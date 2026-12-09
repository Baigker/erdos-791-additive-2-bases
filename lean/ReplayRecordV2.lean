import UpperBoundV2
import Lean.Data.Json

/-! Streaming V2 certificate replay. Mathematical checks are shared with the kernel theorems.
The integer-only JSON parser below adapts Lean 4.12 Lean.Data.Json.Parser, copyright
Gabriel Ebner and Marc Huisinga, under the Apache License 2.0. -/
open Lean TwoBasisV2
namespace V2Replay

namespace StrictJSON
open Std.Internal.Parsec
open Std.Internal.Parsec.String
open Lean.Json.Parser (str lookahead numSign nat)

mutual

  partial def arrayCore (acc : Array Json) : Parser (Array Json) := do
    let hd ← anyCore
    let acc' := acc.push hd
    let c ← any
    if c == ']' then
      ws
      return acc'
    else if c == ',' then
      ws
      arrayCore acc'
    else
      fail "unexpected character in array"

  partial def objectCore (kvs : RBNode String (fun _ => Json)) : Parser (RBNode String (fun _ => Json)) := do
    lookahead (fun c => c == '"') "\""; skip;
    let k ← str; ws
    if (kvs.find compare k).isSome then fail "duplicate JSON member"
    lookahead (fun c => c == ':') ":"; skip; ws
    let v ← anyCore
    let c ← any
    if c == '}' then
      ws
      return kvs.insert compare k v
    else if c == ',' then
      ws
      objectCore (kvs.insert compare k v)
    else
      fail "unexpected character in object"

  partial def anyCore : Parser Json := do
    let c ← peek!
    if c == '[' then
      skip; ws
      let c ← peek!
      if c == ']' then
        skip; ws
        return Json.arr (Array.mkEmpty 0)
      else
        let a ← arrayCore (Array.mkEmpty 4)
        return Json.arr a
    else if c == '{' then
      skip; ws
      let c ← peek!
      if c == '}' then
        skip; ws
        return Json.obj (RBNode.leaf)
      else
        let kvs ← objectCore RBNode.leaf
        return Json.obj kvs
    else if c == '\"' then
      skip
      let s ← str
      ws
      return Json.str s
    else if c == 'f' then
      skipString "false"; ws
      return Json.bool false
    else if c == 't' then
      skipString "true"; ws
      return Json.bool true
    else if c == 'n' then
      skipString "null"; ws
      return Json.null
    else if c == '-' || ('0' <= c && c <= '9') then
      let sign ← numSign
      let n ← nat
      ws
      return Json.num (JsonNumber.fromInt (sign*(n:Int)))
    else
      fail "unexpected input"

end

def any : Parser Json := do
  ws
  let res ← anyCore
  eof
  return res


def parse (s : String) : Except String Json := Parser.run any s
end StrictJSON

private abbrev Check := Except String

private def require (ok : Bool) (msg : String) : Check Unit :=
  if ok then .ok () else .error msg

private def tuple (j : Json) (n : Nat) : Check (Array Json) := do
  let xs ← j.getArr?
  require (xs.size == n) "wrong tuple length"
  return xs

private def parseBracket (j : Json) : Check Bracket := do
  let t ← tuple j 3
  let kind ← t[0]!.getStr?
  require (kind == "lo" || kind == "hi") "unknown bracket"
  return ⟨kind == "lo",← t[1]!.getNat?,← t[2]!.getNat?⟩

private def optionalRows (j : Json) (k : String) : Check (Array Json) := do
  let obj ← j.getObj?
  match obj.find compare k with
  | none => return #[]
  | some v => v.getArr?

private def parsePrices (j : Json) : Check Prices := do
  let obj ← j.getObj?
  let keys := ["intervals","linear","products","scale","squares"]
  require (obj.fold (fun ok k _ => ok && keys.contains k) true) "unknown price field"
  let sc ← match obj.find compare "scale" with
    | none => pure 1
    | some v => v.getNat?
  let intervals ← (← j.getObjVal? "intervals" >>= Json.getArr?).mapM fun row => do
    let v ← tuple row 3
    return (⟨← v[0]!.getNat?,← v[1]!.getNat?,← v[2]!.getNat?⟩ : IntervalPrice)
  let linear ← (← optionalRows j "linear").mapM fun row => do
    let v ← tuple row 2
    return (← parseBracket v[0]!,← v[1]!.getNat?)
  let products ← (← optionalRows j "products").mapM fun row => do
    let v ← tuple row 3
    return (← parseBracket v[0]!,← parseBracket v[1]!,← v[2]!.getNat?)
  let squares ← (← optionalRows j "squares").mapM fun row => do
    let v ← tuple row 2
    let coeff ← (← v[1]!.getArr?).mapM Json.getInt?
    return (← v[0]!.getNat?,coeff)
  return ⟨intervals.toList,linear.toList,products.toList,sc,squares.toList⟩

private def params (j : Json) : Check (Parameters × Box) := do
  let n := fun k => j.getObjVal? k >>= Json.getNat?
  require ((← n "version") == 2 && (← j.getObjVal? "mode" >>= Json.getStr?) == "EXTREMAL_BNB") "wrong V2 format"
  let P : Parameters := ⟨← n "M",← n "D",← n "c_num",← n "c_den",← n "gamma_num",← n "gamma_den"⟩
  let v := fun k => do
    let a ← j.getObjVal? k >>= Json.getArr?
    require (a.size == P.m+1) "wrong corner length"
    a.mapM Json.getNat?
  let l ← v "L"
  let u ← v "U"
  let box : Box := ⟨l,u⟩
  require (checkRoot P box) "root box fails"
  return (P,box)

private structure Counts where
  splits : Nat := 0
  refs : Nat := 0
  intervals : Nat := 0
  products : Nat := 0

private def Counts.toObject (c : Counts) : Json := Id.run do
  let pairs := [("S",c.splits),("R",c.refs),("A",c.intervals),("B2",c.products)]
  return Json.mkObj ((pairs.filter (fun p => p.2>0)).map (fun p => (p.1,toJson p.2)))

private structure Cursor where
  pending : List (Json × Box)
  counts : Counts

/-- Run all loaded nodes until the next preorder reference requires a new shard row. -/
private partial def advance (P : Parameters) (state : Cursor) : IO Cursor := do
  match state.pending with
  | [] => return state
  | (node,b)::rest =>
    let tag ← IO.ofExcept (node.getArrVal? 0 >>= Json.getStr?)
    let c := state.counts
    match tag with
    | "R" => return state
    | "S" =>
      let v ← IO.ofExcept (tuple node 5)
      let i ← IO.ofExcept v[1]!.getNat?
      let z ← IO.ofExcept v[2]!.getNat?
      unless checkSplit P b i z do throw (IO.userError "invalid split")
      advance P ⟨(v[3]!,leftBox P.m b i z)::(v[4]!,rightBox P.m b i z)::rest,
          {c with splits := c.splits+1}⟩
    | "A" =>
      let v ← IO.ofExcept (tuple node 3)
      let a ← IO.ofExcept v[1]!.getNat?
      let e ← IO.ofExcept v[2]!.getNat?
      unless checkLeafA P b a e do throw (IO.userError "A leaf fails strict bound")
      advance P ⟨rest,{c with intervals := c.intervals+1}⟩
    | "B2" =>
      let v ← IO.ofExcept (tuple node 2)
      let prices ← IO.ofExcept (parsePrices v[1]!)
      unless checkLeafB2 P b prices do throw (IO.userError "B2 leaf fails strict bound or payload")
      advance P ⟨rest,{c with products := c.products+1}⟩
    | _ => throw (IO.userError "unknown certificate node")

private def consume (P : Parameters) (state : Cursor) (line : String) : IO Cursor := do
  match state.pending with
  | [] => throw (IO.userError "unreferenced shard row")
  | (node,b)::rest =>
    let ref ← IO.ofExcept (tuple node 2)
    let expected ← IO.ofExcept ref[1]!.getNat?
    let row ← IO.ofExcept (StrictJSON.parse line >>= (tuple · 2))
    let idx ← IO.ofExcept row[0]!.getNat?
    unless idx == expected do throw (IO.userError "wrong preorder reference")
    advance P ⟨(row[1]!,b)::rest,{state.counts with refs := state.counts.refs+1}⟩

private def sha256 (p : System.FilePath) : IO String := do
  let r ← IO.Process.output {cmd := "sha256sum",args := #["--",p.toString]}
  unless r.exitCode == 0 do throw (IO.userError "sha256sum failed")
  let value := r.stdout.take 64
  unless value.length == 64 do throw (IO.userError "incomplete SHA-256")
  return value

/-- Hash and decompress the same private byte snapshot. -/
private def withSnapshot {α : Type} (path : System.FilePath) (use : System.FilePath → IO α) : IO α :=
  IO.FS.withTempFile fun dst temp => do
    let src ← IO.FS.Handle.mk path .read
    repeat
      let block ← src.read (1024*1024)
      if block.isEmpty then break
      dst.write block
    dst.flush
    use temp

private def readShard (P : Parameters) (base : System.FilePath) (state : Cursor) (spec : Json) :
    IO (Cursor × String) := do
  let name ← IO.ofExcept (spec.getObjVal? "file" >>= Json.getStr?)
  let expected ← IO.ofExcept (spec.getObjVal? "sha256" >>= Json.getStr?)
  let n ← IO.ofExcept (spec.getObjVal? "count" >>= Json.getNat?)
  let rel : System.FilePath := name
  let source ← IO.FS.realPath (base/rel)
  unless !rel.isAbsolute && base.components.isPrefixOf source.components && base != source do
    throw (IO.userError "invalid shard path")
  withSnapshot source fun file => do
    let digest ← sha256 file
    unless digest == expected do throw (IO.userError "shard digest mismatch")
    let child ← IO.Process.spawn {cmd := "gzip",args := #["-dc","--",file.toString],stdout := .piped}
    let updated ← try
      let mut current := state
      for _ in [:n] do
        let line ← child.stdout.getLine
        if line.isEmpty then throw (IO.userError "fewer rows than declared")
        current ← consume P current line
      unless (← child.stdout.getLine).isEmpty do throw (IO.userError "surplus shard rows")
      pure current
    catch err =>
      try child.kill catch _ => pure ()
      let _ ← child.wait
      throw err
    unless (← child.wait) == 0 do throw (IO.userError "gzip failed")
    return (updated,digest)

def run (path : System.FilePath) : IO Unit := do
  let base ← IO.FS.realPath (path.parent.getD ".")
  let (doc,hash) ← withSnapshot path fun file => do
    let contents ← if path.extension == some "gz" then do
      let r ← IO.Process.output {cmd := "gzip",args := #["-dc","--",file.toString]}
      unless r.exitCode == 0 do throw (IO.userError "manifest decompression failed")
      pure r.stdout
    else IO.FS.readFile file
    return (← IO.ofExcept (StrictJSON.parse contents),← sha256 file)
  let (P,b) ← IO.ofExcept (params doc)
  let tree ← IO.ofExcept (doc.getObjVal? "proof")
  let shards ← IO.ofExcept (doc.getObjVal? "shards" >>= Json.getArr?)
  let mut cursor ← advance P ⟨[(tree,b)],{}⟩
  let mut hashes : Array String := #[]
  for s in shards do
    let (next,digest) ← readShard P base cursor s
    cursor := next
    hashes := hashes.push digest
  unless cursor.pending.isEmpty do throw (IO.userError "unresolved reference after final shard")
  let result := Json.mkObj [("verified",toJson true),("target",toJson #[P.num,P.den]),
    ("nodes",cursor.counts.toObject),("manifest_sha256",toJson hash),("shard_sha256",toJson hashes)]
  IO.println result.compress

end V2Replay

def main : List String → IO Unit
  | [path] => V2Replay.run path
  | _ => throw (IO.userError "usage: ReplayRecordV2 manifest.json")
