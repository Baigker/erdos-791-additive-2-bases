import Lean.Data.Json.Parser

/-! Exact replay of the published 32-bin certificate. All polynomial values
are in units of D⁻². Read one gzip JSONL row at each reference in preorder.
Only the two leaf rules present in this certificate are accepted. -/

open Lean
namespace RecordReplay

private abbrev Check := Except String
private abbrev Corner := Array Int
private def bins : Nat := 32
private def grid : Int := 65536
private def num : Int := 227
private def den : Int := 500

private def require (test : Bool) (message : String) : Check Unit :=
  unless test do throw message

private def tuple (j : Json) (size : Nat) : Check (Array Json) := do
  let v ← j.getArr?
  require (v.size == size) "wrong tuple length"
  return v

private def endpoints (v : Array Json) (start : Nat) : Check (Nat × Nat) := do
  let a ← v[start]!.getNat?
  let b ← v[start+1]!.getNat?
  require (a < b && b ≤ bins) "invalid interval"
  return (a,b)

private def root (doc : Json) : Check (Corner × Corner) := do
  require ((← (← doc.getObjVal? "mode").getStr?) == "HYBRID_BNB") "invalid mode"
  for (key, value) in [("M", (bins : Int)), ("D", grid), ("c_num", num), ("c_den", den)] do
    require ((← (← doc.getObjVal? key).getInt?) == value) ("incorrect " ++ key)
  let readCorner := fun (key : String) => do
    let v ← tuple (← doc.getObjVal? key) (bins+1)
    v.mapM Json.getInt?
  let l ← readCorner "L"
  let u ← readCorner "U"
  require (l[0]! == 0 && u[0]! == 0 && l[bins]! == grid && u[bins]! == grid)
    "wrong root endpoints"
  for s in [0:bins] do
    require (l[s]! ≤ u[s]! && l[s]! ≤ l[s+1]! && u[s]! ≤ u[s+1]!) "invalid root box"
    if s > 0 then
      let m : Int := bins
      let i : Int := s
      require (den*m*l[s]!^2 ≤ 2*num*i*grid^2) "invalid root lower bound"
      if 2*s < bins then
        require ((m*den-2*num*(m-2*i))*grid^2 ≤ den*m*u[s]!^2) "invalid root upper bound"
      else require (u[s]! == grid) "unjustified root upper bound"
  return (l,u)

/-- Scaled cumulative mass of ordered pairs whose bin sum is below s. -/
private def prefixPairs (f : Corner) (s : Nat) : Int := Id.run do
  let mut total := 0
  for k in [0:s] do
    total := total + (f[k+1]! - f[k]!) * f[s-k]!
  return total

private def coeffIndex (i j : Nat) := min i j * (bins+1) + max i j

private def addCoeff (q : Array Int) (i j : Nat) (v : Int) : Array Int :=
  q.modify (coeffIndex i j) (· + v)

/-- Expand S_s = ∑ F_i F_(s+1-i) − ∑ F_i F_(s-i). -/
private def addPrefix (q : Array Int) (s : Nat) (w : Int) : Array Int := Id.run do
  let mut q := q
  for i in [1:s+1] do q := addCoeff q i (s+1-i) w
  for i in [1:s] do q := addCoeff q i (s-i) (-w)
  return q

/-- In the coordinates X_i = D F_i a bracket is sign*(X_t-X_s)+bias. -/
private structure Bracket where
  s : Nat
  t : Nat
  sign : Int
  bias : Int

private def bracket (spec : Json) (l u : Corner) : Check Bracket := do
  let v ← tuple spec 3
  let (s,t) ← endpoints v 1
  match ← v[0]!.getStr? with
  | "lo" => return ⟨s,t,1,-max 0 (l[t]!-u[s]!)⟩
  | "hi" => return ⟨s,t,-1,u[t]!-l[s]!⟩
  | _ => throw "unknown bracket"

private def Bracket.addLinear (b : Bracket) (v : Array Int) (weight : Int) :=
  (v.modify b.t (· + weight*b.sign)).modify b.s (· - weight*b.sign)

private def optionalRows (j : Json) (key : String) : Check (Array Json) := do
  match (← j.getObj?).find compare key with
  | none => return #[]
  | some v => v.getArr?

private def productLeaf (proof : Json) (l u : Corner) : Check Unit := do
  let mut q := Array.mkArray ((bins+1)*(bins+1)) (0 : Int)
  let mut lin := Array.mkArray (bins+1) (0 : Int)
  let mut bias : Int := 0
  let mut width : Int := 0
  for row in ← (← proof.getObjVal? "intervals").getArr? do
    let v ← tuple row 3
    let (a,b) ← endpoints v 0
    let w : Int := ← v[2]!.getNat?
    width := width + w*(b-a : Nat)
    q := addPrefix (addPrefix q b w) (a-1) (-w)
  for row in ← optionalRows proof "linear" do
    let v ← tuple row 2
    let f ← bracket v[0]! l u
    let w : Int := ← v[1]!.getNat?
    lin := f.addLinear lin (w*grid)
    bias := bias + w*grid*f.bias
  for row in ← optionalRows proof "products" do
    let v ← tuple row 3
    let f ← bracket v[0]! l u
    let g ← bracket v[1]! l u
    let w : Int := ← v[2]!.getNat?
    bias := bias + w*f.bias*g.bias
    lin := f.addLinear lin (w*g.bias)
    lin := g.addLinear lin (w*f.bias)
    let z := w*f.sign*g.sign
    q := addCoeff q f.t g.t z
    q := addCoeff q f.s g.s z
    q := addCoeff q f.s g.t (-z)
    q := addCoeff q f.t g.s (-z)
  let mut total := bias
  for i in [0:bins+1] do
    let c := lin[i]!
    total := total + c*(if c > 0 then u[i]! else l[i]!)
    for j in [i:bins+1] do
      let c := q[coeffIndex i j]!
      if c != 0 then
        let corner := if c > 0 then u else l
        total := total + c*corner[i]!*corner[j]!
  require ((bins : Int)*den*total < 2*num*grid^2*width) "B2 leaf fails strict bound"

private structure Counts where
  splits : Nat := 0
  intervals : Nat := 0
  products : Nat := 0
  refs : Nat := 0
deriving Repr

private partial def walk (readRow : IO String) (node : Json) (l u : Corner)
    (count : Counts) : IO Counts := do
  let tag ← IO.ofExcept ((node.getArrVal? 0).bind Json.getStr?)
  match tag with
  | "S" =>
    let v ← IO.ofExcept (tuple node 5)
    let k ← IO.ofExcept v[1]!.getNat?
    let m ← IO.ofExcept v[2]!.getInt?
    unless 0 < k && k < bins && l[k]! < m && m < u[k]! do throw (IO.userError "invalid split")
    let left := u.mapIdx fun i x => if i ≤ k then min m x else x
    let right := l.mapIdx fun i x => if k ≤ i then max m x else x
    let count ← walk readRow v[3]! l left {count with splits := count.splits+1}
    walk readRow v[4]! right u count
  | "R" =>
    let v ← IO.ofExcept (tuple node 2)
    let idx ← IO.ofExcept v[1]!.getNat?
    let line ← readRow
    let result ← IO.ofExcept do
      let row ← tuple (← Json.parse line) 2
      require ((← row[0]!.getNat?) == idx) "wrong subtree reference"
      return row[1]!
    try walk readRow result l u {count with refs := count.refs+1}
    catch e => throw (IO.userError s!"subtree {idx}: {e}")
  | "A" =>
    IO.ofExcept do
      let v ← tuple node 3
      let (a,b) ← endpoints v 1
      require ((bins : Int)*den*(prefixPairs u b - prefixPairs l (a-1))
        < 2*num*(b-a : Nat)*grid^2) "A leaf fails strict bound"
    return {count with intervals := count.intervals+1}
  | "B2" =>
    let v ← IO.ofExcept (tuple node 2)
    IO.ofExcept (productLeaf v[1]! l u)
    return {count with products := count.products+1}
  | _ => throw (IO.userError ("unknown node: " ++ tag))

/-- The immutable shard is hashed before it is decompressed. Integer inequalities
are recomputed from the manifest and the tree; recorded replay results are unused. -/
def run (manifest : System.FilePath) : IO Unit := do
  let doc ← IO.ofExcept (Json.parse (← IO.FS.readFile manifest))
  let (l,u) ← IO.ofExcept (root doc)
  let proof ← IO.ofExcept (doc.getObjVal? "proof")
  let shards ← IO.ofExcept (doc.getObjVal? "shards" >>= (tuple · 1))
  let shard := shards[0]!
  let filename ← IO.ofExcept (shard.getObjVal? "file" >>= Json.getStr?)
  let expected ← IO.ofExcept (shard.getObjVal? "sha256" >>= Json.getStr?)
  let rows ← IO.ofExcept (shard.getObjVal? "count" >>= Json.getNat?)
  unless filename == "upper/finish32_4540a.tree.jsonl.gz" &&
      expected == "846622ac8d56f808dae63c1c8263a04a59c3917c74f985864a4fd7daab6bf604" do
    throw (IO.userError "unexpected record shard")
  let path := (manifest.parent.getD ".") / filename
  let hash ← IO.Process.output {cmd := "sha256sum", args := #["--",path.toString]}
  unless hash.exitCode == 0 && hash.stdout.startsWith (expected ++ " ") do
    throw (IO.userError "shard digest mismatch")
  let child ← IO.Process.spawn {cmd := "gzip", args := #["-dc","--",path.toString], stdout := .piped}
  let count ← try
    let count ← walk child.stdout.getLine proof l u {}
    unless (← child.stdout.getLine).isEmpty do throw (IO.userError "surplus subtree")
    pure count
  catch e =>
    child.kill
    let _ ← child.wait
    throw e
  unless (← child.wait) == 0 do throw (IO.userError "gzip failed")
  unless count.refs == rows do throw (IO.userError "wrong subtree count")
  IO.println s!"227/500 verified: S={count.splits} A={count.intervals} B2={count.products} R={count.refs}"

end RecordReplay

def main : List String → IO Unit
  | [manifest] => RecordReplay.run manifest
  | _ => throw (IO.userError "usage: ReplayRecord results/UPPER_RECORD_CERTIFICATE.json")
