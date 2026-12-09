import Lean
import KernelCalibrationV2
import UpperBoundV2
open Lean TwoBasisV2
macro "useFuelSort" : tactic => do
  let privateId (s : String) := mkIdent (Name.str ((Name.num `_private.UpperBoundV2 0).str "TwoBasisV2") s)
  let upper := privateId "upperPoly"
  let canon := privateId "canonical"
  `(tactic| (unfold checkLeafB2 $upper:ident $canon:ident; simp only [CalibrationSort.sort_eq_length]))
macro "cornerCost" p:term:max b:term:max ps:term:max : term => do
  let cost := mkIdent (Name.str ((Name.num `_private.UpperBoundV2 0).str "TwoBasisV2") "upperPoly")
  `($cost:ident $p $b $ps)
theorem sameCornerCost (q : Parameters) (num den : Nat) (b : Box) (s : Prices) :
    cornerCost ({q with num:=num, den:=den} : Parameters) b s = cornerCost q b s := by
  rfl
#print axioms sameCornerCost
