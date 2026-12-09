import Init
/-! Structural recursion for kernel reduction of concrete calibration polynomials.
Production replay uses the standard merge sort; the lemmas below establish exact agreement. -/
namespace CalibrationSort

def mergeFuel (cmp : α → α → Bool) : Nat → List α → List α → List α
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, x::xs, [] => x::xs
  | f+1, x::xs, y::ys =>
      if cmp x y then x::mergeFuel cmp f xs (y::ys) else y::mergeFuel cmp f (x::xs) ys

theorem merge_eq (cmp : α → α → Bool) (f : Nat) (xs ys : List α)
    (h : xs.length+ys.length ≤ f) : List.merge cmp xs ys = mergeFuel cmp f xs ys := by
  induction f generalizing xs ys with
  | zero =>
    cases xs <;> cases ys <;> simp_all [mergeFuel,List.merge] <;> omega
  | succ f ih =>
    cases xs with
    | nil => simp [mergeFuel,List.merge]
    | cons x xs =>
      cases ys with
      | nil => simp [mergeFuel,List.merge]
      | cons y ys =>
        rw [List.merge,mergeFuel]
        split <;> congr 1 <;> apply ih <;> simp_all [List.length_cons] <;> omega

def sortFuel (cmp : α → α → Bool) : Nat → List α → List α
  | 0,l => l
  | _+1,[] => []
  | _+1,[x] => [x]
  | f+1,x::y::xs =>
    let l := x::y::xs
    let halves := l.splitAt ((l.length+1)/2)
    mergeFuel cmp l.length (sortFuel cmp f halves.1) (sortFuel cmp f halves.2)

theorem sort_eq (cmp : α → α → Bool) (f : Nat) (xs : List α) (h : xs.length ≤ f) :
    List.mergeSort cmp xs = sortFuel cmp f xs := by
  induction f generalizing xs with
  | zero =>
    cases xs <;> simp_all [sortFuel,List.mergeSort]
  | succ f ih =>
    cases xs with
    | nil => simp [sortFuel,List.mergeSort]
    | cons x xs =>
      cases xs with
      | nil => simp [sortFuel,List.mergeSort]
      | cons y ys =>
        let l := x::y::ys
        let halves := List.splitInTwo (n:=l.length) ⟨l,rfl⟩
        have hl := halves.1.2
        have hr := halves.2.2
        have two : 2 ≤ l.length := by simp [l]
        have len : l.length ≤ f+1 := h
        have a := ih halves.1.1 (by omega)
        have b := ih halves.2.1 (by omega)
        rw [List.mergeSort,sortFuel]
        change List.merge cmp (List.mergeSort cmp halves.1.1) (List.mergeSort cmp halves.2.1) =
          mergeFuel cmp l.length (sortFuel cmp f halves.1.1) (sortFuel cmp f halves.2.1)
        rw [merge_eq cmp l.length]
        · rw [a,b]
        · simp only [List.mergeSort_length]; omega

theorem sort_eq_length (cmp : α → α → Bool) (xs : List α) :
    List.mergeSort cmp xs = sortFuel cmp xs.length xs := sort_eq cmp _ _ (by omega)

#print axioms merge_eq
#print axioms sort_eq
#print axioms sort_eq_length

end CalibrationSort
