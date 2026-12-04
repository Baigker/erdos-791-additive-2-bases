import Init

/-! Finite-bin reduction for additive two-bases (Theorem 1 of paper/main.tex).
The pigeonhole argument counts unordered representations with multiplicity.
Its matrix form and the asymptotic corollary use natural numbers with all denominators cleared.
The record corollary names its grid premise.
-/

namespace TwoBasis

/-- Clamp the right endpoint N into the last bin. -/
def bin (M N x : Nat) := min (x * M / N) (M - 1)

theorem bin_right_endpoint (M : Nat) {N : Nat} (hN : 0 < N) : bin M N N = M - 1 := by
  unfold bin
  rw [Nat.mul_div_cancel_left M hN, Nat.min_eq_right (by omega)]

theorem bin_of_lt {x N M : Nat} (hx : x < N) (hM : 0 < M) :
    bin M N x = x * M / N := by
  have h : x * M / N < M := (Nat.div_lt_iff_lt_mul (by omega)).2 (by
    simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right hx hM)
  exact Nat.min_eq_left (by omega)

def window (a b i j : Nat) : Bool :=
  decide (a - 1 ≤ i + j ∧ i + j < b)

theorem floor_bins {M N x y a b : Nat} (hM : 0 < M) (hN : 0 < N)
    (hb : b ≤ M) (lo : a * N ≤ (x + y) * M)
    (hi : (x + y) * M < b * N) :
    window a b (bin M N x) (bin M N y) := by
  have top := Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_right N hb)
  rw [Nat.add_mul] at lo hi top
  let i := x * M / N
  let j := y * M / N
  have ix : i < M := (Nat.div_lt_iff_lt_mul hN).2 (by omega)
  have jy : j < M := (Nat.div_lt_iff_lt_mul hN).2 (by omega)
  have ixlo : i * N ≤ x * M := Nat.div_mul_le_self ..
  have jylo : j * N ≤ y * M := Nat.div_mul_le_self ..
  have ixhi : x * M < (i + 1) * N :=
    (Nat.div_lt_iff_lt_mul hN).1 (Nat.lt_succ_self i)
  have jyhi : y * M < (j + 1) * N :=
    (Nat.div_lt_iff_lt_mul hN).1 (Nat.lt_succ_self j)
  have sumHi : i + j < b := Nat.lt_of_mul_lt_mul_right
    (show (i + j) * N < b * N by rw [Nat.add_mul]; omega)
  have sumLo : a < (i + 1) + (j + 1) := Nat.lt_of_mul_lt_mul_right
    (show a * N < ((i + 1) + (j + 1)) * N by rw [Nat.add_mul]; omega)
  have ex : bin M N x = i := Nat.min_eq_left (by change i ≤ M - 1; omega)
  have ey : bin M N y = j := Nat.min_eq_left (by change j ≤ M - 1; omega)
  rw [ex, ey]
  exact decide_eq_true (And.intro (by omega) sumHi)

/-- Each unordered pair of list positions occurs once, including the diagonal. -/
def triangle : List Nat → List Nat
  | [] => []
  | x :: xs => ((x :: xs).map (x + ·)) ++ triangle xs

private theorem sum_mem {x y : Nat} {A : List Nat} (hx : x ∈ A) (hy : y ∈ A) :
    x + y ∈ triangle A := by
  induction A with
  | nil => simp at hx
  | cons z zs ih =>
    simp only [triangle, List.mem_append, List.mem_map]
    rcases List.mem_cons.1 hx with h | h
    · subst x
      exact Or.inl ⟨y, hy, rfl⟩
    rcases List.mem_cons.1 hy with h' | h'
    · subst y
      exact Or.inl ⟨x, hx, Nat.add_comm ..⟩
    · exact Or.inr (ih h h')

/-- For a symmetric window, this counts ordered pairs. -/
def capacity (w : Nat → Nat → Bool) : List Nat → Nat
  | [] => 0
  | x :: xs => (if w x x then 1 else 0) + 2 * xs.countP (w x) + capacity w xs

private theorem triangle_le (A : List Nat) (t : Nat → Bool)
    (w : Nat → Nat → Bool) (outer : ∀ x y, t (x + y) → w x y) :
    2 * (triangle A).countP t ≤ capacity w A + A.length := by
  induction A with
  | nil => simp [triangle, capacity]
  | cons x xs ih =>
    have row : xs.countP (t ∘ (x + ·)) ≤ xs.countP (w x) :=
      List.countP_mono_left (fun y _ => outer x y)
    simp only [triangle, capacity, List.countP_append, List.countP_map,
      List.countP_cons, List.length_cons, Function.comp_apply]
    by_cases ht : t (x + x) = true
    · have hw := outer x x ht
      simp [ht, hw] <;> omega
    · by_cases hw : w x x = true <;> simp [ht, hw] <;> omega

private theorem length_le_of_subset {xs ys : List Nat} (nd : xs.Nodup)
    (sub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨fresh, distinct⟩ := List.nodup_cons.1 nd
    have hx := sub x (List.mem_cons_self ..)
    have pos := List.length_pos_iff_exists_mem.2 ⟨x, hx⟩
    have rest := ih distinct (ys := ys.erase x) (by
      intro y hy
      apply (List.mem_erase_of_ne (by intro h; exact fresh (h ▸ hy))).2
      exact sub _ (List.mem_cons_of_mem _ hy))
    rw [List.length_erase_of_mem hx] at rest
    simp only [List.length_cons]
    omega

def cut (M x : Nat) := (x + M - 1) / M

private theorem cut_bounds {M : Nat} (hM : 0 < M) (x : Nat) :
    x ≤ cut M x * M ∧ cut M x * M < x + M := by
  have lo := Nat.div_mul_le_self (x + M - 1) M
  have hi := (Nat.div_lt_iff_lt_mul hM).1 (Nat.lt_succ_self ((x + M - 1) / M))
  rw [Nat.succ_mul] at hi
  unfold cut
  omega

def Covers (A : List Nat) (N : Nat) : Prop :=
  ∀ t, t ≤ N → ∃ x ∈ A, ∃ y ∈ A, x + y = t

/-- The finite inequality before division by 2(b-a)k² in Theorem 1. -/
theorem finite_bin_reduction {M N : Nat} (hM : 0 < M) (hN : 0 < N)
    {A : List Nat} (cover : Covers A N) {a b : Nat} (hab : a < b) (hb : b ≤ M) :
    2 * ((b - a) * N) ≤ M *
      (capacity (fun x y => window a b (bin M N x) (bin M N y)) A + A.length + 2) := by
  let l := cut M (a * N)
  let u := cut M (b * N)
  let t := fun n : Nat => decide (a * N ≤ n * M ∧ n * M < b * N)
  let w := fun x y => window a b (bin M N x) (bin M N y)
  have hl := cut_bounds hM (a * N)
  have hu := cut_bounds hM (b * N)
  change a * N ≤ l * M ∧ l * M < a * N + M at hl
  change b * N ≤ u * M ∧ u * M < b * N + M at hu
  have ab := Nat.mul_le_mul_right N (Nat.le_of_lt hab)
  have lu : l ≤ u := by
    apply Nat.le_of_not_gt
    intro h
    have hgap := Nat.mul_le_mul_right M h
    rw [Nat.succ_mul] at hgap
    omega
  have count : u - l ≤ (triangle A).countP t := by
    rw [List.countP_eq_length_filter]
    have sub : ∀ n ∈ List.range' l (u - l), n ∈ (triangle A).filter t := by
      intro n hn
      obtain ⟨ln, nu⟩ := List.mem_range'_1.1 hn
      have low := Nat.le_trans hl.1 (Nat.mul_le_mul_right M ln)
      have hsu : n + 1 ≤ u := by omega
      have hnu := Nat.mul_le_mul_right M hsu
      rw [Nat.succ_mul] at hnu
      have high : n * M < b * N := by omega
      have top := Nat.lt_of_lt_of_le high (Nat.mul_le_mul_right N hb)
      rw [Nat.mul_comm M N] at top
      obtain ⟨x, hx, y, hy, e⟩ :=
        cover n (Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right top))
      exact List.mem_filter.2 ⟨e ▸ sum_mem hx hy, decide_eq_true ⟨low, high⟩⟩
    simpa using length_le_of_subset (List.nodup_range' l (u - l)) sub
  have outer : ∀ x y, t (x + y) → w x y := by
    intro x y h
    obtain ⟨lo, hi⟩ := of_decide_eq_true h
    exact floor_bins hM hN hb lo hi
  have pairs := triangle_le A t w outer
  have hlen : (b - a) * N ≤ (u - l) * M + M := by
    rw [Nat.mul_sub_right_distrib, Nat.mul_sub_right_distrib]
    omega
  have scaled := Nat.mul_le_mul_right M
    (show 2 * (u - l) ≤ capacity w A + A.length by omega)
  rw [Nat.mul_assoc] at scaled
  change 2 * ((b - a) * N) ≤ M * (capacity w A + A.length + 2)
  rw [Nat.mul_comm M, Nat.add_mul, Nat.mul_comm 2 M]
  omega

/-- Sum over the bin indices 0, …, M-1. -/
def binSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => binSum n f + f n

private theorem binSum_add (n : Nat) (f g : Nat → Nat) :
    binSum n (fun i => f i + g i) = binSum n f + binSum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [binSum, ih]; omega

private theorem binSum_zero (n : Nat) : binSum n (fun _ => 0) = 0 := by
  induction n <;> simp [binSum, *]

private theorem binSum_single (M i : Nat) (v : Nat) :
    binSum M (fun j => if i = j then v else 0) = if i < M then v else 0 := by
  induction M with
  | zero => simp [binSum]
  | succ n ih =>
    simp only [binSum, ih]
    split <;> split <;> split <;> omega

private def weighted : List Nat → (Nat → Nat) → Nat
  | [], _ => 0
  | x :: xs, f => f x + weighted xs f

private theorem weighted_add (xs : List Nat) (f g : Nat → Nat) :
    weighted xs (fun x => f x + g x) = weighted xs f + weighted xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [weighted, ih]; omega

private theorem weighted_count (xs : List Nat) (f : Nat → Bool) :
    weighted xs (fun x => if f x then 1 else 0) = xs.countP f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [weighted, List.countP_cons, ih]; omega

/-- Integer bin occupancies; their sum is the size of the basis. -/
def occupancy (idx : Nat → Nat) (A : List Nat) (i : Nat) :=
  A.countP fun x => decide (idx x = i)

private theorem group_bins (M : Nat) (idx : Nat → Nat) (bound : ∀ x, idx x < M)
    (A : List Nat) (f : Nat → Nat) :
    weighted A (fun x => f (idx x)) = binSum M (fun i => occupancy idx A i * f i) := by
  induction A with
  | nil => simp [weighted, occupancy, binSum_zero]
  | cons x xs ih =>
    have row (i : Nat) :
        occupancy idx (x :: xs) i * f i =
        occupancy idx xs i * f i + (if idx x = i then f (idx x) else 0) := by
      by_cases hi : idx x = i <;>
        simp [occupancy, List.countP_cons, hi, Nat.add_mul]
    simp only [weighted, ih, row, binSum_add, binSum_single, if_pos (bound x)]
    omega

private theorem bin_lt {M : Nat} (hM : 0 < M) (N x : Nat) : bin M N x < M := by
  have h : bin M N x ≤ M - 1 := Nat.min_le_right ..
  omega

theorem occupancy_total {M : Nat} (hM : 0 < M) (N : Nat) (A : List Nat) :
    binSum M (occupancy (bin M N) A) = A.length := by
  have one : weighted A (fun _ => 1) = A.length := by
    induction A <;> simp [weighted, *, Nat.add_comm]
  have e := group_bins M (bin M N) (bin_lt hM N) A (fun _ => 1)
  simpa using (e.symm.trans one)

private def ordered (w : Nat → Nat → Bool) (A B : List Nat) :=
  weighted A fun x => B.countP (w x)

private theorem ordered_cons_right (w : Nat → Nat → Bool) (A B : List Nat) (y : Nat) :
    ordered w A (y :: B) = ordered w A B + A.countP (fun x => w x y) := by
  unfold ordered
  simp only [List.countP_cons, weighted_add, weighted_count]

private theorem capacity_ordered (w : Nat → Nat → Bool) (symm : ∀ x y, w x y = w y x)
    (A : List Nat) : capacity w A = ordered w A A := by
  induction A with
  | nil => rfl
  | cons x xs ih =>
    change _ = (x :: xs).countP (w x) + ordered w xs (x :: xs)
    have eqrow : (fun y => w y x) = w x := funext (fun _ => symm _ _)
    simp only [capacity, List.countP_cons, ordered_cons_right, eqrow, ih]
    omega

/-- Unnormalised quadratic form hᵀW_{a,b}h from the finite reduction. -/
def windowMass (M a b : Nat) (h : Nat → Nat) :=
  binSum M fun i => h i * binSum M fun j => h j * (if window a b i j then 1 else 0)

theorem finite_bin_histogram {M N : Nat} (hM : 0 < M) (hN : 0 < N)
    {A : List Nat} (cover : Covers A N) {a b : Nat} (hab : a < b) (hb : b ≤ M) :
    2 * ((b-a)*N) ≤ M * (windowMass M a b (occupancy (bin M N) A) + A.length + 2) := by
  let idx := bin M N
  let w := fun x y => window a b (idx x) (idx y)
  have symm (x y : Nat) : w x y = w y x := by simp [w, window, Nat.add_comm]
  have row (x : Nat) : A.countP (w x) =
      binSum M (fun j => occupancy idx A j * (if window a b (idx x) j then 1 else 0)) := by
    rw [← weighted_count]
    exact group_bins M idx (bin_lt hM N) A
      (fun j => if window a b (idx x) j then 1 else 0)
  have eqform : capacity w A = windowMass M a b (occupancy idx A) := by
    rw [capacity_ordered _ symm, ordered]
    simp only [row]
    exact group_bins M idx (bin_lt hM N) A
      (fun i => binSum M fun j => occupancy idx A j * (if window a b i j then 1 else 0))
  rw [← eqform]
  exact finite_bin_reduction hM hN cover hab hb

private theorem binSum_cut (M t : Nat) (f : Nat → Nat) :
    binSum M (fun i => if i < t then f i else 0) = binSum (min M t) f := by
  induction M with
  | zero => simp [binSum]
  | succ n ih =>
    by_cases hn : n < t
    · have h₁ : n + 1 ≤ t := by omega
      simp [binSum, ih, hn, Nat.min_eq_left h₁, Nat.min_eq_left (Nat.le_of_lt hn)]
    · have h₁ : t ≤ n := by omega
      simp [binSum, ih, hn, Nat.min_eq_right h₁, Nat.min_eq_right (by omega : t ≤ n+1)]

/-- Integer form of S_s in the replay, with F_s the prefix sum of occupancies. -/
def prefixMass (s : Nat) (h : Nat → Nat) :=
  binSum s fun i => h i * binSum (s-i) h

private def belowMass (M s : Nat) (h : Nat → Nat) :=
  binSum M fun i => h i * binSum M fun j => if i+j < s then h j else 0

private theorem below_eq_prefix (M s : Nat) (hs : s ≤ M) (h : Nat → Nat) :
    belowMass M s h = prefixMass s h := by
  have inner (i : Nat) : (fun j => if i+j < s then h j else 0) =
      (fun j => if j < s-i then h j else 0) := by
    funext j
    split <;> split <;> first | rfl | omega
  have cap (i : Nat) : min M (s-i) = s-i := Nat.min_eq_right (by omega)
  have outer (i : Nat) : h i * binSum (s-i) h =
      (if i < s then h i * binSum (s-i) h else 0) := by
    by_cases hi : i < s
    · simp [hi]
    · simp [hi, Nat.sub_eq_zero_of_le (by omega : s ≤ i), binSum]
  unfold belowMass prefixMass
  simp only [inner, binSum_cut, cap]
  calc
    _ = binSum M (fun i => if i < s then h i * binSum (s-i) h else 0) :=
      congrArg (binSum M) (funext outer)
    _ = _ := by rw [binSum_cut, Nat.min_eq_right hs]

/-- The quadratic window in the kernel theorem is precisely the difference
of the same cumulative pair counts used by the certificate. -/
theorem windowMass_eq_prefix {M a b : Nat} (hab : a < b) (hb : b ≤ M) (h : Nat → Nat) :
    windowMass M a b h + prefixMass (a-1) h = prefixMass b h := by
  rw [← below_eq_prefix M b hb, ← below_eq_prefix M (a-1) (by omega)]
  have cell (i j : Nat) :
      h j * (if window a b i j then 1 else 0) + (if i+j < a-1 then h j else 0) =
      (if i+j < b then h j else 0) := by
    unfold window
    by_cases lo : a-1 ≤ i+j <;> by_cases hi : i+j < b <;>
      simp [lo, hi, show (i+j < a-1) ↔ ¬(a-1 ≤ i+j) by omega] <;> omega
  unfold windowMass belowMass
  rw [← binSum_add]
  apply congrArg (binSum M)
  funext i
  rw [← Nat.mul_add, ← binSum_add]
  exact congrArg (fun row => h i * binSum M row) (funext (cell i))

/-- A rational upper bound on the finite-bin problem, restricted to integer
occupancies. Dividing h by its total gives the simplex vector in the paper.
Only such empirical distributions are needed for bases. -/
def GridUpper (M num den : Nat) : Prop :=
  ∀ h : Nat → Nat, ∃ a b : Nat, a < b ∧ b ≤ M ∧
    den * M * windowMass M a b h ≤ (2 * (b-a)) * (num * (binSum M h)^2)

/-- Any upper bound on the grid gives a finite range bound with the paper's
explicit error M(k+2)/2, including N = 0. -/
theorem range_of_grid {M num den N : Nat} (hM : 0 < M) (grid : GridUpper M num den)
    {A : List Nat} (cover : Covers A N) :
    2 * den * N ≤ 2 * (num * A.length^2) + den * M * (A.length + 2) := by
  by_cases hn : N = 0
  · simp [hn]
  have hN : 0 < N := by omega
  let h := occupancy (bin M N) A
  obtain ⟨a,b,hab,hb,cap⟩ := grid h
  have size : binSum M h = A.length := occupancy_total hM N A
  rw [size] at cap
  let d := b-a
  let err := den * M * (A.length+2)
  have hd : 1 ≤ d := by dsimp [d]; omega
  have grow : err ≤ d * err := by simpa using Nat.mul_le_mul_right err hd
  have fin := Nat.mul_le_mul_left den (finite_bin_histogram hM hN cover hab hb)
  change den * (2 * (d * N)) ≤ den * (M * (windowMass M a b h + A.length + 2)) at fin
  rw [Nat.add_assoc] at fin
  rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc den M, ← Nat.mul_assoc den M] at fin
  have lhs : d * (2 * den * N) = den * (2 * (d * N)) := by ac_rfl
  have rhs : d * (2 * (num * A.length^2)) = (2*d) * (num * A.length^2) := by ac_rfl
  apply Nat.le_of_mul_le_mul_left (c := d) _ (by omega)
  rw [Nat.mul_add, lhs, rhs]
  exact Nat.le_trans fin (Nat.add_le_add cap grow)

private theorem error_small {M q k : Nat} (hk : max 2 (q*M) ≤ k) :
    q*M*(k+2) ≤ 2*k^2 := by
  have h2 : 2 ≤ k := Nat.le_trans (Nat.le_max_left ..) hk
  have hm : q*M ≤ k := Nat.le_trans (Nat.le_max_right ..) hk
  calc
    q*M*(k+2) ≤ k*(2*k) := Nat.mul_le_mul hm (by omega)
    _ = 2*k^2 := by rw [Nat.pow_succ, Nat.pow_one]; ac_rfl

/-- The upper-limit assertion in rational epsilon form. For every positive q,
all sufficiently large bases satisfy N/k² ≤ num/den + 1/q (den > 0).
The quantified statement applies in particular to bases attaining R(k). -/
theorem asymptotic_of_grid {M num den : Nat} (hM : 0 < M) (grid : GridUpper M num den)
    (q : Nat) : ∃ K, ∀ (A : List Nat) (N : Nat), K ≤ A.length → Covers A N →
      den*q*N ≤ (num*q + den)*A.length^2 := by
  refine ⟨max 2 (q*M), ?_⟩
  intro A N hk cover
  have finite := Nat.mul_le_mul_left q (range_of_grid hM grid cover)
  rw [Nat.mul_add] at finite
  have err := Nat.mul_le_mul_left den (error_small hk)
  have left : q * (2 * den * N) = 2 * (den*q*N) := by ac_rfl
  have term : q * (2 * (num * A.length^2)) = 2 * (num*q*A.length^2) := by ac_rfl
  have rem : q * (den*M*(A.length+2)) = den * (q*M*(A.length+2)) := by ac_rfl
  have small : den*(2*A.length^2) = 2*(den*A.length^2) := by ac_rfl
  rw [left, term, rem] at finite
  rw [small] at err
  rw [Nat.add_mul]
  omega

theorem record_range_of_grid (grid : GridUpper 32 227 500) {A : List Nat} {N : Nat}
    (cover : Covers A N) : 500*N ≤ 227*A.length^2 + 8000*(A.length+2) := by
  have h := range_of_grid (by decide : 0 < 32) grid cover
  omega

theorem record_asymptotic_of_grid (grid : GridUpper 32 227 500) (q : Nat) :
    ∃ K, ∀ (A : List Nat) (N : Nat), K ≤ A.length → Covers A N →
      500 * q * N ≤ (227 * q + 500) * A.length^2 :=
  asymptotic_of_grid (by decide : 0 < 32) grid q

#print axioms windowMass_eq_prefix
#print axioms finite_bin_histogram
#print axioms asymptotic_of_grid
#print axioms record_range_of_grid
#print axioms record_asymptotic_of_grid

end TwoBasis
