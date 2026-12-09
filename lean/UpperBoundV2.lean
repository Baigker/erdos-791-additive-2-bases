import Init

namespace TwoBasisV2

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


def GoodWindow (M num den : Nat) (h : Nat → Nat) : Prop :=
  ∃ a b : Nat, a < b ∧ b ≤ M ∧
    den*M*windowMass M a b h ≤ (2*(b-a))*(num*(binSum M h)^2)

def PrefixFloor (M p q : Nat) (h : Nat → Nat) : Prop :=
  ∀ s, 0 < s → s < M → p*s*(binSum M h)^2 ≤ q*M*(binSum s h)^2

def ExtGridUpper (M num den p q : Nat) : Prop :=
  ∀ h, PrefixFloor M p q h → GoodWindow M num den h

private theorem range_at_hist {M num den N : Nat} (hM : 0 < M)
    {A : List Nat} (cover : Covers A N) (good : GoodWindow M num den (occupancy (bin M N) A)) :
    2 * den * N ≤ 2 * (num * A.length^2) + den * M * (A.length + 2) := by
  by_cases hn : N = 0
  · simp [hn]
  have hN : 0 < N := by omega
  let h := occupancy (bin M N) A
  obtain ⟨a,b,hab,hb,cap⟩ := good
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


private theorem finite_at_hist {M num den q N : Nat} {A : List Nat}
    (hM : 0 < M) (hk : max 2 (q*M) ≤ A.length) (cover : Covers A N)
    (good : GoodWindow M num den (occupancy (bin M N) A)) :
    den*q*N ≤ (num*q+den)*A.length^2 := by
  have finite := Nat.mul_le_mul_left q (range_at_hist hM cover good)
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


private theorem square_order {a b : Nat} (h : a^2 ≤ b^2) : a ≤ b := by
  apply Nat.le_of_not_gt
  intro hi
  have hb := Nat.mul_lt_mul_of_pos_right hi (by omega : 0 < a)
  have ha := Nat.mul_le_mul_left b (Nat.le_of_lt hi)
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] at h
  omega

private theorem trivial_range {A : List Nat} {N : Nat} (cover : Covers A N) : N < A.length^2 := by
  have sub : ∀ i ∈ List.range (N+1), i ∈ triangle A := by
    intro i hi
    obtain ⟨x,hx,y,hy,h⟩ := cover i (by have := List.mem_range.1 hi; omega)
    exact h ▸ sum_mem hx hy
  have cnt := length_le_of_subset (List.nodup_range _) sub
  have size (xs : List Nat) : (triangle xs).length ≤ xs.length^2 := by
    induction xs with
    | nil => simp [triangle]
    | cons x xs ih =>
      simp only [triangle,List.length_append,List.length_map,List.length_cons,Nat.pow_two,Nat.succ_mul_succ_eq] at *
      omega
  simp only [List.length_range] at cnt
  exact Nat.lt_of_lt_of_le (by omega) (size A)

private theorem truncate {A : List Nat} {M N s : Nat} (hM : 0<M) (hN : 0<N)
    (hs : 0<s) (hsM : s<M) (cover : Covers A N) :
    ∃ B N', Covers B N' ∧ B.length = binSum s (occupancy (bin M N) A) ∧
       s*N ≤ N'*M+M := by
  let pred := fun x : Nat => decide (bin M N x < s)
  let B := A.filter pred
  let z := cut M (s*N)
  have hz := cut_bounds hM (s*N)
  change s*N ≤ z*M ∧ z*M < s*N+M at hz
  have sn := Nat.mul_pos hs hN
  have zpos : 0<z := by
    by_cases he : z=0
    · simp [he] at hz; omega
    · omega
  have cut_eq : (z-1)+1=z := by omega
  have vz : (z-1)*M+M = z*M := by rw [← Nat.add_one_mul, cut_eq]
  have equiv (x : Nat) : bin M N x < s ↔ x*M < s*N := by
    unfold bin
    have : min (x*M/N) (M-1) < s ↔ x*M/N < s := by omega
    exact this.trans (Nat.div_lt_iff_lt_mul hN)
  have sz : B.length = binSum s (occupancy (bin M N) A) := by
    have grp := group_bins M (bin M N) (bin_lt hM N) A (fun i => if i<s then 1 else 0)
    have row (i : Nat) : occupancy (bin M N) A i * (if i<s then 1 else 0) =
        (if i<s then occupancy (bin M N) A i else 0) := by split <;> simp
    simp only [row,binSum_cut,Nat.min_eq_right (Nat.le_of_lt hsM)] at grp
    have cnt := weighted_count A pred
    simp [pred] at cnt
    rw [← grp, ← List.countP_eq_length_filter]
    exact cnt.symm
  refine ⟨B,z-1,?_,sz,by omega⟩
  intro t ht
  have tm := Nat.mul_le_mul_right M ht
  have ts : t*M < s*N := by omega
  have top := Nat.mul_lt_mul_of_pos_right hsM hN
  rw [Nat.mul_comm M N] at top
  obtain ⟨x,hx,y,hy,he⟩ := cover t (Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right (Nat.lt_trans ts top)))
  have xi := Nat.mul_le_mul_right M (show x ≤ t by omega)
  have yi := Nat.mul_le_mul_right M (show y ≤ t by omega)
  exact ⟨x,List.mem_filter.2 ⟨hx,decide_eq_true ((equiv x).2 (by omega))⟩,
         y,List.mem_filter.2 ⟨hy,decide_eq_true ((equiv y).2 (by omega))⟩,he⟩

private theorem amplify {M p q N s k b n : Nat} (hM : 0<M) (hp : 0<p)
    (hpq : p<q) (hs : 0<s) (large : 2*q*M ≤ N)
    (cutoff : s*N ≤ n*M+M) (bad : q*M*b^2 < p*s*k^2) :
    N ≤ 2*M*n ∧ (p+q)*N*b^2 < 2*p*n*k^2 := by
  have sn : N ≤ s*N := by simpa using Nat.mul_le_mul_right N hs
  have qM : M ≤ q*M := by simpa using Nat.mul_le_mul_right M (show 1≤q by omega)
  have qtwo : 2*q*M = 2*(q*M) := by ac_rfl
  have ntwo : 2*M*n = 2*(n*M) := by ac_rfl
  refine ⟨by rw [ntwo]; omega,?_⟩
  have small := Nat.mul_le_mul_right (s*N) (show p+q+1 ≤ 2*q by omega)
  rw [Nat.succ_mul] at small
  have big := Nat.mul_le_mul_left (2*q) cutoff
  rw [Nat.mul_add] at big
  have gain : (p+q)*(s*N) ≤ 2*q*(n*M) := by omega
  have posN : 0 < N := by
    have := Nat.mul_pos (Nat.mul_pos (by decide : 0<2) (show 0<q by omega)) hM
    omega
  have left := Nat.mul_lt_mul_of_pos_left bad (Nat.mul_pos (show 0<p+q by omega) posN)
  have right := Nat.mul_le_mul_right (p*k^2) gain
  apply Nat.lt_of_mul_lt_mul_left (a := q*M)
  calc
    q*M*((p+q)*N*b^2) = ((p+q)*N)*(q*M*b^2) := by ac_rfl
    _ < ((p+q)*N)*(p*s*k^2) := left
    _ = ((p+q)*(s*N))*(p*k^2) := by ac_rfl
    _ ≤ (2*q*(n*M))*(p*k^2) := right
    _ = q*M*(2*p*n*k^2) := by ac_rfl

/-- Finite natural-number descent. Each failed prefix increases the numerator
of the forbidden ratio by one while retaining a controlled range. -/
theorem prefix_descent_asymptotic {M num den p q : Nat} (hM : 2 ≤ M) (_hn : 0<num)
    (hd : 0<den) (hp : 0<p) (hpq : p<q) (grid : ExtGridUpper M num den p q)
    (e : Nat) (he : 0<e) : ∃ K, ∀ (A : List Nat) (N : Nat),
    K ≤ A.length → Covers A N → den*e*N ≤ (num*e+den)*A.length^2 := by
  let W := 2*p*(den*e)
  let T₀ := 2*p*(num*e+den)
  let B₀ := max (2*q*M) ((max 2 (e*M))^2)
  let N₀ := (2*M)^W*B₀
  have two : 0<2*p := Nat.mul_pos (by decide) hp
  have wpos : 0<W := Nat.mul_pos two (Nat.mul_pos hd he)
  have tb : 2*p ≤ T₀ := by
    have := Nat.mul_le_mul_left (2*p) (show 1≤num*e+den by omega)
    simpa [T₀] using this
  have base : 0<2*M := by omega
  have descend (fuel : Nat) : ∀ (T : Nat) (A : List Nat) (N : Nat), T₀ ≤ T → W ≤ T+fuel →
      (2*M)^fuel*B₀ ≤ N → Covers A N → T*A.length^2 < W*N → False := by
    induction fuel with
    | zero =>
      intro T A N _ ht _ cover bad
      have tw : W≤T := by omega
      have h := Nat.mul_le_mul tw (Nat.le_of_lt (trivial_range cover))
      omega
    | succ f ih =>
      intro T A N ht fuelBound lower cover bad
      have pp : 0 < (2*M)^(f+1) := Nat.pow_pos base
      have bl : B₀≤N := Nat.le_trans (by simpa using Nat.mul_le_mul_right B₀ pp) lower
      have large : 2*q*M ≤ N := Nat.le_trans (Nat.le_max_left ..) bl
      have size := trivial_range cover
      have kbig := square_order (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans bl (Nat.le_of_lt size)))
      let h := occupancy (bin M N) A
      by_cases floor : PrefixFloor M p q h
      · have good := finite_at_hist (by omega : 0<M) kbig cover (grid h floor)
        have scaled := Nat.mul_le_mul_left (2*p) good
        have eq1 : 2*p*(den*e*N) = W*N := by dsimp [W]; ac_rfl
        have eq2 : 2*p*((num*e+den)*A.length^2) = T₀*A.length^2 := by dsimp [T₀]; ac_rfl
        rw [eq1,eq2] at scaled
        have next := Nat.mul_le_mul_right (A.length^2) ht
        omega
      · have witness : ∃ s, 0<s ∧ s<M ∧ q*M*(binSum s h)^2 < p*s*(binSum M h)^2 := by
          apply Classical.byContradiction
          intro no
          apply floor
          intro s hs hm
          apply Nat.le_of_not_gt
          intro wrong
          exact no ⟨s,hs,hm,wrong⟩
        obtain ⟨s,hs,sm,wrong⟩ := witness
        have Npos : 0<N := Nat.lt_of_lt_of_le
          (Nat.mul_pos (Nat.mul_pos (by decide) (show 0<q by omega)) (by omega)) large
        obtain ⟨B,n,cov,card,cutoff⟩ := truncate (by omega : 0<M) Npos hs sm cover
        change B.length = binSum s h at card
        rw [← card,occupancy_total (by omega : 0<M) N A] at wrong
        obtain ⟨shrink,gain⟩ := amplify (by omega : 0<M) hp hpq hs large cutoff wrong
        have nbound : (2*M)^f*B₀ ≤ n := by
          apply Nat.le_of_mul_le_mul_left (c:=2*M) _ base
          calc
            2*M*((2*M)^f*B₀) = (2*M)^(f+1)*B₀ := by rw [Nat.pow_succ]; ac_rfl
            _ ≤ N := lower
            _ ≤ 2*M*n := shrink
        have inc : 2*p*(T+1) ≤ (p+q)*T := by
          have step := Nat.mul_le_mul_right T (show 2*p+1≤p+q by omega)
          rw [Nat.succ_mul] at step
          rw [Nat.mul_succ]
          omega
        apply ih (T+1) B n (by omega) (by omega) nbound cov
        apply Nat.lt_of_mul_lt_mul_left (a:=2*p*A.length^2)
        calc
          2*p*A.length^2*((T+1)*B.length^2) = (2*p*(T+1))*(A.length^2*B.length^2) := by ac_rfl
          _ ≤ ((p+q)*T)*(A.length^2*B.length^2) := Nat.mul_le_mul_right _ inc
          _ = ((p+q)*B.length^2)*(T*A.length^2) := by ac_rfl
          _ ≤ ((p+q)*B.length^2)*(W*N) := Nat.mul_le_mul_left _ (Nat.le_of_lt bad)
          _ = W*((p+q)*N*B.length^2) := by ac_rfl
          _ < W*(2*p*n*A.length^2) := Nat.mul_lt_mul_of_pos_left gain wpos
          _ = 2*p*A.length^2*(W*n) := by ac_rfl
  refine ⟨W*N₀+1,?_⟩
  intro A N hk cover
  apply Nat.le_of_not_gt
  intro fail
  have strict : T₀*A.length^2 < W*N := by
    simpa only [T₀,W,Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_left fail two
  have grow : A.length ≤ A.length^2 := by
    simpa [Nat.pow_two] using Nat.mul_le_mul_left A.length (show 1≤A.length by omega)
  have bigger : A.length^2 ≤ T₀*A.length^2 := by
    simpa using Nat.mul_le_mul_right (A.length^2) (show 1≤T₀ by omega)
  have start : N₀≤N := by
    apply Nat.le_of_not_gt
    intro h
    have low := Nat.mul_le_mul_left W (Nat.le_of_lt h)
    omega
  exact descend W T₀ A N (Nat.le_refl _) (by omega) start cover strict

private theorem sum_mono (n : Nat) {f g : Nat → Nat} (le : ∀ i, i<n → f i ≤ g i) :
    binSum n f ≤ binSum n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add (ih (fun i hi => le i (by omega))) (le n (by omega))

private theorem prefix_le (h : Nat → Nat) {i j : Nat} (le : i≤j) : binSum i h ≤ binSum j h := by
  induction j with
  | zero =>
    have eq : i=0 := by omega
    simp [eq]
  | succ j ih =>
    by_cases h' : i≤j
    · exact Nat.le_trans (ih h') (Nat.le_add_right ..)
    · have : i=j+1 := by omega
      simp [this]

private theorem sum_scale_nat (n : Nat) (h : Nat → Nat) (k : Nat) :
    binSum n (fun i => h i*k) = binSum n h*k := by
  induction n <;> simp [binSum, Nat.add_mul, *]

private theorem window_complement (M s : Nat) (hs : s≤M) (h : Nat → Nat) :
    windowMass M (2*s) M h + (binSum s h)^2 ≤ (binSum M h)^2 := by
  let low := fun i => if i<s then h i else 0
  have cut : binSum M low = binSum s h := by simp [low,binSum_cut,Nat.min_eq_right hs]
  have cap (i : Nat) : binSum M (fun j => h j*(if window (2*s) M i j then 1 else 0)) +
      (if i<s then binSum s h else 0) ≤ binSum M h := by
    by_cases hi : i<s
    · rw [if_pos hi, ← cut, ← binSum_add]
      apply sum_mono
      intro j _
      by_cases hj : j<s
      · have no : window (2*s) M i j = false := by simp [window]; omega
        simp [no,low,hj]
      · cases window (2*s) M i j <;> simp [low,hj]
    · rw [if_neg hi,Nat.add_zero]
      apply sum_mono
      intro j _
      cases window (2*s) M i j <;> simp
  unfold windowMass
  rw [Nat.pow_two,Nat.pow_two,← sum_scale_nat M h,← cut,← sum_scale_nat M low,← binSum_add]
  apply sum_mono
  intro i _
  have bound := Nat.mul_le_mul_left (h i) (cap i)
  rw [Nat.mul_add] at bound
  by_cases hi : i<s <;> simpa [hi,low,cut] using bound

structure Parameters where
  m : Nat
  d : Nat
  num : Nat
  den : Nat
  p : Nat
  q : Nat
  deriving Repr

abbrev Corner := Nat → Nat
structure Box where
  lower : Array Nat
  upper : Array Nat

private def Box.l (b : Box) (i : Nat) := b.lower.getD i 0
private def Box.u (b : Box) (i : Nat) := b.upper.getD i 0

def monoOn (M : Nat) (v : Corner) := ∀ i j, i≤j → j≤M → v i ≤ v j

structure Shape (M : Nat) (b : Box) : Prop where
  lowZero : b.l 0=0
  highZero : b.u 0=0
  lowMono : monoOn M b.l
  highMono : monoOn M b.u

def Inside (P : Parameters) (b : Box) (h : Nat → Nat) : Prop :=
  ∀ i, i≤P.m → binSum P.m h*b.l i ≤ P.d*binSum i h ∧ P.d*binSum i h ≤ binSum P.m h*b.u i

private def allTo (M : Nat) (test : Nat → Bool) := (List.range (M+1)).all test

private theorem allTo_spec {M : Nat} {f : Nat → Bool} (ok : allTo M f = true) (i : Nat) (hi : i≤M) :
    f i = true := List.all_eq_true.1 ok i (List.mem_range.2 (by omega))

def checkRoot (P : Parameters) (b : Box) : Bool :=
  decide (2≤P.m ∧ 0<P.d ∧ 0<P.num ∧ 0<P.den ∧ P.p=999 ∧ P.q=1000 ∧
          b.l 0=0 ∧ b.u 0=0 ∧ b.l P.m=P.d ∧ b.u P.m=P.d ∧
          b.lower.size=P.m+1 ∧ b.upper.size=P.m+1) &&
  allTo P.m (fun i => decide (b.l i≤b.u i) &&
    allTo P.m (fun j => decide (i≤j → b.l i≤b.l j ∧ b.u i≤b.u j)) &&
    decide (0<i ∧ i<P.m → P.q*P.m*(b.l i)^2 ≤ P.p*i*P.d^2 ∧
      (if 2*i<P.m then P.den*P.m*P.d^2 ≤ P.den*P.m*(b.u i)^2 + 2*P.num*(P.m-2*i)*P.d^2
       else b.u i=P.d)))

private theorem both {a b : Bool} (ok : (a && b) = true) : a=true ∧ b=true :=
  (Bool.and_eq_true a b).mp ok

private theorem root_shape {P : Parameters} {b : Box} (ok : checkRoot P b=true) : Shape P.m b := by
  obtain ⟨param,rows⟩ := both ok
  obtain ⟨_,_,_,_,_,_,zl,zu,_⟩ := of_decide_eq_true param
  have mono (i j : Nat) (ij : i≤j) (jm : j≤P.m) : b.l i≤b.l j ∧ b.u i≤b.u j := by
    have row := (both (allTo_spec rows i (by omega))).1
    exact of_decide_eq_true (allTo_spec (both row).2 j jm) ij
  exact ⟨zl,zu,fun i j u v => (mono i j u v).1,fun i j u v => (mono i j u v).2⟩

private theorem missed {M num den a b : Nat} {h : Nat → Nat} (bad : ¬GoodWindow M num den h)
    (hab : a<b) (hm : b≤M) : 2*(b-a)*(num*(binSum M h)^2) < den*M*windowMass M a b h :=
  Nat.lt_of_not_ge (fun e => bad ⟨a,b,hab,hm,e⟩)

private theorem total_positive {P : Parameters} {h : Nat → Nat} (hm : 0<P.m)
    (bad : ¬GoodWindow P.m P.num P.den h) : 0 < binSum P.m h := by
  by_cases none : binSum P.m h=0
  · have bound := window_complement P.m 0 (Nat.zero_le _) h
    simp [none,binSum] at bound
    have impossible := missed bad (a:=0) (b:=P.m) hm (Nat.le_refl _)
    simp [none,bound] at impossible
  · omega

theorem root_box_sound {P : Parameters} {b : Box} (ok : checkRoot P b=true) {h : Nat → Nat}
    (floor : PrefixFloor P.m P.p P.q h) (bad : ¬GoodWindow P.m P.num P.den h) : Inside P b h := by
  obtain ⟨param,rows⟩ := both ok
  obtain ⟨hm,_,_,hd,_,hq,lz,uz,lm,um,_,_⟩ := of_decide_eq_true param
  intro s hs
  by_cases hz : s=0
  · simp [hz,lz,uz,binSum]
  by_cases endpt : s=P.m
  · simp [endpt,lm,um,Nat.mul_comm]
  have pos : 0<s := by omega
  have inner : s<P.m := by omega
  have cond := of_decide_eq_true (both (allTo_spec rows s hs)).2 (And.intro pos inner)
  let k := binSum P.m h
  let H := binSum s h
  change k*b.l s ≤ P.d*H ∧ P.d*H ≤ k*b.u s
  constructor
  · apply square_order
    apply Nat.le_of_mul_le_mul_left (c:=P.q*P.m) _ (Nat.mul_pos (by omega) (by omega))
    have lhs := Nat.mul_le_mul_right (k^2) cond.1
    have rhs := Nat.mul_le_mul_right (P.d^2) (floor s pos inner)
    change (P.p*s*k^2)*P.d^2 ≤ (P.q*P.m*H^2)*P.d^2 at rhs
    calc
      P.q*P.m*(k*b.l s)^2 = (P.q*P.m*(b.l s)^2)*k^2 := by simp only [Nat.pow_two]; ac_rfl
      _ ≤ (P.p*s*P.d^2)*k^2 := lhs
      _ = (P.p*s*k^2)*P.d^2 := by ac_rfl
      _ ≤ (P.q*P.m*H^2)*P.d^2 := rhs
      _ = P.q*P.m*(P.d*H)^2 := by simp only [Nat.pow_two]; ac_rfl
  · by_cases short : 2*s<P.m
    · have cap := cond.2
      simp only [if_pos short] at cap
      have window := missed bad short (Nat.le_refl _)
      have disjoint := Nat.mul_le_mul_left (P.den*P.m) (window_complement P.m s hs h)
      rw [Nat.mul_add] at disjoint
      let c := 2*P.num*(P.m-2*s)
      let e := P.den*P.m
      have w : c*k^2 < e*windowMass P.m (2*s) P.m h := by
        calc
          c*k^2 = 2*(P.m-2*s)*(P.num*k^2) := by dsimp [c]; ac_rfl
          _ < _ := window
      have d' : e*windowMass P.m (2*s) P.m h+e*H^2 ≤ e*k^2 := disjoint
      have budget := Nat.mul_le_mul_right (P.d^2) (show c*k^2+e*H^2 ≤ e*k^2 by omega)
      rw [Nat.add_mul] at budget
      have cap' := Nat.mul_le_mul_right (k^2) cap
      rw [Nat.add_mul] at cap'
      change e*P.d^2*k^2 ≤ e*(b.u s)^2*k^2+c*P.d^2*k^2 at cap'
      have eq1 : c*k^2*P.d^2 = c*P.d^2*k^2 := by ac_rfl
      have eq2 : e*k^2*P.d^2 = e*P.d^2*k^2 := by ac_rfl
      apply square_order
      apply Nat.le_of_mul_le_mul_left (c:=e) _ (Nat.mul_pos hd (by omega))
      calc
        e*(P.d*H)^2 = e*H^2*P.d^2 := by simp only [Nat.pow_two]; ac_rfl
        _ ≤ e*(b.u s)^2*k^2 := by omega
        _ = e*(k*b.u s)^2 := by simp only [Nat.pow_two]; ac_rfl
    · have tail := cond.2
      simp only [if_neg short] at tail
      rw [tail,Nat.mul_comm k P.d]
      exact Nat.mul_le_mul_left _ (prefix_le h hs)

private def cacheCorner (M : Nat) (f : Corner) : Array Nat :=
  Array.ofFn (fun i : Fin (M+1) => f i.val)

private theorem cached {M i : Nat} (f : Corner) (hi : i≤M) : (cacheCorner M f).getD i 0 = f i := by
  have h : i<M+1 := by omega
  simp [cacheCorner,Array.getD_get?,h]

def leftBox (M : Nat) (b : Box) (j z : Nat) : Box :=
  ⟨b.lower,cacheCorner M (fun i => if i≤j then min z (b.u i) else b.u i)⟩

def rightBox (M : Nat) (b : Box) (j z : Nat) : Box :=
  ⟨cacheCorner M (fun i => if j≤i then max z (b.l i) else b.l i),b.upper⟩

def checkSplit (P : Parameters) (b : Box) (j z : Nat) : Bool :=
  decide (0<j ∧ j<P.m ∧ b.l j<z ∧ z<b.u j)

theorem split_sound {P : Parameters} {b : Box} {j z : Nat} (valid : checkSplit P b j z=true)
    (shape : Shape P.m b) {h : Nat → Nat} (inside : Inside P b h) :
    Shape P.m (leftBox P.m b j z) ∧ Shape P.m (rightBox P.m b j z) ∧
    (Inside P (leftBox P.m b j z) h ∨ Inside P (rightBox P.m b j z) h) := by
  obtain ⟨jp,_,_,_⟩ := of_decide_eq_true valid
  have lu (i : Nat) (hi : i≤P.m) : (leftBox P.m b j z).u i =
      if i≤j then min z (b.u i) else b.u i :=
    cached (fun t => if t≤j then min z (b.u t) else b.u t) hi
  have rl (i : Nat) (hi : i≤P.m) : (rightBox P.m b j z).l i =
      if j≤i then max z (b.l i) else b.l i :=
    cached (fun t => if j≤t then max z (b.l t) else b.l t) hi
  constructor
  · refine ⟨shape.lowZero,?_,shape.lowMono,?_⟩
    · simp [lu 0 (Nat.zero_le _),shape.highZero]
    · intro i k ik km
      rw [lu k km,lu i (by omega)]
      have hh := shape.highMono i k ik km
      split <;> split <;> omega
  constructor
  · refine ⟨?_,shape.highZero,?_,shape.highMono⟩
    · simp [rl 0 (Nat.zero_le _),show ¬j≤0 by omega,shape.lowZero]
    · intro i k ik km
      rw [rl k km,rl i (by omega)]
      have hh := shape.lowMono i k ik km
      split <;> split <;> omega
  · by_cases side : P.d*binSum j h ≤ binSum P.m h*z
    · left
      intro i hi
      obtain ⟨lo,up⟩ := inside i hi
      refine ⟨lo,?_⟩
      rw [lu i hi]
      split
      next ij =>
        rw [← Nat.mul_min_mul_left]
        have := Nat.mul_le_mul_left P.d (prefix_le h ij)
        omega
      next => exact up
    · right
      intro i hi
      obtain ⟨lo,up⟩ := inside i hi
      refine ⟨?_,up⟩
      rw [rl i hi]
      split
      next ji =>
        rw [← Nat.mul_max_mul_left]
        have := Nat.mul_le_mul_left P.d (prefix_le h ji)
        omega
      next => exact lo

/-! Cumulative pair counts. Summation by parts makes their symmetry and
coordinatewise monotonicity explicit despite the signed finite differences. -/

private def zsum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => zsum n f + f n

private theorem zcongr (n : Nat) {f g : Nat → Int} (eq : ∀ i, i<n → f i=g i) :
    zsum n f = zsum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [zsum,ih (fun i hi => eq i (by omega)),eq n (by omega)]

private theorem zmono (n : Nat) {f g : Nat → Int} (le : ∀ i, i<n → f i≤g i) :
    zsum n f ≤ zsum n g := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih => exact Int.add_le_add (ih (fun i hi => le i (by omega))) (le n (by omega))

private theorem zhead (n : Nat) (f : Nat → Int) :
    zsum (n+1) f = f 0 + zsum n (fun i => f (i+1)) := by
  induction n with
  | zero => simp [zsum]
  | succ n ih => change zsum (n+1) f + f (n+1) = _; rw [ih]; simp [zsum,Int.add_assoc]

private theorem zreverse (n : Nat) (f : Nat → Int) :
    zsum n (fun i => f (n-1-i)) = zsum n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [zhead n]
    have eq (i : Nat) : n+1-1-(i+1) = n-1-i := by omega
    simp only [Nat.add_sub_cancel,Nat.sub_zero,eq] at *
    change f n + zsum n (fun i => f (n-(i+1))) = zsum n f+f n
    have eq' (i : Nat) : n-(i+1)=n-1-i := by omega
    have rev : zsum n (fun i => f (n-(i+1))) = zsum n f :=
      (zcongr n (fun i _ => congrArg f (eq' i))).trans ih
    rw [rev,Int.add_comm]

private theorem zsub (n : Nat) (f g : Nat → Int) :
    zsum n (fun i => f i-g i) = zsum n f-zsum n g := by
  induction n <;> simp [zsum, *] <;> omega

private theorem zscale (n : Nat) (v : Int) (f : Nat → Int) :
    zsum n (fun i => v*f i) = v*zsum n f := by
  induction n <;> simp [zsum,Int.mul_add, *]

private def convolution (n : Nat) (f g : Nat → Int) :=
  zsum n (fun i => f (i+1)*g (n-i))

private theorem convolution_comm (n : Nat) (f g : Nat → Int) :
    convolution n f g=convolution n g f := by
  unfold convolution
  rw [← zreverse n (fun i => g (i+1)*f (n-i))]
  apply zcongr
  intro i hi
  have first : n-1-i+1=n-i := by omega
  have second : n-(n-1-i)=i+1 := by omega
  rw [first,second,Int.mul_comm]

private def cross (n : Nat) (f g : Nat → Int) :=
  zsum n (fun i => (f (i+1)-f i)*g (n-i))

def prefixPairs (n : Nat) (f : Nat → Int) := cross n f f

private theorem parts (n : Nat) (f g : Nat → Int) (fz : f 0=0) :
    cross n f g=convolution n f g-convolution (n-1) f g := by
  cases n with
  | zero => simp [cross,convolution,zsum]
  | succ n =>
    unfold cross convolution
    simp only [Int.sub_mul,zsub,Nat.add_sub_cancel]
    rw [zhead n (fun i => f i * g (n+1-i))]
    simp only [fz,Int.zero_mul,Int.zero_add]
    have eq (i : Nat) : n+1-(i+1)=n-i := by omega
    simp [eq]

private theorem cross_comm (n : Nat) (f g : Nat → Int) (fz : f 0=0) (gz : g 0=0) :
    cross n f g=cross n g f := by
  rw [parts n f g fz,parts n g f gz,convolution_comm n f g,convolution_comm (n-1) f g]

private theorem cross_mono (n : Nat) (f g h : Nat → Int)
    (mono : ∀ i, i<n → f i≤f (i+1)) (bound : ∀ i, i≤n → g i≤h i) :
    cross n f g ≤ cross n f h := by
  apply zmono
  intro i hi
  exact Int.mul_le_mul_of_nonneg_left (bound _ (by omega)) (by have := mono i hi; omega)

theorem prefixPairs_mono (n : Nat) (f g : Nat → Int) (fz : f 0=0) (gz : g 0=0)
    (fm : ∀ i, i<n → f i≤f (i+1)) (gm : ∀ i, i<n → g i≤g (i+1))
    (bound : ∀ i, i≤n → f i≤g i) : prefixPairs n f ≤ prefixPairs n g := by
  calc
    cross n f f ≤ cross n f g := cross_mono n f f g fm bound
    _ = cross n g f := cross_comm n f g fz gz
    _ ≤ cross n g g := cross_mono n g f g gm bound

private def integral (f : Corner) (i : Nat) : Int := (f i : Int)
private def scaledAt (k : Nat) (f : Corner) (i : Nat) : Int := (k : Int)*integral f i

private theorem prefix_scaled (n : Nat) (k : Nat) (f : Corner) :
    prefixPairs n (scaledAt k f) = ((k:Int)*k)*prefixPairs n (integral f) := by
  unfold prefixPairs cross scaledAt
  rw [← zscale]
  apply zcongr
  intro i _
  rw [← Int.mul_sub]
  ac_rfl

private theorem zsum_cast (n : Nat) (f : Nat → Nat) : zsum n (integral f) = (binSum n f : Int) := by
  induction n <;> simp [integral,zsum,binSum,Int.natCast_add, *]

private theorem prefix_hist (n : Nat) (h : Nat → Nat) :
    prefixPairs n (integral (fun s => binSum s h)) = (prefixMass n h : Int) := by
  unfold prefixPairs cross prefixMass
  rw [← zsum_cast]
  apply zcongr
  intro i _
  simp only [integral,binSum,Int.natCast_add,Int.natCast_mul]
  congr 1 <;> omega

private theorem raw_missed {P : Parameters} {a b : Nat} {h : Nat → Nat}
    (bad : ¬GoodWindow P.m P.num P.den h) (ab : a<b) (bm : b≤P.m) :
    2*(P.num:Int)*(b-a : Nat)*((binSum P.m h:Int)*binSum P.m h) <
    (P.m:Int)*P.den*(windowMass P.m a b h : Int) := by
  have fail := Int.ofNat_lt.2 (missed bad ab bm)
  simp only [Nat.pow_two,Int.natCast_mul] at fail
  calc
    _ = (2*(b-a : Nat) : Int)*((P.num:Int)*((binSum P.m h:Int)*binSum P.m h)) := by
      ac_rfl
    _ < _ := by simpa only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using fail

private theorem pair_bounds {P : Parameters} {box : Box} {h : Nat → Nat} (shape : Shape P.m box)
    (inside : Inside P box h) {n : Nat} (hn : n≤P.m) :
    ((binSum P.m h:Int)*binSum P.m h)*prefixPairs n (integral box.l)
      ≤ ((P.d:Int)*P.d)*(prefixMass n h : Int) ∧
    ((P.d:Int)*P.d)*(prefixMass n h : Int)
      ≤ ((binSum P.m h:Int)*binSum P.m h)*prefixPairs n (integral box.u) := by
  let H := fun s => binSum s h
  let k := binSum P.m h
  rw [← prefix_hist,← prefix_scaled,← prefix_scaled,← prefix_scaled]
  have zero (v : Corner) (e : v 0=0) (d : Nat) : scaledAt d v 0=0 := by simp [scaledAt,integral,e]
  have mono (v : Corner) (d : Nat) (ordered : monoOn P.m v) :
      ∀ i, i<n → scaledAt d v i ≤ scaledAt d v (i+1) := by
    intro i hi
    exact Int.ofNat_le.2 (Nat.mul_le_mul_left d (ordered i (i+1) (by omega) (by omega)))
  have Hmono : monoOn P.m H := fun _ _ ij _ => prefix_le h ij
  constructor
  · apply prefixPairs_mono _ _ _ (zero _ shape.lowZero k) (zero H rfl _) (mono _ _ shape.lowMono) (mono _ _ Hmono)
    intro i hi
    exact Int.ofNat_le.2 (inside i (by omega)).1
  · apply prefixPairs_mono _ _ _ (zero H rfl _) (zero _ shape.highZero k) (mono _ _ Hmono) (mono _ _ shape.highMono)
    intro i hi
    exact Int.ofNat_le.2 (inside i (by omega)).2

def checkLeafA (P : Parameters) (box : Box) (a b : Nat) : Bool :=
  decide (a<b ∧ b≤P.m ∧ (P.m:Int)*P.den*(prefixPairs b (integral box.u)-
         prefixPairs (a-1) (integral box.l)) < 2*(P.num:Int)*(b-a : Nat)*((P.d:Int)*P.d))

theorem leafA_sound {P : Parameters} {box : Box} {a b : Nat} (hm : 0<P.m)
    (ok : checkLeafA P box a b=true) (shape : Shape P.m box)
    {h : Nat → Nat} (inside : Inside P box h) : GoodWindow P.m P.num P.den h := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨ab,bm,pass⟩ := of_decide_eq_true ok
  let k : Int := binSum P.m h
  let D : Int := P.d
  let e : Int := (P.m:Int)*P.den
  let t : Int := 2*(P.num:Int)*(b-a : Nat)
  let bound := prefixPairs b (integral box.u)-prefixPairs (a-1) (integral box.l)
  have kpos : 0<k := Int.ofNat_lt.2 (total_positive hm bad)
  have epos : 0≤e := Int.ofNat_nonneg _
  have high := (pair_bounds shape inside bm).2
  have low := (pair_bounds shape inside (n:=a-1) (by omega)).1
  have eq := windowMass_eq_prefix ab bm h
  have diff : D*D*(windowMass P.m a b h : Int) ≤ k*k*bound := by
    change D*D*(prefixMass b h:Int) ≤ k*k*prefixPairs b (integral box.u) at high
    change k*k*prefixPairs (a-1) (integral box.l) ≤ D*D*(prefixMass (a-1) h:Int) at low
    have rest : (windowMass P.m a b h : Int) = (prefixMass b h:Int)-(prefixMass (a-1) h:Int) := by omega
    rw [rest,Int.mul_sub]
    dsimp [bound]
    rw [Int.mul_sub]
    omega
  have miss : t*(k*k) ≤ e*(windowMass P.m a b h : Int) := Int.le_of_lt (raw_missed bad ab bm)
  have pass' : e*bound < t*(D*D) := pass
  have contra : t*(k*k)*(D*D) < t*(k*k)*(D*D) := calc
    _ ≤ (e*(windowMass P.m a b h : Int))*(D*D) :=
      Int.mul_le_mul_of_nonneg_right miss (Int.mul_nonneg (Int.ofNat_nonneg _) (Int.ofNat_nonneg _))
    _ = e*(D*D*(windowMass P.m a b h:Int)) := by ac_rfl
    _ ≤ e*(k*k*bound) := Int.mul_le_mul_of_nonneg_left diff epos
    _ = k*k*(e*bound) := by ac_rfl
    _ < k*k*(t*(D*D)) := Int.mul_lt_mul_of_pos_left pass' (Int.mul_pos kpos kpos)
    _ = _ := by ac_rfl
  exact Int.lt_irrefl _ contra

/-! Sparse homogeneous quadratic polynomials. Index zero carries the total
mass k. Index i+1 carries the integral cumulative coordinate D·Hᵢ. -/
private def sumList {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | a::as, f => f a + sumList as f

private theorem sl_congr {α : Type} (l : List α) {f g : α → Int} (eq : ∀ x ∈ l, f x=g x) :
    sumList l f=sumList l g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [sumList,eq a (List.mem_cons_self ..),ih (fun x hx => eq x (List.mem_cons_of_mem _ hx))]

private theorem sl_mono {α : Type} (l : List α) {f g : α → Int} (le : ∀ x ∈ l, f x≤g x) :
    sumList l f≤sumList l g := by
  induction l with
  | nil => exact Int.le_refl _
  | cons a as ih => exact Int.add_le_add (le _ (List.mem_cons_self ..)) (ih (fun x hx => le x (List.mem_cons_of_mem _ hx)))

private theorem sl_pos {α : Type} (l : List α) (f : α → Int) (nonneg : ∀ x ∈ l, 0≤f x) :
    0≤sumList l f := by
  induction l with
  | nil => exact Int.le_refl _
  | cons a as ih =>
    exact Int.add_nonneg (nonneg _ (List.mem_cons_self ..)) (ih (fun x hx => nonneg x (List.mem_cons_of_mem _ hx)))

private theorem sl_append {α : Type} (a b : List α) (f : α → Int) :
    sumList (a++b) f=sumList a f+sumList b f := by
  induction a <;> simp [sumList,Int.add_assoc, *]

private theorem sl_map {α β : Type} (l : List α) (g : α → β) (f : β → Int) :
    sumList (l.map g) f=sumList l (fun a => f (g a)) := by
  induction l <;> simp [sumList, *]

private theorem sl_bind {α β : Type} (l : List α) (g : α → List β) (f : β → Int) :
    sumList (l.bind g) f=sumList l (fun a => sumList (g a) f) := by
  induction l <;> simp [sumList,List.bind_cons,sl_append, *]

private theorem sl_left {α : Type} (l : List α) (f : α → Int) (v : Int) :
    sumList l (fun a => v*f a)=v*sumList l f := by
  induction l <;> simp [sumList,Int.mul_add, *]

private theorem sl_right {α : Type} (l : List α) (f : α → Int) (v : Int) :
    sumList l (fun a => f a*v)=sumList l f*v := by
  induction l <;> simp [sumList,Int.add_mul, *]

private theorem sl_range (n : Nat) (f : Nat → Int) : sumList (List.range n) f = zsum n f := by
  induction n <;> simp [List.range_succ,sl_append,sumList,zsum, *]

private abbrev Key := Nat × Nat
private abbrev Term := Key × Int
private abbrev Poly := List Term
private abbrev Form := List (Nat × Int)

private def canon (i j : Nat) : Key := if i≤j then (i,j) else (j,i)
private def mon (w : Int) (i j : Nat) : Term := (canon i j,w)
private def atKey (X : Nat → Int) (k : Key) := X k.1*X k.2
private def valueTerm (X : Nat → Int) (t : Term) := t.2*atKey X t.1
private def evalPoly (X : Nat → Int) (terms : Poly) := sumList terms (valueTerm X)
private def evalForm (X : Nat → Int) (form : Form) := sumList form (fun t => t.2*X t.1)

private theorem value_mon (X : Nat → Int) (w : Int) (i j : Nat) :
    valueTerm X (mon w i j) = w*(X i*X j) := by
  unfold mon canon
  split <;> simp [valueTerm,atKey,Int.mul_comm]

private def productPoly (w : Int) (a b : Form) : Poly :=
  a.bind fun r => b.map fun s => mon (w*r.2*s.2) r.1 s.1

private theorem product_value (X : Nat → Int) (w : Int) (a b : Form) :
    evalPoly X (productPoly w a b) = w*(evalForm X a*evalForm X b) := by
  unfold evalPoly productPoly evalForm
  rw [sl_bind]
  calc
    _ = sumList a (fun r => (w*(r.2*X r.1))*sumList b (fun s => s.2*X s.1)) := by
      apply sl_congr
      intro r _
      rw [sl_map,← sl_left]
      apply sl_congr
      intro s _
      rw [value_mon]
      ac_rfl
    _ = _ := by rw [sl_right,sl_left,Int.mul_assoc]

private def prefixPoly (s : Nat) (w : Int) : Poly :=
  (List.range s).bind fun i => [mon w (i+2) (s-i+1),mon (-w) (i+1) (s-i+1)]

private theorem addPrefix_value (X : Nat → Int) (s : Nat) (w : Int) :
    evalPoly X (prefixPoly s w) = w*prefixPairs s (fun i => X (i+1)) := by
  unfold evalPoly prefixPoly prefixPairs cross
  rw [sl_bind,sl_range,← zscale]
  apply zcongr
  intro i _
  simp only [sumList,Int.add_zero,value_mon,Int.neg_mul,Int.sub_mul,Int.mul_sub]
  simp only [Int.sub_eq_add_neg,Int.mul_assoc]

private def keyLE (a b : Term) := decide (a.1.1<b.1.1 ∨ a.1.1=b.1.1 ∧ a.1.2≤b.1.2)

private def collect (k : Key) (z : Int) : Poly → Poly
  | [] => [(k,z)]
  | (l,w)::xs => if l=k then collect k (z+w) xs else (k,z)::collect l w xs

private def canonical (p : Poly) : Poly :=
  match p.mergeSort keyLE with
  | [] => []
  | (k,z)::xs => collect k z xs

private theorem collect_value (X : Nat → Int) (k : Key) (z : Int) (p : Poly) :
    evalPoly X (collect k z p) = z*atKey X k + evalPoly X p := by
  induction p generalizing k z with
  | nil => simp [collect,evalPoly,sumList,valueTerm]
  | cons a xs ih =>
    obtain ⟨l,w⟩ := a
    by_cases eq : l=k
    · subst l
      change evalPoly X (if k=k then collect k (z+w) xs else _) = _
      rw [if_pos rfl,ih k (z+w)]
      simp [evalPoly,sumList,valueTerm,Int.add_mul,Int.add_assoc]
    · simp only [collect,if_neg eq,evalPoly,sumList,valueTerm]
      have h := ih l w
      change sumList (collect l w xs) (valueTerm X) = _ at h
      rw [h]
      rfl

private theorem perm_value (X : Nat → Int) {p q : Poly} (perm : List.Perm p q) :
    evalPoly X p = evalPoly X q := by
  induction perm with
  | nil => rfl
  | cons t _ ih => exact congrArg (fun v => valueTerm X t+v) ih
  | swap x y l => simp [evalPoly,sumList,Int.add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem canonical_value (X : Nat → Int) (p : Poly) :
    evalPoly X (canonical p)=evalPoly X p := by
  have perm := perm_value X (List.mergeSort_perm keyLE p)
  unfold canonical
  cases eq : List.mergeSort keyLE p with
  | nil => simpa only [eq] using perm
  | cons t ts =>
    rw [collect_value]
    rw [eq] at perm
    exact perm

structure Bracket where
  lower : Bool
  i : Nat
  j : Nat
  deriving Repr

structure IntervalPrice where
  a : Nat
  b : Nat
  w : Nat
  deriving Repr

structure Prices where
  intervals : List IntervalPrice
  linear : List (Bracket × Nat)
  products : List (Bracket × Bracket × Nat)
  scale : Nat
  squares : List (Nat × Array Int)
  deriving Repr

private def validBracket (m : Nat) (r : Bracket) := decide (r.i<r.j ∧ r.j≤m)
private def validPrices (m : Nat) (p : Prices) : Bool :=
  decide (0<p.scale) && p.intervals.all (fun r => decide (r.a<r.b ∧ r.b≤m)) &&
  p.linear.all (fun r => validBracket m r.1) &&
  p.products.all (fun r => validBracket m r.1 && validBracket m r.2.1) &&
  p.squares.all (fun r => decide (r.2.size=m+1))

private def bracketForm (box : Box) (v : Bracket) : Form :=
  if v.lower then
    [(v.j+1,1),(v.i+1,-1),(0,min 0 ((box.u v.i:Int)-box.l v.j))]
  else
    [(v.i+1,1),(v.j+1,-1),(0,(box.u v.j:Int)-box.l v.i)]

private def squareForm (v : Array Int) : Form :=
  (List.range v.size).map (fun i => (i+1,v.getD i 0))

private def ivPoly (scale : Nat) (r : IntervalPrice) : Poly :=
  let w := (scale:Int)*r.w
  prefixPoly r.b w ++ prefixPoly (r.a-1) (-w)

private def linPoly (P : Parameters) (b : Box) (s : Nat) (r : Bracket × Nat) :=
  productPoly ((s:Int)*r.2) (bracketForm b r.1) [(0,(P.d:Int))]

private def prodPoly (b : Box) (s : Nat) (r : Bracket × Bracket × Nat) :=
  productPoly ((s:Int)*r.2.2) (bracketForm b r.1) (bracketForm b r.2.1)

private def sqPoly (r : Nat × Array Int) :=
  productPoly (r.1:Int) (squareForm r.2) (squareForm r.2)

private def rawPoly (P : Parameters) (b : Box) (p : Prices) : Poly :=
  p.intervals.bind (ivPoly p.scale) ++ (p.linear.bind (linPoly P b p.scale) ++
    (p.products.bind (prodPoly b p.scale) ++ p.squares.bind sqPoly))

private def width (p : Prices) : Int := sumList p.intervals (fun r => (r.w:Int)*(r.b-r.a : Nat))

private def axis (P : Parameters) (f : Corner) : Nat → Int
  | 0 => 1
  | i+1 => if i≤P.m then integral f i else 0

private def physical (P : Parameters) (h : Nat → Nat) : Nat → Int
  | 0 => binSum P.m h
  | i+1 => if i≤P.m then scaledAt P.d (fun s => binSum s h) i else 0

private def cornerTerm (P : Parameters) (b : Box) (t : Term) :=
  valueTerm (if t.2>0 then axis P b.u else axis P b.l) t

private def upperPoly (P : Parameters) (b : Box) (p : Prices) :=
  sumList (canonical (rawPoly P b p)) (cornerTerm P b)

def checkLeafB2 (P : Parameters) (b : Box) (p : Prices) : Bool :=
  validPrices P.m p && decide ((P.m:Int)*P.den*upperPoly P b p <
         2*(P.num:Int)*((P.d:Int)*P.d)*width p*p.scale)

private theorem point_bounds {P : Parameters} {b : Box} {h : Nat → Nat} (inside : Inside P b h)
    (i : Nat) : (binSum P.m h:Int)*axis P b.l i ≤ physical P h i ∧
      physical P h i ≤ (binSum P.m h:Int)*axis P b.u i := by
  cases i with
  | zero => simp [axis,physical]
  | succ i =>
    by_cases hi : i≤P.m
    · simp only [axis,physical,if_pos hi]
      exact ⟨Int.ofNat_le.2 (inside i hi).1,Int.ofNat_le.2 (inside i hi).2⟩
    · simp [axis,physical,hi]

private theorem axis_nonnegative (P : Parameters) (v : Corner) (i : Nat) : 0≤axis P v i := by
  cases i with
  | zero => exact Int.ofNat_nonneg 1
  | succ i =>
    simp only [axis]
    split <;> first | exact Int.ofNat_nonneg _ | exact Int.le_refl _

private theorem corner_upper {P : Parameters} {b : Box} {h : Nat → Nat} (inside : Inside P b h) (t : Term) :
    valueTerm (physical P h) t ≤ ((binSum P.m h:Int)*binSum P.m h)*cornerTerm P b t := by
  let k : Int := binSum P.m h
  let X := physical P h
  let i := t.1.1
  let j := t.1.2
  have ki : 0≤k := Int.ofNat_nonneg _
  have iv := point_bounds inside i
  have jv := point_bounds inside j
  change k*axis P b.l i ≤ X i ∧ X i≤k*axis P b.u i at iv
  change k*axis P b.l j ≤ X j ∧ X j≤k*axis P b.u j at jv
  have nl (i : Nat) : 0≤k*axis P b.l i := Int.mul_nonneg ki (axis_nonnegative ..)
  have nu (i : Nat) : 0≤k*axis P b.u i := Int.mul_nonneg ki (axis_nonnegative ..)
  by_cases pos : t.2>0
  · simp only [cornerTerm,if_pos pos]
    change t.2*(X i*X j) ≤ k*k*(t.2*(axis P b.u i*axis P b.u j))
    calc
      _ ≤ t.2*((k*axis P b.u i)*(k*axis P b.u j)) :=
        Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul iv.2 jv.2 (Int.le_trans (nl j) jv.1) (nu i))
          (Int.le_of_lt pos)
      _ = _ := by ac_rfl
  · simp only [cornerTerm,if_neg pos]
    change t.2*(X i*X j) ≤ k*k*(t.2*(axis P b.l i*axis P b.l j))
    calc
      _ ≤ t.2*((k*axis P b.l i)*(k*axis P b.l j)) :=
        Int.mul_le_mul_of_nonpos_left (by omega) (Int.mul_le_mul iv.1 jv.1 (nl j) (Int.le_trans (nl i) iv.1))
      _ = _ := by ac_rfl

private theorem bound_poly {P : Parameters} {b : Box} {h : Nat → Nat} (inside : Inside P b h) (p : Prices) :
    evalPoly (physical P h) (rawPoly P b p) ≤ ((binSum P.m h:Int)*binSum P.m h)*upperPoly P b p := by
  rw [← canonical_value,upperPoly,← sl_left]
  exact sl_mono _ (fun t _ => corner_upper inside t)

private theorem bracket_nonnegative {P : Parameters} {b : Box} {h : Nat → Nat} (inside : Inside P b h)
    (r : Bracket) (valid : validBracket P.m r=true) : 0≤evalForm (physical P h) (bracketForm b r) := by
  obtain ⟨ij,jm⟩ := of_decide_eq_true valid
  have im : r.i≤P.m := by omega
  let k : Int := binSum P.m h
  let X := scaledAt P.d (fun s => binSum s h)
  have xi := point_bounds inside (r.i+1)
  have xj := point_bounds inside (r.j+1)
  simp only [physical,axis,if_pos im,if_pos jm] at xi xj
  have mono : X r.i≤X r.j := Int.ofNat_le.2 (Nat.mul_le_mul_left _ (prefix_le h (by omega)))
  change k*(b.l r.i:Int)≤X r.i ∧ X r.i≤k*(b.u r.i:Int) at xi
  change k*(b.l r.j:Int)≤X r.j ∧ X r.j≤k*(b.u r.j:Int) at xj
  cases eq : r.lower
  · simp only [bracketForm,eq,Bool.false_eq_true,if_false,evalForm,sumList,physical,
      if_pos jm,if_pos im,Int.one_mul,Int.neg_mul,Int.one_mul,Int.add_zero]
    change 0≤X r.i+(-X r.j+(((b.u r.j:Int)-b.l r.i)*k))
    rw [Int.mul_comm _ k,Int.mul_sub]
    omega
  · simp only [bracketForm,eq,if_true,evalForm,sumList,physical,if_pos jm,if_pos im,
      Int.one_mul,Int.neg_mul,Int.one_mul,Int.add_zero]
    change 0≤X r.j+(-X r.i+(min 0 ((b.u r.i:Int)-b.l r.j))*k)
    by_cases side : 0≤(b.u r.i:Int)-b.l r.j
    · rw [Int.min_eq_left side,Int.zero_mul]; omega
    · rw [Int.min_eq_right (by omega),Int.mul_comm _ k,Int.mul_sub]; omega

private theorem square_nonnegative (v : Int) : 0≤v*v := by
  by_cases hv : 0≤v
  · exact Int.mul_nonneg hv hv
  · have ne : 0≤-v := by omega
    simpa using Int.mul_nonneg ne ne

private theorem window_value {P : Parameters} {h : Nat → Nat} {a b : Nat} (ab : a<b) (bm : b≤P.m) :
    prefixPairs b (fun i => physical P h (i+1)) - prefixPairs (a-1) (fun i => physical P h (i+1))
    = ((P.d:Int)*P.d)*(windowMass P.m a b h:Int) := by
  have atPrefix (s : Nat) (sm : s≤P.m) : prefixPairs s (fun i => physical P h (i+1)) =
      ((P.d:Int)*P.d)*(prefixMass s h:Int) := by
    rw [← prefix_hist,← prefix_scaled]
    unfold prefixPairs cross
    apply zcongr
    intro i hi
    simp only [physical,if_pos (show i+1≤P.m by omega),if_pos (show i≤P.m by omega),
      if_pos (show s-i≤P.m by omega)]
  rw [atPrefix b bm,atPrefix (a-1) (by omega),← Int.mul_sub]
  have eq := windowMass_eq_prefix ab bm h
  congr 1 <;> omega

private theorem iv_value {P : Parameters} {h : Nat → Nat} (s : Nat) (r : IntervalPrice)
    (valid : r.a<r.b ∧ r.b≤P.m) :
    evalPoly (physical P h) (ivPoly s r) =
    ((s:Int)*((P.d:Int)*P.d))*((r.w:Int)*(windowMass P.m r.a r.b h : Int)) := by
  unfold ivPoly evalPoly
  rw [sl_append]
  change evalPoly _ (prefixPoly _ _) + evalPoly _ (prefixPoly _ _) = _
  rw [addPrefix_value,addPrefix_value,Int.neg_mul,← Int.sub_eq_add_neg,← Int.mul_sub,
    window_value valid.1 valid.2]
  ac_rfl

private def weightedMass (P : Parameters) (p : Prices) (h : Nat → Nat) :=
  sumList p.intervals (fun r => (r.w:Int)*(windowMass P.m r.a r.b h : Int))

private theorem lower_poly {P : Parameters} {b : Box} {h : Nat → Nat} (inside : Inside P b h)
    (p : Prices) (valid : validPrices P.m p=true) :
    ((p.scale:Int)*((P.d:Int)*P.d))*weightedMass P p h ≤ evalPoly (physical P h) (rawPoly P b p) := by
  let X := physical P h
  have split₁ := (both valid).1
  have split₂ := (both split₁).1
  have intervals := (both (both split₂).1).2
  have linear := (both split₂).2
  have products := (both split₁).2
  have iv : evalPoly X (p.intervals.bind (ivPoly p.scale)) =
      ((p.scale:Int)*((P.d:Int)*P.d))*weightedMass P p h := by
    unfold evalPoly weightedMass
    rw [sl_bind,← sl_left]
    apply sl_congr
    intro r hr
    exact iv_value p.scale r (of_decide_eq_true (List.all_eq_true.1 intervals r hr))
  have lin : 0≤evalPoly X (p.linear.bind (linPoly P b p.scale)) := by
    unfold evalPoly
    rw [sl_bind]
    apply sl_pos
    intro r hr
    change 0≤evalPoly X (productPoly _ _ _)
    rw [product_value]
    apply Int.mul_nonneg (Int.ofNat_nonneg _)
    apply Int.mul_nonneg (bracket_nonnegative inside _ (List.all_eq_true.1 linear r hr))
    change 0≤(P.d:Int)*(binSum P.m h:Int)+0
    exact Int.add_nonneg (Int.ofNat_nonneg _) (Int.le_refl _)
  have prod : 0≤evalPoly X (p.products.bind (prodPoly b p.scale)) := by
    unfold evalPoly
    rw [sl_bind]
    apply sl_pos
    intro r hr
    obtain ⟨left,right⟩ := both (List.all_eq_true.1 products r hr)
    change 0≤evalPoly X (productPoly _ _ _)
    rw [product_value]
    exact Int.mul_nonneg (Int.ofNat_nonneg _)
      (Int.mul_nonneg (bracket_nonnegative inside _ left) (bracket_nonnegative inside _ right))
  have sq : 0≤evalPoly X (p.squares.bind sqPoly) := by
    unfold evalPoly
    rw [sl_bind]
    apply sl_pos
    intro r _
    change 0≤evalPoly X (productPoly _ _ _)
    rw [product_value]
    exact Int.mul_nonneg (Int.ofNat_nonneg _) (square_nonnegative _)
  have joined : evalPoly X (rawPoly P b p) =
      evalPoly X (p.intervals.bind (ivPoly p.scale)) + (evalPoly X (p.linear.bind (linPoly P b p.scale)) +
      (evalPoly X (p.products.bind (prodPoly b p.scale)) + evalPoly X (p.squares.bind sqPoly))) := by
    simp only [rawPoly,evalPoly,sl_append]
  change _ ≤ evalPoly X (rawPoly P b p)
  rw [joined,iv]
  omega

private theorem missed_weighted {P : Parameters} {h : Nat → Nat} (bad : ¬GoodWindow P.m P.num P.den h)
    (p : Prices) (valid : validPrices P.m p=true) :
    (2*(P.num:Int)*((binSum P.m h:Int)*binSum P.m h))*width p ≤
    ((P.m:Int)*P.den)*weightedMass P p h := by
  have ivs := (both (both (both (both valid).1).1).1).2
  unfold weightedMass width
  rw [← sl_left,← sl_left]
  apply sl_mono
  intro r hr
  obtain ⟨ab,bm⟩ := of_decide_eq_true (List.all_eq_true.1 ivs r hr)
  let k : Int := binSum P.m h
  calc
    _ = (r.w:Int)*(2*(P.num:Int)*(r.b-r.a : Nat)*(k*k)) := by dsimp [k]; ac_rfl
    _ ≤ (r.w:Int)*((P.m:Int)*P.den*(windowMass P.m r.a r.b h : Int)) :=
      Int.mul_le_mul_of_nonneg_left (Int.le_of_lt (raw_missed bad ab bm)) (Int.ofNat_nonneg _)
    _ = _ := by ac_rfl

theorem leafB2_sound {P : Parameters} {b : Box} {p : Prices} (hm : 0<P.m)
    (ok : checkLeafB2 P b p=true) {h : Nat → Nat} (inside : Inside P b h) :
    GoodWindow P.m P.num P.den h := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨valid,strict⟩ := both ok
  have pass := of_decide_eq_true strict
  let k : Int := binSum P.m h
  let D : Int := P.d
  let e : Int := (P.m:Int)*P.den
  let t : Int := 2*(P.num:Int)
  let s : Int := p.scale
  let W := weightedMass P p h
  let v := evalPoly (physical P h) (rawPoly P b p)
  let u := upperPoly P b p
  have kp : 0<k := Int.ofNat_lt.2 (total_positive hm bad)
  have lo : s*(D*D)*W ≤ v := lower_poly inside p valid
  have hi : v ≤ k*k*u := bound_poly inside p
  have mass : (t*(k*k))*width p ≤ e*W := missed_weighted bad p valid
  have pass' : e*u < t*(D*D)*width p*s := pass
  have clash : k*k*(t*(D*D)*width p*s) < k*k*(t*(D*D)*width p*s) := calc
    _ = (s*(D*D))*(t*(k*k)*width p) := by ac_rfl
    _ ≤ (s*(D*D))*(e*W) := Int.mul_le_mul_of_nonneg_left mass (Int.ofNat_nonneg _)
    _ = e*(s*(D*D)*W) := by ac_rfl
    _ ≤ e*v := Int.mul_le_mul_of_nonneg_left lo (Int.ofNat_nonneg _)
    _ ≤ e*(k*k*u) := Int.mul_le_mul_of_nonneg_left hi (Int.ofNat_nonneg _)
    _ = k*k*(e*u) := by ac_rfl
    _ < _ := Int.mul_lt_mul_of_pos_left pass' (Int.mul_pos kp kp)
  exact Int.lt_irrefl _ clash

/-- A reference carries its resolved subtree. The streaming reader checks its
identifier against the next authenticated JSONL row before visiting that subtree. -/
inductive Tree where
  | split (i z : Nat) (left right : Tree)
  | ref (id : Nat) (subtree : Tree)
  | interval (a b : Nat)
  | product (p : Prices)

def checkTree (P : Parameters) (b : Box) : Tree → Bool
  | .split i z l r => checkSplit P b i z &&
      checkTree P (leftBox P.m b i z) l && checkTree P (rightBox P.m b i z) r
  | .ref _ t => checkTree P b t
  | .interval a e => checkLeafA P b a e
  | .product p => checkLeafB2 P b p

private theorem checked_box {P : Parameters} (hm : 0<P.m) (tree : Tree) {b : Box}
    (ok : checkTree P b tree=true) (shape : Shape P.m b) {h : Nat → Nat}
    (inside : Inside P b h) : GoodWindow P.m P.num P.den h := by
  induction tree generalizing b with
  | interval a e => exact leafA_sound hm ok shape inside
  | product p => exact leafB2_sound hm ok inside
  | ref _ t ih => exact ih ok shape inside
  | split i z l r ihl ihr =>
    obtain ⟨left,right⟩ := both ok
    obtain ⟨split,lcheck⟩ := both left
    obtain ⟨ls,rs,sub⟩ := split_sound split shape inside
    cases sub with
    | inl li => exact ihl lcheck ls li
    | inr ri => exact ihr right rs ri

theorem checkTree_sound {P : Parameters} {b : Box} {tree : Tree}
    (root : checkRoot P b=true) (accepted : checkTree P b tree=true) :
    ExtGridUpper P.m P.num P.den 999 1000 := by
  have param := of_decide_eq_true (both root).1
  obtain ⟨hm,_,_,_,p,q,_⟩ := param
  intro h floor
  apply Classical.byContradiction
  intro bad
  have floors : PrefixFloor P.m P.p P.q h := by simpa [p,q] using floor
  exact bad (checked_box (by omega) tree accepted (root_shape root) (root_box_sound root floors bad))

theorem certified_asymptotic {P : Parameters} {b : Box} {tree : Tree}
    (root : checkRoot P b=true) (accepted : checkTree P b tree=true) (e : Nat) (he : 0<e) :
    ∃ K, ∀ (A : List Nat) (N : Nat), K≤A.length → Covers A N →
      P.den*e*N ≤ (P.num*e+P.den)*A.length^2 := by
  obtain ⟨hm,_,hn,hd,_⟩ := of_decide_eq_true (both root).1
  exact prefix_descent_asymptotic hm hn hd (by decide : 0<999) (by decide : 999<1000)
    (checkTree_sound root accepted) e he

#print axioms bin_right_endpoint
#print axioms bin_of_lt
#print axioms floor_bins
#print axioms sum_mem
#print axioms triangle_le
#print axioms length_le_of_subset
#print axioms cut_bounds
#print axioms finite_bin_reduction
#print axioms binSum_add
#print axioms binSum_zero
#print axioms binSum_single
#print axioms weighted_add
#print axioms weighted_count
#print axioms group_bins
#print axioms bin_lt
#print axioms occupancy_total
#print axioms ordered_cons_right
#print axioms capacity_ordered
#print axioms finite_bin_histogram
#print axioms binSum_cut
#print axioms below_eq_prefix
#print axioms windowMass_eq_prefix
#print axioms range_at_hist
#print axioms error_small
#print axioms finite_at_hist
#print axioms square_order
#print axioms trivial_range
#print axioms truncate
#print axioms amplify
#print axioms prefix_descent_asymptotic
#print axioms sum_mono
#print axioms prefix_le
#print axioms sum_scale_nat
#print axioms window_complement
#print axioms allTo_spec
#print axioms both
#print axioms root_shape
#print axioms missed
#print axioms total_positive
#print axioms root_box_sound
#print axioms cached
#print axioms split_sound
#print axioms zcongr
#print axioms zmono
#print axioms zhead
#print axioms zreverse
#print axioms zsub
#print axioms zscale
#print axioms convolution_comm
#print axioms parts
#print axioms cross_comm
#print axioms cross_mono
#print axioms prefixPairs_mono
#print axioms prefix_scaled
#print axioms zsum_cast
#print axioms prefix_hist
#print axioms raw_missed
#print axioms pair_bounds
#print axioms leafA_sound
#print axioms sl_congr
#print axioms sl_mono
#print axioms sl_pos
#print axioms sl_append
#print axioms sl_map
#print axioms sl_bind
#print axioms sl_left
#print axioms sl_right
#print axioms sl_range
#print axioms value_mon
#print axioms product_value
#print axioms addPrefix_value
#print axioms collect_value
#print axioms perm_value
#print axioms canonical_value
#print axioms point_bounds
#print axioms axis_nonnegative
#print axioms corner_upper
#print axioms bound_poly
#print axioms bracket_nonnegative
#print axioms square_nonnegative
#print axioms window_value
#print axioms iv_value
#print axioms lower_poly
#print axioms missed_weighted
#print axioms leafB2_sound
#print axioms checked_box
#print axioms checkTree_sound
#print axioms certified_asymptotic

end TwoBasisV2
