module

/- Core definitions and lemmas for the fixed-four construction. -/
public import Mathlib

@[expose] public section
namespace RP46Q18

-- Stage i is zero-based: width N i is e_(i+1), scale i is L_(i+1).
def bound : ℕ → ℕ
  | 0 => 2
  | i+1 => (2 * (2 * bound i + 1)) * (bound i + 1)

def width (N i : ℕ) : ℕ := N - i

def radius (i : ℕ) : ℕ := 2 * bound i + 1

def scale (i : ℕ) : ℕ := 2 * radius i

def cushion (i : ℕ) : ℕ := 2 * bound i

def gap : ℕ → ℕ
  | 0 => 2
  | i+1 => scale i * gap i

def F (N : ℕ) : ℕ → ℕ → ℕ
  | 0, n => 2 * n
  | i+1, n => scale i * F N i n + n / width N i

-- Exact finite superset D_t^(j), including all unused members.
def distances : ℕ → ℕ → Finset ℕ
  | 0, t => {2*t}
  | j+1, t => (distances j t).biUnion (fun x => {scale j * x, scale j * x + 1})

def frontDistances (N i : ℕ) : Finset ℕ := distances i (width N i)

def smallMoves (i : ℕ) : Finset ℕ := Finset.Ico 1 (scale i * gap i)

-- Range index z represents v=z-R; signed arithmetic precedes conversion.
def transportValue (i s z : ℕ) : ℤ :=
  (scale i : ℤ) * (s : ℤ) + (z : ℤ) - (radius i : ℤ)

def transportMoves (i : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.biUnion (fun s => (Finset.range (2 * radius i + cushion i)).image
    (fun z => (transportValue i s z).toNat))

-- z=j-1, so the exact signed front move is L*d-z.
def frontValue (i d z : ℕ) : ℤ := (scale i : ℤ) * (d : ℤ) - (z : ℤ)

def frontMoves (N i : ℕ) : Finset ℕ :=
  (frontDistances N i).biUnion (fun d => (Finset.range (radius i + 1)).image
    (fun z => (frontValue i d z).toNat))

def moves (N : ℕ) : ℕ → Finset ℕ
  | 0 => {1}
  | i+1 => smallMoves i ∪ transportMoves i (moves N i) ∪ frontMoves N i

def Positive (S : Finset ℕ) : Prop := S.Nonempty ∧ ∀ s ∈ S, 0 < s

def Step (S : Finset ℕ) (x y : ℕ) : Prop :=
  ∃ s ∈ S, 0 < s ∧ s ≤ x ∧ y + s = x

def Image (f : ℕ → ℕ) (x : ℕ) : Prop := ∃ n : ℕ, x = f n

def OutcomeEquation (S : Finset ℕ) (P : ℕ → Prop) : Prop :=
  ∀ x, P x ↔ ∀ y, Step S x y → ¬ P y

def Realizes (S : Finset ℕ) (f : ℕ → ℕ) : Prop :=
  Positive S ∧ OutcomeEquation S (Image f)

def Safe (S : Finset ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ x y, Image f x → Image f y → ¬ Step S x y

def Reach (S : Finset ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ x, ¬ Image f x → ∃ y, Step S x y ∧ Image f y

-- All three types of moves are sets, not multisets.
-- Source-bound proof obligation: toNat must never truncate a signed move.
def SignedPositive (N i : ℕ) : Prop :=
  (∀ s ∈ moves N i, ∀ z < 2 * radius i + cushion i, 0 < transportValue i s z) ∧
  (∀ d ∈ frontDistances N i, ∀ z < radius i + 1, 0 < frontValue i d z)

def ShortCoverage (N i : ℕ) : Prop :=
  ∀ j ≤ i, ∀ t, 0 < t → t ≤ width N i → ∀ n,
    F N j (n+t) - F N j n ∈ distances j t

def ShortSeparation (N i : ℕ) : Prop :=
  ∀ t t', 0 < t → t < t' → t' ≤ width N i →
    Disjoint (distances i t) (distances i t')

def LiftHypotheses (N i : ℕ) : Prop :=
  2 ≤ width N i ∧ 0 < gap i ∧ StrictMono (F N i) ∧ F N i 0 = 0 ∧
  Realizes (moves N i) (F N i) ∧
  (∀ n, F N i n + gap i ≤ F N i (n+1)) ∧
  (∀ n < width N i, F N i n = gap i * n) ∧
  (frontDistances N i).Nonempty ∧
  (∀ d ∈ frontDistances N i, 0 < d ∧ d ≤ cushion i * width N i) ∧
  (∀ s ∈ moves N i, s ≤ cushion i * width N i) ∧
  (∀ n, F N i (n + width N i) - F N i n ∈ frontDistances N i) ∧
  (∀ t, 0 < t → t < width N i → ∀ n,
    F N i (n+t) - F N i n ∉ frontDistances N i) ∧
  cushion i < radius i

-- Source-bound move membership obligation.
def LiftConclusion (N i : ℕ) : Prop :=
  SignedPositive N i ∧ Positive (moves N (i+1)) ∧
  Safe (moves N (i+1)) (F N (i+1)) ∧ Reach (moves N (i+1)) (F N (i+1))

-- Cardinality bound without enumerating a large finite game.
def moveBudget : ℕ → ℕ
  | 0 => 1
  | i+1 => scale i * gap i - 1 + moveBudget i * (2 * radius i + cushion i) +
      2^i * (radius i + 1)

def StageBounds (N i : ℕ) : Prop :=
  gap i ≤ bound i ∧ (moves N i).card ≤ moveBudget i ∧
  (∀ s ∈ moves N i, s ≤ bound i * N) ∧
  (∀ t, 0 < t → t ≤ N → ∀ d ∈ distances i t, d ≤ bound i * N) ∧
  (∀ n, F N i n + gap i ≤ F N i (n+1))

-- Fixed-four comparison boundary. No variable-depth principal theorem.
def A : ℕ := scale 0 * scale 1 * scale 2 * scale 3

def a1 : ℕ := scale 1 * scale 2 * scale 3

def a2 : ℕ := scale 2 * scale 3

def a3 : ℕ := scale 3

def fourCoeff (j : Fin 4) : ℚ :=
  if j.val = 0 then (a1 : ℚ) else if j.val = 1 then (a2 : ℚ)
  else if j.val = 2 then (a3 : ℚ) else 1

def fourSlope (N : ℕ) (j : Fin 4) : ℚ :=
  if j.val = 3 then 2 * (A : ℚ) + 1 / (width N 3 : ℚ)
  else 1 / (width N j.val : ℚ)

def Represents (f : ℕ → ℕ) (r : ℕ) (c α : Fin r → ℚ) : Prop :=
  ∀ n : ℕ, (f n : ℚ) = ∑ j : Fin r, c j * ((⌊α j * (n : ℚ)⌋ : ℤ) : ℚ)

def FourEssential (N : ℕ) : Prop :=
  Represents (F N 4) 4 fourCoeff (fourSlope N) ∧
  ∀ (r : ℕ) (c α : Fin r → ℚ), Represents (F N 4) r c α → 4 ≤ r

def Q (N : ℕ) : ℕ := Nat.lcm (Nat.lcm (Nat.lcm (width N 0) (width N 1)) (width N 2)) (width N 3)

def H (N : ℕ) : ℕ :=
  2 * A * Q N + a1 * (Q N / width N 0) + a2 * (Q N / width N 1) +
    a3 * (Q N / width N 2) + Q N / width N 3

def M (N : ℕ) : ℕ := (moves N 4).sup id

def IsMaximum (S : Finset ℕ) (m : ℕ) : Prop := m ∈ S ∧ ∀ s ∈ S, s ≤ m

def AffinePeriod (f : ℕ → ℕ) (q h : ℕ) : Prop :=
  ∀ n, f (n+q) = f n + h

def PurePeriod (P : ℕ → Prop) (h : ℕ) : Prop := ∀ x, P (x+h) ↔ P x

def EventualPeriod (P : ℕ → Prop) (h T : ℕ) : Prop :=
  ∀ x ≥ T, P (x+h) ↔ P x

def LeastPeriod (P : ℕ → Prop) (h : ℕ) : Prop :=
  0 < h ∧ PurePeriod P h ∧
    ∀ h' T, 0 < h' → EventualPeriod P h' T → h ∣ h'

-- Arithmetic and order bridge interfaces; these are definitions, not axioms.
def LeastAffineIndex (N : ℕ) : Prop :=
  0 < Q N ∧ AffinePeriod (F N 4) (Q N) (H N) ∧
    ∀ q h, 0 < q → AffinePeriod (F N 4) q h → Q N ∣ q

def ReverseOrderBridge (f : ℕ → ℕ) : Prop :=
  f 0 = 0 → StrictMono f → ∀ h, 0 < h → PurePeriod (Image f) h →
    ∃ q : ℕ, 0 < q ∧ f q = h ∧ AffinePeriod f q h

-- The principal target: realization and leastness are stated for all heaps.
-- Uniform constants outside the universal N quantifier; positive rational constants.
def FixedFourTarget : Prop :=
  ∃ c C : ℚ, ∃ K : ℕ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 10 ≤ N →
    Realizes (moves N 4) (F N 4) ∧ (moves N 4).card ≤ K ∧
    F N 4 0 = 0 ∧ StrictMono (F N 4) ∧ FourEssential N ∧
    IsMaximum (moves N 4) (M N) ∧ LeastPeriod (Image (F N 4)) (H N) ∧
    scale 3 * N ≤ M N ∧ M N ≤ bound 4 * N ∧
    c * (M N : ℚ)^4 ≤ (H N : ℚ) ∧ (H N : ℚ) ≤ C * (M N : ℚ)^4

-- Supporting arithmetic lemmas.
theorem scale_pos (i : ℕ) : 0 < scale i := by
  unfold scale radius
  omega

theorem F_zero (N i : ℕ) : F N i 0 = 0 := by
  induction i with
  | zero => simp [F]
  | succ i ih => simp [F, ih]

-- Local numerator monotonicity using authenticated Nat division interfaces.
-- The zero-denominator case retains the original total Nat division semantics.
theorem q18_div_mono_num {x y e : ℕ} (hxy : x ≤ y) : x / e ≤ y / e := by
  by_cases he : e = 0
  · simp [he, Nat.div_zero]
  · have hepos : 0 < e := by omega
    apply (Nat.le_div_iff_mul_le hepos).2
    exact (Nat.div_mul_le_self x e).trans hxy

theorem F_strictMono (N i : ℕ) : StrictMono (F N i) := by
  induction i with
  | zero =>
    intro x y hxy
    change 2*x < 2*y
    omega
  | succ i ih =>
    intro x y hxy
    change scale i * F N i x + x / width N i < scale i * F N i y + y / width N i
    have hs : scale i * F N i x < scale i * F N i y :=
      Nat.mul_lt_mul_of_pos_left (ih hxy) (scale_pos i)
    have hd : x / width N i ≤ y / width N i := q18_div_mono_num (Nat.le_of_lt hxy)
    omega

theorem step_lt {S : Finset ℕ} {x y : ℕ} (h : Step S x y) : y < x := by
  rcases h with ⟨s, hs, hp, hle, he⟩
  omega

theorem outcome_of_safe_reach (S : Finset ℕ) (f : ℕ → ℕ)
    (hs : Safe S f) (hr : Reach S f) : OutcomeEquation S (Image f) := by
  classical
  intro x
  constructor
  · intro hx y hy hyP
    exact hs x y hx hyP hy
  · intro hx
    by_contra hn
    obtain ⟨y, hy, hyP⟩ := hr x hn
    exact hx y hy hyP

theorem outcome_unique_pointwise (S : Finset ℕ) (P P' : ℕ → Prop)
    (hP : OutcomeEquation S P) (hP' : OutcomeEquation S P') : ∀ x, P x ↔ P' x := by
  intro x
  apply Nat.strongRecOn (motive := fun n => P n ↔ P' n) x
  intro n ih
  constructor
  · intro hp
    apply (hP' n).2
    intro y hy hyP'
    exact (hP n).1 hp y hy ((ih y (step_lt hy)).2 hyP')
  · intro hp'
    apply (hP n).2
    intro y hy hyP
    exact (hP' n).1 hp' y hy ((ih y (step_lt hy)).1 hyP)

theorem base_realizes (N : ℕ) : Realizes (moves N 0) (F N 0) := by
  constructor
  · constructor
    · exact ⟨1, by simp [moves]⟩
    · intro s hs
      have he : s = 1 := by simpa [moves] using hs
      omega
  · intro x
    constructor
    · rintro ⟨n, hn⟩ y ⟨s, hs, hp, hle, he⟩ ⟨m, hm⟩
      have hs1 : s = 1 := by simpa [moves] using hs
      simp only [F] at hn hm
      omega
    · intro hx
      refine ⟨x / 2, ?_⟩
      change x = 2 * (x / 2)
      by_contra hn
      have he : x = 2 * (x / 2) + 1 := by omega
      have hstep : Step (moves N 0) x (2 * (x / 2)) :=
        ⟨1, by simp [moves], by omega, by omega, he.symm⟩
      exact hx _ hstep ⟨x/2, rfl⟩

-- Forward affine-to-pure order bridge.
theorem pure_of_affine (f : ℕ → ℕ) (q h : ℕ) (hz : f 0 = 0)
    (hm : StrictMono f) (ha : AffinePeriod f q h) : PurePeriod (Image f) h := by
  intro x
  constructor
  · rintro ⟨m, he⟩
    have hq : f q = h := by simpa [hz] using ha 0
    have hqm : q ≤ m := by
      by_contra hn
      have hlt : m < q := by omega
      have hlt' := hm hlt
      omega
    refine ⟨m-q, ?_⟩
    have hh := ha (m-q)
    have hs : m-q+q = m := by omega
    rw [hs] at hh
    omega
  · rintro ⟨m, he⟩
    refine ⟨m+q, ?_⟩
    rw [ha m, ← he]

-- Any eventual period of a purely periodic predicate is already pure.
theorem eventual_is_pure (P : ℕ → Prop) (H h T : ℕ) (hH : 0 < H)
    (hp : PurePeriod P H) (he : EventualPeriod P h T) : PurePeriod P h := by
  have repeatPeriod : ∀ x m : ℕ, P (x+m*H) ↔ P x := by
    intro x m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, hp, ih]
  intro x
  have hmul : T*1 ≤ T*H := Nat.mul_le_mul_left T (show 1 ≤ H by omega)
  have hT : T ≤ x+T*H := by
    simp only [Nat.mul_one] at hmul
    omega
  have hh := he (x+T*H) hT
  have hswap : x+T*H+h = x+h+T*H := by omega
  rw [hswap, repeatPeriod (x+h) T, repeatPeriod x T] at hh
  exact hh

-- Short-distance arithmetic lemmas.
theorem scale_ge_two (i : ℕ) : 2 ≤ scale i := by
  unfold scale radius
  omega

theorem distances_nonempty (j t : ℕ) : (distances j t).Nonempty := by
  induction j with
  | zero => exact ⟨2*t, by simp [distances]⟩
  | succ j ih =>
    obtain ⟨x, hx⟩ := ih
    refine ⟨scale j*x, ?_⟩
    change scale j*x ∈ (distances j t).biUnion (fun x => {scale j*x, scale j*x+1})
    exact Finset.mem_biUnion.mpr ⟨x, hx, by simp⟩

theorem distances_extend (j t x b : ℕ) (hx : x ∈ distances j t) (hb : b ≤ 1) :
    scale j*x+b ∈ distances (j+1) t := by
  change scale j*x+b ∈ (distances j t).biUnion (fun x => {scale j*x, scale j*x+1})
  apply Finset.mem_biUnion.mpr
  refine ⟨x, hx, ?_⟩
  have hc : b = 0 ∨ b = 1 := by omega
  rcases hc with rfl | rfl <;> simp

theorem distances_lower (j t d : ℕ) (hd : d ∈ distances j t) : 2*t ≤ d := by
  revert d
  induction j with
  | zero =>
    intro d hd
    simp only [distances, Finset.mem_singleton] at hd
    omega
  | succ j ih =>
    intro d hd
    change d ∈ (distances j t).biUnion (fun x => {scale j*x, scale j*x+1}) at hd
    obtain ⟨x, hx, hdx⟩ := Finset.mem_biUnion.mp hd
    have hlow := ih x hx
    have hmul := Nat.mul_le_mul_right x (show 1 ≤ scale j by have := scale_ge_two j; omega)
    simp only [Nat.one_mul] at hmul
    have hc : d = scale j*x ∨ d = scale j*x+1 := by simpa using hdx
    rcases hc with hh | hh <;> omega

-- Injectivity across bit bands replaces a remainder computation by an order proof.
theorem bit_bands_separate (L x y u v : ℕ) (hL : 2 ≤ L) (hu : u ≤ 1) (hv : v ≤ 1)
    (he : L*x+u = L*y+v) : x = y := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with hxy | hyx
  · have hh := Nat.mul_le_mul_left L (show x+1 ≤ y by omega)
    rw [Nat.mul_add, Nat.mul_one] at hh
    omega
  · have hh := Nat.mul_le_mul_left L (show y+1 ≤ x by omega)
    rw [Nat.mul_add, Nat.mul_one] at hh
    omega

theorem distances_disjoint (j t t' : ℕ) (hne : t ≠ t') :
    Disjoint (distances j t) (distances j t') := by
  induction j with
  | zero =>
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    simp only [distances, Finset.mem_singleton] at hz hz'
    omega
  | succ j ih =>
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    change z ∈ (distances j t).biUnion (fun x => {scale j*x, scale j*x+1}) at hz
    change z ∈ (distances j t').biUnion (fun x => {scale j*x, scale j*x+1}) at hz'
    obtain ⟨x, hx, hzx⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨y, hy, hzy⟩ := Finset.mem_biUnion.mp hz'
    have bx : ∃ b : ℕ, b ≤ 1 ∧ z = scale j*x+b := by
      have hc : z = scale j*x ∨ z = scale j*x+1 := by simpa using hzx
      rcases hc with h | h
      · exact ⟨0, by omega, by omega⟩
      · exact ⟨1, by omega, h⟩
    have bybit : ∃ b : ℕ, b ≤ 1 ∧ z = scale j*y+b := by
      have hc : z = scale j*y ∨ z = scale j*y+1 := by simpa using hzy
      rcases hc with h | h
      · exact ⟨0, by omega, by omega⟩
      · exact ⟨1, by omega, h⟩
    obtain ⟨u, hu, heu⟩ := bx
    obtain ⟨v, hv, hev⟩ := bybit
    have hxy := bit_bands_separate (scale j) x y u v (scale_ge_two j) hu hv (heu.symm.trans hev)
    subst y
    exact (Finset.disjoint_left.mp ih) hx hy

-- Floor increment for t <= e, including the equality endpoint.
theorem short_floor_increment (n t e : ℕ) (he : 0 < e) (ht : t ≤ e) :
    n/e ≤ (n+t)/e ∧ (n+t)/e - n/e ≤ 1 := by
  have hle : n/e ≤ (n+t)/e := q18_div_mono_num (show n ≤ n+t by omega)
  refine ⟨hle, ?_⟩
  have hmod := Nat.mod_lt n he
  have h1 := Nat.mod_add_div n e
  have h2 := Nat.mod_add_div (n+t) e
  by_contra hn
  have hq : n/e+2 ≤ (n+t)/e := by omega
  have hp := Nat.mul_le_mul_left e hq
  rw [Nat.mul_add] at hp
  omega

theorem distances_cover (N j t n : ℕ) (ht0 : 0 < t)
    (ht : ∀ i < j, t ≤ width N i) (he : ∀ i < j, 0 < width N i) :
    F N j (n+t) - F N j n ∈ distances j t := by
  revert ht he
  induction j with
  | zero =>
    intro ht he
    simp only [F, distances, Finset.mem_singleton]
    omega
  | succ j ih =>
    intro ht he
    have hbase := ih (fun i hi => ht i (by omega)) (fun i hi => he i (by omega))
    have hbit := short_floor_increment n t (width N j) (he j (by omega)) (ht j (by omega))
    have hf : F N j n ≤ F N j (n+t) :=
      Nat.le_of_lt (F_strictMono N j (show n < n+t by omega))
    have hAdd : F N j n + (F N j (n+t) - F N j n) = F N j (n+t) := by omega
    have hMul : scale j * (F N j n + (F N j (n+t) - F N j n)) =
        scale j * F N j (n+t) := congrArg (fun z : ℕ => scale j*z) hAdd
    rw [Nat.mul_add] at hMul
    have hEq : F N (j+1) (n+t) - F N (j+1) n =
        scale j*(F N j (n+t)-F N j n) + ((n+t)/width N j-n/width N j) := by
      simp only [F]
      omega
    rw [hEq]
    exact distances_extend j t _ _ hbase hbit.2

theorem F_gap (N i n : ℕ) : F N i n + gap i ≤ F N i (n+1) := by
  induction i with
  | zero => simp only [F, gap]; omega
  | succ i ih =>
    have hh := Nat.mul_le_mul_left (scale i) ih
    rw [Nat.mul_add] at hh
    have hd : n/width N i ≤ (n+1)/width N i := q18_div_mono_num (show n ≤ n+1 by omega)
    simp only [F, gap]
    omega

theorem initial_linear (N i n : ℕ) (hn : ∀ j < i, n < width N j) :
    F N i n = gap i*n := by
  revert hn
  induction i with
  | zero => intro hn; rfl
  | succ i ih =>
    intro hn
    have hh := ih (fun j hj => hn j (by omega))
    change scale i * F N i n + n/width N i = (scale i*gap i)*n
    rw [hh, Nat.div_eq_of_lt (hn i (by omega)), Nat.add_zero, Nat.mul_assoc]

-- Realization from safety and reaching.
theorem realize_of_liftConclusion (N i : ℕ) (h : LiftConclusion N i) :
    Realizes (moves N (i+1)) (F N (i+1)) :=
  ⟨h.2.1, outcome_of_safe_reach _ _ h.2.2.1 h.2.2.2⟩

end RP46Q18

namespace RP46Q18
/- Range and signed-to-natural membership lemmas. -/

-- Finset.mem_image: Image.lean 293–294. Retain range membership, not an
-- unverified mem_range or mem_biUnion rewrite. Equality is image value = m.
theorem q18_transport_inner_image_iff (i s m : ℕ) :
    m ∈ (Finset.range (2 * radius i + cushion i)).image
      (fun z => (transportValue i s z).toNat) ↔
    ∃ z ∈ Finset.range (2 * radius i + cushion i),
      (transportValue i s z).toNat = m := by
  exact Finset.mem_image

theorem q18_front_inner_image_iff (i d m : ℕ) :
    m ∈ (Finset.range (radius i + 1)).image
      (fun z => (frontValue i d z).toNat) ↔
    ∃ z ∈ Finset.range (radius i + 1), (frontValue i d z).toNat = m := by
  exact Finset.mem_image

-- Init/Data/Nat/Basic.lean: 220, 324, 751. The natural product bound
-- precedes the signed cast step; no nonlinear arithmetic oracle is assumed.
theorem q18_scaled_nat_lower (i x : ℕ) (hx : 0 < x) : scale i ≤ scale i * x := by
  have h1 : 1 ≤ x := Nat.succ_le_of_lt hx
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left (scale i) h1

end RP46Q18

/- Lower bounds for the signed transport and front moves. -/
namespace RP46Q18

theorem q18_03a_transport_lower (i s z : ℕ) (hs : 0 < s) :
    (radius i : ℤ) ≤ transportValue i s z := by
  have hp : (scale i : ℤ) ≤ ((scale i * s : ℕ) : ℤ) :=
    Int.ofNat_le.mpr (q18_scaled_nat_lower i s hs)
  have hsc : (scale i : ℤ) = 2 * (radius i : ℤ) := by
    change ((2 * radius i : ℕ) : ℤ) = 2 * (radius i : ℤ)
    exact Int.natCast_mul 2 (radius i)
  have hz : 0 ≤ (z : ℤ) := Int.natCast_nonneg z
  unfold transportValue
  rw [← Int.natCast_mul (scale i) s]
  omega

theorem q18_03a_front_lower (i d z : ℕ) (hd : 0 < d)
    (hz : z < radius i + 1) : (radius i : ℤ) ≤ frontValue i d z := by
  have hp : (scale i : ℤ) ≤ ((scale i * d : ℕ) : ℤ) :=
    Int.ofNat_le.mpr (q18_scaled_nat_lower i d hd)
  have hsc : (scale i : ℤ) = 2 * (radius i : ℤ) := by
    change ((2 * radius i : ℕ) : ℤ) = 2 * (radius i : ℤ)
    exact Int.natCast_mul 2 (radius i)
  have hz' : z ≤ radius i := by omega
  have hzZ : (z : ℤ) ≤ (radius i : ℤ) := Int.ofNat_le.mpr hz'
  unfold frontValue
  rw [← Int.natCast_mul (scale i) d]
  omega

theorem q18_03a_signedPositive (N i : ℕ) (hS : Positive (moves N i))
    (hD : ∀ d ∈ frontDistances N i, 0 < d) : SignedPositive N i := by
  have hr : 0 < radius i := by unfold radius; omega
  have hrZ : (0 : ℤ) < (radius i : ℤ) := Int.natCast_pos.mpr hr
  constructor
  · intro s hs z hz
    exact lt_of_lt_of_le hrZ (q18_03a_transport_lower i s z (hS.2 s hs))
  · intro d hd z hz
    exact lt_of_lt_of_le hrZ (q18_03a_front_lower i d z (hD d hd) hz)

theorem q18_03a_positive_toNat (v : ℤ) (hv : 0 < v) :
    0 < v.toNat ∧ (v.toNat : ℤ) = v := by
  have he : (v.toNat : ℤ) = v := Int.toNat_of_nonneg (le_of_lt hv)
  have hp : (0 : ℤ) < (v.toNat : ℤ) := by rw [he]; exact hv
  exact ⟨Int.natCast_pos.mp hp, he⟩

theorem q18_03a_toNat_iff (v : ℤ) (m : ℕ) (hv : 0 < v) :
    v.toNat = m ↔ (m : ℤ) = v := by
  have he := (q18_03a_positive_toNat v hv).2
  constructor
  · intro hm
    exact (congrArg (fun n : ℕ => (n : ℤ)) hm).symm.trans he
  · intro hm
    exact Int.ofNat_inj.mp (he.trans hm.symm)

theorem q18_03a_small_mem (i m : ℕ) :
    m ∈ smallMoves i ↔ 1 ≤ m ∧ m < scale i * gap i := by
  unfold smallMoves
  exact Finset.mem_Ico

theorem q18_03a_transport_mem (N i m : ℕ) (hp : SignedPositive N i) :
    m ∈ transportMoves i (moves N i) ↔
      ∃ s ∈ moves N i, ∃ z : ℕ, z < 2 * radius i + cushion i ∧
        (m : ℤ) = transportValue i s z := by
  unfold transportMoves
  constructor
  · intro hm
    obtain ⟨s, hs, hi⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hi
    have hzr := Finset.mem_range.mp hz
    exact ⟨s, hs, z, hzr, (q18_03a_toNat_iff _ _ (hp.1 s hs z hzr)).mp he⟩
  · rintro ⟨s, hs, z, hz, he⟩
    exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image.mpr
      ⟨z, Finset.mem_range.mpr hz, (q18_03a_toNat_iff _ _ (hp.1 s hs z hz)).mpr he⟩⟩

theorem q18_03a_front_mem (N i m : ℕ) (hp : SignedPositive N i) :
    m ∈ frontMoves N i ↔
      ∃ d ∈ frontDistances N i, ∃ z : ℕ, z < radius i + 1 ∧
        (m : ℤ) = frontValue i d z := by
  unfold frontMoves
  constructor
  · intro hm
    obtain ⟨d, hd, hi⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hi
    have hzr := Finset.mem_range.mp hz
    exact ⟨d, hd, z, hzr, (q18_03a_toNat_iff _ _ (hp.2 d hd z hzr)).mp he⟩
  · rintro ⟨d, hd, z, hz, he⟩
    exact Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_image.mpr
      ⟨z, Finset.mem_range.mpr hz, (q18_03a_toNat_iff _ _ (hp.2 d hd z hz)).mpr he⟩⟩

-- Parentheses explicitly follow the original left-associated union.
-- Disjunction is inclusive; no family or witness uniqueness is assumed.
theorem q18_03a_moves_mem (N i m : ℕ) (hp : SignedPositive N i) :
    m ∈ moves N (i+1) ↔
      ((1 ≤ m ∧ m < scale i * gap i) ∨
        (∃ s ∈ moves N i, ∃ z : ℕ, z < 2 * radius i + cushion i ∧
          (m : ℤ) = transportValue i s z)) ∨
      (∃ d ∈ frontDistances N i, ∃ z : ℕ, z < radius i + 1 ∧
        (m : ℤ) = frontValue i d z) := by
  change m ∈ ((smallMoves i ∪ transportMoves i (moves N i)) ∪ frontMoves N i) ↔ _
  simp only [Finset.mem_union, q18_03a_small_mem i m,
    q18_03a_transport_mem N i m hp, q18_03a_front_mem N i m hp]

theorem q18_03a_next_positive (N i : ℕ) (hp : SignedPositive N i)
    (hg : 0 < gap i) : Positive (moves N (i+1)) := by
  have hs := scale_ge_two i
  have hprod := q18_scaled_nat_lower i (gap i) hg
  have hlt : 1 < scale i * gap i := by omega
  constructor
  · exact ⟨1, (q18_03a_moves_mem N i 1 hp).mpr (Or.inl (Or.inl ⟨by omega, hlt⟩))⟩
  · intro m hm
    rcases (q18_03a_moves_mem N i m hp).mp hm with (hs | ht) | hf
    · omega
    · obtain ⟨s, hs, z, hz, he⟩ := ht
      have hpos := hp.1 s hs z hz
      rw [← he] at hpos
      exact Int.natCast_pos.mp hpos
    · obtain ⟨d, hd, z, hz, he⟩ := hf
      have hpos := hp.2 d hd z hz
      rw [← he] at hpos
      exact Int.natCast_pos.mp hpos

-- Exactly the two 03a components of LiftConclusion. No Safe/Reach assertion.
theorem q18_03a_lift_components (N i : ℕ) (h : LiftHypotheses N i) :
    SignedPositive N i ∧ Positive (moves N (i+1)) := by
  rcases h with ⟨he, hg, hm, hzero, hreal, hgap, hinit, hne, hfront,
    hmove, hcover, hsep, hc⟩
  have hp := q18_03a_signedPositive N i hreal.1 (fun d hd => (hfront d hd).1)
  exact ⟨hp, q18_03a_next_positive N i hp hg⟩

end RP46Q18

end
