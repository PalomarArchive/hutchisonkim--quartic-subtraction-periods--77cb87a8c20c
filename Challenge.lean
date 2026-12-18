module

/- Statement-only challenge. The proof is provided separately. -/
public import Mathlib

@[expose] public section
namespace RP46Q18

/-- Stage bound defined by the construction recurrence. -/
def bound : ℕ → ℕ
  | 0 => 2
  | i+1 => (2 * (2 * bound i + 1)) * (bound i + 1)

/-- Width at stage i for family parameter N. -/
def width (N i : ℕ) : ℕ := N - i

/-- Signed offset radius at stage i. -/
def radius (i : ℕ) : ℕ := 2 * bound i + 1

/-- Scaling factor at stage i. -/
def scale (i : ℕ) : ℕ := 2 * radius i

/-- Additional offset range for transported moves. -/
def cushion (i : ℕ) : ℕ := 2 * bound i

/-- Gap parameter, multiplied by the stage scale at each step. -/
def gap : ℕ → ℕ
  | 0 => 2
  | i+1 => scale i * gap i

/-- Enumerating sequence for the losing heaps, before its realization is proved. -/
def F (N : ℕ) : ℕ → ℕ → ℕ
  | 0, n => 2 * n
  | i+1, n => scale i * F N i n + n / width N i

/-- Finite recursive set of candidate distances, including the unused candidates. -/
def distances : ℕ → ℕ → Finset ℕ
  | 0, t => {2*t}
  | j+1, t => (distances j t).biUnion (fun x => {scale j * x, scale j * x + 1})

/-- Candidate front distances at the current width. -/
def frontDistances (N i : ℕ) : Finset ℕ := distances i (width N i)

/-- The short positive moves below the stage threshold. -/
def smallMoves (i : ℕ) : Finset ℕ := Finset.Ico 1 (scale i * gap i)

/-- Integer value of one transported move before conversion to Nat. -/
def transportValue (i s z : ℕ) : ℤ :=
  (scale i : ℤ) * (s : ℤ) + (z : ℤ) - (radius i : ℤ)

/-- Finite image of the transported moves over all allowed offsets. -/
def transportMoves (i : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.biUnion (fun s => (Finset.range (2 * radius i + cushion i)).image
    (fun z => (transportValue i s z).toNat))

/-- Integer value of one front move before conversion to Nat. -/
def frontValue (i d z : ℕ) : ℤ := (scale i : ℤ) * (d : ℤ) - (z : ℤ)

/-- Finite image of the front moves over all allowed offsets. -/
def frontMoves (N i : ℕ) : Finset ℕ :=
  (frontDistances N i).biUnion (fun d => (Finset.range (radius i + 1)).image
    (fun z => (frontValue i d z).toNat))

/-- The recursively constructed finite set of legal subtraction moves. -/
def moves (N : ℕ) : ℕ → Finset ℕ
  | 0 => {1}
  | i+1 => smallMoves i ∪ transportMoves i (moves N i) ∪ frontMoves N i

/-- Nonempty move set with all members strictly positive. -/
def Positive (S : Finset ℕ) : Prop := S.Nonempty ∧ ∀ s ∈ S, 0 < s

/-- One legal ordinary subtraction move from heap x to heap y. -/
def Step (S : Finset ℕ) (x y : ℕ) : Prop :=
  ∃ s ∈ S, 0 < s ∧ s ≤ x ∧ y + s = x

/-- Membership in the range of the candidate enumeration. -/
def Image (f : ℕ → ℕ) (x : ℕ) : Prop := ∃ n : ℕ, x = f n

/-- A heap is losing exactly when every legal option is not losing. -/
def OutcomeEquation (S : Finset ℕ) (P : ℕ → Prop) : Prop :=
  ∀ x, P x ↔ ∀ y, Step S x y → ¬ P y

/-- The candidate range satisfies the ordinary outcome equation for positive finite moves. -/
def Realizes (S : Finset ℕ) (f : ℕ → ℕ) : Prop :=
  Positive S ∧ OutcomeEquation S (Image f)

/-- Product of the four stage scales. -/
def A : ℕ := scale 0 * scale 1 * scale 2 * scale 3

/-- Coefficient of the first stage floor term. -/
def a1 : ℕ := scale 1 * scale 2 * scale 3

/-- Coefficient of the second stage floor term. -/
def a2 : ℕ := scale 2 * scale 3

/-- Coefficient of the third stage floor term. -/
def a3 : ℕ := scale 3

/-- The four rational coefficients of the stated homogeneous bracket sum. -/
def fourCoeff (j : Fin 4) : ℚ :=
  if j.val = 0 then (a1 : ℚ) else if j.val = 1 then (a2 : ℚ)
  else if j.val = 2 then (a3 : ℚ) else 1

/-- The four rational slopes; the last includes the integer-linear part. -/
def fourSlope (N : ℕ) (j : Fin 4) : ℚ :=
  if j.val = 3 then 2 * (A : ℚ) + 1 / (width N 3 : ℚ)
  else 1 / (width N j.val : ℚ)

/-- Equality on all natural indices with a rational combination of homogeneous floors. -/
def Represents (f : ℕ → ℕ) (r : ℕ) (c α : Fin r → ℚ) : Prop :=
  ∀ n : ℕ, (f n : ℚ) = ∑ j : Fin r, c j * ((⌊α j * (n : ℚ)⌋ : ℤ) : ℚ)

/-- The displayed four-term representation exists and no shorter one in this class does. -/
def FourEssential (N : ℕ) : Prop :=
  Represents (F N 4) 4 fourCoeff (fourSlope N) ∧
  ∀ (r : ℕ) (c α : Fin r → ℚ), Represents (F N 4) r c α → 4 ≤ r

/-- Least common multiple of the four stage widths. -/
def Q (N : ℕ) : ℕ := Nat.lcm (Nat.lcm (Nat.lcm (width N 0) (width N 1)) (width N 2)) (width N 3)

/-- Heap displacement associated with an index shift of Q N. -/
def H (N : ℕ) : ℕ :=
  2 * A * Q N + a1 * (Q N / width N 0) + a2 * (Q N / width N 1) +
    a3 * (Q N / width N 2) + Q N / width N 3

/-- Largest legal move of the fixed-four construction, as certified by IsMaximum. -/
def M (N : ℕ) : ℕ := (moves N 4).sup id

/-- Membership together with an upper bound for every member. -/
def IsMaximum (S : Finset ℕ) (m : ℕ) : Prop := m ∈ S ∧ ∀ s ∈ S, s ≤ m

/-- A positive h satisfying this predicate acts as a period from heap zero. -/
def PurePeriod (P : ℕ → Prop) (h : ℕ) : Prop := ∀ x, P (x+h) ↔ P x

/-- Period h for all heaps from threshold T onwards. -/
def EventualPeriod (P : ℕ → Prop) (h T : ℕ) : Prop :=
  ∀ x ≥ T, P (x+h) ↔ P x

/-- Positive pure period dividing every positive eventual period. -/
def LeastPeriod (P : ℕ → Prop) (h : ℕ) : Prop :=
  0 < h ∧ PurePeriod P h ∧
    ∀ h' T, 0 < h' → EventualPeriod P h' T → h ∣ h'

/-- The fixed-four realization, essentiality and quartic least-outcome-period statement. -/
def FixedFourTarget : Prop :=
  ∃ c C : ℚ, ∃ K : ℕ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 10 ≤ N →
    Realizes (moves N 4) (F N 4) ∧ (moves N 4).card ≤ K ∧
    F N 4 0 = 0 ∧ StrictMono (F N 4) ∧ FourEssential N ∧
    IsMaximum (moves N 4) (M N) ∧ LeastPeriod (Image (F N 4)) (H N) ∧
    scale 3 * N ≤ M N ∧ M N ≤ bound 4 * N ∧
    c * (M N : ℚ)^4 ≤ (H N : ℚ) ∧ (H N : ℚ) ≤ C * (M N : ℚ)^4

theorem q18_fixedFour_candidate : FixedFourTarget := by
  sorry

theorem q18_04a_slopes_pos (N : ℕ) (hN : 10 ≤ N) (j : Fin 4) :
    0 < fourSlope N j := by
  sorry

end RP46Q18

end
