module

public import Q18Realization

@[expose] public section
/- Rational-floor representation of the fixed-four sequence. -/
namespace RP46Q18

-- The positive denominator guard is indispensable: Nat division at zero
-- must not be used to justify a rational-floor interpretation.
theorem q18_04a_nat_div_floor (n e : ℕ) (he : 0 < e) :
    ⌊(n : ℚ) / (e : ℚ)⌋ = ((n / e : ℕ) : ℤ) := by
  have heQ : (0 : ℚ) < (e : ℚ) := by exact_mod_cast he
  have hr : n % e < e := Nat.mod_lt n he
  have hrQ : ((n % e : ℕ) : ℚ) < (e : ℚ) := by exact_mod_cast hr
  have hr0 : (0 : ℚ) ≤ ((n % e : ℕ) : ℚ) := by positivity
  have hdiv : n % e + e * (n / e) = n := Nat.mod_add_div n e
  have hdivQ : ((n % e : ℕ) : ℚ) + (e : ℚ) * ((n / e : ℕ) : ℚ) =
      (n : ℚ) := by exact_mod_cast hdiv
  apply Int.floor_eq_iff.mpr
  simp only [Int.cast_natCast]
  constructor
  · apply (le_div_iff₀ heQ).2
    nlinarith only [hdivQ, hr0]
  · apply (div_lt_iff₀ heQ).2
    nlinarith only [hdivQ, hrQ]

theorem q18_04a_recip_floor (n e : ℕ) (he : 0 < e) :
    ⌊(1 / (e : ℚ)) * (n : ℚ)⌋ = ((n / e : ℕ) : ℤ) := by
  have harg : (1 / (e : ℚ)) * (n : ℚ) = (n : ℚ) / (e : ℚ) := by
    simp only [div_eq_mul_inv, one_mul]
    ring
  rw [harg, q18_04a_nat_div_floor n e he]

-- Exact integer-linear absorption, not an additional bracket term.
theorem q18_04a_floor_absorb (c n e : ℕ) (he : 0 < e) :
    ⌊((c : ℚ) + 1 / (e : ℚ)) * (n : ℚ)⌋ =
      ((c * n + n / e : ℕ) : ℤ) := by
  have harg : ((c : ℚ) + 1 / (e : ℚ)) * (n : ℚ) =
      ((c * n : ℕ) : ℚ) + (n : ℚ) / (e : ℚ) := by
    push_cast
    simp only [div_eq_mul_inv, one_mul]
    ring
  simp only [harg, Int.floor_natCast_add, q18_04a_nat_div_floor n e he, Nat.cast_add]

theorem q18_04a_width_pos (N : ℕ) (hN : 10 ≤ N) (j : Fin 4) :
    0 < width N j.val := by
  have hj := j.isLt
  unfold width
  omega

theorem q18_04a_coeff_pos (j : Fin 4) : 0 < fourCoeff j := by
  have h1 : 0 < a1 := by
    unfold a1
    exact Nat.mul_pos (Nat.mul_pos (scale_pos 1) (scale_pos 2)) (scale_pos 3)
  have h2 : 0 < a2 := by
    unfold a2
    exact Nat.mul_pos (scale_pos 2) (scale_pos 3)
  have h3 : 0 < a3 := scale_pos 3
  fin_cases j
  · change 0 < (a1 : ℚ)
    exact_mod_cast h1
  · change 0 < (a2 : ℚ)
    exact_mod_cast h2
  · change 0 < (a3 : ℚ)
    exact_mod_cast h3
  · change (0 : ℚ) < 1
    norm_num

theorem q18_04a_slopes_pos (N : ℕ) (hN : 10 ≤ N) (j : Fin 4) :
    0 < fourSlope N j := by
  have he : (0 : ℚ) < (width N j.val : ℚ) := by
    exact_mod_cast (q18_04a_width_pos N hN j)
  unfold fourSlope
  split
  · rename_i hj
    rw [hj] at he
    have hA : (0 : ℚ) ≤ 2 * (A : ℚ) := by positivity
    have hrecip : (0 : ℚ) < 1 / (width N 3 : ℚ) :=
      div_pos (by norm_num) he
    linarith only [hA, hrecip]
  · exact div_pos (by norm_num) he

-- Exact existing Represents contract, for all natural indices, four terms.
theorem q18_04a_represents (N : ℕ) (hN : 10 ≤ N) :
    Represents (F N 4) 4 fourCoeff (fourSlope N) := by
  intro n
  rw [Fin.sum_univ_four]
  change (F N 4 n : ℚ) =
    (a1 : ℚ) * ((⌊(1 / (width N 0 : ℚ)) * (n : ℚ)⌋ : ℤ) : ℚ) +
    (a2 : ℚ) * ((⌊(1 / (width N 1 : ℚ)) * (n : ℚ)⌋ : ℤ) : ℚ) +
    (a3 : ℚ) * ((⌊(1 / (width N 2 : ℚ)) * (n : ℚ)⌋ : ℤ) : ℚ) +
    1 * ((⌊(2 * (A : ℚ) + 1 / (width N 3 : ℚ)) * (n : ℚ)⌋ : ℤ) : ℚ)
  have h0 : 0 < width N 0 := q18_04a_width_pos N hN (0 : Fin 4)
  have h1 : 0 < width N 1 := q18_04a_width_pos N hN (1 : Fin 4)
  have h2 : 0 < width N 2 := q18_04a_width_pos N hN (2 : Fin 4)
  have h3 : 0 < width N 3 := q18_04a_width_pos N hN (3 : Fin 4)
  have hlin : ((2 * A : ℕ) : ℚ) = 2 * (A : ℚ) := by simp only [Nat.cast_mul, Nat.cast_ofNat]
  rw [q18_04a_recip_floor n (width N 0) h0,
      q18_04a_recip_floor n (width N 1) h1,
      q18_04a_recip_floor n (width N 2) h2,
      ← hlin, q18_04a_floor_absorb (2 * A) n (width N 3) h3,
      q18_04a_nat_expansion]
  push_cast
  simp only [← Int.natCast_ediv, Int.cast_natCast]
  ring

-- Extend the representation using reflection and a common integral shift.
-- No restriction on the sign of x or on the eventual alternative slopes.
theorem q18_04b_floor_reflection (x : ℚ) :
    ⌊x⌋ + ⌊-x⌋ = if x = (⌊x⌋ : ℚ) then 0 else -1 := by
  have hb : (⌊x⌋ : ℚ) ≤ x ∧ x < (⌊x⌋ : ℚ) + 1 :=
    Int.floor_eq_iff.mp rfl
  by_cases hx : x = (⌊x⌋ : ℚ)
  · rw [ite_eq_left hx]
    have hn : ⌊-x⌋ = -⌊x⌋ := by
      apply Int.floor_eq_iff.mpr
      simp only [Int.cast_neg]
      constructor <;> linarith only [hx]
    rw [hn]
    omega
  · rw [ite_eq_right hx]
    have hstrict : (⌊x⌋ : ℚ) < x := lt_of_le_of_ne hb.1 (Ne.symm hx)
    have hn : ⌊-x⌋ = -⌊x⌋ - 1 := by
      apply Int.floor_eq_iff.mpr
      simp only [Int.cast_sub, Int.cast_neg, Int.cast_one]
      constructor <;> linarith only [hb.2, hstrict]
    rw [hn]
    omega

-- Auxiliary signed-index expression; does not change Represents or FourEssential.
def signedBracket {r : ℕ} (c α : Fin r → ℚ) (x : ℤ) : ℚ :=
  ∑ j : Fin r, c j * ((⌊α j * (x : ℚ)⌋ : ℤ) : ℚ)

theorem q18_04b_nonneg_agreement {r s : ℕ} {f : ℕ → ℕ}
    {c α : Fin r → ℚ} {d β : Fin s → ℚ}
    (hc : Represents f r c α) (hd : Represents f s d β)
    (x : ℤ) (hx : 0 ≤ x) : signedBracket c α x = signedBracket d β x := by
  have hxZ : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx
  have hxQ : ((x.toNat : ℕ) : ℚ) = (x : ℚ) := by exact_mod_cast hxZ
  have h1 := hc x.toNat
  have h2 := hd x.toNat
  rw [hxQ] at h1 h2
  exact h1.symm.trans h2

-- Integral shift values z are genuine premises here, not axioms.
theorem q18_04b_bracket_shift {r : ℕ} (c α : Fin r → ℚ)
    (q : ℤ) (z : Fin r → ℤ) (hz : ∀ j, α j * (q : ℚ) = (z j : ℚ))
    (x : ℤ) : signedBracket c α (x + q) =
      signedBracket c α x + ∑ j : Fin r, c j * (z j : ℚ) := by
  unfold signedBracket
  calc
    (∑ j : Fin r, c j * ((⌊α j * ((x + q : ℤ) : ℚ)⌋ : ℤ) : ℚ)) =
        ∑ j : Fin r, (c j * ((⌊α j * (x : ℚ)⌋ : ℤ) : ℚ) + c j * (z j : ℚ)) := by
      apply Finset.sum_congr rfl
      intro j hj
      have harg : α j * ((x + q : ℤ) : ℚ) = α j * (x : ℚ) + (z j : ℚ) := by
        rw [Int.cast_add, mul_add, hz j]
      rw [harg, Int.floor_add_intCast, Int.cast_add, mul_add]
    _ = _ := Finset.sum_add_distrib

-- Extend nonnegative agreement once a common positive integral shift is supplied.
-- The common denominator construction is still a separate obligation.
theorem q18_04b_extend_common_shift (f g : ℤ → ℚ) (q : ℤ) (hq : 0 < q)
    (u v : ℚ) (hf : ∀ x, f (x + q) = f x + u)
    (hg : ∀ x, g (x + q) = g x + v)
    (hn : ∀ x, 0 ≤ x → f x = g x) : ∀ x, f x = g x := by
  have h0 := hn 0 (by omega)
  have hqeq := hn q (by omega)
  have hf0 := hf 0
  have hg0 := hg 0
  simp only [zero_add] at hf0 hg0
  have huv : u = v := by linarith only [h0, hqeq, hf0, hg0]
  have hback : ∀ (m : ℕ) (x : ℤ),
      f (x + (m : ℤ) * q) = g (x + (m : ℤ) * q) → f x = g x := by
    intro m
    induction m with
    | zero =>
      intro x h
      simpa using h
    | succ m ih =>
      intro x h
      apply ih x
      have harg : x + ((m + 1 : ℕ) : ℤ) * q = (x + (m : ℤ) * q) + q := by
        push_cast
        ring
      rw [harg, hf, hg, huv] at h
      linarith only [h]
  intro x
  by_cases hx : 0 ≤ x
  · exact hn x hx
  · let m := (-x).toNat
    have hm : (m : ℤ) = -x := Int.toNat_of_nonneg (by omega)
    have hmul : (m : ℤ) * 1 ≤ (m : ℤ) * q :=
      mul_le_mul_of_nonneg_left (show 1 ≤ q by omega) (by omega)
    have hnon : 0 ≤ x + (m : ℤ) * q := by linarith only [hm, hmul]
    exact hback m x (hn _ hnon)

end RP46Q18

end
