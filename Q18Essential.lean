module

public import Q18Bracket

@[expose] public section
/- Essentiality over unrestricted rational slopes. -/
namespace RP46Q18

-- A positive denominator is supplied by the rational type, even at zero
-- and for negative rationals. No positivity of the numerator is used.
theorem q18_04b_integral_iff (a : ℚ) (n : ℤ) :
    (∃ z : ℤ, a * (n : ℚ) = (z : ℚ)) ↔ (a.den : ℤ) ∣ n := by
  constructor
  · rintro ⟨z, hz⟩
    by_cases hn : n = 0
    · simp [hn]
    · have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn
      have ha : a = (z : ℚ) / (n : ℚ) := (eq_div_iff hnQ).2 hz
      have hdivInt : a = Rat.divInt z n :=
        ha.trans (Rat.intCast_div_eq_divInt z n)
      rw [hdivInt]
      exact Rat.den_dvd z n
  · rintro ⟨k, hk⟩
    refine ⟨a.num * k, ?_⟩
    have hncast : (n : ℚ) = (a.den : ℚ) * (k : ℚ) := by
      exact_mod_cast hk
    calc
      a * (n : ℚ) = a * ((a.den : ℚ) * (k : ℚ)) :=
        congrArg (fun t : ℚ => a * t) hncast
      _ = (a * (a.den : ℚ)) * (k : ℚ) := (mul_assoc _ _ _).symm
      _ = (a.num : ℚ) * (k : ℚ) :=
        congrArg (fun t : ℚ => t * (k : ℚ)) (Rat.mul_den_eq_num a)
      _ = ((a.num * k : ℤ) : ℚ) := (Int.cast_mul _ _).symm

theorem q18_04b_floor_integral_iff (a : ℚ) (n : ℤ) :
    a * (n : ℚ) = ((⌊a * (n : ℚ)⌋ : ℤ) : ℚ) ↔ (a.den : ℤ) ∣ n := by
  constructor
  · intro h
    exact (q18_04b_integral_iff a n).1 ⟨_, h⟩
  · intro h
    obtain ⟨z, hz⟩ := (q18_04b_integral_iff a n).2 h
    rw [hz, Int.floor_intCast]

-- The empty product is 1. Common shift includes arbitrary auxiliary slopes.
def q18CommonDen {r s : ℕ} (α : Fin r → ℚ) (β : Fin s → ℚ) : ℕ :=
  (∏ j : Fin r, (α j).den) * (∏ j : Fin s, (β j).den)

theorem q18_04b_common_den {r s : ℕ} (α : Fin r → ℚ) (β : Fin s → ℚ) :
    0 < q18CommonDen α β ∧
    (∀ j, (α j).den ∣ q18CommonDen α β) ∧
    (∀ j, (β j).den ∣ q18CommonDen α β) := by
  classical
  unfold q18CommonDen
  constructor
  · exact mul_pos (Finset.prod_pos (fun j _ => Rat.pos (α j)))
      (Finset.prod_pos (fun j _ => Rat.pos (β j)))
  constructor
  · intro j
    exact dvd_mul_of_dvd_left
      (Finset.dvd_prod_of_mem (fun k : Fin r => (α k).den) (Finset.mem_univ j)) _
  · intro j
    exact dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem (fun k : Fin s => (β k).den) (Finset.mem_univ j)) _

-- Integral drift values for every denominator-clearing shift.
theorem q18_04b_shift_of_den {r : ℕ} (c α : Fin r → ℚ) (q : ℕ)
    (hd : ∀ j, (α j).den ∣ q) :
    ∃ u : ℚ, ∀ x : ℤ, signedBracket c α (x + (q : ℤ)) = signedBracket c α x + u := by
  classical
  have hz : ∀ j : Fin r, ∃ z : ℤ, α j * ((q : ℤ) : ℚ) = (z : ℚ) := by
    intro j
    apply (q18_04b_integral_iff (α j) (q : ℤ)).2
    exact Int.ofNat_dvd.mpr (hd j)
  choose z hz using hz
  exact ⟨∑ j : Fin r, c j * (z j : ℚ), fun x =>
    q18_04b_bracket_shift c α (q : ℤ) z hz x⟩

theorem q18_04b_signed_agreement {r s : ℕ} {f : ℕ → ℕ}
    {c α : Fin r → ℚ} {d β : Fin s → ℚ}
    (hc : Represents f r c α) (hd : Represents f s d β) :
    ∀ x : ℤ, signedBracket c α x = signedBracket d β x := by
  obtain ⟨hq, hα, hβ⟩ := q18_04b_common_den α β
  obtain ⟨u, hu⟩ := q18_04b_shift_of_den c α (q18CommonDen α β) hα
  obtain ⟨v, hv⟩ := q18_04b_shift_of_den d β (q18CommonDen α β) hβ
  exact q18_04b_extend_common_shift (signedBracket c α) (signedBracket d β)
    (q18CommonDen α β : ℤ) (by exact_mod_cast hq) u v hu hv
    (q18_04b_nonneg_agreement hc hd)

-- Proper-denominator indicator. Integer slopes (including zero) contribute
-- zero, irrespective of their coefficient. Reflection is evaluated at Nat
-- indices after the equality has been extended to signed indices.
def q18DenWeight {r : ℕ} (c α : Fin r → ℚ) (m : ℕ) : ℚ :=
  ∑ j : Fin r, if (α j).den = m then c j else 0

def q18NondivSum {r : ℕ} (c α : Fin r → ℚ) (n : ℕ) : ℚ :=
  ∑ j : Fin r, if (α j).den ∣ n then 0 else c j

def q18DivSum {r : ℕ} (c α : Fin r → ℚ) (n : ℕ) : ℚ :=
  ∑ j : Fin r, if 1 < (α j).den ∧ (α j).den ∣ n then c j else 0

theorem q18_04b_reflection_sum {r : ℕ} (c α : Fin r → ℚ) (n : ℕ) :
    signedBracket c α (n : ℤ) + signedBracket c α (-(n : ℤ)) =
      -q18NondivSum c α n := by
  classical
  unfold signedBracket q18NondivSum
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hf := q18_04b_floor_reflection (α j * ((n : ℤ) : ℚ))
  have hneg : α j * ((-(n : ℤ)) : ℚ) = -(α j * ((n : ℤ) : ℚ)) := by simp
  try simp only [Int.cast_neg, mul_neg]
  change c j * ((⌊α j * ((n : ℤ) : ℚ)⌋ : ℤ) : ℚ) +
    c j * ((⌊-(α j * ((n : ℤ) : ℚ))⌋ : ℤ) : ℚ) =
    -(if (α j).den ∣ n then 0 else c j)
  have hiff : α j * ((n : ℤ) : ℚ) = ((⌊α j * ((n : ℤ) : ℚ)⌋ : ℤ) : ℚ) ↔
      (α j).den ∣ n := (q18_04b_floor_integral_iff (α j) (n : ℤ)).trans Int.ofNat_dvd
  by_cases hj : (α j).den ∣ n
  · rw [ite_eq_left (hiff.mpr hj)] at hf
    rw [ite_eq_left hj]
    have hQ : ((⌊α j * ((n : ℤ) : ℚ)⌋ : ℤ) : ℚ) +
      ((⌊-(α j * ((n : ℤ) : ℚ))⌋ : ℤ) : ℚ) = 0 := by exact_mod_cast hf
    rw [← mul_add, hQ, mul_zero, neg_zero]
  · rw [ite_eq_right (fun h => hj (hiff.mp h))] at hf
    rw [ite_eq_right hj]
    have hQ : ((⌊α j * ((n : ℤ) : ℚ)⌋ : ℤ) : ℚ) +
      ((⌊-(α j * ((n : ℤ) : ℚ))⌋ : ℤ) : ℚ) = -1 := by exact_mod_cast hf
    rw [← mul_add, hQ]
    ring

-- Subtract the value at index 1: it contains every proper denominator
-- exactly once per term, but no integer slope. No sign condition on c.
theorem q18_04b_div_from_nondiv {r : ℕ} (c α : Fin r → ℚ) (n : ℕ) :
    q18DivSum c α n = q18NondivSum c α 1 - q18NondivSum c α n := by
  classical
  unfold q18DivSum q18NondivSum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hp := Rat.pos (α j)
  by_cases h1 : (α j).den = 1
  · simp [h1]
  · have hlt : 1 < (α j).den := by omega
    have hn1 : ¬ (α j).den ∣ 1 := by
      intro h
      exact h1 (Nat.dvd_one.mp h)
    by_cases hd : (α j).den ∣ n <;> simp [hlt, hn1, hd]

-- At a positive n only denominators m<=n can divide n. Finite interchange
-- of sums makes this a triangular system; no bound on alternative denoms.
theorem q18_04b_group_div {r : ℕ} (c α : Fin r → ℚ) (n : ℕ) (hn : 0 < n) :
    q18DivSum c α n = ∑ m ∈ Finset.range (n+1),
      if 1 < m ∧ m ∣ n then q18DenWeight c α m else 0 := by
  classical
  unfold q18DivSum q18DenWeight
  calc
    _ = ∑ j : Fin r, ∑ m ∈ Finset.range (n+1),
        if 1 < m ∧ m ∣ n then (if (α j).den = m then c j else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : 1 < (α j).den ∧ (α j).den ∣ n
      · have hm : (α j).den ∈ Finset.range (n+1) := Finset.mem_range.mpr
          (by have := Nat.le_of_dvd hn h.2; omega)
        rw [ite_eq_left h]
        symm
        calc
          (∑ m ∈ Finset.range (n+1),
            if 1 < m ∧ m ∣ n then (if (α j).den = m then c j else 0) else 0) =
            (if 1 < (α j).den ∧ (α j).den ∣ n then
              (if (α j).den = (α j).den then c j else 0) else 0) := by
              apply Finset.sum_eq_single_of_mem (α j).den hm
              intro m _ hne
              simp [Ne.symm hne]
          _ = c j := by simp [h]
      · rw [ite_eq_right h]
        symm
        apply Finset.sum_eq_zero
        intro m _
        by_cases he : (α j).den = m
        · have hh : ¬ (1 < m ∧ m ∣ n) := by simpa only [he] using h
          simp [hh]
        · simp [he]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      by_cases hm : 1 < m ∧ m ∣ n <;> simp [hm]

-- Ascending divisor elimination for arbitrary two finite signed sums.
theorem q18_04b_weights_equal {r s : ℕ} (c α : Fin r → ℚ) (d β : Fin s → ℚ)
    (h : ∀ n : ℕ, q18NondivSum c α n = q18NondivSum d β n) :
    ∀ m : ℕ, 1 < m → q18DenWeight c α m = q18DenWeight d β m := by
  classical
  intro m
  apply Nat.strongRecOn (motive := fun m => 1 < m →
    q18DenWeight c α m = q18DenWeight d β m) m
  intro n ih hn
  have hdiv : q18DivSum c α n = q18DivSum d β n := by
    rw [q18_04b_div_from_nondiv, q18_04b_div_from_nondiv, h 1, h n]
  rw [q18_04b_group_div c α n (by omega), q18_04b_group_div d β n (by omega),
      Finset.sum_range_succ, Finset.sum_range_succ] at hdiv
  have hlow : (∑ k ∈ Finset.range n, if 1 < k ∧ k ∣ n then q18DenWeight c α k else 0) =
      ∑ k ∈ Finset.range n, if 1 < k ∧ k ∣ n then q18DenWeight d β k else 0 := by
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hkn : 1 < k ∧ k ∣ n
    · simp only [ite_eq_left hkn, ih k (Finset.mem_range.mp hk) hkn.1]
    · simp [hkn]
  simp only [ite_eq_left (show 1 < n ∧ n ∣ n from ⟨hn, dvd_refl n⟩)] at hdiv
  linarith only [hdiv, hlow]

-- Adding an integer to a reduced reciprocal leaves its denominator intact.
-- In particular the fourth numerator is 2*A*e+1, coprime to e.
theorem q18_04b_four_den (N : ℕ) (hN : 10 ≤ N) (j : Fin 4) :
    (fourSlope N j).den = width N j.val := by
  have hp := q18_04a_width_pos N hN j
  unfold fourSlope
  split
  · rename_i hj
    rw [hj] at hp ⊢
    have he : ((2 * A : ℕ) : ℚ) = 2 * (A : ℚ) := by push_cast; ring
    have hrec : (1 / (width N 3 : ℚ)).den = width N 3 := by
      simpa only [one_div] using (Rat.inv_natCast_den_of_pos hp)
    calc
      (2 * (A : ℚ) + 1 / (width N 3 : ℚ)).den =
          (((2 * A : ℕ) : ℚ) + 1 / (width N 3 : ℚ)).den := by rw [he]
      _ = (1 / (width N 3 : ℚ)).den :=
        Rat.natCast_add_den (2 * A) (1 / (width N 3 : ℚ))
      _ = width N 3 := hrec
  · simpa only [one_div] using (Rat.inv_natCast_den_of_pos hp)

theorem q18_04b_width_injective (N : ℕ) (hN : 10 ≤ N) :
    Function.Injective (fun j : Fin 4 => width N j.val) := by
  intro j k h
  apply Fin.ext
  have hjlt := j.isLt
  have hklt := k.isLt
  have hj : j.val ≤ N := by omega
  have hk : k.val ≤ N := by omega
  change N - j.val = N - k.val at h
  omega

theorem q18_04b_intrinsic_weight (N : ℕ) (hN : 10 ≤ N) (j : Fin 4) :
    q18DenWeight fourCoeff (fourSlope N) (width N j.val) = fourCoeff j := by
  classical
  unfold q18DenWeight
  rw [Finset.sum_eq_single j]
  · simp [q18_04b_four_den N hN]
  · intro k _ hne
    have hh : width N k.val ≠ width N j.val := fun h => hne (q18_04b_width_injective N hN h)
    simp [q18_04b_four_den N hN, hh]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

-- This is the original unrestricted necessity statement, not a positive-only
-- variant. Distinct witnesses are chosen by denominator, not by coefficient.
theorem q18_04b_essential (N : ℕ) (hN : 10 ≤ N) : FourEssential N := by
  classical
  refine ⟨q18_04a_represents N hN, ?_⟩
  intro r c α hr
  have hs := q18_04b_signed_agreement (q18_04a_represents N hN) hr
  have hind : ∀ n : ℕ, q18NondivSum fourCoeff (fourSlope N) n = q18NondivSum c α n := by
    intro n
    have h1 := q18_04b_reflection_sum fourCoeff (fourSlope N) n
    have h2 := q18_04b_reflection_sum c α n
    rw [hs (n : ℤ), hs (-(n : ℤ))] at h1
    linarith only [h1,h2]
  have hw := q18_04b_weights_equal fourCoeff (fourSlope N) c α hind
  have hex : ∀ j : Fin 4, ∃ k : Fin r, (α k).den = width N j.val := by
    intro j
    have hj := j.isLt
    have he : 1 < width N j.val := by unfold width; omega
    have hweight := hw (width N j.val) he
    rw [q18_04b_intrinsic_weight N hN j] at hweight
    by_contra hn
    have hz : q18DenWeight c α (width N j.val) = 0 := by
      unfold q18DenWeight
      apply Finset.sum_eq_zero
      intro k _
      exact ite_eq_right (fun hk => hn ⟨k,hk⟩)
    rw [hz] at hweight
    exact (ne_of_gt (q18_04a_coeff_pos j)) hweight
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro j k h
    apply q18_04b_width_injective N hN
    exact (hf j).symm.trans
      ((congrArg (fun x : Fin r => (α x).den) h).trans (hf k))
  let g : ℕ → ℕ := fun n => if hn : n < 4 then (f ⟨n, hn⟩).val else 0
  have hmaps : Set.MapsTo g (↑(Finset.range 4) : Set ℕ) (↑(Finset.range r) : Set ℕ) := by
    intro n hn
    have hn' : n < 4 := Finset.mem_range.mp (show n ∈ Finset.range 4 from hn)
    change g n ∈ Finset.range r
    apply Finset.mem_range.mpr
    simpa only [g, dite_eq_left hn'] using (f ⟨n, hn'⟩).isLt
  have hginj : (↑(Finset.range 4) : Set ℕ).InjOn g := by
    intro n hn m hm heq
    have hn' : n < 4 := Finset.mem_range.mp (show n ∈ Finset.range 4 from hn)
    have hm' : m < 4 := Finset.mem_range.mp (show m ∈ Finset.range 4 from hm)
    have hvals : (f ⟨n, hn'⟩).val = (f ⟨m, hm'⟩).val := by
      simpa only [g, dite_eq_left hn', dite_eq_left hm'] using heq
    have hfin : f ⟨n, hn'⟩ = f ⟨m, hm'⟩ := Fin.ext hvals
    exact congrArg Fin.val (hinj hfin)
  have hcard : (Finset.range 4).card ≤ (Finset.range r).card :=
    Finset.card_le_card_of_injOn g hmaps hginj
  simpa only [Finset.card_range] using hcard

end RP46Q18

end
