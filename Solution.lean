module

public import Q18Prelude

@[expose] public section
namespace RP46Q18

private theorem q18_finset_sup_isMaximum
    (S : Finset ℕ) (hS : S.Nonempty) : IsMaximum S (S.sup id) := by
  constructor
  · obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup S hS id
    rw [he]
    exact hm
  · intro s hs
    exact Finset.le_sup (f := id) hs

-- First bounded 06 result: actual maximum, not a padded upper bound.
-- Choose the z=0 front move from the complete distance superset.
private theorem q18_front_zero_mem (N i d : ℕ)
    (hd : d ∈ frontDistances N i) : scale i * d ∈ moves N (i + 1) := by
  have hf : scale i * d ∈ frontMoves N i := by
    unfold frontMoves
    refine Finset.mem_biUnion.mpr ⟨d, hd, ?_⟩
    refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), ?_⟩
    change ((↑(scale i) * ↑d : Int) - 0).toNat = scale i * d
    rw [Int.sub_zero, ← Nat.cast_mul, Int.toNat_natCast]
  change scale i * d ∈ (smallMoves i ∪ transportMoves i (moves N i)) ∪ frontMoves N i
  exact Finset.mem_union.mpr (Or.inr hf)

private theorem q18_sup_bounds_of_mem
    (S : Finset ℕ) (m lo hi : ℕ) (hm : m ∈ S)
    (hl : lo ≤ m) (hu : ∀ x ∈ S, x ≤ hi) :
    IsMaximum S (S.sup id) ∧ lo ≤ S.sup id ∧ S.sup id ≤ hi := by
  have hmax := q18_finset_sup_isMaximum S ⟨m, hm⟩
  exact ⟨hmax, Nat.le_trans hl (hmax.2 m hm), hu _ hmax.1⟩

private theorem q18_stage_upper (N i : ℕ) (hb : StageBounds N i) :
    ∀ x ∈ moves N i, x ≤ bound i * N :=
  hb.2.2.1

private theorem q18_stage_lower_witness (N i : ℕ) (hN : 10 ≤ N) (hi : i < 4) :
    ∃ m ∈ moves N (i + 1), scale i * N ≤ m := by
  obtain ⟨d, hd⟩ := distances_nonempty i (width N i)
  have hw := q18_02b_widths N i hN hi
  have hNd : N ≤ d := Nat.le_trans hw.2.1 (distances_lower i (width N i) d hd)
  have hd' : d ∈ frontDistances N i := hd
  exact ⟨scale i * d, q18_front_zero_mem N i d hd', Nat.mul_le_mul_left (scale i) hNd⟩

-- Keep the finite set symbolic while elaborating the maximum argument.
section
attribute [local irreducible] moves

private theorem q18_stage_sup_bounds (N i : Nat) (hN : 10 ≤ N) (hi : i < 4) :
    IsMaximum (moves N (i + 1)) ((moves N (i + 1)).sup id) ∧
      scale i * N ≤ (moves N (i + 1)).sup id ∧
      (moves N (i + 1)).sup id ≤ bound (i + 1) * N :=
  Exists.elim (q18_stage_lower_witness N i hN hi) (fun m hm =>
    q18_sup_bounds_of_mem (moves N (i + 1)) m (scale i * N) (bound (i + 1) * N)
      hm.1 hm.2
      (q18_stage_upper N (i + 1)
        (q18_03d_four_stages N hN (i + 1) (Nat.succ_le_of_lt hi)).2))

set_option linter.constructorNameAsVariable false in
theorem q18_06_max_bounds (N : Nat) (hN : 10 ≤ N) :
    IsMaximum (moves N 4) (M N) ∧ scale 3 * N ≤ M N ∧ M N ≤ bound 4 * N :=
  q18_stage_sup_bounds N 3 hN (Nat.lt_succ_self 3)

end

end RP46Q18

/- Quartic bounds for the least outcome period. -/
namespace RP46Q18

theorem q18_06_gcd_diff (x y : ℕ) (h : x < y) : Nat.gcd x y ≤ y-x := by
  exact Nat.le_of_dvd (by omega) (Nat.dvd_sub (Nat.gcd_dvd_right x y) (Nat.gcd_dvd_left x y))

-- gcd(k,lcm(x,y)) <= gcd(k,x)*gcd(k,y), via lcm | x*y and
-- the general Nat gcd-product divisibility inequality.
theorem q18_06_gcd_lcm_bound (k x y : ℕ) (hk : 0 < k) :
    Nat.gcd k (Nat.lcm x y) ≤ Nat.gcd k x * Nat.gcd k y := by
  have hd : Nat.gcd k (Nat.lcm x y) ∣ Nat.gcd k (x*y) :=
    Nat.dvd_gcd (Nat.gcd_dvd_left k _) ((Nat.gcd_dvd_right k _).trans (Nat.lcm_dvd_mul x y))
  exact Nat.le_of_dvd
    (Nat.mul_pos (Nat.gcd_pos_of_pos_left x hk) (Nat.gcd_pos_of_pos_left y hk))
    (hd.trans (Nat.gcd_mul_right_dvd_mul_gcd k x y))

-- Four consecutive widths have pairwise gcd bounded by their separation.
-- Use product of differences 1*2*3*1*2*1 = 12.
theorem q18_06_Q_bounds (N : ℕ) (hN : 10 ≤ N) :
    N^4 ≤ 192 * Q N ∧ Q N ≤ N^4 := by
  let w0 := width N 0
  let w1 := width N 1
  let w2 := width N 2
  let w3 := width N 3
  let l01 := Nat.lcm w0 w1
  let l012 := Nat.lcm l01 w2
  have hp0 : 0 < w0 := q18_04a_width_pos N hN (0 : Fin 4)
  have hp1 : 0 < w1 := q18_04a_width_pos N hN (1 : Fin 4)
  have hp2 : 0 < w2 := q18_04a_width_pos N hN (2 : Fin 4)
  have hp3 : 0 < w3 := q18_04a_width_pos N hN (3 : Fin 4)
  have hl01 : 0 < l01 := Nat.lcm_pos hp0 hp1
  have hl012 : 0 < l012 := Nat.lcm_pos hl01 hp2
  have hg10 : Nat.gcd w1 w0 ≤ 1 := by
    have h := q18_06_gcd_diff w1 w0 (by dsimp [w1,w0,width]; omega)
    have he : w0-w1 = 1 := by dsimp [w0,w1,width]; omega
    rwa [he] at h
  have hg20 : Nat.gcd w2 w0 ≤ 2 := by
    have h := q18_06_gcd_diff w2 w0 (by dsimp [w2,w0,width]; omega)
    have he : w0-w2 = 2 := by dsimp [w0,w2,width]; omega
    rwa [he] at h
  have hg21 : Nat.gcd w2 w1 ≤ 1 := by
    have h := q18_06_gcd_diff w2 w1 (by dsimp [w2,w1,width]; omega)
    have he : w1-w2 = 1 := by dsimp [w1,w2,width]; omega
    rwa [he] at h
  have hg30 : Nat.gcd w3 w0 ≤ 3 := by
    have h := q18_06_gcd_diff w3 w0 (by dsimp [w3,w0,width]; omega)
    have he : w0-w3 = 3 := by dsimp [w0,w3,width]; omega
    rwa [he] at h
  have hg31 : Nat.gcd w3 w1 ≤ 2 := by
    have h := q18_06_gcd_diff w3 w1 (by dsimp [w3,w1,width]; omega)
    have he : w1-w3 = 2 := by dsimp [w1,w3,width]; omega
    rwa [he] at h
  have hg32 : Nat.gcd w3 w2 ≤ 1 := by
    have h := q18_06_gcd_diff w3 w2 (by dsimp [w3,w2,width]; omega)
    have he : w2-w3 = 1 := by dsimp [w2,w3,width]; omega
    rwa [he] at h
  have hg2 : Nat.gcd w2 l01 ≤ 2 := by
    calc
      _ ≤ Nat.gcd w2 w0 * Nat.gcd w2 w1 := q18_06_gcd_lcm_bound w2 w0 w1 hp2
      _ ≤ 2*1 := Nat.mul_le_mul hg20 hg21
      _ = 2 := by rfl
  have hg301 : Nat.gcd w3 l01 ≤ 6 := by
    calc
      _ ≤ Nat.gcd w3 w0 * Nat.gcd w3 w1 := q18_06_gcd_lcm_bound w3 w0 w1 hp3
      _ ≤ 3*2 := Nat.mul_le_mul hg30 hg31
      _ = 6 := by rfl
  have hg3 : Nat.gcd w3 l012 ≤ 6 := by
    calc
      _ ≤ Nat.gcd w3 l01 * Nat.gcd w3 w2 := q18_06_gcd_lcm_bound w3 l01 w2 hp3
      _ ≤ 6*1 := Nat.mul_le_mul hg301 hg32
      _ = 6 := by rfl
  have hP1 : w0*w1 ≤ l01 := by
    have h := Nat.gcd_mul_lcm w0 w1
    have hg : Nat.gcd w0 w1 ≤ 1 := by rwa [Nat.gcd_comm]
    calc
      w0*w1 = Nat.gcd w0 w1*l01 := h.symm
      _ ≤ 1*l01 := Nat.mul_le_mul_right _ hg
      _ = l01 := one_mul _
  have hP2 : w0*w1*w2 ≤ 2*l012 := by
    have hg : Nat.gcd l01 w2 ≤ 2 := by rwa [Nat.gcd_comm]
    calc
      _ ≤ l01*w2 := Nat.mul_le_mul_right _ hP1
      _ = Nat.gcd l01 w2*l012 := (Nat.gcd_mul_lcm l01 w2).symm
      _ ≤ _ := Nat.mul_le_mul_right _ hg
  have hP3 : w0*w1*w2*w3 ≤ 12*Q N := by
    have hg : Nat.gcd l012 w3 ≤ 6 := by rwa [Nat.gcd_comm]
    have h := Nat.gcd_mul_lcm l012 w3
    calc
      _ ≤ (2*l012)*w3 := Nat.mul_le_mul_right _ hP2
      _ = 2*(l012*w3) := by ring
      _ = 2*(Nat.gcd l012 w3*Q N) := by
        change 2*(l012*w3) = 2*(Nat.gcd l012 w3 * Nat.lcm l012 w3)
        rw [h]
      _ ≤ 2*(6*Q N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hg)
      _ = _ := by ring
  have hhalf0 : N ≤ 2*w0 := (q18_02b_widths N 0 hN (by omega)).2.1
  have hhalf1 : N ≤ 2*w1 := (q18_02b_widths N 1 hN (by omega)).2.1
  have hhalf2 : N ≤ 2*w2 := (q18_02b_widths N 2 hN (by omega)).2.1
  have hhalf3 : N ≤ 2*w3 := (q18_02b_widths N 3 hN (by omega)).2.1
  constructor
  · calc
      N^4 = N*N*N*N := by ring
      _ ≤ (2*w0)*(2*w1)*(2*w2)*(2*w3) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hhalf0 hhalf1) hhalf2) hhalf3
      _ = 16*(w0*w1*w2*w3) := by ring
      _ ≤ 16*(12*Q N) := Nat.mul_le_mul_left _ hP3
      _ = 192*Q N := by ring
  · have h0 : w0 ≤ N := by dsimp [w0,width]; omega
    have h1 : w1 ≤ N := by dsimp [w1,width]; omega
    have h2 : w2 ≤ N := by dsimp [w2,width]; omega
    have h3 : w3 ≤ N := by dsimp [w3,width]; omega
    have h01 : l01 ≤ w0*w1 := Nat.lcm_le_mul hp0 hp1
    have h012 : l012 ≤ w0*w1*w2 := (Nat.lcm_le_mul hl01 hp2).trans (Nat.mul_le_mul_right _ h01)
    calc
      Q N ≤ l012*w3 := Nat.lcm_le_mul hl012 hp3
      _ ≤ w0*w1*w2*w3 := Nat.mul_le_mul_right _ h012
      _ ≤ N*N*N*N := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2) h3
      _ = N^4 := by ring

def q18DriftBound : ℕ := 2*A + a1 + a2 + a3 + 1

theorem q18_06_H_bounds (N : ℕ) : Q N ≤ H N ∧ H N ≤ q18DriftBound * Q N := by
  have hA : 0 < A := by decide
  have hle : Q N ≤ 2*A*Q N := by
    simpa only [one_mul] using Nat.mul_le_mul_right (Q N) (show 1 ≤ 2*A by omega)
  constructor
  · unfold H
    exact hle.trans
      (le_trans (Nat.le_add_right _ _)
        (le_trans (Nat.le_add_right _ _)
          (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
  · unfold H q18DriftBound
    calc
      _ ≤ 2*A*Q N + a1*Q N + a2*Q N + a3*Q N + Q N := by
        have h1 := Nat.mul_le_mul_left a1 (Nat.div_le_self (Q N) (width N 0))
        have h2 := Nat.mul_le_mul_left a2 (Nat.div_le_self (Q N) (width N 1))
        have h3 := Nat.mul_le_mul_left a3 (Nat.div_le_self (Q N) (width N 2))
        have h4 := Nat.div_le_self (Q N) (width N 3)
        omega
      _ = _ := by ring

-- Uniform constants independent of N; actual M (sup of finite legal moves).
def q18LowerConstant : ℚ := 1 / (192 * (bound 4 : ℚ)^4)
def q18UpperConstant : ℚ := (q18DriftBound : ℚ)

theorem q18_06_constants_pos : 0 < q18LowerConstant ∧ 0 < q18UpperConstant := by
  have hB : 0 < bound 4 := by have := q18_02b_gap_le_bound 4; have := q18_02b_gap_pos 4; omega
  have hBQ : (0 : ℚ) < (bound 4 : ℚ) := by exact_mod_cast hB
  constructor
  · unfold q18LowerConstant; positivity
  · unfold q18UpperConstant q18DriftBound; positivity

theorem q18_06_quartic (N : ℕ) (hN : 10 ≤ N) :
    q18LowerConstant * (M N : ℚ)^4 ≤ (H N : ℚ) ∧
    (H N : ℚ) ≤ q18UpperConstant * (M N : ℚ)^4 := by
  obtain ⟨_, hMlow, hMup⟩ := q18_06_max_bounds N hN
  obtain ⟨hQlow, hQup⟩ := q18_06_Q_bounds N hN
  obtain ⟨hHlow, hHup⟩ := q18_06_H_bounds N
  have hB : 0 < bound 4 := by have := q18_02b_gap_le_bound 4; have := q18_02b_gap_pos 4; omega
  have hBQ : (0 : ℚ) < (bound 4 : ℚ) := by exact_mod_cast hB
  have hNM : N ≤ M N := by
    have h := Nat.mul_le_mul_right N (show 1 ≤ scale 3 by have := scale_pos 3; omega)
    simpa only [one_mul] using h.trans hMlow
  have hMupQ : (M N : ℚ) ≤ (bound 4 : ℚ)*(N : ℚ) := by exact_mod_cast hMup
  have hQlowQ : (N : ℚ)^4 ≤ 192*(Q N : ℚ) := by exact_mod_cast hQlow
  have hQupQ : (Q N : ℚ) ≤ (N : ℚ)^4 := by exact_mod_cast hQup
  have hHlowQ : (Q N : ℚ) ≤ (H N : ℚ) := by exact_mod_cast hHlow
  have hHupQ : (H N : ℚ) ≤ (q18DriftBound : ℚ)*(Q N : ℚ) := by exact_mod_cast hHup
  have hNM4 : (N : ℚ)^4 ≤ (M N : ℚ)^4 := by
    have hh : (N : ℚ) ≤ (M N : ℚ) := by exact_mod_cast hNM
    have hNq : (0 : ℚ) ≤ (N : ℚ) := by
      exact_mod_cast Nat.zero_le N
    exact pow_le_pow_left₀ hNq hh 4
  have hprod : (M N : ℚ)^4 ≤ 192*(bound 4 : ℚ)^4*(H N : ℚ) := by
    calc
      _ ≤ ((bound 4 : ℚ)*(N : ℚ))^4 := by
        have hMq : (0 : ℚ) ≤ (M N : ℚ) := by
          exact_mod_cast Nat.zero_le (M N)
        exact pow_le_pow_left₀ hMq hMupQ 4
      _ = (bound 4 : ℚ)^4*(N : ℚ)^4 := by ring
      _ ≤ (bound 4 : ℚ)^4*(192*(Q N : ℚ)) := by
        exact mul_le_mul_of_nonneg_left hQlowQ (pow_nonneg hBQ.le 4)
      _ = 192*(bound 4 : ℚ)^4*(Q N : ℚ) := by ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left hHlowQ
          (mul_nonneg (by norm_num : (0 : ℚ) ≤ 192) (pow_nonneg hBQ.le 4))
  constructor
  · have hden : (0 : ℚ) < 192 * (bound 4 : ℚ)^4 :=
      mul_pos (by norm_num) (pow_pos hBQ 4)
    have hdiv :
        (M N : ℚ)^4 / (192 * (bound 4 : ℚ)^4) ≤
          (H N : ℚ) :=
      (div_le_iff₀ hden).2
        (by simpa only [mul_comm (H N : ℚ)] using hprod)
    simpa only [q18LowerConstant, div_eq_mul_inv,
      one_mul, mul_comm ((M N : ℚ)^4)] using hdiv
  · unfold q18UpperConstant
    have hCq : (0 : ℚ) ≤ (q18DriftBound : ℚ) := by
      exact_mod_cast Nat.zero_le q18DriftBound
    exact hHupQ.trans
      (mul_le_mul_of_nonneg_left (hQupQ.trans hNM4) hCq)

-- Principal theorem: the fixed-four target, including the least-period bounds.
theorem q18_fixedFour_candidate : FixedFourTarget := by
  obtain ⟨hc,hC⟩ := q18_06_constants_pos
  refine ⟨q18LowerConstant, q18UpperConstant, moveBudget 4, hc, hC, ?_⟩
  intro N hN
  obtain ⟨hreal, hb⟩ := q18_03d_fixed_four_realizes N hN
  obtain ⟨hmax, hMlow, hMup⟩ := q18_06_max_bounds N hN
  obtain ⟨hlo,hup⟩ := q18_06_quartic N hN
  exact ⟨hreal, hb.2.1, F_zero N 4, F_strictMono N 4,
    q18_04b_essential N hN, hmax, q18_05_least_period N hN,
    hMlow, hMup, hlo, hup⟩

end RP46Q18

end
