module

public import Q18Core

@[expose] public section
/- Stage bounds and anti-collision lemmas. -/
namespace RP46Q18

-- 02b: fixed-four width geometry, with zero-based stage i.
theorem q18_02b_widths (N i : ℕ) (hN : 10 ≤ N) (hi : i < 4) :
    2 ≤ width N i ∧ N ≤ 2 * width N i ∧ width N i ≤ N ∧
      ∀ j ≤ i, width N i ≤ width N j := by
  unfold width
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro j hj
  omega

theorem q18_02b_gap_pos (i : ℕ) : 0 < gap i := by
  induction i with
  | zero => simp [gap]
  | succ i ih => exact Nat.mul_pos (scale_pos i) ih

theorem q18_02b_gap_le_bound (i : ℕ) : gap i ≤ bound i := by
  induction i with
  | zero => simp [gap, bound]
  | succ i ih =>
    change scale i * gap i ≤ scale i * (bound i + 1)
    exact Nat.mul_le_mul_left (scale i) (by omega)

-- The induction is on the ENTIRE binary distance superset, not only actual gaps.
theorem q18_02b_distance_upper (N i t : ℕ) (hN : 1 ≤ N) (ht : t ≤ N) :
    ∀ d ∈ distances i t, d ≤ bound i * N := by
  induction i with
  | zero =>
    intro d hd
    have he : d = 2 * t := by simpa [distances] using hd
    change d ≤ 2 * N
    omega
  | succ i ih =>
    intro d hd
    change d ∈ (distances i t).biUnion (fun x => {scale i*x, scale i*x+1}) at hd
    obtain ⟨x, hx, hd⟩ := Finset.mem_biUnion.mp hd
    have he : d = scale i*x ∨ d = scale i*x+1 := by simpa using hd
    have hxB := Nat.mul_le_mul_left (scale i) (ih x hx)
    have hsN : scale i ≤ scale i * N := q18_scaled_nat_lower i N (by omega)
    have hs := scale_ge_two i
    have hEq : bound (i+1) * N = scale i * (bound i * N) + scale i * N := by
      change (scale i * (bound i + 1)) * N = _
      ring
    rcases he with he | he <;> omega

-- Duplicate collapse is handled by a union inequality, never by assuming disjointness.
theorem q18_02b_union_card_uniform (S : Finset ℕ) (T : ℕ → Finset ℕ) (K : ℕ)
    (h : ∀ s ∈ S, (T s).card ≤ K) : (S.biUnion T).card ≤ S.card * K := by
  revert h
  induction S using Finset.induction_on with
  | empty => intro h; simp
  | @insert a S ha ih =>
    intro h
    have hA : (T a).card ≤ K := h a (by simp)
    have hRest := ih (fun s hs => h s (by simp [hs]))
    rw [Finset.biUnion_insert, Finset.card_insert_of_notMem ha, Nat.add_mul, Nat.one_mul]
    exact (Finset.card_union_le (T a) (S.biUnion T)).trans (by omega)

theorem q18_02b_distance_card (i t : ℕ) : (distances i t).card ≤ 2^i := by
  induction i with
  | zero => simp [distances]
  | succ i ih =>
    change ((distances i t).biUnion (fun x => {scale i*x, scale i*x+1})).card ≤ 2^(i+1)
    have hb := q18_02b_union_card_uniform (distances i t)
      (fun x => {scale i*x, scale i*x+1}) 2 (fun x hx => Finset.card_le_two)
    exact hb.trans (by rw [pow_succ]; exact Nat.mul_le_mul_right 2 ih)

-- Convert the stage bound into the width-scaled bound.
theorem q18_02b_bound_to_cushion (N i : ℕ) (hN : N ≤ 2 * width N i) :
    bound i * N ≤ cushion i * width N i := by
  calc
    bound i * N ≤ bound i * (2 * width N i) := Nat.mul_le_mul_left _ hN
    _ = cushion i * width N i := by unfold cushion; ring

-- All of LiftHypotheses from the actual previous realization and move bound.
-- The latter two are induction obligations, not new principal hypotheses.
theorem q18_02b_liftHypotheses (N i : ℕ) (hN : 10 ≤ N) (hi : i < 4)
    (hreal : Realizes (moves N i) (F N i))
    (hmove : ∀ s ∈ moves N i, s ≤ bound i * N) : LiftHypotheses N i := by
  obtain ⟨he, hhalf, heN, hmono⟩ := q18_02b_widths N i hN hi
  have hcap := q18_02b_bound_to_cushion N i hhalf
  have hcover (t n : ℕ) (ht : 0 < t) (ht' : t ≤ width N i) :
      F N i (n+t) - F N i n ∈ distances i t := by
    apply distances_cover N i t n ht
    · intro j hj
      exact ht'.trans (hmono j (by omega))
    · intro j hj
      have hh := hmono j (by omega)
      omega
  refine ⟨he, q18_02b_gap_pos i, F_strictMono N i, F_zero N i, hreal,
    F_gap N i, ?_, distances_nonempty i (width N i), ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    exact initial_linear N i n (fun j hj => lt_of_lt_of_le hn (hmono j (by omega)))
  · intro d hd
    change d ∈ distances i (width N i) at hd
    have hl := distances_lower i (width N i) d hd
    exact ⟨by omega, (q18_02b_distance_upper N i _ (by omega) heN d hd).trans hcap⟩
  · intro s hs
    exact (hmove s hs).trans hcap
  · intro n
    exact hcover (width N i) n (by omega) (Nat.le_refl _)
  · intro t ht ht' n hn
    have hD := distances_disjoint i t (width N i) (by omega)
    exact (Finset.disjoint_left.mp hD) (hcover t n ht (by omega)) hn
  · unfold cushion radius
    omega

-- Stage bounds are needed to discharge the next LiftHypotheses. These two
-- proofs use the existing three-family union, not disjointness of the families.
theorem q18_02b_next_move_upper (N i : ℕ) (hN : 10 ≤ N) (hi : i < 4)
    (hmove : ∀ s ∈ moves N i, s ≤ bound i * N) (hp : SignedPositive N i) :
    ∀ m ∈ moves N (i+1), m ≤ bound (i+1) * N := by
  intro m hm
  obtain ⟨he, hhalf, heN, hmono⟩ := q18_02b_widths N i hN hi
  have hB := q18_02b_gap_le_bound i
  have hBN : bound i ≤ bound i * N := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (bound i) (show 1 ≤ N by omega)
  have hLN : scale i ≤ scale i * N := q18_scaled_nat_lower i N (by omega)
  have hEq : bound (i+1) * N = scale i * (bound i * N) + scale i * N := by
    change (scale i * (bound i+1)) * N = _
    ring
  have hL : (scale i : ℤ) = 2*(radius i : ℤ) := by
    change ((2*radius i : ℕ) : ℤ) = _
    exact Int.natCast_mul 2 (radius i)
  have hcZ : (cushion i : ℤ) < (radius i : ℤ) := by
    have hc : cushion i < radius i := by unfold cushion radius; omega
    exact_mod_cast hc
  have hLN_Z : (scale i : ℤ) ≤ (scale i : ℤ)*(N : ℤ) := by exact_mod_cast hLN
  have hEqZ : (bound (i+1) : ℤ)*(N : ℤ) =
      (scale i : ℤ)*((bound i : ℤ)*(N : ℤ)) + (scale i : ℤ)*(N : ℤ) := by
    exact_mod_cast hEq
  rcases (q18_03a_moves_mem N i m hp).mp hm with (hs | ht) | hf
  · have hmul := Nat.mul_le_mul_left (scale i) (hB.trans hBN)
    omega
  · obtain ⟨s, hs, z, hz, hval⟩ := ht
    unfold transportValue at hval
    have hzZ : (z : ℤ) < 2*(radius i : ℤ)+(cushion i : ℤ) := by exact_mod_cast hz
    have hmul := Nat.mul_le_mul_left (scale i) (hmove s hs)
    have hmulZ : (scale i : ℤ)*(s : ℤ) ≤ (scale i : ℤ)*((bound i : ℤ)*(N : ℤ)) := by
      exact_mod_cast hmul
    have hfinal : (m : ℤ) ≤ (bound (i+1) : ℤ)*(N : ℤ) := by omega
    exact_mod_cast hfinal
  · obtain ⟨d, hd, z, hz, hval⟩ := hf
    unfold frontValue at hval
    have hzZ : (0 : ℤ) ≤ (z : ℤ) := Int.natCast_nonneg _
    have hdb := q18_02b_distance_upper N i (width N i) (by omega) heN d hd
    have hmul := Nat.mul_le_mul_left (scale i) hdb
    have hmulZ : (scale i : ℤ)*(d : ℤ) ≤ (scale i : ℤ)*((bound i : ℤ)*(N : ℤ)) := by
      exact_mod_cast hmul
    have hfinal : (m : ℤ) ≤ (bound (i+1) : ℤ)*(N : ℤ) := by omega
    exact_mod_cast hfinal

theorem q18_02b_next_move_card (N i : ℕ) (hS : (moves N i).card ≤ moveBudget i) :
    (moves N (i+1)).card ≤ moveBudget (i+1) := by
  have ht : (transportMoves i (moves N i)).card ≤
      (moves N i).card * (2 * radius i + cushion i) := by
    unfold transportMoves
    apply q18_02b_union_card_uniform
    intro s hs
    exact Finset.card_image_le.trans (by rw [Finset.card_range])
  have hf : (frontMoves N i).card ≤ (frontDistances N i).card * (radius i+1) := by
    unfold frontMoves
    apply q18_02b_union_card_uniform
    intro d hd
    exact Finset.card_image_le.trans (by rw [Finset.card_range])
  have hd : (frontDistances N i).card ≤ 2^i := q18_02b_distance_card i (width N i)
  have ht' := ht.trans (Nat.mul_le_mul_right (2*radius i+cushion i) hS)
  have hf' := hf.trans (Nat.mul_le_mul_right (radius i+1) hd)
  have hsmall : (smallMoves i).card = scale i * gap i - 1 := by
    unfold smallMoves
    exact Nat.card_Ico _ _
  have h1 := Finset.card_union_le (smallMoves i) (transportMoves i (moves N i))
  have h2 := Finset.card_union_le (smallMoves i ∪ transportMoves i (moves N i)) (frontMoves N i)
  change ((smallMoves i ∪ transportMoves i (moves N i)) ∪ frontMoves N i).card ≤
    scale i * gap i - 1 + moveBudget i * (2*radius i+cushion i) + 2^i*(radius i+1)
  omega

-- 03b: integer-span and floor-delta lemmas for arbitrary indices (not a finite window).
theorem q18_03b_gap_span (f : ℕ → ℕ) (g n t : ℕ)
    (hg : ∀ j, f j + g ≤ f (j+1)) : f n + g*t ≤ f (n+t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hs := hg (n+t)
    change f n + g*(t+1) ≤ f (n+t+1)
    rw [Nat.mul_succ]
    omega

theorem q18_03b_floor_upper (n t e C : ℕ) (he : 0 < e) (ht : t ≤ e*C) :
    (n+t)/e - n/e ≤ C := by
  have hq : (n+t)/e ≤ (n+e*C)/e := q18_div_mono_num (by omega)
  rw [Nat.add_mul_div_left n C he] at hq
  omega

theorem q18_03b_floor_zero_short (n t e : ℕ) (he : 0 < e)
    (hk : (n+t)/e - n/e = 0) : t < e := by
  by_contra hn
  have hq : (n+e)/e ≤ (n+t)/e := q18_div_mono_num (by omega)
  rw [Nat.add_div_right n he] at hq
  omega

-- Exact natural difference identity, with no unsafe subtraction.
theorem q18_03b_pair_delta (N i n t : ℕ) :
    F N (i+1) n + (scale i * (F N i (n+t) - F N i n) +
      ((n+t)/width N i - n/width N i)) = F N (i+1) (n+t) := by
  have hbase := (F_strictMono N i).monotone (show n ≤ n+t by omega)
  -- Explicit type on quotient monotonicity (the divisor is not inferred from hbase).
  have hu' : n/width N i ≤ (n+t)/width N i := q18_div_mono_num (by omega : n ≤ n+t)
  have hsum : F N i n + (F N i (n+t) - F N i n) = F N i (n+t) := by omega
  have hm := congrArg (fun x : ℕ => scale i*x) hsum
  rw [Nat.mul_add] at hm
  simp only [F]
  omega

-- Conditional anti-collision for all three move families and all index pairs.
-- No restriction on the phase is assumed.
theorem q18_03b_safe (N i : ℕ) (h : LiftHypotheses N i)
    (hp : SignedPositive N i) : Safe (moves N (i+1)) (F N (i+1)) := by
  rcases h with ⟨he, hg, hm, hzero, hreal, hgap, hinit, hne, hfront,
    hmove, hcover, hsep, hc⟩
  intro x y hx hy hstep
  obtain ⟨p, rfl⟩ := hx
  obtain ⟨n, rfl⟩ := hy
  obtain ⟨m, hmem, hmpos, hmlt, heq⟩ := hstep
  have hnp : n < p := by
    by_contra hn
    have hh := (F_strictMono N (i+1)).monotone (show p ≤ n by omega)
    omega
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℕ, 0 < t ∧ p = n+t :=
    ⟨p-n, by omega, by omega⟩
  let D := F N i (n+t) - F N i n
  let K := (n+t)/width N i - n/width N i
  have hspan := q18_03b_gap_span (F N i) (gap i) n t hgap
  have htD : t ≤ D := by
    have hh := Nat.mul_le_mul_right t (show 1 ≤ gap i by omega)
    rw [Nat.one_mul] at hh
    dsimp [D]
    omega
  have hgD : gap i ≤ D := by
    have hh := Nat.mul_le_mul_left (gap i) (show 1 ≤ t by omega)
    rw [Nat.mul_one] at hh
    dsimp [D]
    omega
  have hdelta := q18_03b_pair_delta N i n t
  change F N (i+1) n + (scale i*D+K) = F N (i+1) (n+t) at hdelta
  have hme : m = scale i*D+K := by omega
  have hmeZ : (m : ℤ) = (scale i : ℤ)*(D : ℤ)+(K : ℤ) := by exact_mod_cast hme
  have hL : (scale i : ℤ) = 2*(radius i : ℤ) := by
    change ((2*radius i : ℕ) : ℤ) = _
    exact Int.natCast_mul 2 (radius i)
  have hcZ : (cushion i : ℤ) < (radius i : ℤ) := by exact_mod_cast hc
  have hK0 : (0 : ℤ) ≤ (K : ℤ) := Int.natCast_nonneg _
  rcases (q18_03a_moves_mem N i m hp).mp hmem with (hs | htmem) | hfmem
  · have hmul := Nat.mul_le_mul_left (scale i) hgD
    omega
  · obtain ⟨s, hs, z, hz, hzEq⟩ := htmem
    unfold transportValue at hzEq
    have hzZ : (z : ℤ) < 2*(radius i : ℤ)+(cushion i : ℤ) := by exact_mod_cast hz
    have hz0 : (0 : ℤ) ≤ (z : ℤ) := Int.natCast_nonneg _
    rcases lt_trichotomy D s with hlt | hSame | hgt
    · have hkBound : K ≤ cushion i := by
        apply q18_03b_floor_upper n t (width N i) (cushion i) (by omega)
        have hB := hmove s hs
        rw [Nat.mul_comm] at hB
        omega
      have hKZ : (K : ℤ) ≤ (cushion i : ℤ) := by exact_mod_cast hkBound
      have hmul := Nat.mul_le_mul_left (scale i) (show D+1 ≤ s by omega)
      rw [Nat.mul_add, Nat.mul_one] at hmul
      have hmZ : (scale i : ℤ)*(D : ℤ)+(scale i : ℤ) ≤ (scale i : ℤ)*(s : ℤ) := by
        exact_mod_cast hmul
      omega
    · have hbase : F N i n + s = F N i (n+t) := by
        have hh := hm.monotone (show n ≤ n+t by omega)
        dsimp [D] at hSame
        omega
      have hlegal : Step (moves N i) (F N i (n+t)) (F N i n) :=
        ⟨s, hs, hreal.1.2 s hs, by omega, hbase⟩
      exact ((hreal.2 _).mp ⟨n+t, rfl⟩) _ hlegal ⟨n, rfl⟩
    · have hmul := Nat.mul_le_mul_left (scale i) (show s+1 ≤ D by omega)
      rw [Nat.mul_add, Nat.mul_one] at hmul
      have hmZ : (scale i : ℤ)*(s : ℤ)+(scale i : ℤ) ≤ (scale i : ℤ)*(D : ℤ) := by
        exact_mod_cast hmul
      omega
  · obtain ⟨d, hd, z, hz, hzEq⟩ := hfmem
    unfold frontValue at hzEq
    have hzN : z ≤ radius i := by omega
    have hzZ : (z : ℤ) ≤ (radius i : ℤ) := by exact_mod_cast hzN
    have hz0 : (0 : ℤ) ≤ (z : ℤ) := Int.natCast_nonneg _
    rcases lt_trichotomy D d with hlt | hSame | hgt
    · have hkBound : K ≤ cushion i := by
        apply q18_03b_floor_upper n t (width N i) (cushion i) (by omega)
        have hB := (hfront d hd).2
        rw [Nat.mul_comm] at hB
        omega
      have hKZ : (K : ℤ) ≤ (cushion i : ℤ) := by exact_mod_cast hkBound
      have hmul := Nat.mul_le_mul_left (scale i) (show D+1 ≤ d by omega)
      rw [Nat.mul_add, Nat.mul_one] at hmul
      have hmZ : (scale i : ℤ)*(D : ℤ)+(scale i : ℤ) ≤ (scale i : ℤ)*(d : ℤ) := by
        exact_mod_cast hmul
      omega
    · rw [hSame] at hmeZ
      have hKZ : (K : ℤ) = 0 := by omega
      have hKN : K = 0 := by exact_mod_cast hKZ
      have htshort := q18_03b_floor_zero_short n t (width N i) (by omega) hKN
      apply hsep t ht htshort n
      change D ∈ frontDistances N i
      rw [hSame]
      exact hd
    · have hmul := Nat.mul_le_mul_left (scale i) (show d+1 ≤ D by omega)
      rw [Nat.mul_add, Nat.mul_one] at hmul
      have hmZ : (scale i : ℤ)*(d : ℤ)+(scale i : ℤ) ≤ (scale i : ℤ)*(D : ℤ) := by
        exact_mod_cast hmul
      omega

-- These components establish signed positivity, positive moves and safety.
theorem q18_03b_components (N i : ℕ) (h : LiftHypotheses N i) :
    SignedPositive N i ∧ Positive (moves N (i+1)) ∧ Safe (moves N (i+1)) (F N (i+1)) := by
  obtain ⟨hp, hpos⟩ := q18_03a_lift_components N i h
  exact ⟨hp, hpos, q18_03b_safe N i h hp⟩

-- The stage-bound induction does not require reaching.
theorem q18_stageBounds_base (N : ℕ) (hN : 10 ≤ N) : StageBounds N 0 := by
  refine ⟨q18_02b_gap_le_bound 0, by simp [moves, moveBudget], ?_, ?_, F_gap N 0⟩
  · intro s hs
    have hh : s = 1 := by simpa [moves] using hs
    change s ≤ 2*N
    omega
  · intro t ht htN
    exact q18_02b_distance_upper N 0 t (by omega) htN

theorem q18_stageBounds_next (N i : ℕ) (hN : 10 ≤ N) (hi : i < 4)
    (hb : StageBounds N i) (hp : SignedPositive N i) : StageBounds N (i+1) := by
  refine ⟨q18_02b_gap_le_bound (i+1), q18_02b_next_move_card N i hb.2.1,
    q18_02b_next_move_upper N i hN hi hb.2.2.1 hp, ?_, F_gap N (i+1)⟩
  intro t ht htN
  exact q18_02b_distance_upper N (i+1) t (by omega) htN

-- Stage-by-stage realization, conditional on reaching at every stage.
theorem q18_four_stages_if_reach (N : ℕ) (hN : 10 ≤ N)
    (hr : ∀ i < 4, LiftHypotheses N i → Reach (moves N (i+1)) (F N (i+1))) :
    ∀ i ≤ 4, Realizes (moves N i) (F N i) ∧ StageBounds N i := by
  intro i
  induction i with
  | zero => intro hi; exact ⟨base_realizes N, q18_stageBounds_base N hN⟩
  | succ i ih =>
    intro hi
    have hi' : i < 4 := by omega
    obtain ⟨hreal, hb⟩ := ih (by omega)
    have hh := q18_02b_liftHypotheses N i hN hi' hreal hb.2.2.1
    obtain ⟨hp, hpos, hs⟩ := q18_03b_components N i hh
    have hreach := hr i hi' hh
    exact ⟨realize_of_liftConclusion N i ⟨hp, hpos, hs, hreach⟩,
      q18_stageBounds_next N i hN hi' hb hp⟩

end RP46Q18

end
