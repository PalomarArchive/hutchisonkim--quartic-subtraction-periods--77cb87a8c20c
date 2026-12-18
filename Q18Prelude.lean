module

public import Q18Essential

@[expose] public section
/- Period and order lemmas for the fixed-four construction. -/
namespace RP46Q18

theorem q18_05_Q_pos (N : ℕ) (hN : 10 ≤ N) : 0 < Q N := by
  have h0 : 0 < width N 0 := q18_04a_width_pos N hN (0 : Fin 4)
  have h1 : 0 < width N 1 := q18_04a_width_pos N hN (1 : Fin 4)
  have h2 : 0 < width N 2 := q18_04a_width_pos N hN (2 : Fin 4)
  have h3 : 0 < width N 3 := q18_04a_width_pos N hN (3 : Fin 4)
  exact Nat.lcm_pos (Nat.lcm_pos (Nat.lcm_pos h0 h1) h2) h3

theorem q18_05_width_dvd_Q (N : ℕ) (j : Fin 4) : width N j.val ∣ Q N := by
  unfold Q
  fin_cases j
  · exact (Nat.dvd_lcm_left (width N 0) (width N 1)).trans
      ((Nat.dvd_lcm_left _ (width N 2)).trans (Nat.dvd_lcm_left _ (width N 3)))
  · exact (Nat.dvd_lcm_right (width N 0) (width N 1)).trans
      ((Nat.dvd_lcm_left _ (width N 2)).trans (Nat.dvd_lcm_left _ (width N 3)))
  · exact (Nat.dvd_lcm_right _ (width N 2)).trans (Nat.dvd_lcm_left _ (width N 3))
  · exact Nat.dvd_lcm_right _ (width N 3)

theorem q18_05_Q_dvd_of_widths (N q : ℕ) (h : ∀ j : Fin 4, width N j.val ∣ q) :
    Q N ∣ q := by
  exact Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (h 0) (h 1)) (h 2)) (h 3)

theorem q18_05_signed_nat (N : ℕ) (hN : 10 ≤ N) (n : ℕ) :
    signedBracket fourCoeff (fourSlope N) (n : ℤ) = (F N 4 n : ℚ) := by
  symm
  simpa [signedBracket] using q18_04a_represents N hN n

theorem q18_05_affine_Q (N : ℕ) (hN : 10 ≤ N) :
    AffinePeriod (F N 4) (Q N) (H N) := by
  obtain ⟨u, hu⟩ := q18_04b_shift_of_den fourCoeff (fourSlope N) (Q N)
    (fun j => by rw [q18_04b_four_den N hN]; exact q18_05_width_dvd_Q N j)
  have hz : signedBracket fourCoeff (fourSlope N) 0 = 0 := by simp [signedBracket]
  have hu0 := hu 0
  rw [zero_add, q18_05_signed_nat N hN, hz, zero_add] at hu0
  have hFQ : F N 4 (Q N) = H N := by
    simpa [H] using q18_04a_nat_expansion N (Q N)
  intro n
  have h := hu (n : ℤ)
  have harg : (n : ℤ) + (Q N : ℤ) = ((n + Q N : ℕ) : ℤ) := by simp only [Nat.cast_add]
  rw [harg, q18_05_signed_nat N hN, q18_05_signed_nat N hN, ← hu0, hFQ] at h
  exact_mod_cast h

-- Any natural affine shift extends to all signed indices, since its translate
-- has the SAME common-denominator drift. This includes arbitrary positive q.
theorem q18_05_signed_affine (N q h : ℕ) (hN : 10 ≤ N)
    (ha : AffinePeriod (F N 4) q h) :
    ∀ x : ℤ, signedBracket fourCoeff (fourSlope N) (x + (q : ℤ)) =
      signedBracket fourCoeff (fourSlope N) x + (h : ℚ) := by
  let B := signedBracket fourCoeff (fourSlope N)
  let G : ℤ → ℚ := fun x => B (x + (q : ℤ)) - (h : ℚ)
  obtain ⟨u, hu⟩ := q18_04b_shift_of_den fourCoeff (fourSlope N) (Q N)
    (fun j => by rw [q18_04b_four_den N hN]; exact q18_05_width_dvd_Q N j)
  have hB (x : ℤ) : B (x + (Q N : ℤ)) = B x + u := hu x
  have hG (x : ℤ) : G (x + (Q N : ℤ)) = G x + u := by
    change B (x + (Q N : ℤ) + (q : ℤ)) - (h : ℚ) = B (x + (q : ℤ)) - (h : ℚ) + u
    rw [show x + (Q N : ℤ) + (q : ℤ) = x + (q : ℤ) + (Q N : ℤ) by ring, hB]
    ring
  have hn (x : ℤ) (hx : 0 ≤ x) : B x = G x := by
    let n := x.toNat
    have hx' : (n : ℤ) = x := Int.toNat_of_nonneg hx
    have harg : x + (q : ℤ) = ((n + q : ℕ) : ℤ) := by
      rw [← hx', Nat.cast_add]
    change signedBracket fourCoeff (fourSlope N) x =
      signedBracket fourCoeff (fourSlope N) (x + (q : ℤ)) - (h : ℚ)
    calc
      signedBracket fourCoeff (fourSlope N) x = (F N 4 n : ℚ) := by
        rw [← hx']; exact q18_05_signed_nat N hN n
      _ = signedBracket fourCoeff (fourSlope N) (x + (q : ℤ)) - (h : ℚ) := by
        rw [harg, q18_05_signed_nat N hN, ha n, Nat.cast_add]
        ring
  have hext := q18_04b_extend_common_shift B G (Q N : ℤ)
    (by exact_mod_cast q18_05_Q_pos N hN) u u hB hG hn
  intro x
  have hx := hext x
  change signedBracket fourCoeff (fourSlope N) x =
    signedBracket fourCoeff (fourSlope N) (x + (q : ℤ)) - (h : ℚ) at hx
  linarith only [hx]

theorem q18_05_affine_divisible (N q h : ℕ) (hN : 10 ≤ N)
    (ha : AffinePeriod (F N 4) q h) : Q N ∣ q := by
  have hs := q18_05_signed_affine N q h hN ha
  have hz : signedBracket fourCoeff (fourSlope N) 0 = 0 := by simp [signedBracket]
  have hp := hs 0
  have hm := hs (-(q : ℤ))
  simp only [zero_add, neg_add_cancel, hz] at hp hm
  have href := q18_04b_reflection_sum fourCoeff (fourSlope N) q
  have hsum : q18NondivSum fourCoeff (fourSlope N) q = 0 := by
    linarith only [hp,hm,href]
  apply q18_05_Q_dvd_of_widths N q
  intro j
  by_contra hd
  have hd' : ¬ (fourSlope N j).den ∣ q := by rwa [q18_04b_four_den N hN]
  have hle : fourCoeff j ≤ q18NondivSum fourCoeff (fourSlope N) q := by
    unfold q18NondivSum
    have hh := Finset.single_le_sum
      (f := fun k : Fin 4 => if (fourSlope N k).den ∣ q then (0 : ℚ) else fourCoeff k)
      (fun k _ => by
        by_cases hk : (fourSlope N k).den ∣ q <;> simp [hk, (q18_04a_coeff_pos k).le])
      (Finset.mem_univ j)
    simpa [hd'] using hh
  rw [hsum] at hle
  exact (not_le_of_gt (q18_04a_coeff_pos j)) hle

theorem q18_05_least_affine (N : ℕ) (hN : 10 ≤ N) : LeastAffineIndex N :=
  ⟨q18_05_Q_pos N hN, q18_05_affine_Q N hN,
    fun q h _ ha => q18_05_affine_divisible N q h hN ha⟩

-- A positive heap period maps consecutive image members to consecutive image members.
theorem q18_05_reverse_order (f : ℕ → ℕ) : ReverseOrderBridge f := by
  intro hz hm h hh hp
  have h0 : Image f 0 := ⟨0, hz.symm⟩
  have himage : Image f h := by simpa using (hp 0).2 h0
  obtain ⟨q, hq⟩ := himage
  have hqpos : 0 < q := by
    by_contra hn
    have hzero : q = 0 := by omega
    rw [hzero, hz] at hq
    omega
  refine ⟨q, hqpos, hq.symm, ?_⟩
  intro n
  induction n with
  | zero => simpa [hz] using hq.symm
  | succ n ih =>
    have hnimg : Image f (f (n+1)) := ⟨n+1, rfl⟩
    obtain ⟨m, hme⟩ := (hp (f (n+1))).2 hnimg
    have hinc := hm (show n < n+1 by omega)
    have hmgt : n+q < m := by
      by_contra hn
      have hle : f m ≤ f (n+q) := hm.monotone (by omega)
      omega
    have hmeq : m = n+q+1 := by
      by_contra hn
      have hgap : n+q+1 < m := by omega
      have hlow := hm (show n+q < n+q+1 by omega)
      have hupp := hm hgap
      have hsub : f (n+q+1)-h+h = f (n+q+1) := by omega
      have hpre : Image f (f (n+q+1)-h) :=
        (hp (f (n+q+1)-h)).1 (by rw [hsub]; exact ⟨n+q+1,rfl⟩)
      obtain ⟨k, hk⟩ := hpre
      have hkl : f n < f k := by omega
      have hku : f k < f (n+1) := by omega
      have hnk : n < k := by
        by_contra hc
        exact (not_lt_of_ge (hm.monotone (by omega))) hkl
      have hkn : k < n+1 := by
        by_contra hc
        exact (not_lt_of_ge (hm.monotone (by omega))) hku
      omega
    have he : n+1+q = m := by omega
    rw [he]
    exact hme.symm

theorem q18_05_affine_repeat (f : ℕ → ℕ) (q h : ℕ) (ha : AffinePeriod f q h)
    (n k : ℕ) : f (n+k*q) = f n+k*h := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      f (n+(k+1)*q) = f ((n+k*q)+q) := by
        congr 1
        ring
      _ = f (n+k*q)+h := ha _
      _ = f n+(k+1)*h := by rw [ih]; ring

theorem q18_05_least_period (N : ℕ) (hN : 10 ≤ N) : LeastPeriod (Image (F N 4)) (H N) := by
  obtain ⟨hQ, ha, hmin⟩ := q18_05_least_affine N hN
  have hz := F_zero N 4
  have hm := F_strictMono N 4
  have hFQ : F N 4 (Q N) = H N := by simpa [hz] using ha 0
  have hH : 0 < H N := by have hh := hm hQ; omega
  have hp := pure_of_affine (F N 4) (Q N) (H N) hz hm ha
  refine ⟨hH, hp, ?_⟩
  intro h T hh he
  have hp' := eventual_is_pure (Image (F N 4)) (H N) h T hH hp he
  obtain ⟨q, hq, hfq, haq⟩ := q18_05_reverse_order (F N 4) hz hm h hh hp'
  obtain ⟨k, hk⟩ := hmin q h hq haq
  refine ⟨k, ?_⟩
  calc
    h = F N 4 q := hfq.symm
    _ = F N 4 (0+k*Q N) := by
      rw [hk, zero_add, Nat.mul_comm k (Q N)]
    _ = F N 4 0+k*H N := q18_05_affine_repeat (F N 4) (Q N) (H N) ha 0 k
    _ = H N*k := by rw [hz, zero_add, Nat.mul_comm k (H N)]

end RP46Q18

end
