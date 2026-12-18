module

public import Q18StageBounds

@[expose] public section
/- Reaching and realization for the fixed-four construction. -/
namespace RP46Q18

-- Global gap bracket, not a finite-prefix surrogate for the game.
theorem q18_03c_bracket (f : ℕ → ℕ) (hf : StrictMono f) (h0 : f 0 = 0)
    (x : ℕ) (hx : ¬ Image f x) : ∃ n, f n < x ∧ x < f (n+1) := by
  have hge (k : ℕ) : k ≤ f k := by
    induction k with
    | zero => omega
    | succ k ih =>
      have hlt := hf (show k < k+1 by omega)
      omega
  have findBracket : ∀ k, x < f k → ∃ n, f n < x ∧ x < f (n+1) := by
    intro k
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro hk
      by_cases hleft : x < f k
      · exact ih hleft
      · have hne : x ≠ f k := fun hEq => hx ⟨k, hEq⟩
        exact ⟨k, by omega, hk⟩
  exact findBracket (x+1) (by have hh := hge (x+1); omega)

-- Exact half-up division. z = v+R, so the residual is signed z-R.
-- Products are compared explicitly; no variable-denominator division by omega.
theorem q18_03c_round (L R lo hi u : ℕ) (hR : 0 < R) (hL : L = 2*R)
    (hlo : L*lo < u) (hhi : u ≤ L*hi) :
    ∃ y z : ℕ, y = (u+R)/L ∧ z = (u+R)%L ∧
      lo ≤ y ∧ y ≤ hi ∧ z < L ∧ u+R = L*y+z := by
  let y := (u+R)/L
  let z := (u+R)%L
  have hLp : 0 < L := by omega
  have hz : z < L := Nat.mod_lt _ hLp
  have hdiv : z+L*y = u+R := Nat.mod_add_div (u+R) L
  have hylo : lo ≤ y := by
    by_contra hn
    have hprod := Nat.mul_le_mul_left L (show y+1 ≤ lo by omega)
    rw [Nat.mul_add, Nat.mul_one] at hprod
    omega
  have hyhi : y ≤ hi := by
    by_contra hn
    have hprod := Nat.mul_le_mul_left L (show hi+1 ≤ y by omega)
    rw [Nat.mul_add, Nat.mul_one] at hprod
    omega
  exact ⟨y, z, rfl, rfl, hylo, hyhi, hz, by omega⟩

-- Recover the signed residual v from the unsigned remainder z.
theorem q18_03c_signed_residual (L R u y z : ℕ) (hL : L = 2*R)
    (hz : z < L) (hsum : u+R = L*y+z) :
    -(R : ℤ) ≤ (z : ℤ)-(R : ℤ) ∧
    (z : ℤ)-(R : ℤ) ≤ (R : ℤ)-1 ∧
    (u : ℤ)-(L : ℤ)*(y : ℤ) = (z : ℤ)-(R : ℤ) := by
  have hsumZ : (u : ℤ)+(R : ℤ)=(L : ℤ)*(y : ℤ)+(z : ℤ) := by
    exact_mod_cast hsum
  have hLZ : (L : ℤ)=2*(R : ℤ) := by exact_mod_cast hL
  have hzZ : (z : ℤ)<(L : ℤ) := by exact_mod_cast hz
  have hz0 : (0 : ℤ) ≤ (z : ℤ) := Int.natCast_nonneg _
  exact ⟨by omega, by omega, by omega⟩

-- Legal earlier heap from a natural positive difference.
theorem q18_03c_small_step (N i x p : ℕ) (hp : SignedPositive N i)
    (hlt : F N (i+1) p < x) (hsmall : x-F N (i+1) p < scale i*gap i) :
    ∃ y, Step (moves N (i+1)) x y ∧ Image (F N (i+1)) y := by
  let m := x-F N (i+1) p
  have hmpos : 0 < m := by dsimp [m]; omega
  have hm : m ∈ moves N (i+1) :=
    (q18_03a_moves_mem N i m hp).mpr (Or.inl (Or.inl ⟨by omega, hsmall⟩))
  have hsum : F N (i+1) p + m = x := by dsimp [m]; omega
  exact ⟨F N (i+1) p, ⟨m, hm, hmpos, by omega, hsum⟩, ⟨p, rfl⟩⟩

-- For transported/front moves the signed value is positive BEFORE conversion.
-- The natural move reaches a genuine earlier image heap, not a negative heap.
theorem q18_03c_signed_step (N i x p : ℕ) (v : ℤ) (hv : 0 < v)
    (hmem : v.toNat ∈ moves N (i+1))
    (he : (F N (i+1) p : ℤ) + v = (x : ℤ)) :
    ∃ y, Step (moves N (i+1)) x y ∧ Image (F N (i+1)) y := by
  obtain ⟨hvnat, hcast⟩ := q18_03a_positive_toNat v hv
  have hsumZ : (F N (i+1) p : ℤ) + (v.toNat : ℤ) = (x : ℤ) := by
    rw [hcast]
    exact he
  have hsum : F N (i+1) p + v.toNat = x := by exact_mod_cast hsumZ
  exact ⟨F N (i+1) p, ⟨v.toNat, hmem, hvnat, by omega, hsum⟩, ⟨p, rfl⟩⟩

-- A heap strictly between consecutive base-image points has a legal move
-- to the base image by the actual ordinary OutcomeEquation.
theorem q18_03c_base_winner (S : Finset ℕ) (f : ℕ → ℕ)
    (hr : Realizes S f) (hm : StrictMono f) (n y : ℕ)
    (hlo : f n < y) (hhi : y < f (n+1)) :
    ∃ p s : ℕ, p ≤ n ∧ s ∈ S ∧ 0 < s ∧ f p+s = y := by
  have hnot : ¬ Image f y := by
    rintro ⟨p, hp⟩
    by_cases hpn : p ≤ n
    · have hle := hm.monotone hpn
      omega
    · have hle := hm.monotone (show n+1 ≤ p by omega)
      omega
  have hex : ∃ x, Step S y x ∧ Image f x := by
    classical
    by_contra hn
    apply hnot
    apply (hr.2 y).mpr
    intro x hs hx
    exact hn ⟨x, hs, hx⟩
  obtain ⟨x, ⟨s, hs, hsp, hsl, hsum⟩, ⟨p, hp⟩⟩ := hex
  have hpn : p ≤ n := by
    by_contra hn
    have hle := hm.monotone (show n+1 ≤ p by omega)
    omega
  exact ⟨p, s, hpn, hs, hsp, by omega⟩

-- In the middle branch t ≤ s ≤ C*e, so the quotient drift is at most C.
theorem q18_03c_middle_drift (f : ℕ → ℕ) (g e C n p s y : ℕ)
    (hg : 0 < g) (he : 0 < e) (hgap : ∀ j, f j+g ≤ f (j+1))
    (hpn : p ≤ n) (hbase : f p+s=y) (hlo : f n < y) (hcap : s ≤ C*e) :
    p/e ≤ n/e ∧ n/e-p/e ≤ C := by
  have hpEq : p+(n-p) = n := by omega
  have hspan := q18_03b_gap_span f g p (n-p) hgap
  rw [hpEq] at hspan
  have hmul := Nat.mul_le_mul_right (n-p) (show 1 ≤ g by omega)
  rw [Nat.one_mul] at hmul
  have ht : n-p ≤ s := by omega
  have htCap : n-p ≤ e*C := by rw [Nat.mul_comm e C]; exact ht.trans hcap
  have hbound := q18_03b_floor_upper p (n-p) e C he htCap
  rw [hpEq] at hbound
  exact ⟨q18_div_mono_num hpn, hbound⟩

-- Exact original reaching, all heaps and all phases.
theorem q18_03c_reach (N i : ℕ) (h : LiftHypotheses N i) :
    Reach (moves N (i+1)) (F N (i+1)) := by
  have hSigned := (q18_03a_lift_components N i h).1
  rcases h with ⟨he, hg, hm, hzero, hreal, hgap, hinit, hne, hfront,
    hmove, hcover, hsep, hc⟩
  intro x hx
  let e := width N i
  let L := scale i
  let R := radius i
  let f := F N i
  let G := F N (i+1)
  let U : ℕ → ℕ := fun j => j/e
  have hE : 2 ≤ e := he
  have hepos : 0 < e := by omega
  have hR : 0 < R := by dsimp [R, radius]; omega
  have hL : L = 2*R := rfl
  have hG (j : ℕ) : G j = L*f j+U j := rfl
  obtain ⟨n, hxlo, hxhi⟩ := q18_03c_bracket G (F_strictMono N (i+1))
    (F_zero N (i+1)) x hx
  have hlo := hxlo
  have hhi := hxhi
  rw [hG n] at hlo
  rw [hG (n+1)] at hhi
  have hUstep := short_floor_increment n 1 e hepos (by omega)
  change U n ≤ U (n+1) ∧ U (n+1)-U n ≤ 1 at hUstep
  have hUmono := hUstep.1
  have hUdiff := hUstep.2
  have hUupper : U (n+1) ≤ U n+1 := by omega
  have hxU : U n ≤ x := by omega
  let u := x-U n
  have huEq : u+U n=x := by dsimp [u]; omega
  have hulo : L*f n < u := by omega
  have huhi : u ≤ L*f (n+1) := by omega
  obtain ⟨y, z, hydef, hzdef, hylo, hyhi, hz, hround⟩ :=
    q18_03c_round L R (f n) (f (n+1)) u hR hL hulo huhi
  have hroundX : x+R=L*y+U n+z := by omega
  have hLg : L ≤ L*gap i := q18_scaled_nat_lower i (gap i) hg
  -- CASE 1: round to the left base losing heap.
  by_cases hyLeft : y=f n
  · have hsum : x+R=G n+z := by rw [hG n]; rw [hyLeft] at hroundX; exact hroundX
    have hsmall : x-G n < L*gap i := by omega
    exact q18_03c_small_step N i x n hSigned hxlo hsmall
  -- CASE 2: the rounded heap lies strictly between base losing heaps.
  · have hyStrict : f n < y := by omega
    by_cases hyMiddle : y < f (n+1)
    · obtain ⟨p, s, hpn, hs, hspos, hys⟩ :=
        q18_03c_base_winner (moves N i) f hreal hm n y hyStrict hyMiddle
      have hcap : s ≤ cushion i*e := hmove s hs
      have hduBound := q18_03c_middle_drift f (gap i) e (cushion i) n p s y
        hg hepos hgap hpn hys hyStrict hcap
      change U p ≤ U n ∧ U n-U p ≤ cushion i at hduBound
      let du := U n-U p
      let zT := z+du
      have hUmonoP := hduBound.1
      have hUeq : U p+du=U n := by dsimp [du]; omega
      have hdu : du ≤ cushion i := hduBound.2
      have hzT : zT < 2*radius i+cushion i := by
        change z+du < 2*R+cushion i
        omega
      have hprod : L*y=L*f p+L*s := by rw [← hys, Nat.mul_add]
      have hTx : x+R=G p+L*s+zT := by
        rw [hG p]
        dsimp [zT]
        omega
      have hTxZ : (x : ℤ)+(R : ℤ)=(G p : ℤ)+(L : ℤ)*(s : ℤ)+(zT : ℤ) := by
        exact_mod_cast hTx
      have hv : 0 < transportValue i s zT := hSigned.1 s hs zT hzT
      have hcast := (q18_03a_positive_toNat _ hv).2
      have hmem : (transportValue i s zT).toNat ∈ moves N (i+1) :=
        (q18_03a_moves_mem N i _ hSigned).mpr
          (Or.inl (Or.inr ⟨s, hs, zT, hzT, hcast⟩))
      have hsumZ : (G p : ℤ)+transportValue i s zT=(x : ℤ) := by
        unfold transportValue
        change (G p : ℤ)+((L : ℤ)*(s : ℤ)+(zT : ℤ)-(R : ℤ))=(x : ℤ)
        omega
      exact q18_03c_signed_step N i x p _ hv hmem hsumZ
    -- CASE 3: round to the right base losing heap.
    · have hyRight : y=f (n+1) := by omega
      have hroundRight : x+R=L*f (n+1)+U n+z := by simpa only [hyRight] using hroundX
      let j := G (n+1)-x
      have hjpos : 0 < j := by dsimp [j]; omega
      have hjEq : x+j=G (n+1) := by dsimp [j]; omega
      have hjBound : j ≤ R+1 := by
        have hjEqExpanded : x+j=L*f (n+1)+U (n+1) := by
          rw [← hG (n+1)]
          exact hjEq
        omega
      -- CASE 3a: before the first index-floor insertion, exact initial spacing.
      by_cases hInitial : n+1 < e
      · have hnE : n < e := by omega
        have hf0 : f n=gap i*n := hinit n hnE
        have hf1 : f (n+1)=gap i*(n+1) := hinit (n+1) hInitial
        have hbaseNext : f (n+1)=f n+gap i := by
          rw [hf0, hf1, Nat.mul_add, Nat.mul_one]
        have hU0 : U n=0 := Nat.div_eq_of_lt hnE
        have hU1 : U (n+1)=0 := Nat.div_eq_of_lt hInitial
        have hGapEq : G (n+1)=G n+L*gap i := by
          rw [hG (n+1), hG n, hbaseNext, Nat.mul_add, hU0, hU1]
          omega
        have hsmall : x-G n < L*gap i := by omega
        exact q18_03c_small_step N i x n hSigned hxlo hsmall
      -- CASE 3b: the full e-step front move, including j=1.
      · let p := n+1-e
        have hpEq : p+e=n+1 := by dsimp [p]; omega
        have hpn : p ≤ n+1 := by dsimp [p]; omega
        let d := f (n+1)-f p
        have hDmem : d ∈ frontDistances N i := by
          have hh := hcover p
          change f (p+e)-f p ∈ frontDistances N i at hh
          rw [hpEq] at hh
          exact hh
        have hUExact : U (n+1)=U p+1 := by
          change (n+1)/e=p/e+1
          rw [← hpEq, Nat.add_div_right p hepos]
        have hfp : f p ≤ f (n+1) := hm.monotone hpn
        have hfd : f p+d=f (n+1) := by dsimp [d]; omega
        have hprod : L*f p+L*d=L*f (n+1) := by rw [← Nat.mul_add, hfd]
        have hGdiff : G p+L*d+1=G (n+1) := by
          rw [hG p, hG (n+1), hUExact]
          omega
        let zF := j-1
        have hzF : zF < radius i+1 := by change j-1 < R+1; omega
        have hFx : x+zF=G p+L*d := by dsimp [zF]; omega
        have hFxZ : (x : ℤ)+(zF : ℤ)=(G p : ℤ)+(L : ℤ)*(d : ℤ) := by exact_mod_cast hFx
        have hv : 0 < frontValue i d zF := hSigned.2 d hDmem zF hzF
        have hcast := (q18_03a_positive_toNat _ hv).2
        have hmem : (frontValue i d zF).toNat ∈ moves N (i+1) :=
          (q18_03a_moves_mem N i _ hSigned).mpr (Or.inr ⟨d, hDmem, zF, hzF, hcast⟩)
        have hsumZ : (G p : ℤ)+frontValue i d zF=(x : ℤ) := by
          unfold frontValue
          change (G p : ℤ)+((L : ℤ)*(d : ℤ)-(zF : ℤ))=(x : ℤ)
          omega
        exact q18_03c_signed_step N i x p _ hv hmem hsumZ

-- The lift uses the proved reaching lemma, not an additional premise.
theorem q18_03d_lift (N i : ℕ) (h : LiftHypotheses N i) : LiftConclusion N i := by
  obtain ⟨hp, hpos, hsafe⟩ := q18_03b_components N i h
  exact ⟨hp, hpos, hsafe, q18_03c_reach N i h⟩

theorem q18_03d_four_stages (N : ℕ) (hN : 10 ≤ N) :
    ∀ i ≤ 4, Realizes (moves N i) (F N i) ∧ StageBounds N i := by
  apply q18_four_stages_if_reach N hN
  intro i hi hh
  exact q18_03c_reach N i hh

theorem q18_03d_fixed_four_realizes (N : ℕ) (hN : 10 ≤ N) :
    Realizes (moves N 4) (F N 4) ∧ StageBounds N 4 :=
  q18_03d_four_stages N hN 4 (by omega)

-- Expand the recurrence over natural numbers before the rational-floor step.
theorem q18_04a_nat_expansion (N n : ℕ) :
    F N 4 n = 2*A*n + a1*(n/width N 0) + a2*(n/width N 1) +
      a3*(n/width N 2) + n/width N 3 := by
  simp only [F, A, a1, a2, a3]
  ring

end RP46Q18

end
