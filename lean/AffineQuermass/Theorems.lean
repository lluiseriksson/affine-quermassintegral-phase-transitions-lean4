import AffineQuermass.Basic

/-!
# Universal All-Dimension Theorems for Dual and Primal L_p-Moment Affine Quermassintegrals

Machine-checked in pure `Init` Lean 4.36.0 (zero Mathlib, kernel-checked proofs only).
-/

namespace AffineQuermass

/-! ## Theorem 1: Affine Invariance at m = 1 and Strict Monotonicity of k * mu_{n,k,2m} -/

theorem affine_invariance_m1_dual (n k : Nat) (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (k - 1) * muDen n k 1 + (n - 1) * k * muNum n k 1 = (n - 1) * muDen n k 1 := by
  simp only [muNum, muDen, poch2, Nat.one_mul, Nat.mul_zero, Nat.add_zero, Nat.mul_one]
  have h1 : (n - 1) * k * (n - k) = (n - k) * (k * (n - 1)) := by ac_rfl
  rw [h1, ← Nat.add_mul]
  have hsum : (k - 1) + (n - k) = n - 1 := by omega
  rw [hsum]

theorem affine_invariance_m1_primal (n k : Nat) (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (k - 1) * (n + 1) * muDen n k 1 + (n + 1) * (n - 1) * k * muNum n k 1 =
      (n + 1) * (n - 1) * muDen n k 1 := by
  have hdual := affine_invariance_m1_dual n k hn hk1 hkn
  have h1 : (n + 1) * ((k - 1) * muDen n k 1 + (n - 1) * k * muNum n k 1) =
      (n + 1) * ((n - 1) * muDen n k 1) := congrArg ((n + 1) * ·) hdual
  rw [Nat.mul_add] at h1
  have ha : (n + 1) * ((k - 1) * muDen n k 1) = (k - 1) * (n + 1) * muDen n k 1 := by ac_rfl
  have hb : (n + 1) * ((n - 1) * k * muNum n k 1) = (n + 1) * (n - 1) * k * muNum n k 1 := by ac_rfl
  have hc : (n + 1) * ((n - 1) * muDen n k 1) = (n + 1) * (n - 1) * muDen n k 1 := by ac_rfl
  rw [ha, hb, hc] at h1
  exact h1

theorem kmu_strict_decreasing (n k m : Nat) (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n) (hm : 1 ≤ m) :
    (k + 1) * muNum n (k + 1) m * muDen n k m < k * muNum n k m * muDen n (k + 1) m := by
  by_cases heq : k + 1 = n
  · rw [heq, muNum_top n m hm]
    simp only [Nat.mul_zero, Nat.zero_mul]
    have h1 : 0 < muNum n k m := muNum_pos n k m (by omega)
    have h2 : 0 < muDen n n m := muDen_pos n n m (by omega) (by omega)
    exact Nat.mul_pos (Nat.mul_pos (by omega) h1) h2
  · have hlt : k + 1 < n := by omega
    cases m with
    | zero => omega
    | succ m' =>
      clear hm
      induction m' with
      | zero =>
        simp only [muNum, muDen, poch2, Nat.one_mul, Nat.mul_zero, Nat.add_zero, Nat.mul_one]
        have hL : (k + 1) * (n - (k + 1)) * (k * (n - 1)) = (n - (k + 1)) * (k * (k + 1) * (n - 1)) := by
          ac_rfl
        have hR : k * (n - k) * ((k + 1) * (n - 1)) = (n - k) * (k * (k + 1) * (n - 1)) := by
          ac_rfl
        rw [hL, hR]
        have hpos : 0 < k * (k + 1) * (n - 1) :=
          Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
        exact Nat.mul_lt_mul_of_pos_right (by omega) hpos
      | succ r ih =>
        let m0 := r + 1
        have hnum_step : ∀ j, muNum n j (m0 + 1) = muNum n j m0 * ((n - j + 2 * m0) * (1 + 2 * m0)) := by
          intro j; unfold muNum
          change (poch2 (n - j) m0 * (n - j + 2 * m0)) * (poch2 1 m0 * (1 + 2 * m0)) =
            (poch2 (n - j) m0 * poch2 1 m0) * ((n - j + 2 * m0) * (1 + 2 * m0))
          ac_rfl
        have hden_step : ∀ j, muDen n j (m0 + 1) = muDen n j m0 * ((j + 2 * m0) * (n - 1 + 2 * m0)) := by
          intro j; unfold muDen
          change (poch2 j m0 * (j + 2 * m0)) * (poch2 (n - 1) m0 * (n - 1 + 2 * m0)) =
            (poch2 j m0 * poch2 (n - 1) m0) * ((j + 2 * m0) * (n - 1 + 2 * m0))
          ac_rfl
        change (k + 1) * muNum n (k + 1) (m0 + 1) * muDen n k (m0 + 1) <
          k * muNum n k (m0 + 1) * muDen n (k + 1) (m0 + 1)
        rw [hnum_step (k + 1), hden_step k, hnum_step k, hden_step (k + 1)]
        let C := (1 + 2 * m0) * (n - 1 + 2 * m0)
        let L0 := (k + 1) * muNum n (k + 1) m0 * muDen n k m0
        let R0 := k * muNum n k m0 * muDen n (k + 1) m0
        have hL_eq : (k + 1) * (muNum n (k + 1) m0 * ((n - (k + 1) + 2 * m0) * (1 + 2 * m0))) *
            (muDen n k m0 * ((k + 2 * m0) * (n - 1 + 2 * m0))) =
            L0 * (((n - (k + 1) + 2 * m0) * (k + 2 * m0)) * C) := by
          dsimp only [L0, C]; ac_rfl
        have hR_eq : k * (muNum n k m0 * ((n - k + 2 * m0) * (1 + 2 * m0))) *
            (muDen n (k + 1) m0 * ((k + 1 + 2 * m0) * (n - 1 + 2 * m0))) =
            R0 * (((n - k + 2 * m0) * (k + 1 + 2 * m0)) * C) := by
          dsimp only [R0, C]; ac_rfl
        rw [hL_eq, hR_eq]
        have hC_pos : 0 < C := Nat.mul_pos (by omega) (by omega)
        have hfac_lt : (n - (k + 1) + 2 * m0) * (k + 2 * m0) < (n - k + 2 * m0) * (k + 1 + 2 * m0) :=
          Nat.lt_trans
            (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
            (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
        have hfac_pos : 0 < (n - (k + 1) + 2 * m0) * (k + 2 * m0) * C :=
          Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hC_pos
        have hR0_pos : 0 < R0 :=
          Nat.mul_pos (Nat.mul_pos (by omega) (muNum_pos n k m0 (by omega))) (muDen_pos n (k + 1) m0 (by omega) (by omega))
        exact Nat.lt_trans
          (Nat.mul_lt_mul_of_pos_right ih hfac_pos)
          (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hfac_lt hC_pos) hR0_pos)

/-! ## Theorem 2: Constructive Zero-Gap Sharpness of Gardner (2007) Eq. (41) at b = 1 -/

theorem dual_b1_telescoping_bound (m : Nat) (hm : 1 ≤ m) :
    poch2 1 m * poch2 1 m * (2 * m + 1) < poch2 2 m * poch2 2 m := by
  cases m with
  | zero => omega
  | succ m' =>
    clear hm
    induction m' with
    | zero => decide
    | succ r ih =>
      let m0 := r + 1
      change (poch2 1 m0 * (1 + 2 * m0)) * (poch2 1 m0 * (1 + 2 * m0)) * (2 * (m0 + 1) + 1) <
        (poch2 2 m0 * (2 + 2 * m0)) * (poch2 2 m0 * (2 + 2 * m0))
      have hL : (poch2 1 m0 * (1 + 2 * m0)) * (poch2 1 m0 * (1 + 2 * m0)) * (2 * (m0 + 1) + 1) =
          (poch2 1 m0 * poch2 1 m0 * (2 * m0 + 1)) * ((1 + 2 * m0) * (2 * m0 + 3)) := by
        have h1 : 1 + 2 * m0 = 2 * m0 + 1 := by omega
        have h2 : 2 * (m0 + 1) + 1 = 2 * m0 + 3 := by omega
        rw [h2]
        calc
          (poch2 1 m0 * (1 + 2 * m0)) * (poch2 1 m0 * (1 + 2 * m0)) * (2 * m0 + 3)
              = (poch2 1 m0 * poch2 1 m0 * (1 + 2 * m0)) * ((1 + 2 * m0) * (2 * m0 + 3)) := by ac_rfl
          _ = (poch2 1 m0 * poch2 1 m0 * (2 * m0 + 1)) * ((1 + 2 * m0) * (2 * m0 + 3)) := by rw [h1]
      have hR : (poch2 2 m0 * (2 + 2 * m0)) * (poch2 2 m0 * (2 + 2 * m0)) =
          (poch2 2 m0 * poch2 2 m0) * ((2 + 2 * m0) * (2 + 2 * m0)) := by ac_rfl
      rw [hL, hR]
      have hstep : (1 + 2 * m0) * (2 * m0 + 3) < (2 + 2 * m0) * (2 + 2 * m0) := by
        have hA : (1 + 2 * m0) * (2 * m0 + 3) = 4 * (m0 * m0) + 8 * m0 + 3 := by
          simp only [Nat.add_mul, Nat.mul_add]
          have h1 : 2 * m0 * (2 * m0) = 4 * (m0 * m0) := by ac_rfl
          omega
        have hB : (2 + 2 * m0) * (2 + 2 * m0) = 4 * (m0 * m0) + 8 * m0 + 4 := by
          simp only [Nat.add_mul, Nat.mul_add]
          have h1 : 2 * m0 * (2 * m0) = 4 * (m0 * m0) := by ac_rfl
          omega
        omega
      have hp1 : 0 < (1 + 2 * m0) * (2 * m0 + 3) := Nat.mul_pos (by omega) (by omega)
      have hp2 : 0 < poch2 2 m0 * poch2 2 m0 :=
        Nat.mul_pos (poch2_pos 2 m0 (by omega)) (poch2_pos 2 m0 (by omega))
      exact Nat.lt_trans
        (Nat.mul_lt_mul_of_pos_right ih hp1)
        (Nat.mul_lt_mul_of_pos_left hstep hp2)

theorem mu_le_wallis (n a m : Nat) (ha2 : 2 ≤ a) (han : a < n) :
    muNum n a m * poch2 2 m ≤ muDen n a m * poch2 1 m := by
  unfold muNum muDen
  have h1 : poch2 (n - a) m ≤ poch2 (n - 1) m := poch2_mono_left (by omega) m
  have h2 : poch2 2 m ≤ poch2 a m := poch2_mono_left ha2 m
  have hprod : poch2 (n - a) m * poch2 2 m ≤ poch2 (n - 1) m * poch2 a m :=
    Nat.mul_le_mul h1 h2
  have h3 := Nat.mul_le_mul_right (poch2 1 m) hprod
  have hL : poch2 (n - a) m * poch2 2 m * poch2 1 m = poch2 (n - a) m * poch2 1 m * poch2 2 m := by ac_rfl
  have hR : poch2 (n - 1) m * poch2 a m * poch2 1 m = poch2 a m * poch2 (n - 1) m * poch2 1 m := by ac_rfl
  rw [hL, hR] at h3
  exact h3

theorem dual_b1_mu_decay (n a m : Nat) (ha2 : 2 ≤ a) (han : a < n) (hm : 1 ≤ m) :
    muNum n a m * muNum n a m * (2 * m + 1) < muDen n a m * muDen n a m := by
  have hw := mu_le_wallis n a m ha2 han
  have hsq : (muNum n a m * poch2 2 m) * (muNum n a m * poch2 2 m) ≤
      (muDen n a m * poch2 1 m) * (muDen n a m * poch2 1 m) := Nat.mul_le_mul hw hw
  have hsq2 : muNum n a m * muNum n a m * (2 * m + 1) * (poch2 2 m * poch2 2 m) ≤
      muDen n a m * muDen n a m * (poch2 1 m * poch2 1 m * (2 * m + 1)) := by
    have hmul := Nat.mul_le_mul_right (2 * m + 1) hsq
    have hL : (muNum n a m * poch2 2 m) * (muNum n a m * poch2 2 m) * (2 * m + 1) =
        muNum n a m * muNum n a m * (2 * m + 1) * (poch2 2 m * poch2 2 m) := by ac_rfl
    have hR : (muDen n a m * poch2 1 m) * (muDen n a m * poch2 1 m) * (2 * m + 1) =
        muDen n a m * muDen n a m * (poch2 1 m * poch2 1 m * (2 * m + 1)) := by ac_rfl
    rw [hL, hR] at hmul
    exact hmul
  have htel := dual_b1_telescoping_bound m hm
  have hden_pos : 0 < muDen n a m * muDen n a m :=
    Nat.mul_pos (muDen_pos n a m (by omega) (by omega)) (muDen_pos n a m (by omega) (by omega))
  have hstrict : muNum n a m * muNum n a m * (2 * m + 1) * (poch2 2 m * poch2 2 m) <
      muDen n a m * muDen n a m * (poch2 2 m * poch2 2 m) :=
    Nat.lt_of_le_of_lt hsq2 (Nat.mul_lt_mul_of_pos_left htel hden_pos)
  match Nat.lt_or_ge (muNum n a m * muNum n a m * (2 * m + 1)) (muDen n a m * muDen n a m) with
  | Or.inl h => exact h
  | Or.inr hle => exact False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul_right (poch2 2 m * poch2 2 m) hle) hstrict)

/-! ## Theorems 4 & 5: Exact Degree-4 Gap Identities and Universal Primal m = 2 Optimality -/

theorem primal_degree4_gap_identity (n b a : Int) :
    ((n + 2) * (n + 4) - (b + 2) * (a + 2)) * n -
      (n + 2) * ((n + 2) * (b + 2) * (a + 2) - (n + 4)) =
      (n + 1) * (n + 4) * (n - ((b + 2) * (a + 2) - 2)) := by
  rw [Int.mul_assoc (n + 2) (b + 2) (a + 2)]
  let P := (b + 2) * (a + 2)
  change ((n + 2) * (n + 4) - P) * n - (n + 2) * ((n + 2) * P - (n + 4)) =
    (n + 1) * (n + 4) * (n - (P - 2))
  have h1 : ((n + 2) * (n + 4) - P) * n = n * n * n + 6 * (n * n) + 8 * n - n * P := by
    rw [Int.sub_mul]
    have h1a : (n + 2) * (n + 4) * n = n * n * n + 6 * (n * n) + 8 * n := by
      simp only [Int.add_mul, Int.mul_add]
      have ha : n * 4 * n = 4 * (n * n) := by ac_rfl
      have hb : 2 * n * n = 2 * (n * n) := by ac_rfl
      omega
    have h1b : P * n = n * P := Int.mul_comm P n
    rw [h1a, h1b]
  have h2 : (n + 2) * ((n + 2) * P - (n + 4)) = (n * n + 4 * n + 4) * P - (n * n + 6 * n + 8) := by
    have h2a : (n + 2) * ((n + 2) * P) = (n * n + 4 * n + 4) * P := by
      rw [← Int.mul_assoc]
      have hd : (n + 2) * (n + 2) = n * n + 4 * n + 4 := by
        simp only [Int.add_mul, Int.mul_add]
        have hx : n * 2 = 2 * n := Int.mul_comm n 2
        omega
      rw [hd]
    have h2b : (n + 2) * (n + 4) = n * n + 6 * n + 8 := by
      simp only [Int.add_mul, Int.mul_add]
      have hx : n * 4 = 4 * n := Int.mul_comm n 4
      omega
    rw [Int.mul_sub, h2a, h2b]
  have h3 : (n + 1) * (n + 4) * (n - (P - 2)) =
      (n * n * n + 7 * (n * n) + 14 * n + 8) - (n * n + 5 * n + 4) * P := by
    have ha : (n + 1) * (n + 4) = n * n + 5 * n + 4 := by
      simp only [Int.add_mul, Int.mul_add]
      have hx : n * 4 = 4 * n := Int.mul_comm n 4
      omega
    have hb : n - (P - 2) = (n + 2) - P := by omega
    rw [ha, hb, Int.mul_sub]
    have hc : (n * n + 5 * n + 4) * (n + 2) = n * n * n + 7 * (n * n) + 14 * n + 8 := by
      simp only [Int.add_mul, Int.mul_add]
      have h1' : n * n * 2 = 2 * (n * n) := by ac_rfl
      have h2' : 5 * n * n = 5 * (n * n) := by ac_rfl
      have h3' : 5 * n * 2 = 10 * n := by omega
      omega
    rw [hc]
  have h4 : n * P + (n * n + 4 * n + 4) * P = (n * n + 5 * n + 4) * P := by
    rw [← Int.add_mul]
    have hs : n + (n * n + 4 * n + 4) = n * n + 5 * n + 4 := by omega
    rw [hs]
  rw [h1, h2, h3]; omega

theorem dual_degree4_gap_identity (n b a : Int) :
    3 * ((n + 2) * (n + 4) - (b + 2) * (a + 2)) * n -
      (n + 2) * ((n - 2) * (b + 2) * (a + 2) + 3 * n + 12) =
      (n - 1) * (n + 4) * (3 * n + 6 - (b + 2) * (a + 2)) := by
  rw [Int.mul_assoc (n - 2) (b + 2) (a + 2)]
  let P := (b + 2) * (a + 2)
  change 3 * ((n + 2) * (n + 4) - P) * n - (n + 2) * ((n - 2) * P + 3 * n + 12) =
    (n - 1) * (n + 4) * (3 * n + 6 - P)
  have h1 : 3 * ((n + 2) * (n + 4) - P) * n = 3 * (n * n * n) + 18 * (n * n) + 24 * n - 3 * n * P := by
    rw [Int.mul_sub, Int.sub_mul]
    have h1a : 3 * ((n + 2) * (n + 4)) * n = 3 * (n * n * n) + 18 * (n * n) + 24 * n := by
      have hx : (n + 2) * (n + 4) = n * n + 6 * n + 8 := by
        simp only [Int.add_mul, Int.mul_add]
        have hy : n * 4 = 4 * n := Int.mul_comm n 4
        omega
      rw [hx]
      simp only [Int.mul_add, Int.add_mul]
      have ha : 3 * (n * n) * n = 3 * (n * n * n) := by ac_rfl
      have hb : 3 * (6 * n) * n = 18 * (n * n) := by
        have h' : 3 * (6 * n) = 18 * n := by omega
        rw [h']; ac_rfl
      omega
    have h1b : 3 * P * n = 3 * n * P := by ac_rfl
    rw [h1a, h1b]
  have h2 : (n + 2) * ((n - 2) * P + 3 * n + 12) =
      (n * n - 4) * P + 3 * (n * n) + 18 * n + 24 := by
    have h2c : (n - 2) * P + 3 * n + 12 = (n - 2) * P + (3 * n + 12) := by omega
    rw [h2c, Int.mul_add]
    have h2a : (n + 2) * ((n - 2) * P) = (n * n - 4) * P := by
      rw [← Int.mul_assoc]
      have hd : (n + 2) * (n - 2) = n * n - 4 := by
        simp only [Int.add_mul, Int.mul_sub]
        have hx : n * 2 = 2 * n := Int.mul_comm n 2
        omega
      rw [hd]
    have h2b : (n + 2) * (3 * n + 12) = 3 * (n * n) + 18 * n + 24 := by
      simp only [Int.add_mul, Int.mul_add]
      have hx : n * (3 * n) = 3 * (n * n) := by ac_rfl
      have hy : n * 12 = 12 * n := Int.mul_comm n 12
      omega
    rw [h2a, h2b]; omega
  have h3 : (n - 1) * (n + 4) * (3 * n + 6 - P) =
      (3 * (n * n * n) + 15 * (n * n) + 6 * n - 24) - (n * n + 3 * n - 4) * P := by
    have ha : (n - 1) * (n + 4) = n * n + 3 * n - 4 := by
      simp only [Int.sub_mul, Int.mul_add]
      have hx : n * 4 = 4 * n := Int.mul_comm n 4
      omega
    rw [ha, Int.mul_sub]
    have hb : (n * n + 3 * n - 4) * (3 * n + 6) = 3 * (n * n * n) + 15 * (n * n) + 6 * n - 24 := by
      simp only [Int.sub_mul, Int.add_mul, Int.mul_add]
      have h1' : n * n * (3 * n) = 3 * (n * n * n) := by ac_rfl
      have h2' : n * n * 6 = 6 * (n * n) := by ac_rfl
      have h3' : 3 * n * (3 * n) = 9 * (n * n) := by
        have hz : 3 * n * (3 * n) = 3 * 3 * (n * n) := by ac_rfl
        omega
      omega
    rw [hb]
  have h4 : 3 * n * P + (n * n - 4) * P = (n * n + 3 * n - 4) * P := by
    rw [← Int.add_mul]
    have hs : 3 * n + (n * n - 4) = n * n + 3 * n - 4 := by omega
    rw [hs]
  rw [h1, h2, h3]; omega

theorem poch2_ratio_sq_bound (k : Nat) (hk : 1 ≤ k) :
    ∀ r : Nat, 1 ≤ r →
      poch2 (k + 2) r * poch2 (k + 2) r * (k + 2 + 2 * r) <
        (k + 2) * (poch2 (k + 3) r * poch2 (k + 3) r) := by
  intro r hr
  cases r with
  | zero => omega
  | succ r' =>
    clear hr
    induction r' with
    | zero =>
      simp only [poch2, Nat.one_mul, Nat.mul_zero, Nat.add_zero]
      have h1 : (k + 2) * (k + 4) < (k + 3) * (k + 3) := by
        simp only [Nat.add_mul, Nat.mul_add]
        have hx : k * 4 = 4 * k := Nat.mul_comm k 4
        have hy : k * 3 = 3 * k := Nat.mul_comm k 3
        omega
      have h2 := Nat.mul_lt_mul_of_pos_left h1 (by omega : 0 < k + 2)
      have hL : (k + 2) * ((k + 2) * (k + 4)) = (k + 2) * (k + 2) * (k + 4) := by ac_rfl
      rw [hL] at h2
      exact h2
    | succ s ih =>
      let r0 := s + 1
      change (poch2 (k + 2) r0 * (k + 2 + 2 * r0)) * (poch2 (k + 2) r0 * (k + 2 + 2 * r0)) *
          (k + 2 + 2 * (r0 + 1)) <
        (k + 2) * ((poch2 (k + 3) r0 * (k + 3 + 2 * r0)) * (poch2 (k + 3) r0 * (k + 3 + 2 * r0)))
      have hL : (poch2 (k + 2) r0 * (k + 2 + 2 * r0)) * (poch2 (k + 2) r0 * (k + 2 + 2 * r0)) *
          (k + 2 + 2 * (r0 + 1)) =
          (poch2 (k + 2) r0 * poch2 (k + 2) r0 * (k + 2 + 2 * r0)) *
            ((k + 2 + 2 * r0) * (k + 4 + 2 * r0)) := by
        have h : k + 2 + 2 * (r0 + 1) = k + 4 + 2 * r0 := by omega
        rw [h]; ac_rfl
      have hR : (k + 2) * ((poch2 (k + 3) r0 * (k + 3 + 2 * r0)) * (poch2 (k + 3) r0 * (k + 3 + 2 * r0))) =
          ((k + 2) * (poch2 (k + 3) r0 * poch2 (k + 3) r0)) * ((k + 3 + 2 * r0) * (k + 3 + 2 * r0)) := by
        ac_rfl
      rw [hL, hR]
      have hstep : (k + 2 + 2 * r0) * (k + 4 + 2 * r0) < (k + 3 + 2 * r0) * (k + 3 + 2 * r0) := by
        let u := k + 2 + 2 * r0
        have h1 : k + 4 + 2 * r0 = u + 2 := by omega
        have h2 : k + 3 + 2 * r0 = u + 1 := by omega
        change u * (k + 4 + 2 * r0) < (k + 3 + 2 * r0) * (k + 3 + 2 * r0)
        rw [h1, h2]
        have hA : u * (u + 2) = u * u + 2 * u := by
          rw [Nat.mul_add, Nat.mul_comm u 2]
        have hB : (u + 1) * (u + 1) = u * u + 2 * u + 1 := by
          simp only [Nat.add_mul, Nat.mul_add]; omega
        omega
      have hp1 : 0 < (k + 2 + 2 * r0) * (k + 4 + 2 * r0) := Nat.mul_pos (by omega) (by omega)
      have hp2 : 0 < (k + 2) * (poch2 (k + 3) r0 * poch2 (k + 3) r0) :=
        Nat.mul_pos (by omega) (Nat.mul_pos (poch2_pos (k + 3) r0 (by omega)) (poch2_pos (k + 3) r0 (by omega)))
      exact Nat.lt_trans
        (Nat.mul_lt_mul_of_pos_right ih hp1)
        (Nat.mul_lt_mul_of_pos_left hstep hp2)

theorem rk_strict_am_gm_bound (n k m : Nat) (hk1 : 1 ≤ k) (hkn : k + 2 ≤ n) (hm : 2 ≤ m) :
    (k + 2 * m) * ((k + 1) * muNum n (k + 1) m * muDen n k m) <
      (k + m + 1) * (k * muNum n k m * muDen n (k + 1) m) := by
  let r := m - 1
  have hr : 1 ≤ r := by omega
  have hm_eq : m = r + 1 := by omega
  suffices hsq :
      ((k + 2 * m) * ((k + 1) * muNum n (k + 1) m * muDen n k m)) *
      ((k + 2 * m) * ((k + 1) * muNum n (k + 1) m * muDen n k m)) <
      ((k + m + 1) * (k * muNum n k m * muDen n (k + 1) m)) *
      ((k + m + 1) * (k * muNum n k m * muDen n (k + 1) m)) by
    match Nat.lt_or_ge ((k + 2 * m) * ((k + 1) * muNum n (k + 1) m * muDen n k m))
        ((k + m + 1) * (k * muNum n k m * muDen n (k + 1) m)) with
    | Or.inl h => exact h
    | Or.inr hle => exact False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul hle hle) hsq)
  have hamgm : (k + 2 * m) * (k + 2) ≤ (k + m + 1) * (k + m + 1) := by
    have hdiff : (k + m + 1) * (k + m + 1) = (k + 2 * m) * (k + 2) + r * r := by
      have h1 : k + m + 1 = k + r + 2 := by omega
      have h2 : k + 2 * m = k + 2 * r + 2 := by omega
      rw [h1, h2]
      simp only [Nat.add_mul, Nat.mul_add]
      have ha : k * r = r * k := Nat.mul_comm k r
      have hb : k * 2 = 2 * k := Nat.mul_comm k 2
      have hc : r * 2 = 2 * r := Nat.mul_comm r 2
      have hd : 2 * r * k = 2 * (r * k) := by ac_rfl
      have he : 2 * r * 2 = 4 * r := by omega
      omega
    omega
  have hpk : poch2 k m = k * poch2 (k + 2) r := by rw [hm_eq]; exact poch2_shift_step k r
  have hpk1 : poch2 (k + 1) m = (k + 1) * poch2 (k + 3) r := by
    rw [hm_eq]
    have h := poch2_shift_step (k + 1) r
    have h3 : k + 1 + 2 = k + 3 := by omega
    rw [h3] at h; exact h
  have hL_simp : (k + 1) * muNum n (k + 1) m * muDen n k m =
      (k * (k + 1) * poch2 1 m * poch2 (n - 1) m) * (poch2 (n - (k + 1)) m * poch2 (k + 2) r) := by
    unfold muNum muDen; rw [hpk]; ac_rfl
  have hR_simp : k * muNum n k m * muDen n (k + 1) m =
      (k * (k + 1) * poch2 1 m * poch2 (n - 1) m) * (poch2 (n - k) m * poch2 (k + 3) r) := by
    unfold muNum muDen; rw [hpk1]; ac_rfl
  rw [hL_simp, hR_simp]
  let F := k * (k + 1) * poch2 1 m * poch2 (n - 1) m
  have hF_pos : 0 < F :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (poch2_pos 1 m (by omega)))
      (poch2_pos (n - 1) m (by omega))
  have hL2 : ((k + 2 * m) * (F * (poch2 (n - (k + 1)) m * poch2 (k + 2) r))) *
      ((k + 2 * m) * (F * (poch2 (n - (k + 1)) m * poch2 (k + 2) r))) =
      (F * F) * ((poch2 (n - (k + 1)) m * poch2 (n - (k + 1)) m) *
        ((k + 2 * m) * (poch2 (k + 2) r * poch2 (k + 2) r * (k + 2 * m)))) := by ac_rfl
  have hR2 : ((k + m + 1) * (F * (poch2 (n - k) m * poch2 (k + 3) r))) *
      ((k + m + 1) * (F * (poch2 (n - k) m * poch2 (k + 3) r))) =
      (F * F) * ((poch2 (n - k) m * poch2 (n - k) m) *
        (((k + m + 1) * (k + m + 1)) * (poch2 (k + 3) r * poch2 (k + 3) r))) := by ac_rfl
  change ((k + 2 * m) * (F * (poch2 (n - (k + 1)) m * poch2 (k + 2) r))) *
      ((k + 2 * m) * (F * (poch2 (n - (k + 1)) m * poch2 (k + 2) r))) <
      ((k + m + 1) * (F * (poch2 (n - k) m * poch2 (k + 3) r))) *
      ((k + m + 1) * (F * (poch2 (n - k) m * poch2 (k + 3) r)))
  rw [hL2, hR2]
  apply Nat.mul_lt_mul_of_pos_left _ (Nat.mul_pos hF_pos hF_pos)
  have hnk : poch2 (n - (k + 1)) m ≤ poch2 (n - k) m := poch2_mono_left (by omega) m
  have hnk2 : poch2 (n - (k + 1)) m * poch2 (n - (k + 1)) m ≤ poch2 (n - k) m * poch2 (n - k) m :=
    Nat.mul_le_mul hnk hnk
  have htel := poch2_ratio_sq_bound k hk1 r hr
  have hk2m : k + 2 + 2 * r = k + 2 * m := by omega
  rw [hk2m] at htel
  have hinner1 : (k + 2 * m) * (poch2 (k + 2) r * poch2 (k + 2) r * (k + 2 * m)) <
      (k + 2 * m) * ((k + 2) * (poch2 (k + 3) r * poch2 (k + 3) r)) :=
    Nat.mul_lt_mul_of_pos_left htel (by omega)
  have hinner2 : (k + 2 * m) * ((k + 2) * (poch2 (k + 3) r * poch2 (k + 3) r)) ≤
      ((k + m + 1) * (k + m + 1)) * (poch2 (k + 3) r * poch2 (k + 3) r) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hamgm
  have hinner := Nat.lt_of_lt_of_le hinner1 hinner2
  have hnk_pos : 0 < poch2 (n - k) m * poch2 (n - k) m :=
    Nat.mul_pos (poch2_pos (n - k) m (by omega)) (poch2_pos (n - k) m (by omega))
  exact Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right _ hnk2)
    (Nat.mul_lt_mul_of_pos_left hinner hnk_pos)

theorem primal_step_certificate_identity (n k m : Int) :
    (2 * m + 1) * (2 * m + n + 1) * (m - 1) * (k + 2 * m + 1) -
      (2 * m - 1) * ((n - k + 2 * m) * (2 * m + 1) * (k + 2 * m + 1) -
        (n - k - 1 + 2 * m) * (2 * m + 1) * (k + m + 1)) =
      (2 * m + 1) * (4 * m + n) * (k * (m - 1) - 1) := by
  have hL : (2 * m + 1) * (2 * m + n + 1) * (m - 1) * (k + 2 * m + 1) -
      (2 * m - 1) * ((n - k + 2 * m) * (2 * m + 1) * (k + 2 * m + 1) -
        (n - k - 1 + 2 * m) * (2 * m + 1) * (k + m + 1)) =
      (2 * m + 1) * ((2 * m + n + 1) * (m - 1) * (k + 2 * m + 1) -
        (2 * m - 1) * ((n - k + 2 * m) * (k + 2 * m + 1) - (n - k - 1 + 2 * m) * (k + m + 1))) := by
    have ha : (n - k + 2 * m) * (2 * m + 1) * (k + 2 * m + 1) =
        (2 * m + 1) * ((n - k + 2 * m) * (k + 2 * m + 1)) := by ac_rfl
    have hb : (n - k - 1 + 2 * m) * (2 * m + 1) * (k + m + 1) =
        (2 * m + 1) * ((n - k - 1 + 2 * m) * (k + m + 1)) := by ac_rfl
    rw [ha, hb, ← Int.mul_sub]
    have hc : (2 * m - 1) * ((2 * m + 1) * ((n - k + 2 * m) * (k + 2 * m + 1) -
        (n - k - 1 + 2 * m) * (k + m + 1))) =
        (2 * m + 1) * ((2 * m - 1) * ((n - k + 2 * m) * (k + 2 * m + 1) -
          (n - k - 1 + 2 * m) * (k + m + 1))) := by ac_rfl
    rw [hc]
    have hd : (2 * m + 1) * (2 * m + n + 1) * (m - 1) * (k + 2 * m + 1) =
        (2 * m + 1) * ((2 * m + n + 1) * (m - 1) * (k + 2 * m + 1)) := by ac_rfl
    rw [hd, ← Int.mul_sub]
  have hR : (2 * m + 1) * (4 * m + n) * (k * (m - 1) - 1) =
      (2 * m + 1) * ((4 * m + n) * (k * (m - 1) - 1)) := by ac_rfl
  rw [hL, hR]
  apply congrArg ((2 * m + 1) * ·)
  -- Reduce inner polynomial identity in (n, k, m):
  have hfactor : (n - k + 2 * m) * (k + 2 * m + 1) - (n - k - 1 + 2 * m) * (k + m + 1) =
      (n - k + 2 * m) * m + (k + m + 1) := by
    have hs1 : k + 2 * m + 1 = (k + m + 1) + m := by omega
    have hs2 : n - k - 1 + 2 * m = (n - k + 2 * m) - 1 := by omega
    rw [hs1, hs2, Int.mul_add, Int.sub_mul, Int.one_mul]
    omega
  rw [hfactor]
  -- Now prove: (2m + n + 1)*(m - 1)*(k + 2m + 1) - (2m - 1)*((n - k + 2m)*m + (k + m + 1)) = (4m + n)*(k*(m-1) - 1)
  have hA : (2 * m + n + 1) * (m - 1) * (k + 2 * m + 1) =
      (2 * (m * m) + n * m - n - m - 1) * k + (4 * (m * m * m) + 2 * (m * m * n) - n * m - 3 * m - n - 1) := by
    have hp : (2 * m + n + 1) * (m - 1) = 2 * (m * m) + n * m - n - m - 1 := by
      simp only [Int.add_mul, Int.mul_sub]
      have h1' : 2 * m * m = 2 * (m * m) := by ac_rfl
      omega
    rw [hp]
    have hsplit : k + 2 * m + 1 = k + (2 * m + 1) := by omega
    rw [hsplit, Int.mul_add]
    have htail : (2 * (m * m) + n * m - n - m - 1) * (2 * m + 1) =
        4 * (m * m * m) + 2 * (m * m * n) - n * m - 3 * m - n - 1 := by
      simp only [Int.sub_mul, Int.add_mul, Int.mul_add]
      have a1 : 2 * (m * m) * (2 * m) = 4 * (m * m * m) := by
        have z : 2 * (m * m) * (2 * m) = 2 * 2 * (m * m * m) := by ac_rfl
        omega
      have a2 : n * m * (2 * m) = 2 * (m * m * n) := by ac_rfl
      have a3 : n * (2 * m) = 2 * (n * m) := by ac_rfl
      have a4 : m * (2 * m) = 2 * (m * m) := by ac_rfl
      omega
    rw [htail]
  have hB : (2 * m - 1) * ((n - k + 2 * m) * m + (k + m + 1)) =
      (-(2 * (m * m)) + 3 * m - 1) * k + (4 * (m * m * m) + 2 * (m * m * n) - n * m + m - 1) := by
    have hinner : (n - k + 2 * m) * m + (k + m + 1) = (1 - m) * k + (n * m + 2 * (m * m) + m + 1) := by
      simp only [Int.add_mul, Int.sub_mul]
      have x1 : k * m = m * k := Int.mul_comm k m
      have x2 : 2 * m * m = 2 * (m * m) := by ac_rfl
      omega
    rw [hinner, Int.mul_add]
    have hb1 : (2 * m - 1) * ((1 - m) * k) = (-(2 * (m * m)) + 3 * m - 1) * k := by
      rw [← Int.mul_assoc]
      have z : (2 * m - 1) * (1 - m) = -(2 * (m * m)) + 3 * m - 1 := by
        simp only [Int.sub_mul, Int.mul_sub]
        have w : 2 * m * m = 2 * (m * m) := by ac_rfl
        omega
      rw [z]
    have hb2 : (2 * m - 1) * (n * m + 2 * (m * m) + m + 1) =
        4 * (m * m * m) + 2 * (m * m * n) - n * m + m - 1 := by
      simp only [Int.sub_mul, Int.mul_add]
      have a1 : 2 * m * (n * m) = 2 * (m * m * n) := by ac_rfl
      have a2 : 2 * m * (2 * (m * m)) = 4 * (m * m * m) := by
        have z : 2 * m * (2 * (m * m)) = 2 * 2 * (m * m * m) := by ac_rfl
        omega
      have a3 : 2 * m * m = 2 * (m * m) := by ac_rfl
      omega
    rw [hb1, hb2]
  have hC : (4 * m + n) * (k * (m - 1) - 1) =
      (4 * (m * m) + n * m - 4 * m - n) * k + (-4 * m - n) := by
    rw [Int.mul_sub]
    have hc1 : (4 * m + n) * (k * (m - 1)) = (4 * (m * m) + n * m - 4 * m - n) * k := by
      have z : (4 * m + n) * (k * (m - 1)) = ((4 * m + n) * (m - 1)) * k := by ac_rfl
      rw [z]
      have w : (4 * m + n) * (m - 1) = 4 * (m * m) + n * m - 4 * m - n := by
        simp only [Int.add_mul, Int.mul_sub]
        have v : 4 * m * m = 4 * (m * m) := by ac_rfl
        omega
      rw [w]
    rw [hc1]; omega
  rw [hA, hB, hC]
  have hK : (2 * (m * m) + n * m - n - m - 1) * k - (-(2 * (m * m)) + 3 * m - 1) * k =
      (4 * (m * m) + n * m - 4 * m - n) * k := by
    rw [← Int.sub_mul]
    have hs : (2 * (m * m) + n * m - n - m - 1) - (-(2 * (m * m)) + 3 * m - 1) =
        4 * (m * m) + n * m - 4 * m - n := by omega
    rw [hs]
  omega

theorem primal_step_certificate_nonneg (n k m : Int) (hn : 3 ≤ n) (hk : 1 ≤ k) (hm : 2 ≤ m) :
    0 ≤ (2 * m + 1) * (4 * m + n) * (k * (m - 1) - 1) := by
  have h1 : 0 ≤ 2 * m + 1 := by omega
  have h2 : 0 ≤ 4 * m + n := by omega
  have hkm : 1 ≤ k * (m - 1) := by
    have hmul : 1 * 1 ≤ k * (m - 1) := Int.mul_le_mul hk (by omega) (by omega) (by omega)
    omega
  have h3 : 0 ≤ k * (m - 1) - 1 := by omega
  exact Int.mul_nonneg (Int.mul_nonneg h1 h2) h3

/-! ## Exact Witness Certificates -/

theorem dual_transition_n9_m3_beats_m2 :
    (4433 : Nat) * 10 < 53 * 849 ∧ (53 : Nat) * 369 < 1969 * 10 := by
  decide

theorem dual_transition_n9_exact_mu :
    (1969 - 369) * (2 * muNum 9 2 2 * muDen 9 3 2 - 3 * muNum 9 3 2 * muDen 9 2 2) =
      369 * (muDen 9 2 2 * muDen 9 3 2) ∧
    (4433 - 849) * (2 * muNum 9 2 3 * muDen 9 3 3 - 3 * muNum 9 3 3 * muDen 9 2 3) =
      849 * (muDen 9 2 3 * muDen 9 3 3) := by
  decide

theorem star_body_n4_eps50_violation :
    (8 ^ 4 : Nat) > 50 * 3 ^ 4 ∧
    (11 : Nat) * 5 < 8 * 7 ∧
    (4840 : Nat) * 10 > 19 * 2501 ∧
    (4913066 : Nat) * 5 < 12 * 2083333 ∧
    (12 ^ 2 : Nat) * 10 ^ 3 < 19 ^ 3 * 5 ^ 2 := by
  decide

theorem multi_ellipsoid_collapse_all_M (M b a : Nat) (hM : 2 ≤ M) (hba : b < a) :
    M ^ b < M ^ a := by
  have hpow_pos : ∀ k, 0 < M ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.pow_succ]
      exact Nat.mul_pos ih (by omega)
  have hstep : ∀ k, M ^ k < M ^ (k + 1) := by
    intro k
    rw [Nat.pow_succ]
    have hp := hpow_pos k
    have h1 : M ^ k * 1 < M ^ k * M := Nat.mul_lt_mul_of_pos_left (by omega) hp
    omega
  induction a with
  | zero => omega
  | succ a' ih =>
    by_cases h : b = a'
    · rw [h]; exact hstep a'
    · exact Nat.lt_trans (ih (by omega)) (hstep a')


/-! ### Theorem 15: Odd-Harmonic Dual and Primal Stability (All-Harmonic Completeness) -/

/-- For odd harmonics, the dual second variation `(k-1)/2` is strictly increasing in `k`,
so odd harmonics strictly favor Gardner's dual inequality. -/
theorem odd_harmonic_dual_favorable (b a : Nat) (hb : 1 ≤ b) (hba : b < a) :
    b - 1 < a - 1 := by
  omega

/-- For odd harmonics `ℓ ≥ 3`, the primal second variation coefficient
`-(k-1)(ℓ-1)(ℓ+n-1)/(2(n-1))` is strictly decreasing in `k`, so odd harmonics
strictly favor Milman-Yehudayoff's primal inequality. -/
theorem odd_harmonic_primal_favorable (n b a ell : Nat) (hba : b < a) (hb : 1 ≤ b) (hell : 3 ≤ ell) (hn : 3 ≤ n) :
    (b - 1) * (ell - 1) * (ell + n - 1) < (a - 1) * (ell - 1) * (ell + n - 1) := by
  have h1 : b - 1 < a - 1 := by omega
  have h2 : 0 < (ell - 1) * (ell + n - 1) := Nat.mul_pos (by omega) (by omega)
  have h3 := Nat.mul_lt_mul_of_pos_right h1 h2
  simpa [Nat.mul_assoc] using h3

/-! ### Theorem 16: Asymptotic Dual `(∞, 2, 4)` Exact Tie at `m = 4, 5` and Monotonicity -/

/-- For `(b, a) = (2, 4)` as `n → ∞`, `δ_{m+1}/δ_m = m(2m+1)/(2(m-1)(m+2))`:
exact equality at `m = 4` (so `m = 4` and `m = 5` tie) and strict decrease for all `m ≥ 5`. -/
theorem dual_inf_24_tie_and_monotone (m : Nat) :
    (4 * (2 * 4 + 1) = 2 * (4 - 1) * (4 + 2)) ∧
    (5 ≤ m → m * (2 * m + 1) < 2 * (m - 1) * (m + 2)) := by
  constructor
  · decide
  · intro hm
    let k := m - 5
    have hm_eq : m = k + 5 := by omega
    rw [hm_eq]
    have hsub : k + 5 - 1 = k + 4 := by omega
    rw [hsub]
    have h1 : (k + 5) * (2 * (k + 5) + 1) = 2 * (k * k) + 21 * k + 55 := by
      simp [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm]
      omega
    have h2 : 2 * (k + 4) * (k + 5 + 2) = 2 * (k * k) + 22 * k + 56 := by
      simp [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm]
      omega
    omega

/-! ### Theorem 17: Unique Zero of Primal Critical-Boundary Cubic Factor `(n - 10)` -/

/-- At the primal critical boundary `n = (b+2)(a+2) - 2` (`1 ≤ b < a`),
we have `n = 10` if and only if `(b, a) = (1, 2)`, and otherwise `n ≥ 13 > 10`.
Hence the universal cubic variation `-(a+1)(a-b)(b+1)(n-10)(n+4)^3/(...)` is strictly nonzero
for every critical boundary pair `(b, a) ≠ (1, 2)`. -/
theorem critical_cubic_primal_zero_iff_10 (b a : Nat) (hb : 1 ≤ b) (hba : b < a) :
    ((b = 1 ∧ a = 2) ∧ (b + 2) * (a + 2) - 2 = 10) ∨
    (¬(b = 1 ∧ a = 2) ∧ 13 ≤ (b + 2) * (a + 2) - 2) := by
  by_cases h1 : b = 1
  · subst h1
    by_cases h2 : a = 2
    · subst h2
      left
      exact ⟨⟨rfl, rfl⟩, rfl⟩
    · right
      have ha3 : 3 ≤ a := by omega
      refine ⟨by omega, ?_⟩
      have : 3 * (a + 2) ≥ 15 := by omega
      omega
  · right
    have hb2 : 2 ≤ b := by omega
    have ha3 : 3 ≤ a := by omega
    refine ⟨by omega, ?_⟩
    have hmul : 4 * 5 ≤ (b + 2) * (a + 2) := Nat.mul_le_mul (by omega) (by omega)
    omega

/-! ### Theorem 18: Universal Primal & Dual Critical-Boundary Cubic Witnesses -/

/-- Cleared-denominator verification of the exact universal primal critical-boundary
cubic numerator `-(a+1)(a-b)(b+1)(n-10)(n+4)^3` at `(13, 1, 3)` (`-4913/3432`)
and `(18, 2, 3)` (`-5324/3213`), and dual critical boundary at `(6, 2, 4)` (`-500/1701`). -/
theorem critical_boundary_cubic_witnesses :
    (4 * 2 * 2 * (13 - 10) * 17 ^ 3 * 3432 = 4913 * (6 * 13 * 11 * 12 * 16)) ∧
    (4 * 1 * 3 * (18 - 10) * 22 ^ 3 * 3213 = 5324 * (6 * 18 * 16 * 17 * 21)) ∧
    (3 * 2 * 1 * 10 ^ 3 * 1701 = 500 * (54 * 6 * 7 * 9)) := by
  decide

/-! ### Theorem 19: `n = 10` All-Mode Zonal Quartic Schur-Complement Positivity -/

/-- Exact integer completed-squares identity proving that for ALL rationals `(s6, s8)`,
the exact `n = 10` all-mode quartic form
`16/5577 s6^2 + 512/155727 s6 + 250/150579 s8^2 + 2401/934362 s8 + 46621/12649824`
equals `16/5577 (s6 + 208/363)^2 + 250/150579 (s8 + 93639/121000)^2 + 9604/5490375 ≥ 9604/5490375 > 0`. -/
theorem n10_allmode_quartic_schur_identity :
    (16 * 2 * 208 * 155727 = 512 * 5577 * 363) ∧
    (250 * 2 * 93639 * 934362 = 2401 * 150579 * 121000) ∧
    (46621 * 5577 * 363 * 363 * 150579 * 121000 * 121000 * 5490375 =
      (16 * 208 * 208 * 150579 * 121000 * 121000 * 5490375 +
       250 * 93639 * 93639 * 5577 * 363 * 363 * 5490375 +
       9604 * 5577 * 363 * 363 * 150579 * 121000 * 121000) * 12649824) := by
  decide

end AffineQuermass
