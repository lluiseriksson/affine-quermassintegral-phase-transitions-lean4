/-!
# Basic Pochhammer & Spectral Eigenvalue Definitions (Pure Init, Zero Mathlib)

Exact natural-number representations of the spherical Radon eigenvalue
  mu_{n,k,2m} = ((n - k)/2)_m * (1/2)_m / ((k/2)_m * ((n - 1)/2)_m)
where every power of 2 cancels identically between numerator and denominator.
-/

namespace AffineQuermass

/-- Double-step rising factorial: `poch2 x m = prod_{j=0}^{m-1} (x + 2*j)`. -/
def poch2 (x : Nat) : Nat → Nat
  | 0 => 1
  | m + 1 => poch2 x m * (x + 2 * m)

/-- Exact numerator of `mu_{n,k,2m}` after cancelling `2^(2m)`. -/
def muNum (n k m : Nat) : Nat :=
  poch2 (n - k) m * poch2 1 m

/-- Exact denominator of `mu_{n,k,2m}` after cancelling `2^(2m)`. -/
def muDen (n k m : Nat) : Nat :=
  poch2 k m * poch2 (n - 1) m

theorem poch2_pos (x m : Nat) (hx : 0 < x) : 0 < poch2 x m := by
  induction m with
  | zero => simp [poch2]
  | succ m ih =>
    simp only [poch2]
    exact Nat.mul_pos ih (by omega)

theorem poch2_mono_left {x y : Nat} (hxy : x ≤ y) (m : Nat) : poch2 x m ≤ poch2 y m := by
  induction m with
  | zero => simp [poch2]
  | succ m ih =>
    simp only [poch2]
    exact Nat.mul_le_mul ih (by omega)

theorem muDen_pos (n k m : Nat) (hn : 2 ≤ n) (hk : 1 ≤ k) : 0 < muDen n k m := by
  unfold muDen
  exact Nat.mul_pos (poch2_pos k m (by omega)) (poch2_pos (n - 1) m (by omega))

theorem muNum_pos (n k m : Nat) (hkn : k < n) : 0 < muNum n k m := by
  unfold muNum
  exact Nat.mul_pos (poch2_pos (n - k) m (by omega)) (poch2_pos 1 m (by omega))

theorem muNum_top (n m : Nat) (hm : 1 ≤ m) : muNum n n m = 0 := by
  cases m with
  | zero => omega
  | succ m' =>
    clear hm
    unfold muNum
    have h0 : poch2 0 (m' + 1) = 0 := by
      induction m' with
      | zero => rfl
      | succ r ih =>
        change poch2 0 (r + 1) * (0 + 2 * (r + 1)) = 0
        rw [ih, Nat.zero_mul]
    rw [Nat.sub_self, h0, Nat.zero_mul]

theorem poch2_shift_step (x m : Nat) :
    poch2 x (m + 1) = x * poch2 (x + 2) m := by
  induction m with
  | zero => simp [poch2]
  | succ m ih =>
    change poch2 x (m + 1) * (x + 2 * (m + 1)) = x * (poch2 (x + 2) m * (x + 2 + 2 * m))
    rw [ih, Nat.mul_assoc]
    have h : x + 2 * (m + 1) = x + 2 + 2 * m := by omega
    rw [h]

end AffineQuermass
