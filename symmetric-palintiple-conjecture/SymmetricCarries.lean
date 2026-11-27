import Mathlib.Tactic
import Mathlib.RingTheory.Polynomial.Content

namespace SymmetricPalintiples
open Polynomial

private noncomputable def multiplier (b n : ℤ) : ℤ[X] :=
  C b - C (n+1)*X + C (n*b)*X*X

/-- Holt's Conjecture 1, from the schoolbook columns and the symmetry of the
carry list. The coefficient of c at j is the carry entering position j. -/
theorem symmetric_carries (b n : ℤ) (hn : 1 < n) (k : ℕ) (d : ℕ → ℤ) (c : ℤ[X])
    (initial : c.coeff 0 = 0)
    (outside : ∀ i, k < i → c.coeff i = 0)
    (symmCarry : ∀ j ≤ k, c.coeff (k-j) = c.coeff j)
    (column : ∀ j ≤ k, n*d (k-j) + c.coeff j = d j + b*c.coeff (j+1)) :
    ∀ j, n-1 ∣ c.coeff j := by
  have last : c.coeff k = 0 := by simpa [initial] using symmCarry 0 (Nat.zero_le k)
  have beyond : ∀ i, k ≤ i → c.coeff i = 0 := by
    intro i hi
    rcases hi.eq_or_lt with rfl | h
    · exact last
    · exact outside _ h
  let F := multiplier b n
  have repr : F*c = C b*c - (C (n+1)*c)*X + ((C (n*b)*c)*X)*X := by
    dsimp [F, multiplier]; ring
  have product : C ((n+1)*(n-1)) ∣ F*c := by
    apply (C_dvd_iff_dvd_coeff ..).2
    intro i
    rw [repr]
    cases i with
    | zero => simp [coeff_add, coeff_sub, coeff_C_mul, initial]
    | succ t =>
      simp only [coeff_add, coeff_sub, coeff_mul_X, coeff_C_mul]
      cases t with
      | zero =>
        simp only [initial, mul_zero, sub_zero, coeff_mul_X_zero, add_zero]
        use d 0
        have h := column 0 (Nat.zero_le k)
        have h' := column k (le_refl k)
        simp only [Nat.sub_zero, initial, add_zero] at h
        simp only [Nat.sub_self, last, add_zero, outside _ (Nat.lt_succ_self k),
          mul_zero, add_zero] at h'
        linear_combination -h - n*h'
      | succ j =>
        rw [coeff_mul_X, coeff_C_mul]
        by_cases hj : j+1 ≤ k
        · use d (j+1)
          have h := column (j+1) hj
          have h' := column (k-(j+1)) (Nat.sub_le ..)
          rw [show k-(k-(j+1)) = j+1 by omega, symmCarry _ hj,
            show k-(j+1)+1 = k-j by omega, symmCarry j (by omega)] at h'
          linear_combination -h - n*h'
        · simp [beyond j (by omega), beyond (j+1) (by omega),
                beyond (j+2) (by omega)]
  have mid : F.coeff 1 = -(n+1) := by
    simp only [F, multiplier, coeff_sub, coeff_add, coeff_C, coeff_mul_X,
      coeff_mul_X_zero, if_false, if_true, Nat.one_ne_zero, reduceCtorEq]
    ring
  have divisor : F.content ∣ n+1 := by
    have h := content_dvd_coeff (p := F) 1
    rwa [mid, dvd_neg] at h
  have h := dvd_content_iff_C_dvd.mpr product
  rw [content_mul] at h
  have hh := h.trans (mul_dvd_mul divisor (dvd_refl c.content))
  have hc := Int.dvd_of_mul_dvd_mul_left (show n+1 ≠ 0 by omega) hh
  exact fun j => hc.trans (content_dvd_coeff j)

/-- For a nonzero last digit and the usual carry bound, the base is also forced. -/
theorem base_eq (b n : ℤ) (hn : 1 < n) (k : ℕ) (d : ℕ → ℤ) (c : ℤ[X])
    (initial : c.coeff 0 = 0) (outside : ∀ i, k < i → c.coeff i = 0)
    (symmCarry : ∀ j ≤ k, c.coeff (k-j) = c.coeff j)
    (column : ∀ j ≤ k, n*d (k-j) + c.coeff j = d j + b*c.coeff (j+1))
    (digit : 0 < d 0) (lo : 0 ≤ c.coeff 1) (hi : c.coeff 1 ≤ n-1) :
    b = (n+1)*d 0 := by
  have h := column 0 (Nat.zero_le k)
  have h' := column k (le_refl k)
  have last : c.coeff k = 0 := by simpa [initial] using symmCarry 0 (Nat.zero_le k)
  simp only [Nat.sub_zero, initial, add_zero] at h
  simp only [Nat.sub_self, last, add_zero, outside _ (Nat.lt_succ_self k), mul_zero,
    add_zero] at h'
  have eqn : b*c.coeff 1 = (n-1)*(n+1)*d 0 := by linear_combination -h - n*h'
  have pos : 0 < (n-1)*(n+1)*d 0 := by
    have : 0 < n-1 := by omega
    have : 0 < n+1 := by omega
    positivity
  have cp : 0 < c.coeff 1 := by
    by_contra! bad
    rw [show c.coeff 1 = 0 by omega, mul_zero] at eqn
    omega
  have lower := Int.le_of_dvd cp (symmetric_carries b n hn k d c initial outside symmCarry column 1)
  rw [show c.coeff 1 = n-1 by omega] at eqn
  have hz : (b-(n+1)*d 0)*(n-1) = 0 := by linear_combination eqn
  rcases mul_eq_zero.mp hz with hzero | hzero <;> omega

#print axioms symmetric_carries
#print axioms base_eq
end SymmetricPalintiples
