import Mathlib

namespace ShallitHankel
abbrev Mat := Matrix (Fin 20) (Fin 20) ℤ
def word : Array ℤ := #[-1, -1, 1, 1, 1, -1, -1, -1, 1, -1, 1, 0, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, -1, -1, -1, 1, 1, 1, -1, 1, -1, 0, -1, -1, -1, -1, 1, -1, -1]
def witness : Mat := fun i j => word[i.val+j.val]!

set_option synthInstance.maxHeartbeats 4000000
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem ternary : ∀ i j : Fin 20, witness i j = -1 ∨ witness i j = 0 ∨ witness i j = 1 := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide
theorem hankel {i j k l : Fin 20} (h : i.val+j.val = k.val+l.val) :
    witness i j = witness k l := by simp only [witness, h]
theorem has_zero : witness 0 11 = 0 := by decide

set_option maxHeartbeats 0
set_option maxRecDepth 50000
private def perm : Equiv.Perm (Fin 20) := ((Equiv.swap (3 : Fin 20) 11).trans (Equiv.refl (Fin 20)))
private def reordered := witness.submatrix perm perm
private def lowerRows : Array (Array ℤ) := #[
  #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, -1, -1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 1, -1, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 1, 1, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-2, 0, 1, 2, 1, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[30, -20, 21, -6, -7, 2, -14, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[336, 141, 133, -38, 126, 110, -332, 296, 292, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[188, 348, 63, -18, 276, 254, -388, -4, 333, 274, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-10814, -8649, -3024, 2654, -6088, -3242, 13254, -8758, -13299, -2412, 1790, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[79, -93, 9, 27, -67, -61, 101, 15, 0, -49, -93, 143, 0, 0, 0, 0, 0, 0, 0, 0],
  #[19, 5, -15, -5, 7, -17, 5, 17, 7, -13, -15, 13, 19, 0, 0, 0, 0, 0, 0, 0],
  #[62, 42, -44, -38, 40, -52, -2, 64, 44, -34, -62, 26, 57, 19, 0, 0, 0, 0, 0, 0],
  #[38, -12, -20, 4, -8, -22, 22, 16, 2, -22, -20, 38, 30, -11, 9, 0, 0, 0, 0, 0],
  #[-6, 4, 0, 2, 6, 4, -4, -2, -4, 4, 0, -6, -5, 7, -3, 5, 0, 0, 0, 0],
  #[-2, 0, 0, 2, 2, 4, 0, -2, -4, 0, 0, -2, -1, 3, 1, 3, 2, 0, 0, 0],
  #[-2, 0, 0, 0, 0, 2, 2, 0, -2, -2, 0, -2, 0, 1, 1, 2, 2, 2, 0, 0],
  #[2, -2, 0, 2, 0, 0, -2, 0, 0, 2, -2, 2, -1, 1, 0, 0, 0, -2, 2, 0],
  #[1, -1, -1, 1, 1, 1, -1, -1, -1, 1, -1, 1, 0, 1, 1, 1, 1, -1, 1, 1]]
private def lower : Mat := fun i j => ((lowerRows)[i.val]!)[j.val]!
private def upperRows : Array (Array ℤ) := #[
  #[-1, -1, 1, 0, 1, -1, -1, -1, 1, -1, 1, 1, 1, 1, 1, 1, -1, 1, 1, -1],
  #[0, 2, 0, 1, -2, 0, 0, 2, -2, 2, -1, 0, 0, 0, 0, -2, 2, 0, -2, 2],
  #[0, 0, 2, 1, 0, -2, 0, -2, 2, -1, 2, 0, 2, 2, 0, 2, 0, 0, 2, 0],
  #[0, 0, 0, -4, 4, 0, 2, 2, -2, 1, 1, 2, -4, -4, 2, 2, 0, -2, 2, -4],
  #[0, 0, 0, 0, 4, -4, 2, 4, -2, 5, 3, 2, -4, 0, 6, -2, 4, 2, -2, -4],
  #[0, 0, 0, 0, 0, -4, 4, 4, 2, 7, 7, 2, 0, 4, 2, 2, 8, -2, -2, -4],
  #[0, 0, 0, 0, 0, 0, 8, 7, 2, 9, 2, -2, 0, -2, 0, 4, 6, -8, -4, 0],
  #[0, 0, 0, 0, 0, 0, 0, -73, 74, -91, 70, 22, 16, 62, -24, 44, -42, -16, 100, -16],
  #[0, 0, 0, 0, 0, 0, 0, 0, 274, -333, 1587, 918, 296, 1804, -6, -646, -120, 726, 974, -4],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 895, 1206, 1091, 818, 1590, -522, -1128, 1068, 1512, 346, -622],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -51623, -33573, -17784, -69160, 1786, 39824, 646, -40356, -32718, 1216],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -361, 247, -247, 399, 399, -665, -171, 437, -133],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -19, 57, 133, -19, -133, 57, 19, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 342, 418, -228, -380, 228, 57, 19],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 190, 114, -266, 57, 57, -38],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -38, 57, -19, -19, -19],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, -19, -19, -19],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -19, -19, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, -19],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -19]]
private def upper : Mat := fun i j => ((upperRows)[i.val]!)[j.val]!

private theorem multiply : lower * reordered = upper := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> decide

private theorem det_lower : lower.det = ∏ i, lower i i := by
  apply Matrix.det_of_isLowerTriangular
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | decide | exact False.elim (by revert hij; decide)
private theorem det_upper : upper.det = ∏ i, upper i i := by
  apply Matrix.det_of_isUpperTriangular
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | decide | exact False.elim (by revert hij; decide)

theorem determinant : witness.det = 6131066257801 := by
  have eq := congrArg Matrix.det multiply
  rw [Matrix.det_mul, det_lower, det_upper] at eq
  have same : reordered.det = witness.det := Matrix.det_submatrix_equiv_self perm _
  rw [same] at eq
  have dl : (∏ i, lower i i) = 681352965859737600 := by decide
  have du : (∏ i, upper i i) = 4177420178635273919887813017600 := by decide
  rw [dl,du] at eq
  omega

theorem gram : ∀ i j : Fin 20, (witness * witness.transpose) i j = (if i = j then 19 else 0) := by decide
#print axioms determinant
#print axioms gram
end ShallitHankel
