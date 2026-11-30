import Mathlib

namespace AlcoverHankel

/-- A ternary entry, encoded by 0, 1 or 2. -/
def entry (x : Fin 3) : ℤ := x.val - 1

/-- A Hankel matrix has constant antidiagonals. -/
def hankel (a b c d e : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![a, b, c; b, c, d; c, d, e]

theorem ternary_bound (a b c d e : Fin 3) :
    -4 ≤ (hankel (entry a) (entry b) (entry c) (entry d) (entry e)).det := by
  rw [show (hankel (entry a) (entry b) (entry c) (entry d) (entry e)).det =
      entry a * entry c * entry e - entry a * entry d ^ 2 -
      entry b ^ 2 * entry e + 2 * entry b * entry c * entry d - entry c ^ 3 by
    simp [hankel, Matrix.det_fin_three]
    ring]
  have bound : ∀ a b c d e : Fin 3, -4 ≤
      entry a * entry c * entry e - entry a * entry d ^ 2 -
      entry b ^ 2 * entry e + 2 * entry b * entry c * entry d - entry c ^ 3 := by decide
  exact bound a b c d e

def witness : Matrix (Fin 3) (Fin 3) ℤ := hankel 0 (-1) 1 1 1

theorem disproof :
    witness 0 0 = 0 ∧ witness.det = -4 ∧
    (∀ i j, witness i j = -1 ∨ witness i j = 0 ∨ witness i j = 1) ∧
    (∀ i j k l : Fin 3, i.val + j.val = k.val + l.val → witness i j = witness k l) ∧
    (∀ M : Matrix (Fin 3) (Fin 3) ℤ,
      (∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1) →
      (∀ i j k l : Fin 3, i.val + j.val = k.val + l.val → M i j = M k l) →
      witness.det ≤ M.det) := by
  have hw : witness.det = -4 := by rw [Matrix.det_fin_three]; decide
  refine ⟨rfl, hw, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i j k l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide
  · intro M hm hh
    have encode (i j : Fin 3) : ∃ a : Fin 3, M i j = entry a := by
      rcases hm i j with h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
    obtain ⟨a, ha⟩ := encode 0 0
    obtain ⟨b, hb⟩ := encode 0 1
    obtain ⟨c, hc⟩ := encode 0 2
    obtain ⟨d, hd⟩ := encode 1 2
    obtain ⟨e, he⟩ := encode 2 2
    have hm' : M = hankel (entry a) (entry b) (entry c) (entry d) (entry e) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hankel]
      all_goals first | assumption | exact (hh _ _ _ _ (by decide)).trans hb
                        | exact (hh _ _ _ _ (by decide)).trans hc
                        | exact (hh _ _ _ _ (by decide)).trans hd
    rw [hw,hm']
    exact ternary_bound a b c d e

#print axioms disproof
end AlcoverHankel
