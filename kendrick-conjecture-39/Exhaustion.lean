import Mathlib.Tactic

namespace Kendrick39

/-- From source (a,b) to target (c,d), using low and high digits l,h. -/
def Columns (g k a b c d l h : ℤ) : Prop :=
  k*l+b = h+g*d ∧ k*h+c = l+g*a

/-- Distinct outgoing targets have identical high carry and low carries
spaced by multiples of B. -/
theorem spacing {g k B a b c d l h c₀ d₀ l₀ h₀ : ℤ}
    (factor : k*k-1 = g*B) (hg : 0 < g) (hk : k ≤ g)
    (hc : 0 ≤ c ∧ c < k) (hc₀ : 0 ≤ c₀ ∧ c₀ < k)
    (e : Columns g k a b c d l h) (e₀ : Columns g k a b c₀ d₀ l₀ h₀) :
    c = c₀ ∧ d - d₀ = B*(h-h₀) := by
  obtain ⟨e1,e2⟩ := e
  obtain ⟨f1,f2⟩ := e₀
  let q := k*(d-d₀)-B*(l-l₀)
  have eqc : c-c₀ = g*q := by
    dsimp [q]
    linear_combination k*(e1-f1)+(e2-f2)-(l-l₀)*factor
  have hq : q = 0 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hneg | hpos
    · have := mul_nonneg (le_of_lt hg) (show 0 ≤ -1-q by omega)
      nlinarith [hc.1, hc₀.2]
    · have := mul_nonneg (le_of_lt hg) (show 0 ≤ q-1 by omega)
      nlinarith [hc.2, hc₀.1]
  rw [hq, mul_zero] at eqc
  have cc : c = c₀ := by omega
  refine ⟨cc, ?_⟩
  have hz : g*((d-d₀)-B*(h-h₀)) = 0 := by
    linear_combination -(e1-f1)-k*(e2-f2)+(h-h₀)*factor+k*(cc)
  rcases mul_eq_zero.mp hz with z | z <;> omega

theorem only_two_targets {g k B a b c d l h c₀ d₀ l₀ h₀ : ℤ}
    (factor : k*k-1 = g*B) (hg : 0 < g) (hk : k ≤ g) (hB : 0 < B)
    (limit : k ≤ 2*B) (hd : 0 ≤ d ∧ d < k) (seed : 0 ≤ d₀ ∧ d₀ < B)
    (hc : 0 ≤ c ∧ c < k) (hc₀ : 0 ≤ c₀ ∧ c₀ < k)
    (e : Columns g k a b c d l h) (e₀ : Columns g k a b c₀ d₀ l₀ h₀) :
    c = c₀ ∧ (d = d₀ ∨ d = d₀+B) := by
  obtain ⟨cc, diff⟩ := spacing factor hg hk hc hc₀ e e₀
  refine ⟨cc, ?_⟩
  have lower : 0 ≤ h-h₀ := by
    by_contra! neg
    have := mul_nonneg hB.le (show 0 ≤ -1-(h-h₀) by omega)
    nlinarith [hd.1, seed.2]
  have upper : h-h₀ ≤ 1 := by
    by_contra! large
    have := mul_nonneg hB.le (show 0 ≤ h-h₀-2 by omega)
    nlinarith [hd.2, seed.1]
  rcases (show h-h₀ = 0 ∨ h-h₀ = 1 by omega) with H | H <;> simp [H] at diff <;> omega

#print axioms only_two_targets
end Kendrick39
