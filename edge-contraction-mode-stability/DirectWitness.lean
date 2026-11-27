import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Exact verification of the coefficients of the rooted-tree polynomials.
    Lean 4.19.0, mathlib v4.19.0. -/
namespace EdgeContraction

open Polynomial

-- Entries are contributions with the root absent and present, in that order.
def branch {S : Type*} [CommSemiring S] (x : S) (d : ℕ) (v : S × S) : S × S :=
  ((v.1 + v.2)^d, x * v.1^d)

def rootStates {S : Type*} [CommSemiring S] (x : S) : S × S :=
  branch x 15 (branch x 149 (branch x 6 (1, x)))

def before {S : Type*} [CommSemiring S] (x : S) : S :=
  let v := rootStates x
  (1 + x)*v.1 + v.2

def after {S : Type*} [CommSemiring S] (x : S) : S :=
  let v := rootStates x
  v.1 + v.2

theorem eval_before (x : ℕ) : (before (X : ℕ[X])).eval x = before x := by
  simp [before, rootStates, branch]
theorem eval_after (x : ℕ) : (after (X : ℕ[X])).eval x = after x := by
  simp [after, rootStates, branch]

def digit (b z k : ℕ) := z / b^k % b

private theorem eval_tail (p : ℕ[X]) (b : ℕ) :
    p.eval b = p.coeff 0 + b * p.divX.eval b := by
  simpa [add_comm] using (congrArg (eval b) (X_mul_divX_add p)).symm

-- No carries: the evaluation at one bounds every coefficient, including in each tail.
theorem digit_eval (p : ℕ[X]) (b k : ℕ) (h : p.eval 1 < b) :
    digit b (p.eval b) k = p.coeff k := by
  induction k generalizing p with
  | zero =>
    have h₀ := eval_tail p 1
    simp only [one_mul] at h₀
    simp [digit, eval_tail p b, Nat.mod_eq_of_lt (show p.coeff 0 < b by omega)]
  | succ k ih =>
    have h₀ := eval_tail p 1
    simp only [one_mul] at h₀
    have hb : 0 < b := by omega
    have hq : p.eval b / b = p.divX.eval b := by
      rw [eval_tail, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (by omega), zero_add]
    rw [← coeff_divX, ← ih p.divX (by omega)]
    simp only [digit, pow_succ', ← Nat.div_div_eq_div_mul, hq]

-- Split at the midpoint so each digit is read with logarithmic copying overhead.
def checkBlock (b target value : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, start, z => if start = target then z % b == value else z % b < value
  | d+1, start, z =>
    let half := 2^d
    let split := b^half
    checkBlock b target value d start (z % split) &&
      checkBlock b target value d (start + half) (z / split)

theorem checkBlock_sound {b target value d start z k : ℕ}
    (pass : checkBlock b target value d start z = true) (hk : k < 2^d) :
    if start+k = target then digit b z k = value else digit b z k < value := by
  induction d generalizing start z k with
  | zero =>
    have : k = 0 := by simpa using hk
    subst k
    simp only [checkBlock] at pass
    simpa [digit, apply_ite] using pass
  | succ d ih =>
    simp only [checkBlock, Bool.and_eq_true] at pass
    by_cases small : k < 2^d
    · have h := ih pass.1 small
      have eqn : digit b (z % b^(2^d)) k = digit b z k := by
        unfold digit
        have hd : b^(k+1) ∣ b^(2^d) := pow_dvd_pow b small
        rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self z,
          ← pow_succ, Nat.mod_mod_of_dvd _ hd]
      rwa [eqn] at h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt small)
      have hj : j < 2^d := by rw [pow_succ] at hk; omega
      have h := ih pass.2 hj
      simpa only [digit, Nat.div_div_eq_div_mul, pow_add, Nat.add_assoc] using h

def base : ℕ := 2^15664

def passes (z target : ℕ) : Bool :=
  z < base^(2^14) && 0 < digit base z target &&
    checkBlock base target (digit base z target) 14 0 z

def UniquePeak (p : ℕ[X]) (k : ℕ) := ∀ j, j ≠ k → p.coeff j < p.coeff k

theorem verify_peak (p : ℕ[X]) (z k : ℕ) (hz : p.eval base = z)
    (h₁ : p.eval 1 < base) (test : passes z k = true) : UniquePeak p k := by
  have h := test
  simp only [passes, Bool.and_eq_true, decide_eq_true_eq] at h
  intro j hj
  rw [← digit_eval p base j h₁, ← digit_eval p base k h₁, hz]
  by_cases small : j < 2^14
  · have hj' := checkBlock_sound h.2 small
    simpa [hj] using hj'
  · have upper : z < base^j :=
      lt_of_lt_of_le h.1.1 (Nat.pow_le_pow_right (by unfold base; positivity : 0 < base) (by omega))
    simpa [digit, Nat.div_eq_of_lt upper] using h.1.2

set_option exponentiation.threshold 300000000
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem before_peak : UniquePeak (before (X : ℕ[X])) 6644 :=
  verify_peak _ _ _ (eval_before base) (by rw [eval_before]; decide)
    (by decide +kernel)

theorem after_peak : UniquePeak (after (X : ℕ[X])) 6642 :=
  verify_peak _ _ _ (eval_after base) (by rw [eval_after]; decide)
    (by decide +kernel)

-- Finite classes of legal selections, graded by number of selected vertices.
structure Choices where
  carrier : Type
  listing : Fintype carrier
  size : carrier → ℕ

attribute [instance] Choices.listing

namespace Choices
noncomputable section
open scoped BigOperators
def gen (c : Choices) : ℕ[X] := ∑ s : c.carrier, X^(c.size s)

def count (c : Choices) (k : ℕ) : ℕ := (Finset.univ.filter (fun s : c.carrier => k = c.size s)).card

theorem coeff_gen (c : Choices) (k : ℕ) : c.gen.coeff k = c.count k := by
  simp [gen, count, finset_sum_coeff, coeff_X_pow]

def emptyChoice : Choices := ⟨Unit, inferInstance, fun _ => 0⟩

def mark (c : Choices) : Choices := { c with size := fun s => c.size s + 1 }

def either (a b : Choices) : Choices :=
  ⟨a.carrier ⊕ b.carrier, inferInstance, Sum.elim a.size b.size⟩

def copies (d : ℕ) (c : Choices) : Choices :=
  ⟨Fin d → c.carrier, Pi.instFintype, fun s => ∑ i, c.size (s i)⟩

@[simp] theorem gen_empty : emptyChoice.gen = 1 := by simp [gen, emptyChoice]
@[simp] theorem gen_mark (c : Choices) : (mark c).gen = X*c.gen := by
  simp [gen, mark, pow_succ', Finset.mul_sum]
@[simp] theorem gen_either (a b : Choices) : (either a b).gen = a.gen + b.gen := by
  simp [either, gen, Fintype.sum_sum_type]
@[simp] theorem gen_copies (d : ℕ) (c : Choices) : (copies d c).gen = c.gen^d := by
  simp [copies, gen, Fintype.sum_pow, Finset.prod_pow_eq_pow_sum]

-- A pair encodes selections with the root absent and present. A selected
-- new root forces every child root absent. The function on Fin d labels
-- each copy separately, including copies with identical shapes.
def node (d : ℕ) (c : Choices × Choices) : Choices × Choices :=
  (copies d (either c.1 c.2), mark (copies d c.1))

def rootedChoices : Choices × Choices :=
  node 15 (node 149 (node 6 (emptyChoice, mark emptyChoice)))

def contracted := either rootedChoices.1 rootedChoices.2
def original := either (either rootedChoices.1 (mark rootedChoices.1)) rootedChoices.2

theorem gen_contracted : contracted.gen = after (X : ℕ[X]) := by
  simp [contracted, rootedChoices, node, after, rootStates, branch]
theorem gen_original : original.gen = before (X : ℕ[X]) := by
  simp [original, rootedChoices, node, before, rootStates, branch, add_mul]

end
end Choices

/-- The two actual counts of admissible selections have distinct unique modes. -/
theorem counterexample :
    (∀ k, k ≠ 6644 → Choices.original.count k < Choices.original.count 6644) ∧
    (∀ k, k ≠ 6642 → Choices.contracted.count k < Choices.contracted.count 6642) := by
  simp_rw [← Choices.coeff_gen, Choices.gen_original, Choices.gen_contracted]
  exact ⟨before_peak, after_peak⟩

#print axioms counterexample

end EdgeContraction
