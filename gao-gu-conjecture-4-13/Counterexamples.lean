import Std

namespace MorseLinks

def weight (h : Nat) := (2 * h + 1)^2

/-- Total integer weight of nonnegative walks ending at h after t steps. -/
def walks : Nat → Nat → Nat
  | 0, h => if h = 0 then 1 else 0
  | t+1, 0 => walks t 1
  | t+1, h+1 => weight h * walks t h + walks t (h+2)

def links (n : Nat) := walks (2*n) 0
abbrev modulus := 9765625

def mandatory : Nat → Nat
  | 0 => 1
  | h+1 => weight h * mandatory h

theorem mandatory_dvd (t h : Nat) : mandatory h ∣ walks t h := by
  induction t generalizing h with
  | zero => cases h <;> simp [walks, mandatory]
  | succ t ih =>
    cases h with
    | zero => simp [mandatory]
    | succ h =>
      apply Nat.dvd_add
      · exact Nat.mul_dvd_mul_left _ (ih h)
      · apply Nat.dvd_trans _ (ih (h+2))
        exact Nat.dvd_mul_left _ _

theorem boundary (t : Nat) : walks t 18 % modulus = 0 := by
  apply Nat.mod_eq_zero_of_dvd
  exact Nat.dvd_trans (by decide : modulus ∣ mandatory 18) (mandatory_dvd t 18)

abbrev State := Vector Nat 18

def snapshot (t : Nat) : State := Vector.ofFn fun i => walks t i.val % modulus

def readHeight (v : State) (h : Nat) := if hh : h < 18 then v[h] else 0

def step (v : State) : State := Vector.ofFn fun i =>
  match i.val with
  | 0 => readHeight v 1
  | h+1 => (weight h * readHeight v h + readHeight v (h+2)) % modulus

theorem read_snapshot (t h : Nat) (hh : h ≤ 18) :
    readHeight (snapshot t) h = walks t h % modulus := by
  by_cases hi : h < 18
  · simp [readHeight, snapshot, hi]
  · have he : h = 18 := by omega
    subst h
    simp [readHeight, boundary]

theorem step_snapshot (t : Nat) : step (snapshot t) = snapshot (t+1) := by
  apply Vector.ext
  intro i hi
  simp only [step, snapshot, Vector.getElem_ofFn]
  cases i with
  | zero => exact read_snapshot t 1 (by decide)
  | succ h =>
    change (weight h * readHeight (snapshot t) h +
      readHeight (snapshot t) (h+2)) % modulus = (weight h * walks t h + walks t (h+2)) % modulus
    rw [read_snapshot _ _ (by omega), read_snapshot _ _ (by omega)]
    rw [Nat.add_mod, Nat.add_mod (weight h * walks t h)]
    simp [Nat.mul_mod]

def run : Nat → State → State
  | 0, v => v
  | t+1, v => run t (step v)

theorem run_snapshot (t s : Nat) : run t (snapshot s) = snapshot (s+t) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    simp only [run, step_snapshot, ih]
    congr 1
    omega

def witness := run 1570 (snapshot 0)

theorem initial : snapshot 1570 = witness := (run_snapshot 1570 0).symm

theorem first_residue : witness[0] = 7812500 := by native_decide
theorem repeat_state : run 312500 witness = witness := by native_decide

theorem family_snapshot (k : Nat) :
    snapshot (2 * (785 + 156250 * k)) = witness := by
  induction k with
  | zero => exact initial
  | succ k ih =>
    rw [show 2 * (785 + 156250 * (k+1)) = 2 * (785 + 156250 * k) + 312500 by omega,
      ← run_snapshot, ih, repeat_state]

theorem family_residue (k : Nat) : links (785 + 156250*k) % (5^10) = 4 * 5^9 := by
  have h := congrArg (fun v : State => v[0]) (family_snapshot k)
  simpa [links, snapshot, first_residue] using h

/-- For every natural representative of the prescribed 5-adic suffix, the
difference from the index is zero modulo 5^5 and nonzero modulo 5^6. -/
theorem suffix_comparison (k a : Nat) (ha : a % 15625 = 3910) :
    (785 + 156250*k) % (5^5) = a % (5^5) ∧
    (785 + 156250*k) % (5^6) ≠ a % (5^6) := by
  change (785 + 156250*k) % 3125 = a % 3125 ∧
    (785 + 156250*k) % 15625 ≠ a % 15625
  omega

/-- The paper predicts exponent eight at these odd indices, whereas exactly
nine factors of five divide the integer link count. -/
theorem family_counterexample (k a : Nat) (ha : a % 15625 = 3910) :
    let n := 785 + 156250*k
    4 ≤ n ∧ n % 2 = 1 ∧ n % (5^5) = a % (5^5) ∧ n % (5^6) ≠ a % (5^6) ∧
    5^9 ∣ links n ∧ ¬ 5^10 ∣ links n := by
  dsimp only
  obtain ⟨h₅, h₆⟩ := suffix_comparison k a ha
  refine ⟨by omega, by omega, h₅, h₆, ?_⟩
  have h := family_residue k
  change links _ % 9765625 = 7812500 at h
  change 1953125 ∣ links _ ∧ ¬ 9765625 ∣ links _
  omega

end MorseLinks
