import Std

namespace GapComparison

abbrev Matrix := Nat → Nat → Int

def total (xs : List Nat) (f : Nat → Int) : Int :=
  (xs.map f).sum

theorem total_nonneg {xs : List Nat} {f : Nat → Int}
    (h : ∀ i ∈ xs, 0 ≤ f i) : 0 ≤ total xs f := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    exact Int.add_nonneg (h a (by simp)) (ih (fun i hi => h i (by simp [hi])))

def minor (A : Matrix) (a b p q : Nat) : Int :=
  A a p * A b q - A a q * A b p

def TP2 (A : Matrix) := ∀ a b p q, a ≤ b → p ≤ q → 0 ≤ minor A a b p q

def compose (xs : List Nat) (A B : Matrix) : Matrix :=
  fun a p => total xs (fun i => A a i * B i p)

private theorem cross_nonneg {A B : Matrix} (hA : TP2 A) (hB : TP2 B)
    {a b p q : Nat} (hab : a ≤ b) (hpq : p ≤ q) (i j : Nat) :
    0 ≤ minor A a b i j * minor B i j p q := by
  if hij : i ≤ j then
    exact Int.mul_nonneg (hA _ _ _ _ hab hij) (hB _ _ _ _ hij hpq)
  else
    have hji : j ≤ i := by omega
    have h := Int.mul_nonneg (hA _ _ _ _ hab hji) (hB _ _ _ _ hji hpq)
    simp only [minor] at h ⊢
    grind

private theorem split_minor (xs : List Nat) (A B : Matrix) (a b p q i : Nat) :
    minor (compose (i :: xs) A B) a b p q =
    minor (compose xs A B) a b p q +
      total xs (fun j => minor A a b i j * minor B i j p q) := by
  have cross :
      A a i * B i p * compose xs A B b q +
      A b i * B i q * compose xs A B a p -
      A a i * B i q * compose xs A B b p -
      A b i * B i p * compose xs A B a q =
      total xs (fun j => minor A a b i j * minor B i j p q) := by
    induction xs with
    | nil => simp [total, compose]
    | cons j xs ih =>
      simp only [compose, total, List.map_cons, List.sum_cons, minor] at ih ⊢
      grind
  simp only [minor, compose, total, List.map_cons, List.sum_cons] at cross ⊢
  grind

theorem compose_tp2 (xs : List Nat) {A B : Matrix} (hA : TP2 A) (hB : TP2 B) :
    TP2 (compose xs A B) := by
  induction xs with
  | nil => intro a b p q hab hpq; simp [minor, compose, total]
  | cons i xs ih =>
    intro a b p q hab hpq
    rw [split_minor]
    exact Int.add_nonneg (ih _ _ _ _ hab hpq)
      (total_nonneg (fun j _ => cross_nonneg hA hB hab hpq i j))

/-- One gap takes the running total forward by between one and cap. -/
def gap (cap : Nat) : Matrix :=
  fun i j => if i < j ∧ j ≤ i + cap then 1 else 0

theorem gap_tp2 (cap : Nat) : TP2 (gap cap) := by
  intro a b p q hab hpq
  simp only [minor, gap]
  split <;> split <;> split <;> split <;> omega

def identity : Matrix := fun i j => if i = j then 1 else 0

theorem identity_tp2 : TP2 identity := by
  intro a b p q hab hpq
  simp only [identity, minor]
  split <;> split <;> split <;> split <;> omega

def paths (sites : List Nat) : List Nat → Matrix
  | [] => identity
  | cap :: caps => compose sites (gap cap) (paths sites caps)

theorem paths_tp2 (sites caps : List Nat) : TP2 (paths sites caps) := by
  induction caps with
  | nil => exact identity_tp2
  | cons cap caps ih => exact compose_tp2 sites (gap_tp2 cap) ih

/-- For an appended gap, compare the new low-score weight times the old high-score
weight with the old low-score weight times the new high-score weight. -/
theorem append_minor (sites caps : List Nat) (N cap u v : Nat) (huv : u ≤ v)
    (hsites : ∀ j ∈ sites, j ≤ N) :
    0 ≤ compose sites (paths sites caps) (gap cap) u N * paths sites caps v N -
      paths sites caps u N * compose sites (paths sites caps) (gap cap) v N := by
  let B := paths sites caps
  have expansion (xs : List Nat) :
      compose xs B (gap cap) u N * B v N - B u N * compose xs B (gap cap) v N =
      total xs (fun j => gap cap j N * minor B u v j N) := by
    induction xs with
    | nil => simp [compose, total]
    | cons j xs ih =>
      simp only [minor, compose, total, List.sum_cons, List.map_cons] at ih ⊢
      grind
  change 0 ≤ compose sites B (gap cap) u N * B v N - B u N * compose sites B (gap cap) v N
  rw [expansion]
  apply total_nonneg
  intro j hj
  have hg : 0 ≤ gap cap j N := by simp [gap]; split <;> decide
  exact Int.mul_nonneg hg (paths_tp2 sites caps u v j N huv (hsites j hj))

/-- Expanding a difference of products against a list of weights. -/
private theorem total_cross (xs : List Nat) (f g : Nat → Int) (a b : Int) :
    a * total xs f - b * total xs g = total xs (fun j => a * f j - b * g j) := by
  induction xs with
  | nil => simp [total]
  | cons j xs ih => simp only [total, List.sum_cons, List.map_cons] at ih ⊢; grind

/-- We sum the pointwise comparison on opposite sides of any threshold.
The common mass of the marked pair at score s is A s. The displayed cross
product is precisely the comparison of lower-tail probabilities once the
two totals are positive. -/
theorem append_threshold (sites caps low high : List Nat) (N cap : Nat)
    (A : Nat → Int) (hA : ∀ s, 0 ≤ A s) (hsites : ∀ j ∈ sites, j ≤ N)
    (ordered : ∀ u ∈ low, ∀ v ∈ high, u ≤ v) :
    let old := fun s => A s * paths sites caps s N
    let new := fun s => A s * compose sites (paths sites caps) (gap cap) s N
    total low old * (total low new + total high new) ≤
      total low new * (total low old + total high old) := by
  dsimp only
  let old := fun s => A s * paths sites caps s N
  let new := fun s => A s * compose sites (paths sites caps) (gap cap) s N
  have point (u v : Nat) (h : u ≤ v) : 0 ≤ new u * old v - old u * new v := by
    have nonneg := Int.mul_nonneg (Int.mul_nonneg (hA u) (hA v))
      (append_minor sites caps N cap u v h hsites)
    dsimp [old, new]
    grind
  have row (u : Nat) (hu : u ∈ low) :
      0 ≤ new u * total high old - old u * total high new := by
    rw [total_cross]
    exact total_nonneg (fun v hv => point u v (ordered u hu v hv))
  have allRows : 0 ≤ total high old * total low new - total high new * total low old := by
    rw [total_cross]
    exact total_nonneg (fun u hu => by simpa only [Int.mul_comm] using row u hu)
  change total low old * (total low new + total high new) ≤
    total low new * (total low old + total high old)
  grind

end GapComparison
