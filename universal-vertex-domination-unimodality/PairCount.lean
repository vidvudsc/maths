import Std

namespace UniversalVertex

/-- Summation with multiplicity over a finite list of sites. -/
def total {α : Type} (xs : List α) (f : α → Nat) : Nat := (xs.map f).sum

private theorem total_le {α : Type} (xs : List α) {f g : α → Nat}
    (h : ∀ x, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih => exact Nat.add_le_add (h a) ih

private theorem total_add {α : Type} (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem total_const {α : Type} (xs : List α) :
    total xs (fun _ => 0) = 0 := by induction xs <;> simp_all [total]

private theorem total_scale {α : Type} (xs : List α) (f : α → Nat) (s : Nat) :
    total xs (fun x => f x * s) = total xs f * s := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Nat.add_mul]

private theorem swap {α : Type} (xs ys : List α) (f : α → α → Nat) :
    total xs (fun x => total ys (f x)) =
    total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => simpa [total, total_const] using (total_const ys).symm
  | cons a xs ih =>
    change total ys (f a) + total xs (fun x => total ys (f x)) =
      total ys (fun y => f a y + total xs (fun x => f x y))
    rw [total_add, ih]

/-- An undirected relation on the remaining sites, with every edge incident to
a member of E and at most s possible partners for any member of E. The statement
counts ordered edges, as in the denominator of the two-addition experiment. -/
theorem ordered_pairs {α : Type} (sites : List α) (E : α → Bool)
    (edge : α → α → Bool) (s : Nat)
    (symmetric : ∀ i j, edge i j = edge j i)
    (cover : ∀ i j, edge i j = true → E i = true ∨ E j = true)
    (degree : ∀ i, E i = true → total sites (fun j => (edge i j).toNat) ≤ s) :
    total sites (fun i => total sites (fun j => (edge i j).toNat)) ≤
      2 * total sites (fun i => (E i).toNat) * s := by
  let oriented := fun i j => if E i then (edge i j).toNat else 0
  have split : ∀ i j, (edge i j).toNat ≤ oriented i j + oriented j i := by
    intro i j
    cases h : edge i j with
    | false => simp
    | true =>
      rcases cover i j h with hi | hj
      · simp [oriented, hi, h]
      · simp [oriented, hj, ← symmetric i j, h]
  have incidence : total sites (fun i => total sites (oriented i)) ≤
      total sites (fun i => (E i).toNat) * s := by
    rw [← total_scale]
    apply total_le
    intro i
    cases h : E i with
    | false => simp [oriented, h, total_const]
    | true => simpa [oriented, h] using degree i h
  calc
    _ ≤ total sites (fun i => total sites (fun j => oriented i j + oriented j i)) :=
      total_le sites (fun i => total_le sites (split i))
    _ = total sites (fun i => total sites (oriented i)) +
        total sites (fun i => total sites (fun j => oriented j i)) := by
      simp only [total_add]
    _ ≤ 2 * total sites (fun i => (E i).toNat) * s := by
      rw [← swap sites sites oriented]
      rw [Nat.mul_assoc, Nat.two_mul]
      exact Nat.add_le_add incidence incidence

/-- Clearing denominators in the order 2h inequality for h ≥ 9. -/
theorem large_order (h : Int) (hh : 9 ≤ h) :
    8 * (2*h-3) + 3*h*(h-3) ≤ (2*h+1)*(2*h-3) := by
  have h₀ : 0 ≤ h-9 := by omega
  have h₁ := Int.mul_nonneg h₀ h₀
  grind

/-- The three-site contribution at small even orders. -/
theorem small_order (h : Int) (hl : 3 ≤ h) (hu : h ≤ 8) :
    9*h*(h-2) ≤ (2*h+1)*(2*(2*h-3)) := by
  have h₀ : 0 ≤ h-3 := by omega
  have h₁ : 0 ≤ 8-h := by omega
  have h₂ := Int.mul_nonneg h₀ h₁
  grind

end UniversalVertex
