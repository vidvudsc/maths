import Mathlib

/-!
The definitions through `a` reproduce the Left to Solve statement at
commit 9a09e05bde57b827074deb21116f9f3bb4740ad2 (statement credit to
Sudharsan Rajendiran). The lemmas below certify the two individual
runs and identify the finite exclusion needed for the disproof.
-/

namespace OMA.S_oeis_a395533

/-- The length of row `n` of A237048 and A249223. -/
def rowLen (n : ℕ) : ℕ := (Nat.sqrt (8 * n + 1) - 1) / 2

/-- A237048(n, j). -/
def A237048 (n j : ℕ) : ℤ :=
  if j % 2 = 1 then (if j ∣ n then 1 else 0) else (if j ∣ n - j / 2 then 1 else 0)

/-- A249223(n, k): the width of SRS(n) at position k (alternating partial sum of A237048). -/
def T (n k : ℕ) : ℤ := ∑ j ∈ Finset.Icc 1 k, (-1) ^ (j + 1) * A237048 n j

/-- The number of maximal runs of nonzero widths in the left half of SRS(n). -/
def runs (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (rowLen n)).filter (fun k => T n k ≠ 0 ∧ (k = 1 ∨ T n (k - 1) = 0))).card

/-- A237271(n): the number of parts of SRS(n). -/
def parts (n : ℕ) : ℕ := 2 * runs n - (if T n (rowLen n) ≠ 0 then 1 else 0)

/-- k starts a run of exactly n consecutive SRS with an odd number of parts. -/
def IsStart (n k : ℕ) : Prop :=
  1 ≤ k ∧ (∀ i < n, Odd (parts (k + i))) ∧ (k = 1 ∨ Even (parts (k - 1))) ∧ Even (parts (k + n))

/-- A395533(n): the least such k. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | IsStart n k}

lemma width_one (n : ℕ) : T n 1 = 1 := by
  simp [T, A237048]

lemma odd_parts_iff {n : ℕ} (hn : 1 ≤ n) : Odd (parts n) ↔ T n (rowLen n) ≠ 0 := by
  have hs : 3 ≤ Nat.sqrt (8 * n + 1) := Nat.le_sqrt.mpr (by nlinarith)
  have hr : 1 ≤ rowLen n := by unfold rowLen; omega
  have hp : 0 < runs n := by
    apply Finset.card_pos.mpr
    exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide,hr⟩,
      by simp [width_one]⟩⟩
  unfold parts
  split_ifs with hw
  · constructor
    · exact fun _ => hw
    · exact fun _ => ⟨runs n - 1, by omega⟩
  · constructor
    · rintro ⟨j,hj⟩
      omega
    · exact fun h => (hw h).elim

/-- The local witness and the absence of earlier 13-runs suffice. -/
theorem counterexample_of_scan {b c : ℕ} (h14 : IsStart 14 b)
    (h13 : IsStart 13 c) (hno : ∀ k < b, ¬ IsStart 13 k) :
    ¬ (∀ n : ℕ, 2 ≤ n → a n < a (n + 1)) := by
  intro h
  have lower : b ≤ a 13 := by
    apply le_csInf ⟨c,h13⟩
    intro k hk
    exact le_of_not_gt (fun hlt => hno k hlt hk)
  have upper : a 14 ≤ b := Nat.sInf_le h14
  have bad := h 13 (by decide)
  change a 13 < a 14 at bad
  omega

open scoped Pointwise

def term (n j : ℕ) : ℤ :=
  if j % 2 = 1 then (if j ∣ n then 1 else 0)
  else if j ∣ n - j / 2 then -1 else 0

lemma term_eq (n j : ℕ) : (-1 : ℤ) ^ (j + 1) * A237048 n j = term n j := by
  rw [neg_one_pow_eq_ite]
  by_cases hj : j % 2 = 1
  · have he : Even (j+1) := Nat.even_iff.mpr (by omega)
    simp [A237048, term, hj, he]
  · have he : ¬ Even (j+1) := fun h => by have := Nat.even_iff.mp h; omega
    simp [A237048, term, hj, he]

lemma term_support {n j : ℕ} (hj : j ≤ n) (h : term n j ≠ 0) : j ∣ 2*n := by
  unfold term at h
  split at h
  · split at h
    · rename_i hd
      exact dvd_mul_of_dvd_right hd 2
    · contradiction
  · rename_i hpar
    split at h
    · rename_i hd
      obtain ⟨k,hk⟩ := hd
      refine ⟨2*k+1, ?_⟩
      rw [Nat.mul_add, Nat.mul_one]
      rw [show j * (2*k) = 2*(j*k) by ring]
      have he : 2*(j/2) = j := by omega
      omega
    · contradiction

def expanded : List ℕ → Finset ℕ
  | [] => {1}
  | p :: ps => {1,p} * expanded ps

lemma divisors_expand (ps : List ℕ) (h : ∀ p ∈ ps, Nat.Prime p) :
    ps.prod.divisors = expanded ps := by
  induction ps with
  | nil => simp [expanded]
  | cons p ps ih =>
    rw [List.prod_cons, Nat.divisors_mul, (h p (by simp)).divisors,
      ih (fun q hq => h q (by simp [hq]))]
    rfl

lemma width_from_factors {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (ps : List ℕ) (hp : ∀ p ∈ ps, Nat.Prime p) (hprod : ps.prod = 2*n) :
    T n k = ∑ j ∈ (expanded ps).filter (· ≤ k), term n j := by
  have equal : ((Finset.Icc 1 k).filter (· ∣ 2*n)) =
      ((2*n).divisors.filter (· ≤ k)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_,hjk⟩,hd⟩
      exact ⟨⟨hd,by omega⟩,hjk⟩
    · rintro ⟨⟨hd,_⟩,hjk⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega),hjk⟩,hd⟩
  rw [← divisors_expand ps hp,hprod,← equal]
  unfold T
  simp_rw [term_eq]
  symm
  apply Finset.sum_subset (Finset.filter_subset ..)
  intro j hj hnot
  by_contra hnon
  exact hnot (Finset.mem_filter.mpr ⟨hj,term_support ((Finset.mem_Icc.mp hj).2.trans hk) hnon⟩)


theorem width_5591723859 : T 5591723859 (rowLen 5591723859) = 0 := by
  have r : rowLen 5591723859 = 105751 := by decide +kernel
  rw [r, width_from_factors (by decide) (by decide) [2, 3, 3, 31, 1259, 15919] (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1) (by decide)]
  decide +kernel

theorem width_5591723860 : T 5591723860 (rowLen 5591723860) = 2 := by
  have r : rowLen 5591723860 = 105751 := by decide +kernel
  rw [r, width_from_factors (by decide) (by decide) [2, 2, 2, 5, 10093, 27701] (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1) (by decide)]
  decide +kernel

theorem width_5591723861 : T 5591723861 (rowLen 5591723861) = 2 := by
  have r : rowLen 5591723861 = 105751 := by decide +kernel
  rw [r, width_from_factors (by decide) (by decide) [2, 17, 73, 83, 54287] (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num1) (by decide)]
  decide +kernel

theorem width_5591723862 : T 5591723862 (rowLen 5591723862) = 2 := by
  have r : rowLen 5591723862 = 105751 := by decide +kernel
  rw [r, width_from_factors (by decide) (by decide) [2, 2, 3, 89, 181, 57853] (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1) (by decide)]
  decide +kernel

theorem width_5591723863 : T 5591723863 (rowLen 5591723863) = 2 := by
  have r : rowLen 5591723863 = 105751 := by decide +kernel
  rw [r, width_from_factors (by decide) (by decide) [2, 11, 5519, 92107] (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num1) (by decide)]
  decide +kernel

theorem width_5591723864 : T 5591723864 (rowLen 5591723864) = 4 := by
  have r : rowLen 5591723864 = 105751 := by decide +kernel
  rw [r, width_from_factors (by decide) (by decide) [2, 2, 2, 2, 19, 37, 809, 1229] (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1) (by decide)]
  decide +kernel

theorem width_5591723865 : T 5591723865 (rowLen 5591723865) = 2 := by
  have r : rowLen 5591723865 = 105751 := by decide +kernel
  rw [r, width_from_factors (by decide) (by decide) [2, 3, 5, 7, 13, 131, 31271] (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1) (by decide)]
  decide +kernel

theorem width_5591723866 : T 5591723866 (rowLen 5591723866) = 2 := by
  have r : rowLen 5591723866 = 105751 := by decide +kernel
  rw [r, width_from_factors (by decide) (by decide) [2, 2, 113, 113, 347, 631] (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1) (by decide)]
  decide +kernel

theorem width_5591723867 : T 5591723867 (rowLen 5591723867) = 2 := by
  have r : rowLen 5591723867 = 105751 := by decide +kernel
  rw [r, width_from_factors (by decide) (by decide) [2, 23, 2543, 95603] (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num1) (by decide)]
  decide +kernel

theorem width_5591723868 : T 5591723868 (rowLen 5591723868) = 2 := by
  have r : rowLen 5591723868 = 105751 := by decide +kernel
  rw [r, width_from_factors (by decide) (by decide) [2, 2, 2, 3, 3, 3, 3, 439, 39313] (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1) (by decide)]
  decide +kernel

theorem width_5591723869 : T 5591723869 (rowLen 5591723869) = 2 := by
  have r : rowLen 5591723869 = 105751 := by decide +kernel
  rw [r, width_from_factors (by decide) (by decide) [2, 41, 1913, 71293] (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num1) (by decide)]
  decide +kernel

theorem width_5591723870 : T 5591723870 (rowLen 5591723870) = 2 := by
  have r : rowLen 5591723870 = 105751 := by decide +kernel
  rw [r, width_from_factors (by decide) (by decide) [2, 2, 5, 43, 1979, 6571] (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1) (by decide)]
  decide +kernel

theorem width_5591723871 : T 5591723871 (rowLen 5591723871) = 2 := by
  have r : rowLen 5591723871 = 105751 := by decide +kernel
  rw [r, width_from_factors (by decide) (by decide) [2, 3, 109, 211, 81043] (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num1) (by decide)]
  decide +kernel

theorem width_5591723872 : T 5591723872 (rowLen 5591723872) = 4 := by
  have r : rowLen 5591723872 = 105751 := by decide +kernel
  rw [r, width_from_factors (by decide) (by decide) [2, 2, 2, 2, 2, 2, 7, 53, 449, 1049] (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1) (by decide)]
  decide +kernel

theorem width_5591723873 : T 5591723873 (rowLen 5591723873) = 2 := by
  have r : rowLen 5591723873 = 105751 := by decide +kernel
  rw [r, width_from_factors (by decide) (by decide) [2, 60017, 93169] (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num1) (by decide)]
  decide +kernel

theorem width_5591723874 : T 5591723874 (rowLen 5591723874) = 0 := by
  have r : rowLen 5591723874 = 105751 := by decide +kernel
  rw [r, width_from_factors (by decide) (by decide) [2, 2, 3, 11, 11, 7702099] (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1) (by decide)]
  decide +kernel

theorem width_11890646439 : T 11890646439 (rowLen 11890646439) = 0 := by
  have r : rowLen 11890646439 = 154211 := by decide +kernel
  rw [r, width_from_factors (by decide) (by decide) [2, 3, 7, 29, 19524871] (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num1) (by decide)]
  decide +kernel

theorem width_11890646440 : T 11890646440 (rowLen 11890646440) = 4 := by
  have r : rowLen 11890646440 = 154211 := by decide +kernel
  rw [r, width_from_factors (by decide) (by decide) [2, 2, 2, 2, 5, 31, 457, 20983] (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1) (by decide)]
  decide +kernel

theorem width_11890646441 : T 11890646441 (rowLen 11890646441) = 4 := by
  have r : rowLen 11890646441 = 154211 := by decide +kernel
  rw [r, width_from_factors (by decide) (by decide) [2, 89, 139, 881, 1091] (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num1) (by decide)]
  decide +kernel

theorem width_11890646442 : T 11890646442 (rowLen 11890646442) = 2 := by
  have r : rowLen 11890646442 = 154211 := by decide +kernel
  rw [r, width_from_factors (by decide) (by decide) [2, 2, 3, 3, 11213, 58913] (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1) (by decide)]
  decide +kernel

theorem width_11890646443 : T 11890646443 (rowLen 11890646443) = 2 := by
  have r : rowLen 11890646443 = 154211 := by decide +kernel
  rw [r, width_from_factors (by decide) (by decide) [2, 13, 19, 4421, 10889] (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num1) (by decide)]
  decide +kernel

theorem width_11890646444 : T 11890646444 (rowLen 11890646444) = 2 := by
  have r : rowLen 11890646444 = 154211 := by decide +kernel
  rw [r, width_from_factors (by decide) (by decide) [2, 2, 2, 23, 1093, 118249] (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1) (by decide)]
  decide +kernel

theorem width_11890646445 : T 11890646445 (rowLen 11890646445) = 4 := by
  have r : rowLen 11890646445 = 154211 := by decide +kernel
  rw [r, width_from_factors (by decide) (by decide) [2, 3, 5, 67, 439, 26951] (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1) (by decide)]
  decide +kernel

theorem width_11890646446 : T 11890646446 (rowLen 11890646446) = 2 := by
  have r : rowLen 11890646446 = 154211 := by decide +kernel
  rw [r, width_from_factors (by decide) (by decide) [2, 2, 7, 7, 821, 147787] (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1) (by decide)]
  decide +kernel

theorem width_11890646447 : T 11890646447 (rowLen 11890646447) = 2 := by
  have r : rowLen 11890646447 = 154211 := by decide +kernel
  rw [r, width_from_factors (by decide) (by decide) [2, 17, 41, 3217, 5303] (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num1) (by decide)]
  decide +kernel

theorem width_11890646448 : T 11890646448 (rowLen 11890646448) = 4 := by
  have r : rowLen 11890646448 = 154211 := by decide +kernel
  rw [r, width_from_factors (by decide) (by decide) [2, 2, 2, 2, 2, 3, 79, 97, 32327] (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1) (by decide)]
  decide +kernel

theorem width_11890646449 : T 11890646449 (rowLen 11890646449) = 2 := by
  have r : rowLen 11890646449 = 154211 := by decide +kernel
  rw [r, width_from_factors (by decide) (by decide) [2, 11, 13781, 78439] (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num1) (by decide)]
  decide +kernel

theorem width_11890646450 : T 11890646450 (rowLen 11890646450) = 2 := by
  have r : rowLen 11890646450 = 154211 := by decide +kernel
  rw [r, width_from_factors (by decide) (by decide) [2, 2, 5, 5, 2069, 114941] (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1) (by decide)]
  decide +kernel

theorem width_11890646451 : T 11890646451 (rowLen 11890646451) = 2 := by
  have r : rowLen 11890646451 = 154211 := by decide +kernel
  rw [r, width_from_factors (by decide) (by decide) [2, 3, 3, 3, 37, 2473, 4813] (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1) (by decide)]
  decide +kernel

theorem width_11890646452 : T 11890646452 (rowLen 11890646452) = 2 := by
  have r : rowLen 11890646452 = 154211 := by decide +kernel
  rw [r, width_from_factors (by decide) (by decide) [2, 2, 2, 20717, 143489] (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num1) (by decide)]
  decide +kernel

theorem width_11890646453 : T 11890646453 (rowLen 11890646453) = 0 := by
  have r : rowLen 11890646453 = 154211 := by decide +kernel
  rw [r, width_from_factors (by decide) (by decide) [2, 7, 151, 11249429] (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num1) (by decide)]
  decide +kernel


lemma even_of_zero {n : ℕ} (hn : 1 ≤ n) (h : T n (rowLen n) = 0) : Even (parts n) := by
  exact Nat.not_odd_iff_even.mp (fun ho => (odd_parts_iff hn).mp ho h)

theorem run_14 : IsStart 14 5591723860 := by
  refine ⟨by decide, ?_, Or.inr ?_, ?_⟩
  · intro i hi
    interval_cases i
    · change Odd (parts 5591723860)
      apply (odd_parts_iff (by decide)).mpr
      rw [width_5591723860]
      decide
    · change Odd (parts 5591723861)
      apply (odd_parts_iff (by decide)).mpr
      rw [width_5591723861]
      decide
    · change Odd (parts 5591723862)
      apply (odd_parts_iff (by decide)).mpr
      rw [width_5591723862]
      decide
    · change Odd (parts 5591723863)
      apply (odd_parts_iff (by decide)).mpr
      rw [width_5591723863]
      decide
    · change Odd (parts 5591723864)
      apply (odd_parts_iff (by decide)).mpr
      rw [width_5591723864]
      decide
    · change Odd (parts 5591723865)
      apply (odd_parts_iff (by decide)).mpr
      rw [width_5591723865]
      decide
    · change Odd (parts 5591723866)
      apply (odd_parts_iff (by decide)).mpr
      rw [width_5591723866]
      decide
    · change Odd (parts 5591723867)
      apply (odd_parts_iff (by decide)).mpr
      rw [width_5591723867]
      decide
    · change Odd (parts 5591723868)
      apply (odd_parts_iff (by decide)).mpr
      rw [width_5591723868]
      decide
    · change Odd (parts 5591723869)
      apply (odd_parts_iff (by decide)).mpr
      rw [width_5591723869]
      decide
    · change Odd (parts 5591723870)
      apply (odd_parts_iff (by decide)).mpr
      rw [width_5591723870]
      decide
    · change Odd (parts 5591723871)
      apply (odd_parts_iff (by decide)).mpr
      rw [width_5591723871]
      decide
    · change Odd (parts 5591723872)
      apply (odd_parts_iff (by decide)).mpr
      rw [width_5591723872]
      decide
    · change Odd (parts 5591723873)
      apply (odd_parts_iff (by decide)).mpr
      rw [width_5591723873]
      decide
  · exact even_of_zero (by decide) width_5591723859
  · exact even_of_zero (by decide) width_5591723874

#print axioms run_14

theorem run_13 : IsStart 13 11890646440 := by
  refine ⟨by decide, ?_, Or.inr ?_, ?_⟩
  · intro i hi
    interval_cases i
    · change Odd (parts 11890646440)
      apply (odd_parts_iff (by decide)).mpr
      rw [width_11890646440]
      decide
    · change Odd (parts 11890646441)
      apply (odd_parts_iff (by decide)).mpr
      rw [width_11890646441]
      decide
    · change Odd (parts 11890646442)
      apply (odd_parts_iff (by decide)).mpr
      rw [width_11890646442]
      decide
    · change Odd (parts 11890646443)
      apply (odd_parts_iff (by decide)).mpr
      rw [width_11890646443]
      decide
    · change Odd (parts 11890646444)
      apply (odd_parts_iff (by decide)).mpr
      rw [width_11890646444]
      decide
    · change Odd (parts 11890646445)
      apply (odd_parts_iff (by decide)).mpr
      rw [width_11890646445]
      decide
    · change Odd (parts 11890646446)
      apply (odd_parts_iff (by decide)).mpr
      rw [width_11890646446]
      decide
    · change Odd (parts 11890646447)
      apply (odd_parts_iff (by decide)).mpr
      rw [width_11890646447]
      decide
    · change Odd (parts 11890646448)
      apply (odd_parts_iff (by decide)).mpr
      rw [width_11890646448]
      decide
    · change Odd (parts 11890646449)
      apply (odd_parts_iff (by decide)).mpr
      rw [width_11890646449]
      decide
    · change Odd (parts 11890646450)
      apply (odd_parts_iff (by decide)).mpr
      rw [width_11890646450]
      decide
    · change Odd (parts 11890646451)
      apply (odd_parts_iff (by decide)).mpr
      rw [width_11890646451]
      decide
    · change Odd (parts 11890646452)
      apply (odd_parts_iff (by decide)).mpr
      rw [width_11890646452]
      decide
  · exact even_of_zero (by decide) width_11890646439
  · exact even_of_zero (by decide) width_11890646453

#print axioms run_13

theorem counterexample_of_no_earlier_run
    (h : ∀ k < 5591723860, ¬ IsStart 13 k) :
    ¬ (∀ n : ℕ, 2 ≤ n → a n < a (n + 1)) :=
  counterexample_of_scan run_14 run_13 h

#print axioms counterexample_of_no_earlier_run

end OMA.S_oeis_a395533
