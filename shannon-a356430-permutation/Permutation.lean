import Mathlib

/-!
# OEIS A356430: least unused number sharing a factor with the number of divisors of the previous term

Source: https://oeis.org/A356430
Credit: Sudharsan Rajendiran

A356430: a(1) = 1, a(2) = 2; for n > 2, a(n) is the smallest positive number not occurring
earlier that shares a factor with the number of divisors of a(n-1). The entry (Scott R. Shannon,
Aug 2022) conjectures that the sequence is a permutation of the positive integers, and states that
in the first 100000 terms the only fixed points are 1, 2 and 9 and it is likely no more exist.
We state both.

Conventions: sharing a factor means `1 < gcd`; the number of divisors of `x` is
`x.divisors.card`. `terms k` is the list of the first `k + 2` terms, newest first
(`terms 0 = [2, 1]`); `next l` is the least positive `m` not in `l` with
`1 < gcd m (number of divisors of l.head)` (it exists, since every term is at least `2` from
`a(2)` on, so its number of divisors is at least `2`). `a n` (offset 1) reads the `n`-th term;
`a 0` is junk and excluded from the statement.
-/

namespace OMA.S_oeis_a356430

/-- The next term after the list `l` of previous terms (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.headD 0).divisors.card}

/-- The first `k + 2` terms, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A356430(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

end OMA.S_oeis_a356430

/-!
Scott R. Shannon's permutation conjecture for A356430.
For a prime p that divides the divisor counts of infinitely many terms, the
greedy rule forces every multiple of p to occur. Such a prime exists: if
arbitrarily large prime terms occur then 2 works. Otherwise a common prime
factor larger than every visited prime is itself eligible, forcing the next
term to equal that missing prime. Prime powers transfer recurrence from one
prime to every prime. The finite-prefix lemmas are adapted from the A353989
proof in this repository.
-/

namespace DivisorRule
open OMA.S_oeis_a356430

private lemma gcd_gt_one {d x y : ℕ} (hd : 1 < d) (hx : d ∣ x) (hy : d ∣ y)
    (hpos : 0 < x) : 1 < x.gcd y :=
  hd.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hpos) (Nat.dvd_gcd hx hy))

private lemma shared_prime {x y : ℕ} (h : 1 < x.gcd y) :
    ∃ p, p.Prime ∧ p ∣ x ∧ p ∣ y := by
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (ne_of_gt h)
  exact ⟨p, hp, hpd.trans (Nat.gcd_dvd_left _ _), hpd.trans (Nat.gcd_dvd_right _ _)⟩

private noncomputable def value (k : ℕ) : ℕ := (terms k).headD 0

private lemma value_zero : value 0 = 2 := rfl

private lemma value_succ (k : ℕ) : value (k + 1) = next (terms k) := rfl

private lemma bounded_list (l : List ℕ) : ∃ B, ∀ x ∈ l, x ≤ B := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
      obtain ⟨B, hB⟩ := ih
      refine ⟨max a B, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le_max_left _ _
      · exact (hB x hx).trans (le_max_right _ _)

private lemma divisor_bound {v : ℕ} (hv : 1 < v) : 1 < v.divisors.card := by
  apply Finset.one_lt_card.mpr
  exact ⟨1, Nat.one_mem_divisors.mpr (by omega), v, Nat.mem_divisors.mpr ⟨dvd_rfl,by omega⟩,by omega⟩

private lemma step_spec (k : ℕ) (hk : 1 < value k) :
    0 < value (k+1) ∧ value (k+1) ∉ terms k ∧
      1 < (value (k+1)).gcd (value k).divisors.card := by
  obtain ⟨B,hB⟩ := bounded_list (terms k)
  let d := (value k).divisors.card
  have hd : 1 < d := divisor_bound hk
  let m := d*(B+1)
  have hl : B+1 ≤ m := Nat.le_mul_of_pos_left _ (by omega)
  apply Nat.sInf_mem (s := {x : ℕ | 0 < x ∧ x ∉ terms k ∧ 1 < x.gcd d})
  exact ⟨m,by omega,fun hf => (by have := hB _ hf; omega),
    gcd_gt_one hd (dvd_mul_right d _) dvd_rfl (by omega)⟩

private lemma value_gt_one (k : ℕ) : 1 < value k := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨hm,_,hg⟩ := step_spec k ih
    exact hg.trans_le (Nat.le_of_dvd hm (Nat.gcd_dvd_left _ _))

private lemma step (k : ℕ) : value (k+1) ∉ terms k ∧ 1 < (value (k+1)).gcd (value k).divisors.card := (step_spec k (value_gt_one k)).2

private lemma greedy {m k : ℕ} (hm : 0 < m) (hf : m ∉ terms k)
    (hg : 1 < m.gcd (value k).divisors.card) : value (k+1) ≤ m :=
  Nat.sInf_le ⟨hm,hf,hg⟩

private lemma mem_terms {k x : ℕ} :
    x ∈ terms k ↔ x = 1 ∨ ∃ i ≤ k, x = value i := by
  induction k with
  | zero => simp [terms, value_zero, or_comm]
  | succ k ih =>
      change x ∈ value (k + 1) :: terms k ↔ _
      rw [List.mem_cons, ih]
      constructor
      · rintro (h | h | ⟨i, hi, h⟩)
        · exact Or.inr ⟨k + 1, le_rfl, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨i, by omega, h⟩
      · rintro (h | ⟨i, hi, h⟩)
        · exact Or.inr (Or.inl h)
        · obtain hlt | heq := lt_or_eq_of_le hi
          · exact Or.inr (Or.inr ⟨i, by omega, h⟩)
          · exact Or.inl (heq ▸ h)

private lemma value_injective : Function.Injective value := by
  have distinct {i j : ℕ} (hij : i < j) : value i ≠ value j := by
    cases j with
    | zero => omega
    | succ j =>
        intro he
        exact (step j).1 (mem_terms.mpr (Or.inr ⟨i, by omega, he.symm⟩))
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim (distinct hij h)
  · exact hij
  · exact False.elim (distinct hij h.symm)

private lemma eventually_gt (B : ℕ) : ∃ N, ∀ k ≥ N, B < value k := by
  have hfin : (value ⁻¹' Set.Iic B).Finite :=
    (Set.finite_Iic B).preimage value_injective.injOn
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, fun k hk => ?_⟩
  by_contra! hv
  have hle : k ≤ N := hN hv
  omega

private def Often (P : ℕ → Prop) : Prop := ∀ N, ∃ k ≥ N, P (value k)

private def Visited (x : ℕ) : Prop := ∃ k, value k = x

private lemma missing_fresh {x : ℕ} (hx : x ≠ 1) (h : ¬ Visited x) (k : ℕ) :
    x ∉ terms k := by
  intro hm
  rcases mem_terms.mp hm with he | ⟨i, _, he⟩
  · exact hx he
  · exact h ⟨i, he.symm⟩

private def Recurs (p : ℕ) := Often (fun y => p ∣ y.divisors.card)

private lemma visited_of_often {p m : ℕ} (hp : 1 < p) (hm : 1 < m)
    (ho : Recurs p) (hpm : p ∣ m) : Visited m := by
  by_contra h
  obtain ⟨N,hN⟩ := eventually_gt m
  obtain ⟨k,hk,hpk⟩ := ho N
  exact (not_le_of_gt (hN (k+1) (by omega)))
    (greedy (by omega) (missing_fresh (by omega) h k) (gcd_gt_one hp hpm hpk (by omega)))

private lemma often_of_large_visited {P : ℕ → Prop}
    (h : ∀ B, ∃ x > B, P x ∧ Visited x) : Often P := by
  intro N
  obtain ⟨B, hB⟩ := bounded_list (terms N)
  obtain ⟨x, hx, hPx, k, rfl⟩ := h B
  refine ⟨k, ?_, hPx⟩
  by_contra! hlt
  exact (not_le_of_gt hx) (hB _ (mem_terms.mpr (Or.inr ⟨k, hlt.le, rfl⟩)))

private lemma not_often {P : ℕ → Prop} (h : ¬ Often P) :
    ∃ N, ∀ k ≥ N, ¬ P (value k) := by
  unfold Often at h
  push Not at h
  exact h

private lemma uniform_late {P : ℕ → ℕ → Prop}
    (h : ∀ b, ∃ N, ∀ k ≥ N, P b k) (B : ℕ) :
    ∃ N, ∀ k ≥ N, ∀ b ≤ B, P b k := by
  induction B with
  | zero =>
      obtain ⟨N, hN⟩ := h 0
      exact ⟨N, fun k hk b hb => (Nat.eq_zero_of_le_zero hb).symm ▸ hN k hk⟩
  | succ B ih =>
      obtain ⟨M, hM⟩ := ih
      obtain ⟨N, hN⟩ := h (B + 1)
      refine ⟨max M N, fun k hk b hb => ?_⟩
      obtain hlt | rfl := lt_or_eq_of_le hb
      · exact hM k ((le_max_left _ _).trans hk) b (by omega)
      · exact hN k ((le_max_right _ _).trans hk)

private lemma recurring_prime : ∃ p, p.Prime ∧ Recurs p := by
  classical
  by_contra! hn
  have hbound : ∃ B, ∀ x > B, x.Prime → ¬ Visited x := by
    by_contra! hb
    apply hn 2 Nat.prime_two
    apply often_of_large_visited
    intro B
    obtain ⟨x,hx,hp,hv⟩ := hb B
    refine ⟨x,hx,?_,hv⟩
    rw [hp.divisors]
    simp [Ne.symm hp.ne_one]
  obtain ⟨B,hB⟩ := hbound
  have late (p : ℕ) : ∃ N, ∀ k ≥ N, p.Prime → ¬ p ∣ (value k).divisors.card := by
    by_cases hp : p.Prime
    · obtain ⟨N,hN⟩ := not_often (hn p hp)
      exact ⟨N,fun k hk _ => hN k hk⟩
    · exact ⟨0,fun _ _ h => False.elim (hp h)⟩
  obtain ⟨k,hk⟩ := uniform_late late B
  obtain ⟨p,hp,hpv,hpd⟩ := shared_prime (step k).2
  have hbig : B < p := by
    by_contra! h
    exact hk k le_rfl p h hp hpd
  have hmiss := hB p hbig hp
  have hg := greedy hp.pos (missing_fresh hp.ne_one hmiss k)
    (gcd_gt_one hp.one_lt dvd_rfl hpd hp.pos)
  have hle : p ≤ value (k+1) := Nat.le_of_dvd ((value_gt_one (k+1)).trans' Nat.zero_lt_one) hpv
  exact hmiss ⟨k+1,le_antisymm hg hle⟩

private lemma every_prime_recurs {q : ℕ} (hq : q.Prime) : Recurs q := by
  obtain ⟨p,hp,ho⟩ := recurring_prime
  apply often_of_large_visited
  intro B
  let e := q*(B+2)-1
  have hlarge : B+2 ≤ q*(B+2) := Nat.le_mul_of_pos_left _ hq.pos
  have he : B < e := by dsimp [e]; omega
  have hx : B < p^e := he.trans (Nat.lt_pow_self hp.one_lt)
  have hpos : 1 < p^e := by
    have hp' := hp.one_lt
    exact one_lt_pow₀ hp' (by omega)
  have hsize : (p^e).divisors.card = e+1 := by simp [Nat.divisors_prime_pow hp]
  have hdiv : q ∣ e+1 := by
    have heq : e+1 = q*(B+2) := by dsimp [e]; omega
    rw [heq]; exact dvd_mul_right q _
  refine ⟨p^e,hx,hsize ▸ hdiv,visited_of_often hp.one_lt hpos ho ?_⟩
  exact dvd_pow_self _ (by omega)

private lemma all_visited {m : ℕ} (hm : 1 < m) : Visited m := by
  obtain ⟨q,hq,hqm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  exact visited_of_often hq.one_lt hm (every_prime_recurs hq) hqm

private lemma terms_length (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [terms, List.length_cons, ih]

private lemma a_one : a 1 = 1 := rfl

private lemma a_add_two (k : ℕ) : a (k+2) = value k := by
  unfold a
  rw [List.getD_reverse _ (by rw [terms_length]; omega), terms_length]
  have h : k + 2 + 2 - 1 - (k + 2 - 1) = 2 := by omega
  rw [h]
  cases k <;> rfl

private lemma index_cases {n : ℕ} (hn : 1 ≤ n) : n = 1 ∨ ∃ k, n = k + 2 := by
  by_cases h : n = 1
  · exact Or.inl h
  · exact Or.inr ⟨n - 2, by omega⟩

private lemma result : Set.BijOn OMA.S_oeis_a356430.a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    change 1 ≤ a n
    rcases index_cases hn with rfl | ⟨i,rfl⟩
    · decide
    · rw [a_add_two]; exact (value_gt_one i).le
  · intro n hn m hm he
    rcases index_cases hn with rfl | ⟨i,rfl⟩ <;>
      rcases index_cases hm with rfl | ⟨j,rfl⟩ <;>
      simp only [a_one,a_add_two] at he ⊢
    all_goals first | omega | have := value_gt_one i; omega |
      have := value_gt_one j; omega | rw [value_injective he]
  · intro m hm
    change 1 ≤ m at hm
    by_cases h : m = 1
    · exact ⟨1,by decide,a_one.trans h.symm⟩
    obtain ⟨k,hk⟩ := all_visited (by omega : 1 < m)
    exact ⟨k+2,by change 1 ≤ k+2; omega,(a_add_two k).trans hk⟩

end DivisorRule

theorem DivisorRule.permutation :
    Set.BijOn OMA.S_oeis_a356430.a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := DivisorRule.result

#print axioms DivisorRule.permutation
