import Mathlib

/-!
# OEIS A356431: smallest unused number sharing a factor with a(n-1) and with d(a(n-1))

Source: https://oeis.org/A356431
Credit: Sudharsan Rajendiran

A356431 (offset 1): `a(1) = 1`, `a(2) = 2`; for `n > 2`, `a(n)` is the smallest positive number not
occurring earlier that shares a factor with both `a(n-1)` and the number of divisors of `a(n-1)`.
The entry conjectures that the sequence is a permutation of the positive integers, and says that
the only fixed points (in the first 100000 terms) are the first two terms and that it is likely
that no more exist. We state both claims as a conjunction.

Conventions: the number of divisors is `(Nat.divisors x).card`; sharing a factor with `x` is
`1 < Nat.gcd k x`. The next term is the `sInf` of the admissible `k`. `terms k` lists the first
`k + 2` terms, newest first. A permutation of the positive integers is stated as
`Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`; the fixed-point claim says that the set of `n ≥ 1` with
`a n = n` is exactly `{1, 2}`.
-/

namespace OMA.S_oeis_a356431

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ 1 < Nat.gcd k (l.headD 0) ∧
    1 < Nat.gcd k (Nat.divisors (l.headD 0)).card}

/-- The first `k + 2` terms of A356431, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A356431(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

end OMA.S_oeis_a356431

/-!
Scott R. Shannon's permutation conjecture for A356431. Call a value active
when it has an even number of divisors. At any transition choose a shared
prime p with the current value and a shared prime q with its divisor count.
The candidate p (if p=q) or pq (otherwise) is active, meets both requirements
and divides the next value. Consequently it occurs. At a transition from an
active value, 2p supplies a sharper bound. These two observations force a
recurring pair. Coprime prime powers transfer recurrence to every target.
The finite-prefix scaffold follows the repository proof of A353989.
-/

namespace DualDivisorRule
open OMA.S_oeis_a356431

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
      1 < (value (k+1)).gcd (value k) ∧ 1 < (value (k+1)).gcd (value k).divisors.card := by
  obtain ⟨B,hB⟩ := bounded_list (terms k)
  let d := (value k).divisors.card
  have hd : 1 < d := divisor_bound hk
  let m := (value k*d)*(B+1)
  have hpos : 0 < value k * d := Nat.mul_pos (by omega) (by omega)
  have hl : B+1 ≤ m := Nat.le_mul_of_pos_left _ (by omega)
  apply Nat.sInf_mem (s := {x : ℕ | 0 < x ∧ x ∉ terms k ∧ 1 < x.gcd (value k) ∧ 1 < x.gcd d})
  exact ⟨m,by omega,fun hf => (by have := hB _ hf; omega),
    gcd_gt_one hk (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) dvd_rfl (by omega),
    gcd_gt_one hd (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) dvd_rfl (by omega)⟩

private lemma value_gt_one (k : ℕ) : 1 < value k := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨hm,_,hg,_⟩ := step_spec k ih
    exact hg.trans_le (Nat.le_of_dvd hm (Nat.gcd_dvd_left _ _))

private lemma step (k : ℕ) : value (k+1) ∉ terms k ∧ 1 < (value (k+1)).gcd (value k) ∧ 1 < (value (k+1)).gcd (value k).divisors.card := (step_spec k (value_gt_one k)).2

private lemma greedy {m k : ℕ} (hm : 0 < m) (hf : m ∉ terms k)
    (hg : 1 < m.gcd (value k)) (hd : 1 < m.gcd (value k).divisors.card) : value (k+1) ≤ m :=
  Nat.sInf_le ⟨hm,hf,hg,hd⟩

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

private def Recurs (p q : ℕ) := Often (fun y => p ∣ y ∧ q ∣ y.divisors.card)

private lemma visited_of_often {p q m : ℕ} (hp : 1 < p) (hq : 1 < q) (hm : 1 < m)
    (ho : Recurs p q) (hpm : p ∣ m) (hqm : q ∣ m) : Visited m := by
  by_contra h
  obtain ⟨N,hN⟩ := eventually_gt m
  obtain ⟨k,hk,hpk,hqk⟩ := ho N
  exact (not_le_of_gt (hN (k+1) (by omega)))
    (greedy (by omega) (missing_fresh (by omega) h k) (gcd_gt_one hp hpm hpk (by omega))
      (gcd_gt_one hq hqm hqk (by omega)))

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

private lemma prime_card {p : ℕ} (hp : p.Prime) : p.divisors.card = 2 := by
  simp [hp.divisors,Ne.symm hp.ne_one]

private lemma prime_product_card {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    (p*q).divisors.card = 4 := by
  rw [(Nat.coprime_primes hp hq).mpr hne |>.card_divisors_mul,prime_card hp,prime_card hq]

private lemma bound_of_rare {P : ℕ → Prop} (h : ¬ Often P) :
    ∃ B, ∀ x > B, P x → ¬ Visited x := by
  by_contra! hb
  exact h (often_of_large_visited (fun B => by
    obtain ⟨x,hx,hP,hV⟩ := hb B
    exact ⟨x,hx,hP,hV⟩))

private lemma small_multiple {p x : ℕ} (hx : 0 < x) (hd : p ∣ x)
    (hle : x ≤ 2*p) (hne : x ≠ 2*p) : x = p := by
  obtain ⟨c,rfl⟩ := hd
  have hc : c < 2 := by
    by_contra! hh
    have := Nat.mul_le_mul_left p hh
    omega
  interval_cases c <;> simp_all

private lemma twin_visited {p k : ℕ} (hp : p.Prime) (hv : p ∣ value k)
    (hc : 2 ∣ (value k).divisors.card) (hn : p ∣ value (k+1)) : Visited (2*p) := by
  by_contra hf
  have hp2 := hp.one_lt
  have small (j : ℕ) (h1 : p ∣ value j) (h2 : 2 ∣ (value j).divisors.card)
      (h3 : p ∣ value (j+1)) : value (j+1) = p := by
    apply small_multiple (by have := value_gt_one (j+1); omega) h3 _ (fun he => hf ⟨_,he⟩)
    exact greedy (by omega) (missing_fresh (by omega) hf j)
      (gcd_gt_one hp2 (dvd_mul_left _ _) h1 (by omega))
      (gcd_gt_one (by decide : 1 < 2) (dvd_mul_right _ _) h2 (by omega))
  have hfirst := small k hv hc hn
  obtain ⟨q,hq,hqw,hqv⟩ := shared_prime (step (k+1)).2.1
  rw [hfirst] at hqv
  have heq := ((Nat.dvd_prime hp).mp hqv).resolve_left hq.ne_one
  have hsecond := small (k+1) hn (by rw [hfirst,prime_card hp]) (heq ▸ hqw)
  have hi := value_injective (hfirst.trans hsecond.symm)
  omega

private lemma forced_candidate {m k : ℕ} (hm : 1 < m) (hd : m ∣ value (k+1))
    (h1 : 1 < m.gcd (value k)) (h2 : 1 < m.gcd (value k).divisors.card) : Visited m := by
  by_contra hf
  have hl := greedy (by omega) (missing_fresh (by omega) hf k) h1 h2
  have hr := Nat.le_of_dvd ((value_gt_one (k+1)).trans' Nat.zero_lt_one) hd
  exact hf ⟨_,le_antisymm hl hr⟩

private lemma recurring_pair : ∃ p q, p.Prime ∧ q.Prime ∧ Recurs p q := by
  classical
  by_contra! hn
  have late (p q : ℕ) : ∃ N, ∀ k ≥ N, p.Prime → q.Prime →
      ¬ (p ∣ value k ∧ q ∣ (value k).divisors.card) := by
    by_cases hp : p.Prime
    · by_cases hq : q.Prime
      · obtain ⟨N,hN⟩ := not_often (hn p q hp hq)
        exact ⟨N,fun k hk _ _ => hN k hk⟩
      · exact ⟨0,fun _ _ _ h => False.elim (hq h)⟩
    · exact ⟨0,fun _ _ h => False.elim (hp h)⟩
  obtain ⟨B,hB⟩ := bound_of_rare (hn 2 2 Nat.prime_two Nat.prime_two)
  have rare : ¬ Often (fun x : ℕ => 2 ∣ x.divisors.card) := by
    intro ha
    obtain ⟨N,hN⟩ := uniform_late (fun p => late p 2) (max B 2)
    obtain ⟨k,hk,hc⟩ := ha N
    obtain ⟨p,hp,hpn,hpv⟩ := shared_prime (step k).2.1
    have hlarge : max B 2 < p := by
      by_contra! h
      exact hN k hk p h hp Nat.prime_two ⟨hpv,hc⟩
    have hh : 2 ∣ (2*p).divisors.card := by
      rw [prime_product_card Nat.prime_two hp (by omega)]; decide
    exact hB (2*p) (by omega) ⟨dvd_mul_right 2 p,hh⟩ (twin_visited hp hpv hc hpn)
  obtain ⟨C,hC⟩ := bound_of_rare rare
  have each (p : ℕ) := uniform_late (late p) C
  obtain ⟨k,hk⟩ := uniform_late each C
  obtain ⟨p,hp,hpn,hpv⟩ := shared_prime (step k).2.1
  obtain ⟨q,hq,hqn,hqv⟩ := shared_prime (step k).2.2
  have hp2 := hp.one_lt
  have hq2 := hq.one_lt
  have hlarge : C < p ∨ C < q := by
    by_contra! h
    exact hk k le_rfl p h.1 q h.2 hp hq ⟨hpv,hqv⟩
  by_cases he : p = q
  · subst q
    apply hC p (by omega) (by rw [prime_card hp])
    exact forced_candidate hp2 hpn (gcd_gt_one hp2 dvd_rfl hpv hp.pos)
      (gcd_gt_one hp2 dvd_rfl hqv hp.pos)
  · have hpq := (Nat.coprime_primes hp hq).mpr he
    have h1 := Nat.le_mul_of_pos_right p hq.pos
    have h2 := Nat.le_mul_of_pos_left q hp.pos
    apply hC (p*q) (by omega) (by rw [prime_product_card hp hq he]; decide)
    exact forced_candidate (by omega) (hpq.mul_dvd_of_dvd_of_dvd hpn hqn)
      (gcd_gt_one hp2 (dvd_mul_right _ _) hpv (by omega))
      (gcd_gt_one hq2 (dvd_mul_left _ _) hqv (by omega))

private lemma all_visited {m : ℕ} (hm : 1 < m) : Visited m := by
  obtain ⟨p,q,hp,hq,ho⟩ := recurring_pair
  obtain ⟨r,hr,hrm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  apply visited_of_often hr.one_lt hr.one_lt hm _ hrm hrm
  apply often_of_large_visited
  intro B
  let d := p*q*r
  have hd : 0 < d := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  obtain ⟨t,ht,hprime⟩ := Nat.exists_infinite_primes (max B d+2)
  have hcop : d.Coprime t := (hprime.coprime_iff_not_dvd.mpr
    (fun h => (by have := Nat.le_of_dvd hd h; omega))).symm
  have he : 0 < r-1 := by have := hr.one_lt; omega
  let w := d*t^(r-1)
  have ht1 : t ∣ t^(r-1) := dvd_pow_self _ (by omega)
  have hpos : 0 < w := Nat.mul_pos hd (pow_pos hprime.pos _)
  have htw : t ≤ w := Nat.le_of_dvd hpos (ht1.trans (dvd_mul_left _ _))
  have hdiv : r ∣ w.divisors.card := by
    dsimp [w]
    rw [(hcop.pow_right _).card_divisors_mul]
    have hc : (t^(r-1)).divisors.card = (r-1)+1 := by simp [Nat.divisors_prime_pow hprime]
    rw [hc, Nat.sub_add_cancel (by omega : 1 ≤ r)]
    exact dvd_mul_left _ _
  refine ⟨w,by omega,⟨(dvd_mul_left r (p*q)).trans (dvd_mul_right d _),hdiv⟩,?_⟩
  exact visited_of_often hp.one_lt hq.one_lt (by omega) ho
    (((dvd_mul_right p q).trans (dvd_mul_right (p*q) r)).trans (dvd_mul_right d _))
    (((dvd_mul_left q p).trans (dvd_mul_right (p*q) r)).trans (dvd_mul_right d _))

private lemma terms_length (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [terms, List.length_cons, ih]

private lemma a_one : a 1 = 1 := rfl

private lemma a_add_two (k : ℕ) : a (k+2) = value k := by
  unfold a
  rw [if_neg (by omega)]
  rw [List.getD_reverse _ (by rw [terms_length]; omega), terms_length]
  have h : k + 2 + 2 - 1 - (k + 2 - 1) = 2 := by omega
  rw [h]
  cases k <;> rfl

private lemma index_cases {n : ℕ} (hn : 1 ≤ n) : n = 1 ∨ ∃ k, n = k + 2 := by
  by_cases h : n = 1
  · exact Or.inl h
  · exact Or.inr ⟨n - 2, by omega⟩

private lemma result : Set.BijOn OMA.S_oeis_a356431.a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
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

end DualDivisorRule

theorem DualDivisorRule.permutation :
    Set.BijOn OMA.S_oeis_a356431.a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := DualDivisorRule.result

#print axioms DualDivisorRule.permutation
