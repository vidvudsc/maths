import Mathlib

/-!
# OEIS A380494: least unused multiple of (digit sum of previous term) + 1

Source: https://oeis.org/A380494
Credit: Sudharsan Rajendiran

A380494 (offset 1): `a(1) = 1`; for `n > 1`, `a(n)` is the smallest positive integer not yet in the
sequence which is divisible by `A007953(a(n-1)) + 1`, where A007953 is the sum of the decimal digits
(1, 2, 3, ..., 10, 12, 16, 24, 14, ...). The entry conjectures that the sequence is a permutation of
the natural numbers, with primes in order. We state both parts: `a` is a bijection from the indices
`n ≥ 1` onto the positive integers, and the primes occur in increasing order.

Conventions: the digit sum is `(Nat.digits 10 x).sum`; earlier terms are kept as a list, newest
first; `a 0 = 0` is a placeholder outside the offset. Primes in order means: if `1 ≤ i < j` and
`a i`, `a j` are both prime then `a i < a j`.
-/

namespace OMA.S_oeis_a380494

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ ((Nat.digits 10 (l.headD 0)).sum + 1) ∣ m}

/-- The first `k + 1` terms of A380494, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A380494(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

end OMA.S_oeis_a380494


/-!
The permutation component of the conjecture for A380494. At a tail minimum of
the digit sum plus one, the next term must have a large digit sum. Among the
eligible smaller multiples of d is d(10^k-1), with digit sum 9k. Choosing k
so that 9k+1 is a power of ten forces a recurrent digit sum and then, using
decimal shifts, every target. The tail-minimum method is inspired by
tmarkovich's A330521 suffix proof (PR 115032). The complement identity
and the construction of a divisible candidate address the present rule.
-/

namespace DigitMod
def ds (x : ℕ) := (Nat.digits 10 x).sum

lemma ds_step {r : ℕ} (hr : r<10) (q : ℕ) : ds (10*q+r) = ds q+r := by
  by_cases hz : 10*q+r=0
  · have hq : q=0 := by omega
    have hr' : r=0 := by omega
    simp [hq,hr',ds]
  · unfold ds
    rw [Nat.digits_def' (by decide) (by omega : 0 < 10*q+r)]
    have h1 : (10*q+r)%10 = r := by omega
    have h2 : (10*q+r)/10 = q := by omega
    rw [h1,h2,List.sum_cons,add_comm]

lemma ds_decomp (x : ℕ) : ds x = ds (x/10) + x%10 := by
  have h := ds_step (Nat.mod_lt x (by decide : 0<10)) (x/10)
  rwa [Nat.div_add_mod] at h

lemma ds_le (x : ℕ) : ds x ≤ x := by
  induction x using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n=0
    · simp [hn,ds]
    · have h := ih (n/10) (Nat.div_lt_self (by omega) (by decide))
      rw [ds_decomp n]; omega

lemma ds_small {x : ℕ} (hx : x<10) : ds x=x := by
  rw [ds_decomp,Nat.div_eq_of_lt hx,Nat.mod_eq_of_lt hx]
  simp [ds]

lemma ds_shrink {x : ℕ} (hx : 10≤x) : ds x+1<x := by
  rw [ds_decomp]; have := ds_le (x/10); omega

lemma ds_zero : ds 0=0 := rfl

lemma ds_pos {x : ℕ} (hx : 0<x) : 0<ds x := by
  unfold ds
  have hne : Nat.digits 10 x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  have hn := Nat.getLast_digit_ne_zero 10 (by omega : x≠0)
  have hl := List.single_le_sum (fun (a : ℕ) _ => Nat.zero_le a) _ (List.getLast_mem hne)
  omega

lemma ds_mul_pow {x : ℕ} (hx : 0<x) (j : ℕ) : ds (10^j*x)=ds x := by
  unfold ds
  rw [Nat.digits_base_pow_mul (by decide) hx]
  simp

lemma ds_pow (j : ℕ) : ds (10^j)=1 := by simpa [show ds 1=1 by decide] using ds_mul_pow (x:=1) (by decide) j

lemma ds_concat {x : ℕ} (k z : ℕ) (hx : x < 10^k) : ds (x+10^k*z)=ds x+ds z := by
  by_cases hz : z=0
  · simp [hz,ds_zero]
  have hh := (Nat.digits_length_le_iff (by decide : 1<10) _).mpr hx
  have eq := Nat.digits_append_zeroes_append_digits (b:=10) (k:=k-(Nat.digits 10 x).length)
    (n:=x) (m:=z) (by decide) (by omega)
  rw [Nat.add_sub_of_le hh] at eq
  unfold ds
  rw [←eq]; simp

lemma complement (k u v : ℕ) (h : u+v+1=10^k) : ds u+ds v=9*k := by
  induction k generalizing u v with
  | zero =>
    simp only [pow_zero] at h
    have hu : u=0 := by omega
    have hv : v=0 := by omega
    simp [hu,hv,ds_zero]
  | succ k ih =>
    rw [pow_succ] at h
    have hr : u%10+v%10=9 := by omega
    have hq : u/10+v/10+1=10^k := by omega
    have hs := ih _ _ hq
    rw [ds_decomp u,ds_decomp v]
    omega

lemma product_digits {d k : ℕ} (hd : 0<d) (hb : d≤10^k) :
    ds (d*(10^k-1))=9*k := by
  have hh : (10^k-d)+(d-1)+1=10^k := by omega
  have hp : 0 < (10:ℕ)^k := by positivity
  have he : d*(10^k-1) = (10^k-d)+10^k*(d-1) := by
    rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib,Nat.mul_one,Nat.mul_one,Nat.mul_comm d]
    have h1 := Nat.le_mul_of_pos_right (10^k) hd
    have h2 := Nat.le_mul_of_pos_left d hp
    omega
  rw [he,ds_concat _ _ (by omega),complement _ _ _ hh]

lemma ds_lt_power {x e : ℕ} (hx : x < 10^e) : ds x ≤ 9*e := by
  have aux (l : List ℕ) (h : ∀ n ∈ l, n≤9) : l.sum≤9*l.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have ha := h a (by simp)
      have hl := ih (fun n hn => h n (by simp [hn]))
      simp only [List.sum_cons,List.length_cons,Nat.mul_succ]; omega
  exact (aux _ (fun _ hm => by have := Nat.digits_lt_base (by decide : 1 < 10) hm; omega)).trans
    (Nat.mul_le_mul_left 9 ((Nat.digits_length_le_iff (by decide) _).mpr hx))

lemma large_power (j : ℕ) (hj : 2≤j) : 9*(j+2)+1 ≤ 10^j := by
  induction j,hj using Nat.le_induction with
  | base => decide
  | succ j _ ih => rw [pow_succ]; omega

lemma rep_length (j : ℕ) : 9*((10^j-1)/9)+1 = 10^j := by
  have he : (10:ℕ)^j % 9=1 := by simpa using Nat.pow_mod 10 j 9
  have hp : 0 < (10:ℕ)^j := by positivity
  omega

end DigitMod

namespace DigitMod
open OMA.S_oeis_a380494

private noncomputable def value (k : ℕ) := (terms k).headD 0
private lemma value_zero : value 0 = 1 := rfl

private lemma mem_terms {k x : ℕ} : x ∈ terms k ↔ ∃ i ≤ k, x=value i := by
  induction k with
  | zero => simp [terms,value_zero]
  | succ k ih =>
    change x ∈ value (k+1) :: terms k ↔ _
    rw [List.mem_cons,ih]
    constructor
    · rintro (h | ⟨i,hi,h⟩)
      · exact ⟨k+1,le_rfl,h⟩
      · exact ⟨i,by omega,h⟩
    · rintro ⟨i,hi,h⟩
      obtain hlt | rfl := lt_or_eq_of_le hi
      · exact Or.inr ⟨i,by omega,h⟩
      · exact Or.inl h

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

private noncomputable def base (k : ℕ) := ds (value k)+1

private lemma step (k : ℕ) : 0<value (k+1) ∧ value (k+1) ∉ terms k ∧ base k ∣ value (k+1) := by
  obtain ⟨B,hB⟩ := bounded_list (terms k)
  have hp : 0<base k := Nat.succ_pos _
  let x := base k*(B+1)
  have hl : B+1 ≤ x := Nat.le_mul_of_pos_left _ hp
  apply Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ terms k ∧ base k ∣ m})
  exact ⟨x,by omega,fun hx => (by have := hB _ hx; omega),dvd_mul_right _ _⟩

private lemma value_pos (k : ℕ) : 0 < value k := by
  cases k with
  | zero => decide
  | succ k => exact (step k).1

private lemma value_injective : Function.Injective value := by
  have h {i j : ℕ} (hij : i<j) : value i ≠ value j := by
    cases j with
    | zero => omega
    | succ j =>
      intro he
      exact (step j).2.1 (mem_terms.mpr ⟨i,by omega,he.symm⟩)
  intro i j he
  rcases lt_trichotomy i j with hh | hh | hh
  · exact False.elim (h hh he)
  · exact hh
  · exact False.elim (h hh he.symm)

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

private lemma used_or {k x : ℕ} (hx : 0<x) (hd : base k ∣ x) (hle : x ≤ value (k+1)) :
    Visited x := by
  by_contra h
  have hf : x ∉ terms k := by
    intro hi
    obtain ⟨i,_,he⟩ := mem_terms.mp hi
    exact h ⟨i,he.symm⟩
  have hg : value (k+1) ≤ x := Nat.sInf_le
    (s := {m : ℕ | 0 < m ∧ m ∉ terms k ∧ base k ∣ m}) ⟨hx,hf,hd⟩
  exact h ⟨_,le_antisymm hg hle⟩

private def Recurs (d : ℕ) := Often (fun x => ds x+1=d)

private lemma recurring_hit {d x : ℕ} (hd : Recurs d) (hx : 0<x) (hdx : d ∣ x) : Visited x := by
  obtain ⟨N,hN⟩ := eventually_gt x
  obtain ⟨k,hk,he⟩ := hd N
  exact used_or (k:=k) hx (by change (ds (value k)+1) ∣ x; rwa [he]) (hN (k+1) (by omega)).le

private lemma often_of_large_visited {P : ℕ → Prop}
    (h : ∀ B, ∃ x > B, P x ∧ Visited x) : Often P := by
  intro N
  obtain ⟨B, hB⟩ := bounded_list (terms N)
  obtain ⟨x, hx, hPx, k, rfl⟩ := h B
  refine ⟨k, ?_, hPx⟩
  by_contra! hlt
  exact (not_le_of_gt hx) (hB _ (mem_terms.mpr ⟨k, hlt.le, rfl⟩))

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

private lemma transfer {d x : ℕ} (hd : Recurs d) (hx : 0<x) (hdx : d ∣ x) :
    Recurs (ds x+1) := by
  apply often_of_large_visited
  intro B
  let y := 10^(B+1)*x
  have hp : B+1<10^(B+1) := Nat.lt_pow_self (by decide)
  have hl : 10^(B+1) ≤ y := Nat.le_mul_of_pos_right _ hx
  exact ⟨y,by omega,by rw [ds_mul_pow hx],recurring_hit hd (by omega) (hdx.trans (dvd_mul_left _ _))⟩

private lemma exists_recurring : ∃ d, Recurs d := by
  classical
  by_contra! no
  obtain ⟨B,hB⟩ : ∃ B, ∀ x>B, ds x+1=2 → ¬ Visited x := by
    by_contra! h
    apply no 2
    apply often_of_large_visited
    intro b
    obtain ⟨x,hx,he,hv⟩ := h b
    exact ⟨x,hx,he,hv⟩
  let limit := 10^(B+5)
  have late (d : ℕ) := not_often (no d)
  obtain ⟨N,hN⟩ := uniform_late late limit
  obtain ⟨n,hn,he⟩ := Nat.sInf_mem (s := base '' Set.Ici N) ⟨base N, N, Set.mem_Ici.mpr le_rfl, rfl⟩
  change N ≤ n at hn
  let d := base n
  have hmin : d ≤ base (n+1) := by
    change base n ≤ _
    rw [he]
    exact Nat.sInf_le ⟨n+1,by change N≤n+1; omega,rfl⟩
  have hlim : limit<d := by
    by_contra! hl
    exact hN n hn d hl rfl
  have hd : 0<d := Nat.succ_pos _
  let j := Nat.log 10 d-1
  have hlog : B+5 ≤ Nat.log 10 d :=
    Nat.le_log_of_pow_le (by decide) hlim.le
  have hj : 2≤j := by dsimp [j]; omega
  have heq : j+1=Nat.log 10 d := by dsimp [j]; omega
  have hlow : 10^j*10≤d := by
    rw [←pow_succ,heq]
    exact Nat.pow_log_le_self _ (by omega)
  have hu : d<10^(j+2) := by
    change d<10^(j+1+1)
    rw [heq]
    exact Nat.lt_pow_succ_log_self (by decide) _
  let k := (10^j-1)/9
  have hrep : 9*k+1=10^j := rep_length j
  have hlen : j+2≤k := by have := large_power j hj; omega
  have hdp : d<10^k := hu.trans_le (Nat.pow_le_pow_right (by decide) hlen)
  let z := d*(10^k-1)
  have hpow : 1 < (10:ℕ)^k := one_lt_pow₀ (by decide) (by omega)
  have hz : 0<z := Nat.mul_pos hd (by omega)
  have hzsize : z < 10^(k+(j+2)) := by
    calc
      z ≤ d*10^k := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ < 10^(j+2)*10^k := Nat.mul_lt_mul_of_pos_right hu (by positivity)
      _ = _ := by rw [pow_add (10 : ℕ) k (j+2),Nat.mul_comm]
  have hvsize : z ≤ value (n+1) := by
    by_contra! hh
    have hs := ds_lt_power (hh.trans hzsize)
    change d ≤ ds (value (n+1))+1 at hmin
    omega
  obtain ⟨i,hi⟩ := used_or (k:=n) hz (dvd_mul_right d _) hvsize
  have hbi : base i=10^j := by
    unfold base
    rw [hi]; change ds (d*(10^k-1))+1 = _; rw [product_digits hd hdp.le,hrep]
  have hseen : Visited (10^j) := by
    apply used_or (k:=i) (by positivity) (by rw [hbi])
    exact Nat.le_of_dvd (value_pos _) (hbi ▸ (step i).2.2)
  apply hB (10^j) _ (by rw [ds_pow]) hseen
  have hj' : B<j := by dsimp [j]; omega
  exact hj'.trans (Nat.lt_pow_self (by decide))

private lemma rec_ten : Recurs 10 := by
  have ten_from {d : ℕ} (hd : Recurs d) (hp : 0<d) (hle : d≤10) : Recurs 10 := by
    let gap := 10-d
    have aux (g x : ℕ) (eq : x+g=10) (hx : 0<x) (hr : Recurs x) : Recurs 10 := by
      induction g generalizing x with
      | zero => simpa [show x=10 by omega] using hr
      | succ g ih =>
        have h := transfer hr hx (dvd_rfl : x ∣ x)
        rw [ds_small (by omega : x<10)] at h
        exact ih (x+1) (by omega) (by omega) h
    exact aux gap d (by dsimp [gap]; omega) hp hd
  obtain ⟨d,hr⟩ := exists_recurring
  have aux (x : ℕ) (h : Recurs x) : Recurs 10 := by
    induction x using Nat.strong_induction_on with
    | h x ih =>
      obtain ⟨k,_,he⟩ := h 0
      have hp : 0<x := by omega
      by_cases hl : x≤10
      · exact ten_from h hp hl
      · exact ih (ds x+1) (ds_shrink (by omega)) (transfer h hp dvd_rfl)
  exact aux d hr

private lemma ds_exists (r : ℕ) : ∃ x, ds x=r := by
  induction r with
  | zero => exact ⟨0,ds_zero⟩
  | succ r ih =>
    obtain ⟨x,he⟩ := ih
    exact ⟨10*x+1,(ds_step (by decide) x).trans (by rw [he])⟩

private lemma all_visited {m : ℕ} (hm : 0 < m) : Visited m := by
  by_cases h : m=1
  · exact ⟨0,value_zero.trans h.symm⟩
  obtain ⟨x,hx⟩ := ds_exists (m-1)
  have hxp : 0<x := by
    by_contra! hh
    have h0 : x=0 := by omega
    rw [h0,ds_zero] at hx; omega
  have ht : Recurs (ds (10*x)+1) := transfer rec_ten (by omega) (dvd_mul_right _ _)
  have he : ds (10*x)=ds x := by simpa using ds_mul_pow hxp 1
  rw [he,hx,show m-1+1=m by omega] at ht
  exact recurring_hit ht hm dvd_rfl

private lemma tlen (k : ℕ) : (terms k).length=k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [terms,List.length_cons,ih]

private lemma index_value (k : ℕ) : a (k+1)=value k := by
  unfold a
  rw [if_neg (by omega)]
  rw [List.getD_reverse _ (by rw [tlen]; omega),tlen]
  have h : k+1+1-1-(k+1-1)=1 := by omega
  rw [h]
  cases k <;> rfl

private lemma bijective : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  refine ⟨?_,?_,?_⟩
  · rintro (_|n) hn
    · exact False.elim (by exact Nat.not_succ_le_zero 0 hn)
    · exact (index_value n) ▸ value_pos n
  · rintro (_|i) hi (_|j) hj h
    all_goals first | exact False.elim (Nat.not_succ_le_zero 0 hi) |
      exact False.elim (Nat.not_succ_le_zero 0 hj) | skip
    rw [index_value,index_value] at h
    exact congrArg Nat.succ (value_injective h)
  · intro m hm
    obtain ⟨k,hk⟩ := all_visited hm
    exact ⟨k+1,by change 1 ≤ k+1; omega,(index_value k).trans hk⟩

end DigitMod

theorem DigitMod.permutation :
    Set.BijOn OMA.S_oeis_a380494.a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := DigitMod.bijective

#print axioms DigitMod.permutation
