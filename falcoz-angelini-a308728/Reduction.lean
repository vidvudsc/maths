import Mathlib

/-!
# OEIS A308728: digits of two contiguous terms sum to a prime

Source: https://oeis.org/A308728
Credit: Sudharsan Rajendiran

A308728 is the lexicographically earliest sequence of distinct positive integers, starting with a(1) = 1, such that
the digits of any two contiguous terms sum up to a prime. Eric Angelini and Jean-Marc Falcoz (Jun 2019) conjecture that this sequence is a permutation of the positive
integers.

Conventions: offset 1. The sequence is built greedily: each new term is the least positive integer
not yet used that has the property with the previous term (the standard greedy rule; no
lookahead was needed for the listed data, which this reproduces). The digit sum of `x` is `(Nat.digits 10 x).sum`. `terms k` is the list
`[a(k+1), ..., a(1)]` (newest first). If no admissible value existed, `sInf` would return the junk
value 0, which would break the permutation claim.
-/

namespace OMA.S_oeis_a308728

/-- Decimal digit sum. -/
def ds (x : ℕ) : ℕ := (Nat.digits 10 x).sum

/-- The adjacency property between consecutive terms `x` and `m`. -/
def P (x m : ℕ) : Prop := (ds x + ds m).Prime

/-- The least positive integer not in `l` having the property with the newest term of `l`. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ P (l.headD 0) m}

/-- `terms k = [a(k+1), ..., a(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A308728(n) for `n ≥ 1` (the value at `n = 0` is a junk value). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

end OMA.S_oeis_a308728

/-!
Angelini and Falcoz's prime-digit-sum permutation conjecture follows from two
published results about primes. H1 is a fixed relative-error corollary of
Matomäki, Maynard and Shao, Vinogradov’s theorem with almost equal summands,
Theorem 1.1 (https://doi.org/10.1112/plms.12040). H2 is the short relative
interval consequence of the prime number theorem and also follows from the
same Theorem 1.1. The reduction below checks the entire deduction from these
two analytic inputs. The decimal counting argument is adapted from A308727.
-/

namespace OMA.R_oeis_a308728_R1

/-- Almost equal ternary prime representations, with fixed slack. -/
def H1 : Prop := ∃ T : ℕ, ∀ n ≥ T, Odd n →
  ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p+q+r=n ∧
    (29*n ≤ 100*p ∧ 100*p ≤ 38*n) ∧ (29*n ≤ 100*q ∧ 100*q ≤ 38*n) ∧
    (29*n ≤ 100*r ∧ 100*r ≤ 38*n)

/-- Every sufficiently large relative interval (d, d+d/J] contains a prime. -/
def H2 : Prop := ∀ J : ℕ, 0<J → ∃ N : ℕ, ∀ d ≥ N, ∃ p : ℕ,
  p.Prime ∧ d<p ∧ J*(p-d) ≤ d

end OMA.R_oeis_a308728_R1

namespace PrimeDigits
open OMA.S_oeis_a308728

lemma ds_pow (j : ℕ) : ds (10^j) = 1 := by
  unfold ds
  have hd := Nat.digits_base_pow_mul (b := 10) (k := j) (m := 1) (by decide) (by decide)
  simpa using congrArg List.sum hd

lemma ds_block {L j : ℕ} (hj : j < L) (x : ℕ) :
    ds (10^j + 10^L*x) = ds x+1 := by
  by_cases hx : x = 0
  · subst x
    simpa only [Nat.mul_zero,Nat.add_zero,show ds 0 = 0 by decide,Nat.zero_add] using ds_pow j
  have hlow : (10:ℕ)^j < 10^L := Nat.pow_lt_pow_right (by decide) hj
  have hlen := (Nat.digits_length_le_iff (b := 10) (k := L) (by decide) _).mpr hlow
  have eq := Nat.digits_append_zeroes_append_digits (b := 10) (k := L-(Nat.digits 10 (10^j)).length)
    (n := 10^j) (m := x) (by decide) (by omega)
  rw [Nat.add_sub_of_le hlen] at eq
  unfold ds
  rw [← eq]
  simp only [List.sum_append, List.sum_replicate_nat, Nat.mul_zero, add_zero]
  have := ds_pow j
  unfold ds at this
  omega

private def blockSet (L : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | d+1 => ((blockSet L d) ×ˢ Finset.range L).image (fun z => 10^z.2 + 10^L*z.1)

private lemma blockSet_spec (L d : ℕ) :
    (blockSet L d).card = L^d ∧
      ∀ x ∈ blockSet L d, ds x=d ∧ x<10^(L*d) := by
  induction d with
  | zero => simp [blockSet,ds]
  | succ d ih =>
    constructor
    · rw [blockSet,Finset.card_image_of_injOn]
      · simp [ih.1,pow_succ]
      · rintro ⟨x,i⟩ hxi ⟨y,j⟩ hyj he
        have hi := Finset.mem_range.mp (Finset.mem_product.mp hxi).2
        have hj := Finset.mem_range.mp (Finset.mem_product.mp hyj).2
        change 10^i + 10^L*x = 10^j + 10^L*y at he
        have h1 : (10:ℕ)^i < 10^L := Nat.pow_lt_pow_right (by decide) hi
        have h2 : (10:ℕ)^j < 10^L := Nat.pow_lt_pow_right (by decide) hj
        have hmod := congrArg (fun z : ℕ => z % 10^L) he
        simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2] at hmod
        have hij : i=j := Nat.pow_right_injective (by decide : 2 ≤ 10) hmod
        subst j
        have hxy := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (10:ℕ)^L) (Nat.add_left_cancel he)
        simp [hxy]
    · intro x hx
      obtain ⟨⟨y,j⟩,hy,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hy,hj⟩ := Finset.mem_product.mp hy
      obtain ⟨hs,hl⟩ := ih.2 y hy
      have hj' := Finset.mem_range.mp hj
      change ds (10^j+10^L*y) = d+1 ∧ 10^j+10^L*y < _
      refine ⟨(ds_block hj' y).trans (by rw [hs]),?_⟩
      have hlo : (10:ℕ)^j < 10^L := Nat.pow_lt_pow_right (by decide) hj'
      calc
        10^j + 10^L*y < 10^L*(y+1) := by rw [Nat.mul_succ]; omega
        _ ≤ 10^L * 10^(L*d) := Nat.mul_le_mul_left _ hl
        _ = _ := by rw [Nat.mul_succ,pow_add]; ac_rfl

lemma ds_le_digits (x : ℕ) : ds x ≤ 9*(Nat.digits 10 x).length := by
  have aux (l : List ℕ) (h : ∀ a ∈ l, a ≤ 9) : l.sum ≤ 9*l.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have ha := h a (by simp)
      have ht := ih (fun v hv => h v (by simp [hv]))
      simp only [List.sum_cons,List.length_cons,Nat.mul_succ]
      omega
  exact aux _ (fun _ hv => by have := Nat.digits_lt_base (by decide : 1 < 10) hv; omega)

end PrimeDigits

namespace PrimeDigits
open OMA.R_oeis_a308728_R1

open OMA.S_oeis_a308728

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

private lemma step (k : ℕ) : 0 < value (k+1) ∧ value (k+1) ∉ terms k ∧ P (value k) (value (k+1)) := by
  apply Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ terms k ∧ P (value k) m})
  let D := ds (value k)
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (D+1)
  let t := p-D
  have ht : 0<t := by dsimp [t]; omega
  have hsum : D+t=p := by dsimp [t]; omega
  let L := (terms k).length+2
  have hspec := blockSet_spec L t
  have hcard : (terms k).toFinset.card < (blockSet L t).card := by
    have hlen := List.toFinset_card_le (terms k)
    have hL : L ≤ L^t := Nat.le_pow (by omega)
    rw [hspec.1]
    dsimp [L] at *
    omega
  obtain ⟨x,hx,hout⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨hd,_⟩ := hspec.2 _ hx
  have hp : 0 < x := by
    by_contra! h
    have he : x=0 := by omega
    rw [he,show ds 0=0 by decide] at hd
    omega
  exact ⟨x,hp,by simpa using hout,by change (D+ds x).Prime; rwa [hd,hsum]⟩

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

private def Missing (y : ℕ) := ∀ k, value k ≠ y

private lemma upper {k y : ℕ} (hy : 0<y) (hm : Missing y) (hp : (ds (value k)+ds y).Prime) :
    value (k+1) ≤ y := by
  apply Nat.sInf_le (s := {m : ℕ | 0 < m ∧ m ∉ terms k ∧ P (value k) m})
  refine ⟨hy,?_,hp⟩
  intro hh
  obtain ⟨i,_,hi⟩ := mem_terms.mp hh
  exact hm i hi.symm

private def SmallMissing (K d : ℕ) :=
  ∃ x, 0<x ∧ ds x=d ∧ Missing x ∧ x<10^(K*d)

private lemma propagate {y d K : ℕ} (hy : 0<y) (hm : Missing y) (hd : 0<d)
    (he : (d+ds y).Prime) (hb : y<10^(K*d)) : SmallMissing (10^K+1) d := by
  classical
  let L := 10^K+1
  let S := blockSet L d
  obtain ⟨hcard,hspec⟩ := blockSet_spec L d
  by_contra h
  have each (x : S) : ∃ k, value k = x.val := by
    by_contra! miss
    obtain ⟨hx,hl⟩ := hspec x x.property
    have hpos : 0 < x.val := by
      by_contra! h0
      have hh : x.val=0 := by omega
      rw [hh,show ds 0=0 by decide] at hx
      omega
    exact h ⟨x,hpos,hx,miss,hl⟩
  let ix (x : S) := Classical.choose (each x)
  have hv (x : S) : value (ix x) = x.val := Classical.choose_spec (each x)
  have hsucc (x : S) : value (ix x+1) ≤ y :=
    upper hy hm (by rw [hv,(hspec x x.property).1]; exact he)
  let f (x : S) : Fin (y+1) := ⟨value (ix x+1),by have := hsucc x; omega⟩
  have hinj : Function.Injective f := by
    intro x z heq
    have eqv : value (ix x+1) = value (ix z+1) := congrArg Fin.val heq
    have hix : ix x=ix z := Nat.succ.inj (value_injective eqv)
    exact Subtype.ext ((hv x).symm.trans (hix ▸ hv z))
  have hle := Fintype.card_le_of_injective f hinj
  have hle' : (blockSet L d).card ≤ y+1 := by simpa [S] using hle
  rw [hcard] at hle'
  have hl : (10^K)^d < L^d := Nat.pow_lt_pow_left (by dsimp [L]; omega) (by omega)
  rw [pow_mul] at hb
  omega

private lemma enlarge {K s d C : ℕ} (h : SmallMissing K s) (hd : 0<d)
    (he : (d+s).Prime) (hle : s≤C*d) : SmallMissing (10^(K*C)+1) d := by
  obtain ⟨x,hx,hs,hm,hb⟩ := h
  apply propagate hx hm hd (hs ▸ he)
  apply hb.trans_le
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hle

private lemma start {y b : ℕ} (hy : 0<y) (hm : Missing y) (hb : 0<b)
    (he : (b+ds y).Prime) : SmallMissing (10^(y+1)+1) b := by
  apply propagate hy hm hb he
  have hl : y+1≤(y+1)*b := Nat.le_mul_of_pos_right _ hb
  exact (Nat.lt_succ_self y).trans ((Nat.lt_pow_self (by decide : 1<10)).trans_le
    (Nat.pow_le_pow_right (by decide) hl))

private lemma odd_path (hA : H1) (y : ℕ) (hy : 0<y) (hm : Missing y) :
    ∃ K : ℕ, ∀ d : ℕ, 0<d → Odd (d+ds y) → SmallMissing K d := by
  obtain ⟨T,hT⟩ := hA
  let a := ds y
  let scale := 200*(a+T+2)
  let grow (K : ℕ) := 10^(K*5)+1
  let B := 10^(y+1)+1
  refine ⟨10^(grow (grow (grow B))*scale)+1,?_⟩
  intro d hd ho
  let x := 100*(d+a+T+1)
  obtain ⟨P,hP,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul x (by dsimp [x]; omega)
  let n := 2*P+d+a
  have hn : T≤n := by dsimp [n,x] at *; omega
  have hodd : Odd n := by
    obtain ⟨j,hj⟩ := ho
    exact ⟨P+j,by dsimp [n,a] at *; omega⟩
  obtain ⟨p,q,r,hp,hq,hr,hsum,he1,he2,he3⟩ := hT n hn hodd
  let b := r-a
  let c := P-b
  let f := p-d
  let e := P-f
  have hsz : x=100*(d+a+T+1) := rfl
  have hne : n=2*P+d+a := rfl
  obtain ⟨hpl,hpu⟩ := he1
  obtain ⟨hrl,hru⟩ := he3
  have hb : a+b=r := by dsimp [b]; omega
  have hc : b+c=P := by dsimp [c,b]; omega
  have hf : d+f=p := by dsimp [f]; omega
  have he : e+f=P := by dsimp [e,f]; omega
  have hce : c+e=q := by omega
  have hpos : 0<b ∧ 0<c ∧ 0<e ∧ 0<f := by omega
  have hratio : b≤5*c ∧ c≤5*e ∧ e≤5*f := by omega
  have hbig : f ≤ scale*d := by
    have hh : a+T+1 ≤ (a+T+1)*d := Nat.le_mul_of_pos_right _ hd
    dsimp [scale]
    nlinarith only [hh,hsz,hu,hf,he,Nat.zero_le e]
  have hm1 : SmallMissing B b := start hy hm hpos.1 (by change (b+a).Prime; rwa [add_comm,hb])
  have hm2 : SmallMissing (grow B) c := enlarge hm1 hpos.2.1 (by rwa [add_comm,hc]) hratio.1
  have hm3 : SmallMissing (grow (grow B)) e := enlarge hm2 hpos.2.2.1 (by rwa [add_comm,hce]) hratio.2.1
  have hm4 : SmallMissing (grow (grow (grow B))) f :=
    enlarge hm3 hpos.2.2.2 (by rwa [add_comm,he]) hratio.2.2
  exact enlarge hm4 hd (hf ▸ hp) hbig

private lemma uniform_missing (hA : H1) {y : ℕ} (hy : 0<y) (hm : Missing y) :
    ∃ K : ℕ, ∀ d : ℕ, 0<d → SmallMissing K d := by
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (ds y+3)
  let b := p-ds y
  have hsum : b+ds y=p := by dsimp [b]; omega
  have hb : 0<b := by dsimp [b]; omega
  obtain ⟨z,hz,hds,hmz,_⟩ := start hy hm hb (hsum ▸ hprime)
  obtain ⟨K,hK⟩ := odd_path hA y hy hm
  obtain ⟨L,hL⟩ := odd_path hA z hz hmz
  refine ⟨max K L,?_⟩
  intro d hd
  have mono {I : ℕ} (hi : I ≤ max K L) (h : SmallMissing I d) : SmallMissing (max K L) d := by
    obtain ⟨v,hv,he,hm',hb'⟩ := h
    exact ⟨v,hv,he,hm',hb'.trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hi))⟩
  by_cases ho : Odd (d+ds y)
  · exact mono (le_max_left _ _) (hK d hd ho)
  · have hpo := hprime.odd_of_ne_two (by omega)
    apply mono (le_max_right _ _) (hL d hd ?_)
    rw [hds]
    rw [Nat.odd_iff] at hpo ho ⊢
    omega

private lemma surjective_pos (hA : H1) (hB : H2) {m : ℕ} (hm : 0 < m) : ∃ k, value k=m := by
  by_contra! miss
  obtain ⟨K,hK⟩ := uniform_missing hA hm miss
  let J := 10*(K+1)
  obtain ⟨N,hN⟩ := hB J (by dsimp [J]; omega)
  let L := (K+1)*(2*N+4)
  have bound (k : ℕ) : value k < 10^L := by
    induction k with
    | zero =>
      rw [value_zero]
      exact one_lt_pow₀ (by decide : 1 < (10:ℕ)) (by dsimp [L]; positivity)
    | succ k ih =>
      let d := ds (value k)
      have hd : d≤9*L := (ds_le_digits _).trans (Nat.mul_le_mul_left 9
        ((Nat.digits_length_le_iff (by decide) _).mpr ih))
      obtain ⟨p,hp,hl,hu⟩ : ∃ p : ℕ, p.Prime ∧ d<p ∧ K*(p-d) ≤ L := by
        by_cases hn : N≤d
        · obtain ⟨p,hp,hl,hu⟩ := hN d hn
          refine ⟨p,hp,hl,?_⟩
          dsimp [J] at hu
          nlinarith only [hu,hd,Nat.zero_le (p-d),Nat.zero_le L]
        · obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (d+1) (by omega)
          refine ⟨p,hp,by omega,?_⟩
          have h : p-d≤2*N+4 := by omega
          dsimp [L]
          nlinarith only [Nat.mul_le_mul_left K h,Nat.zero_le N]
      obtain ⟨y,hy,he,hy',hsize⟩ := hK (p-d) (by omega)
      exact (upper hy hy' (by change (d+ds y).Prime; rwa [he,Nat.add_sub_of_le hl.le])).trans_lt
        (hsize.trans_le (Nat.pow_le_pow_right (by decide) hu))
  let f (k : ℕ) : Fin (10^L) := ⟨value k,bound k⟩
  exact not_injective_infinite_finite f (fun i j h => value_injective (congrArg Fin.val h))

private lemma tlen (k : ℕ) : (terms k).length=k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [terms,List.length_cons,ih]

private lemma index_value (k : ℕ) : a (k+1)=value k := by
  unfold a
  rw [List.getD_reverse _ (by rw [tlen]; omega),tlen]
  have h : k+1+1-1-(k+1-1)=1 := by omega
  rw [h]
  cases k <;> rfl

private lemma bijective (hA : H1) (hB : H2) : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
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
    obtain ⟨k,hk⟩ := surjective_pos hA hB hm
    exact ⟨k+1,by change 1 ≤ k+1; omega,(index_value k).trans hk⟩

end PrimeDigits

namespace OMA.R_oeis_a308728_R1
theorem main : H1 → H2 → Set.BijOn OMA.S_oeis_a308728.a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := PrimeDigits.bijective
end OMA.R_oeis_a308728_R1

#print axioms OMA.R_oeis_a308728_R1.main


namespace PrimeDigitAnalytic

open Filter Topology

/-- Theorem 1.1 of Matomäki, Maynard and Shao, specialized to θ = 3/5. -/
def AlmostEqualThreePrimes : Prop :=
  ∃ T : ℕ, ∀ n ≥ T, Odd n → ∃ p q r : ℕ,
    p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n ∧
    (∀ u ∈ [p,q,r], |(u : ℝ) - (n : ℝ)/3| ≤ (n : ℝ) ^ (3/5 : ℝ))

private lemma precision (J : ℕ) (hJ : 0 < J) :
    ∃ T : ℕ, ∀ n ≥ T, (n : ℝ) ^ (3/5 : ℝ) * J ≤ n := by
  have ht := (tendsto_rpow_neg_atTop (y := (2/5 : ℝ)) (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hj : (0:ℝ) < J := by exact_mod_cast hJ
  have h := ht.eventually_lt_const (show (0:ℝ) < 1/(J:ℝ) by positivity)
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  refine ⟨T+1,fun n hn => ?_⟩
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : (n:ℝ) ^ (-(2/5:ℝ)) < 1/(J:ℝ) := hT n (by omega)
  have he' := (lt_div_iff₀ hj).mp he
  have hr : (n:ℝ) ^ (3/5:ℝ) = (n:ℝ) ^ (-(2/5:ℝ)) * n := by
    conv_lhs => rw [show (3/5:ℝ) = -(2/5:ℝ)+1 by norm_num, Real.rpow_add hp,Real.rpow_one]
  rw [hr]
  nlinarith only [mul_lt_mul_of_pos_right he' hp]

private lemma balanced (h : AlmostEqualThreePrimes) : ∃ T : ℕ, ∀ n ≥ T, Odd n →
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p+q+r=n ∧
    (29*n ≤ 100*p ∧ 100*p ≤ 38*n) ∧ (29*n ≤ 100*q ∧ 100*q ≤ 38*n) ∧
    (29*n ≤ 100*r ∧ 100*r ≤ 38*n) := by
  obtain ⟨A,hA⟩ := h
  obtain ⟨B,hB⟩ := precision 100 (by decide)
  refine ⟨max A B,fun n hn ho => ?_⟩
  obtain ⟨p,q,r,hp,hq,hr,hs,he⟩ := hA n (by omega) ho
  have hprec := hB n (by omega)
  norm_num at hprec
  have each (u : ℕ) (hu : u ∈ [p,q,r]) : 29*n ≤ 100*u ∧ 100*u ≤ 38*n := by
    obtain ⟨hl,hh⟩ := abs_le.mp (he u hu)
    constructor
    · exact_mod_cast (by linarith : (29:ℝ)*n ≤ 100*u)
    · exact_mod_cast (by linarith : (100:ℝ)*u ≤ 38*n)
  exact ⟨p,q,r,hp,hq,hr,hs,each p (by simp),each q (by simp),each r (by simp)⟩

private lemma gap (h : AlmostEqualThreePrimes) :
    ∀ J : ℕ, 0 < J → ∃ N : ℕ, ∀ d ≥ N, ∃ p : ℕ, p.Prime ∧ d < p ∧ J*(p-d) ≤ d := by
  intro J hJ
  obtain ⟨A,hA⟩ := h
  obtain ⟨B,hB⟩ := precision (100*J) (by omega)
  refine ⟨max (max A B) (12*J),fun d hd => ?_⟩
  let s := d/(12*J)
  have hs : 1 ≤ s := (Nat.le_div_iff_mul_le (by omega : 0 < 12*J)).mpr (by omega)
  have h1 : s*(12*J) ≤ d := Nat.div_mul_le_self _ _
  have h2 : d < (s+1)*(12*J) := by
    have h := Nat.mod_lt d (by omega : 0 < 12*J)
    have ht := Nat.mod_add_div d (12*J)
    change d < (d/(12*J)+1)*(12*J)
    nlinarith
  let c := 2*(d/2)+1+2*s
  have hc : d+2*s ≤ c ∧ c ≤ d+1+2*s := by dsimp [c]; omega
  let n := 3*c
  have hn : max A B ≤ n := by dsimp [n]; omega
  have ho : Odd n := ⟨3*(d/2)+3*s+1,by dsimp [n,c]; omega⟩
  obtain ⟨p,q,r,hp,_,_,_,he⟩ := hA n (by omega) ho
  have hbnd : n ≤ 100*J*s := by
    have hJs : J ≤ J*s := Nat.le_mul_of_pos_right _ hs
    have hsJ : s ≤ J*s := Nat.le_mul_of_pos_left _ hJ
    dsimp [n]
    nlinarith only [h2,hc.2,hJs,hsJ,hs]
  have hprec := hB n (by omega)
  push_cast at hprec
  have hsreal : (n : ℝ) ^ (3/5:ℝ) ≤ s := by
    have hcmp : (n:ℝ) ≤ (100*(J:ℝ))*s := by exact_mod_cast hbnd
    have hpos : (0:ℝ) < 100*J := by positivity
    apply le_of_mul_le_mul_right (a := 100*(J:ℝ)) _ hpos
    linarith
  obtain ⟨hl,hu⟩ := abs_le.mp (he p (by simp))
  have hcn : (n:ℝ) = 3*c := by exact_mod_cast (rfl : n=3*c)
  have hlow : c ≤ p+s := by exact_mod_cast (by linarith : (c:ℝ) ≤ p+s)
  have hupp : p ≤ c+s := by exact_mod_cast (by linarith : (p:ℝ) ≤ c+s)
  refine ⟨p,hp,by omega,?_⟩
  have hsub : p-d ≤ 4*s := by omega
  exact (Nat.mul_le_mul_left J hsub).trans (by nlinarith only [h1,Nat.zero_le (J*s)])

/-- The complete sequence conjecture from the published almost-equal-primes theorem. -/
theorem permutation_of_almost_equal_three_primes (h : AlmostEqualThreePrimes) :
    Set.BijOn OMA.S_oeis_a308728.a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} :=
  OMA.R_oeis_a308728_R1.main (balanced h) (gap h)

end PrimeDigitAnalytic

#print axioms PrimeDigitAnalytic.permutation_of_almost_equal_three_primes
