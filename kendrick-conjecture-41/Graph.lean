import Mathlib.Tactic

namespace Kendrick41

-- Parameter t=n-2. Carries a,b are at the source, c,d at the target.
def Columns (g k a b c d l h : ℤ) :=
  0 ≤ a ∧ a < k ∧ 0 ≤ b ∧ b < k ∧ 0 ≤ c ∧ c < k ∧ 0 ≤ d ∧ d < k ∧
  0 ≤ l ∧ l < g ∧ 0 ≤ h ∧ h < g ∧ k*l+b = h+g*d ∧ k*h+c = l+g*a

private theorem small {k g w s : ℤ} (hk : 0 < k) (rel : 5*g=6*k+1)
    (eqn : k*w=s) (lo : -5*(k-1) ≤ s) (hi : s ≤ 5*(g-1)+(k-1)) :
    -4 ≤ w ∧ w ≤ 6 := by
  constructor
  · by_contra! bad
    have := mul_nonneg hk.le (show 0 ≤ -5-w by omega)
    nlinarith
  · by_contra! bad
    have := mul_nonneg hk.le (show 0 ≤ w-7 by omega)
    nlinarith

theorem linearize {g k a b c d l h : ℤ}
    (rel : 5*g=6*k+1) (e : Columns g k a b c d l h) :
    ∃ u v : ℤ, (-4 ≤ u ∧ u ≤ 6) ∧ (-4 ≤ v ∧ v ≤ 6) ∧
      5*h=6*a+v ∧ d=k*u-5*h+5*b ∧ 5*l=6*d+u ∧ 5*c=5*l+a-k*v := by
  obtain ⟨ha,ha',hb,hb',hc,hc',hd,hd',hl,hl',hh,hh',e1,e2⟩ := e
  have H : k*(5*l-6*d)=5*h+d-5*b := by linear_combination 5*e1+d*rel
  have J : k*(5*h-6*a)=5*l+a-5*c := by linear_combination 5*e2+a*rel
  have U := small (by omega : 0<k) rel H (by omega) (by omega)
  have V := small (by omega : 0<k) rel J (by omega) (by omega)
  exact ⟨_, _, U, V, by ring, by linarith only [H], by ring, by linarith only [J]⟩


inductive State where
  | start | z | p | q | r | t | m | pRev | qRev | rRev | tRev
  deriving DecidableEq, Repr

inductive System where
  | family (t : ℤ)
  | reference

def System.base : System → ℤ
  | .family t => 77+30*t
  | .reference => 36

def System.mult : System → ℤ
  | .family t => 64+25*t
  | .reference => 10

def System.Valid : System → Prop
  | .family t => 0 ≤ t
  | .reference => True

def coords : System → State → ℤ × ℤ
  | .family _, .start => (0, 0)
  | .family _, .z => (0, 0)
  | .family t, .p => (7 + 5*t, 59 + 25*t)
  | .family t, .q => (32 + 10*t, 58 + 20*t)
  | .family t, .r => (5 + 5*t, 31 + 15*t)
  | .family t, .t => (4, 56 + 20*t)
  | .family t, .m => (63 + 25*t, 63 + 25*t)
  | .family t, .pRev => (59 + 25*t, 7 + 5*t)
  | .family t, .qRev => (58 + 20*t, 32 + 10*t)
  | .family t, .rRev => (31 + 15*t, 5 + 5*t)
  | .family t, .tRev => (56 + 20*t, 4)
  | .reference, .start => (0, 0)
  | .reference, .z => (0, 0)
  | .reference, .p => (9, 8)
  | .reference, .q => (1, 4)
  | .reference, .r => (5, 8)
  | .reference, .t => (1, 0)
  | .reference, .m => (9, 9)
  | .reference, .pRev => (8, 9)
  | .reference, .qRev => (4, 1)
  | .reference, .rRev => (8, 5)
  | .reference, .tRev => (0, 1)

-- The directed template and its low/high digit witnesses.
def next : State → List State
  | .start => [.p]
  | .z => [.p, .z]
  | .p => [.q]
  | .q => [.r]
  | .r => [.t]
  | .t => [.m, .tRev]
  | .m => [.m, .tRev]
  | .pRev => [.p, .z]
  | .qRev => [.pRev]
  | .rRev => [.qRev]
  | .tRev => [.rRev]

def digits : System → State → State → ℤ × ℤ
  | .family t, .start, .p => (71 + 30*t, 1)
  | .family t, .z, .p => (71 + 30*t, 1)
  | .family _, .z, .z => (0, 0)
  | .family t, .p, .q => (69 + 24*t, 9 + 6*t)
  | .family t, .q, .r => (37 + 18*t, 39 + 12*t)
  | .family t, .r, .t => (67 + 24*t, 7 + 6*t)
  | .family t, .t, .m => (75 + 30*t, 5)
  | .family _, .t, .tRev => (4, 4)
  | .family t, .m, .m => (76 + 30*t, 76 + 30*t)
  | .family t, .m, .tRev => (5, 75 + 30*t)
  | .family t, .pRev, .p => (72 + 30*t, 72 + 30*t)
  | .family t, .pRev, .z => (1, 71 + 30*t)
  | .family t, .qRev, .pRev => (9 + 6*t, 69 + 24*t)
  | .family t, .rRev, .qRev => (39 + 12*t, 37 + 18*t)
  | .family t, .tRev, .rRev => (7 + 6*t, 67 + 24*t)
  | .reference, .start, .p => (29, 2)
  | .reference, .z, .p => (29, 2)
  | .reference, .z, .z => (0, 0)
  | .reference, .p, .q => (17, 34)
  | .reference, .q, .r => (29, 6)
  | .reference, .r, .t => (1, 18)
  | .reference, .t, .m => (33, 6)
  | .reference, .t, .tRev => (4, 4)
  | .reference, .m, .m => (35, 35)
  | .reference, .m, .tRev => (6, 33)
  | .reference, .pRev, .p => (31, 31)
  | .reference, .pRev, .z => (2, 29)
  | .reference, .qRev, .pRev => (34, 17)
  | .reference, .rRev, .qRev => (6, 29)
  | .reference, .tRev, .rRev => (18, 1)
  | _, _, _ => (0,0)

def Outer (s : State) (l h : ℤ) := s = .start → 0 < l ∧ 0 < h

set_option maxHeartbeats 0
-- All valid successors, including successors proposed outside the named table.
theorem exhaustive (m : System) (hm : m.Valid) (s : State) (c d l h : ℤ)
    (e : Columns m.base m.mult (coords m s).1 (coords m s).2 c d l h)
    (outer : Outer s l h) : (c,d) ∈ (next s).map (coords m) := by
  cases m with
  | family t =>
    change 0 ≤ t at hm
    obtain ⟨u,v,⟨ul,uu⟩,⟨vl,vu⟩,H,D,L,C⟩ := linearize (by dsimp [System.base,System.mult]; omega) e
    obtain ⟨_,_,_,_,cl,cu,dl,du,ll,lu,hl,hu,_,_⟩ := e
    cases s <;> simp [System.base,System.mult,coords,next,Outer,Prod.mk.injEq,-Prod.mk_zero_zero] at *
    all_goals interval_cases v <;> first | omega | (interval_cases u <;> omega)
  | reference =>
    obtain ⟨_,_,_,_,cl,cu,dl,du,ll,lu,hl,hu,e1,e2⟩ := e
    cases s <;> simp [System.base,System.mult,coords,next,Outer,Prod.mk.injEq,-Prod.mk_zero_zero] at *
    all_goals interval_cases l <;> omega

theorem realized (m : System) (hm : m.Valid) (s j : State) (mem : j ∈ next s) :
    Columns m.base m.mult (coords m s).1 (coords m s).2
      (coords m j).1 (coords m j).2 (digits m s j).1 (digits m s j).2 ∧
      Outer s (digits m s j).1 (digits m s j).2 := by
  cases s <;> simp [next] at mem
  all_goals first | subst j | rcases mem with rfl | rfl
  all_goals cases m <;> simp [System.Valid] at hm
  all_goals dsimp only [System.base, System.mult, coords, digits, Columns, Outer]
  all_goals refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals first | omega | (solve | ring) | (intro h; cases h)

-- Kendrick's unpruned carry graph uses a separate starting vertex.
abbrev Raw := Option (ℤ × ℤ)

def enc (m : System) (s : State) : Raw :=
  if s = .start then none else some (coords m s)

def Edge (m : System) (x y : Raw) : Prop :=
  ∃ c d l h : ℤ, y = some (c,d) ∧
    Columns m.base m.mult (x.getD (0,0)).1 (x.getD (0,0)).2 c d l h ∧
    (x = none → 0 < l ∧ 0 < h)

private theorem coords_enc (m : System) (s : State) :
    (enc m s).getD (0,0) = coords m s := by
  cases m <;> cases s <;> rfl

@[simp] private theorem enc_none (m : System) (s : State) :
    enc m s = none ↔ s = .start := by cases s <;> simp [enc]

private theorem inj (m : System) (hm : m.Valid) : Function.Injective (enc m) := by
  intro s j eq
  cases m <;> cases s <;> cases j <;>
    simp_all [enc,coords,System.Valid,Prod.mk.injEq,-Prod.mk_zero_zero] <;> omega

theorem edges_from_named (m : System) (hm : m.Valid) (s : State) (y : Raw) :
    Edge m (enc m s) y ↔ ∃ j ∈ next s, y = enc m j := by
  constructor
  · rintro ⟨c,d,l,h,rfl,e,outer⟩
    rw [coords_enc] at e
    have hmem := exhaustive m hm s c d l h e (by simpa [Outer] using outer)
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp hmem
    have hjs : j ≠ .start := by intro he; subst j; cases s <;> simp [next] at hj
    exact ⟨j,hj,by simp [enc,hjs,eq]⟩
  · rintro ⟨j,hj,rfl⟩
    have hjs : j ≠ .start := by intro he; subst j; cases s <;> simp [next] at hj
    obtain ⟨e,outer⟩ := realized m hm s j hj
    exact ⟨(coords m j).1,(coords m j).2,_,_,by simp [enc,hjs],by rwa [coords_enc],by simpa [Outer] using outer⟩

def Arc (s j : State) := j ∈ next s

theorem edge_enc (m : System) (hm : m.Valid) (s j : State) :
    Edge m (enc m s) (enc m j) ↔ Arc s j := by
  rw [edges_from_named m hm]
  constructor
  · rintro ⟨j',h,e⟩
    exact (inj m hm e) ▸ h
  · exact fun h => ⟨j,h,rfl⟩

inductive Walk {α : Type} (E : α → α → Prop) : α → α → Prop where
  | stay (a : α) : Walk E a a
  | step {a b c} : E a b → Walk E b c → Walk E a c

private theorem walk_enc (m : System) (hm : m.Valid) {a b} (h : Walk Arc a b) :
    Walk (Edge m) (enc m a) (enc m b) := by
  induction h with
  | stay => exact .stay _
  | step e _ ih => exact .step ((edge_enc m hm _ _).mpr e) ih

private theorem walk_closed (m : System) (hm : m.Valid) {a b}
    (h : Walk (Edge m) a b) : ∀ s, a = enc m s → ∃ j, b = enc m j := by
  induction h with
  | stay => exact fun s hs => ⟨s,hs⟩
  | step e _ ih =>
    intro s hs
    rw [hs] at e
    obtain ⟨j,_,eq⟩ := (edges_from_named m hm _ _).mp e
    exact ih j eq

private def search : ℕ → State → State → Bool
  | 0,s,j => s == j
  | d+1,s,j => s == j || (next s).any (fun i => search d i j)

private theorem search_sound (d : ℕ) (s j : State) (h : search d s j = true) : Walk Arc s j := by
  induction d generalizing s with
  | zero => have eq : s=j := by simpa [search] using h
            subst j; exact .stay _
  | succ d ih =>
    simp [search] at h
    rcases h with eq | ⟨i,hi,hij⟩
    · subst j; exact .stay _
    · exact .step hi (ih i hij)

def Even (a : Raw) := ∃ c : ℤ, a = some (c,c)
def Odd (m : System) (a : Raw) := a ≠ none ∧ Edge m a (a.map Prod.swap)
def Young (m : System) (a : Raw) :=
  Walk (Edge m) none a ∧ ∃ p, Walk (Edge m) a p ∧ (Even p ∨ Odd m p)

private theorem even_enc (m : System) (hm : m.Valid) (s : State) :
    Even (enc m s) ↔ s = .z ∨ s = .m := by
  cases m <;> cases s <;> simp_all [Even,enc,coords,System.Valid,Prod.mk.injEq,-Prod.mk_zero_zero] <;> omega

private def swapState : State → State
  | .p => .pRev | .pRev => .p | .q => .qRev | .qRev => .q
  | .r => .rRev | .rRev => .r | .t => .tRev | .tRev => .t
  | s => s

private theorem swap_enc (m : System) (s : State) :
    (enc m s).map Prod.swap = enc m (swapState s) := by
  cases m <;> cases s <;> rfl

private theorem odd_enc (m : System) (hm : m.Valid) (s : State) :
    Odd m (enc m s) ↔ s ≠ .start ∧ Arc s (swapState s) := by
  simp [Odd,swap_enc,edge_enc m hm]

private theorem enc_young (m : System) (hm : m.Valid) (s : State) : Young m (enc m s) := by
  have fromStart := search_sound 11 .start s (by cases s <;> decide)
  have toPivot := search_sound 11 s .z (by cases s <;> decide)
  exact ⟨walk_enc m hm fromStart, enc m .z, walk_enc m hm toPivot,
    Or.inl ((even_enc m hm .z).mpr (Or.inl rfl))⟩

abbrev Vertex (m : System) := {a : Raw // Young m a}

private noncomputable def identify (m : System) (hm : m.Valid) : State ≃ Vertex m :=
  Equiv.ofBijective (fun s => ⟨enc m s, enc_young m hm s⟩)
    ⟨fun _ _ h => inj m hm (congrArg Subtype.val h), by
      intro a
      obtain ⟨s,hs⟩ := walk_closed m hm a.property.1 .start rfl
      exact ⟨s, Subtype.ext hs.symm⟩⟩

-- The comparison is on the pruned graphs, including both pivot predicates.
theorem conjecture41 (n : ℤ) (hn : 2 ≤ n) :
    let m := System.family (n-2)
    ∃ f : Vertex m ≃ Vertex .reference,
      (∀ a b, Edge m a.val b.val ↔ Edge .reference (f a).val (f b).val) ∧
      (∀ a, Even a.val ↔ Even (f a).val) ∧
      (∀ a, Odd m a.val ↔ Odd .reference (f a).val) := by
  dsimp only
  let m := System.family (n-2)
  have hm : m.Valid := by change 0 ≤ n-2; omega
  let e := identify m hm
  let b := identify .reference trivial
  refine ⟨e.symm.trans b, ?_, ?_, ?_⟩
  · intro x y
    obtain ⟨i,rfl⟩ := e.surjective x
    obtain ⟨j,rfl⟩ := e.surjective y
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    erw [e.symm_apply_apply i, e.symm_apply_apply j]
    exact (edge_enc m hm i j).trans (edge_enc .reference trivial i j).symm
  · intro x
    obtain ⟨i,rfl⟩ := e.surjective x
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    erw [e.symm_apply_apply i]
    exact (even_enc m hm i).trans (even_enc .reference trivial i).symm
  · intro x
    obtain ⟨i,rfl⟩ := e.surjective x
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    erw [e.symm_apply_apply i]
    exact (odd_enc m hm i).trans (odd_enc .reference trivial i).symm

#print axioms conjecture41
end Kendrick41
