import LongTailSurplus

namespace CubicTrap.PentagonFactor.ThetaChords
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
variable {α : Type} [DecidableEq α]

/-- Vertex footprint of one undirected edge. -/
def ends : Sym2 α → Finset α :=
  Sym2.lift ⟨fun u v => {u,v},fun _ _ => Finset.pair_comm _ _⟩

@[simp] theorem ends_pair (u v : α) : ends s(u,v)=({u,v} : Finset α) := rfl

private theorem size_ends (a : Sym2 α) : (ends a).card≤2 := by
  induction a using Sym2.inductionOn with | _ x y => exact Finset.card_le_two

/-- Assign each marked vertex a single incident deleted edge. Edges
assigned two vertices form a matching; each other edge accounts for
at most one marked vertex. -/
private theorem matching_cover (D : Finset (Sym2 α)) (V : Finset α)
    (cover : ∀v∈V, ∃a∈D,v∈ends a) :
    ∃K⊆D, K.toSet.PairwiseDisjoint ends ∧ (∀a∈K, ends a⊆V) ∧ V.card≤D.card+K.card := by
  classical
  let choose (x : α) := if h : x∈V then Classical.choose (cover x h) else s(x,x)
  have assigned {x : α} (hx : x∈V) : choose x∈D ∧ x∈ends (choose x) := by
    simpa only [choose,dif_pos hx] using Classical.choose_spec (cover x hx)
  let F (a : Sym2 α) := V.filter (fun x=>choose x=a)
  let K := D.filter (fun a=>2≤(F a).card)
  have sub {a : Sym2 α} : F a⊆ends a := by
    intro x hx
    obtain ⟨inc,q⟩ := Finset.mem_filter.mp hx
    exact q ▸ (assigned inc).2
  have big (a : Sym2 α) : (F a).card≤2 := (Finset.card_le_card sub).trans (size_ends a)
  have full {a : Sym2 α} (h : a∈K) : F a=ends a :=
    Finset.eq_of_subset_of_card_le sub ((size_ends a).trans (Finset.mem_filter.mp h).2)
  have hk : K⊆D := Finset.filter_subset _ _
  refine ⟨K,hk,?_,?_,?_⟩
  · intro a ha b hb ne
    apply Finset.disjoint_left.mpr
    intro x xa xb
    rw [←full ha] at xa
    rw [←full hb] at xb
    exact ne ((Finset.mem_filter.mp xa).2.symm.trans (Finset.mem_filter.mp xb).2)
  · intro a ha
    rw [←full ha]
    exact Finset.filter_subset _ _
  · have incl : V⊆K.biUnion F ∪ (D\K).biUnion F := by
      intro x hx
      have xf : x∈F (choose x) := Finset.mem_filter.mpr ⟨hx,rfl⟩
      by_cases inK : choose x∈K
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨_,inK,xf⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨_,Finset.mem_sdiff.mpr ⟨(assigned hx).1,inK⟩,xf⟩)
    have total := (Finset.card_le_card incl).trans (Finset.card_union_le _ _)
    have l := Finset.card_biUnion_le_card_mul K F 2 (fun a _ => big a)
    have r := Finset.card_biUnion_le_card_mul (D\K) F 1 (by
      intro a h
      have off := Finset.mem_sdiff.mp h
      exact Nat.le_of_lt_succ (Nat.lt_of_not_ge (fun m=>off.2 (Finset.mem_filter.mpr ⟨off.1,m⟩))))
    have sum := Finset.card_sdiff_add_card_eq_card hk
    omega

/-- A spanning path in a theta augmented by chords has at least as many
pairwise vertex-disjoint omitted base edges between active junctions as
there are used chords. The old edge count is the theta Euler count. -/
theorem used_chords_require_matching (E : Finset (Sym2 α)) (Q : List α) (V : Finset α)
    (nd : Q.Nodup) (nonempty : Q≠[]) (balance : E.card=Q.length+1)
    (junctions : V.card=2*((edges Q).toFinset\E).card+2)
    (cubic : ∀x∈V, ∃N : Fin 3 ↪ α, ∀i, s(x,N i)∈ E ∪ (edges Q).toFinset) :
    let R := (edges Q).toFinset
    ∃K⊆E\R, K.toSet.PairwiseDisjoint ends ∧ (∀a∈K,ends a⊆V) ∧ (R\E).card≤K.card := by
  let R := (edges Q).toFinset
  have cover (x : α) (hx : x∈V) : ∃d∈E\R,x∈ends d := by
    obtain ⟨N,inc⟩ := cubic x hx
    have omitted : ∃ i, ¬Uses Q x (N i) := by
      by_contra! h
      have eqv := neighbors_of_two nd (show N 0≠N 1 from fun u=>(by decide : (0:Fin 3)≠1) (N.injective u))
        (h 0) (h 1) (h 2)
      rcases eqv with u|u
      all_goals have := N.injective u; contradiction
    obtain ⟨i,off⟩ := omitted
    have nq : s(x,N i)∉R := fun h=>off (Multiset.mem_toFinset.mp h)
    exact ⟨s(x,N i),Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp (inc i)).resolve_right nq,nq⟩,by simp⟩
  obtain ⟨K,hk,mat,sp,count⟩ := matching_cover (E\R) V cover
  refine ⟨K,hk,mat,sp,?_⟩
  have len : R.card=Q.length-1 := (Multiset.toFinset_card_of_nodup (edges_nodup nd)).trans (edges_card Q)
  have pos : 0<Q.length := List.length_pos_iff.mpr nonempty
  have one := Finset.card_sdiff_add_card E R
  have two := Finset.card_sdiff_add_card R E
  rw [Finset.union_comm] at two
  change V.card=2*(R\E).card+2 at junctions
  change (R\E).card≤K.card
  omega

/-- The poles together with the endpoints of the extra edges actually used. -/
def active (b c : α) (W : Finset (Sym2 α)) : Finset α := {b,c} ∪ W.biUnion ends

/-- A matching of extra edges joining nonpole vertices of a theta support. -/
structure Packing (E M : Finset (Sym2 α)) (b c : α) : Prop where
  poles : b≠c
  size (d) (hd : d∈M) : (ends d).card=2
  away (d) (hd : d∈M) : Disjoint ({b,c} : Finset α) (ends d)
  paired : M.toSet.PairwiseDisjoint ends
  atPole (x) (hx : x=b ∨ x=c) : ∃N : Fin 3 ↪ α, ∀i,s(x,N i)∈E
  inCorridor (d) (hd : d∈M) (x) (hx : x∈ends d) : ∃u v, u≠v ∧ s(x,u)∈E ∧ s(x,v)∈E

private theorem active_size {E M : Finset (Sym2 α)} {b c : α} (p : Packing E M b c)
    {W : Finset (Sym2 α)} (sub : W⊆M) : (active b c W).card=2*W.card+2 := by
  have dis : Disjoint ({b,c} : Finset α) (W.biUnion ends) := by
    apply Finset.disjoint_left.mpr
    rintro x xp xs
    obtain ⟨d,hd,xm⟩ := Finset.mem_biUnion.mp xs
    exact Finset.disjoint_left.mp (p.away d (sub hd)) xp xm
  have pw : W.toSet.PairwiseDisjoint ends := fun _ ha _ hb ne=>p.paired (sub ha) (sub hb) ne
  rw [active,Finset.card_union_of_disjoint dis,Finset.card_biUnion pw]
  simp [Finset.card_pair p.poles,Finset.sum_congr rfl (fun i hi=>p.size i (sub hi)),Nat.mul_comm,Nat.add_comm]

private theorem active_degree {E M : Finset (Sym2 α)} {b c : α} (p : Packing E M b c)
    {R : Finset (Sym2 α)} (sub : R\E⊆M) {x : α} (hx : x∈active b c (R\E)) :
    ∃N : Fin 3 ↪ α, ∀i,s(x,N i)∈ E ∪ R := by
  rcases Finset.mem_union.mp hx with pole|extra
  · obtain ⟨N,valid⟩ := p.atPole x (by simpa using pole)
    exact ⟨N,fun i=>Finset.mem_union_left _ (valid i)⟩
  obtain ⟨a,ha,xmem⟩ := Finset.mem_biUnion.mp extra
  obtain ⟨u,v,uv,eu,ev⟩ := p.inCorridor a (sub ha) x xmem
  obtain ⟨w,rfl⟩ : ∃w,a=s(x,w) := by
    induction a using Sym2.inductionOn with | _ a d =>
      rcases (by simpa using xmem : x=a ∨ x=d) with rfl|rfl
      · exact ⟨d,rfl⟩
      · exact ⟨a,Sym2.eq_swap⟩
  obtain ⟨on,off⟩ := Finset.mem_sdiff.mp ha
  have un : u≠w := fun eqv=>off (eqv ▸ eu)
  have vn : v≠w := fun eqv=>off (eqv ▸ ev)
  let f : Fin 3 → α := ![u,v,w]
  have inj : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [f]
  refine ⟨⟨f,inj⟩,fun i=>?_⟩
  fin_cases i
  · exact Finset.mem_union_left _ eu
  · exact Finset.mem_union_left _ ev
  · exact Finset.mem_union_right _ on

/-- Each used chord consumes a distinct deleted old edge whose two
endpoints are poles or endpoints of chords used by the same spanning path. -/
theorem matching_witness {E M : Finset (Sym2 α)} {b c : α} (p : Packing E M b c)
    (Q : List α) (nd : Q.Nodup) (pop : Q≠[]) (balance : E.card=Q.length+1)
    (allowed : (edges Q).toFinset⊆E ∪ M) :
    let R := (edges Q).toFinset
    ∃K⊆E\R, K.toSet.PairwiseDisjoint ends ∧ (∀a∈K,ends a⊆active b c (R\E)) ∧ (R\E).card≤K.card := by
  let R := (edges Q).toFinset
  have sub : R\E⊆M := fun _ h=>(Finset.mem_union.mp (allowed (Finset.mem_sdiff.mp h).1)).resolve_left
    (Finset.mem_sdiff.mp h).2
  exact used_chords_require_matching E Q _ nd pop balance (active_size p sub) (fun _ hx => active_degree p sub hx)

/-- A finite support criterion excluding every offered chord, uniformly
over all Hamilton orders of the support and every allowed exchange cost. -/
theorem no_extra_of_sparse_subsets {E M : Finset (Sym2 α)} {b c : α} (p : Packing E M b c)
    (sparse : ∀ W⊆M, W.Nonempty → (E.filter (fun a => ends a⊆active b c W)).card < W.card)
    (Q : List α) (nd : Q.Nodup) (pop : Q≠[]) (balance : E.card=Q.length+1)
    (allowed : (edges Q).toFinset⊆E ∪ M) : (edges Q).toFinset⊆E := by
  let R := (edges Q).toFinset
  have sub : R\E⊆M := fun _ h=>(Finset.mem_union.mp (allowed (Finset.mem_sdiff.mp h).1)).resolve_left
    (Finset.mem_sdiff.mp h).2
  intro d hd
  by_contra off
  have low := sparse (R\E) sub ⟨d,Finset.mem_sdiff.mpr ⟨hd,off⟩⟩
  obtain ⟨K,hk,_,activeEnds,high⟩ := matching_witness p Q nd pop balance allowed
  have incl : K ⊆ E.filter (fun a => ends a⊆active b c (R\E)) :=
    fun a h=>Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hk h)).1,activeEnds a h⟩
  exact (Nat.not_lt_of_ge (high.trans (Finset.card_le_card incl))) low

/-- Exactly two omitted base edges remain after selecting one disjoint
junction-to-junction cut for each used chord. -/
theorem matching_and_two {E M : Finset (Sym2 α)} {b c : α} (p : Packing E M b c)
    (Q : List α) (nd : Q.Nodup) (pop : Q≠[]) (balance : E.card=Q.length+1)
    (allowed : (edges Q).toFinset⊆E ∪ M) :
    let R := (edges Q).toFinset
    ∃K⊆E\R, K.toSet.PairwiseDisjoint ends ∧ (∀a∈K,ends a⊆active b c (R\E)) ∧
      K.card=(R\E).card ∧ ((E\R)\K).card=2 := by
  let R := (edges Q).toFinset
  obtain ⟨L,sub,dis,act,large⟩:=matching_witness p Q nd pop balance allowed
  obtain ⟨K,inc,eqv⟩:=Finset.exists_subset_card_eq large
  have inOld := inc.trans sub
  refine ⟨K,inOld,(fun _ ha _ hb ne=>dis (inc ha) (inc hb) ne),fun a ha=>act a (inc ha),eqv,?_⟩
  have len : R.card=Q.length-1 := (Multiset.toFinset_card_of_nodup (edges_nodup nd)).trans (edges_card Q)
  have pos : 0<Q.length := List.length_pos_iff.mpr pop
  have one := Finset.card_sdiff_add_card E R
  have two := Finset.card_sdiff_add_card R E
  rw [Finset.union_comm] at two
  have three := Finset.card_sdiff_add_card_eq_card inOld
  change ((E\R)\K).card+K.card=(E\R).card at three
  change K.card=(R\E).card at eqv
  change ((E\R)\K).card=2
  omega

/-- A rooted-forest certificate for direct base adjacencies between the
chord endpoints. Each base adjacency is oriented from the higher chord
towards its parent. The higher ends of the oriented adjacencies are
distinct; all such adjacencies avoid the original poles. -/
structure ForestOrder (E M : Finset (Sym2 α)) (b c : α) where
  higher : Sym2 α → Sym2 α
  lower : Sym2 α → Sym2 α
  rank : Sym2 α → ℕ
  connects (a) (old : a∈E) (touch : ends a⊆active b c M) :
    ∃ x y, a=s(x,y) ∧ higher a∈M ∧ lower a∈M ∧
      x∈ends (higher a) ∧ y∈ends (lower a) ∧ rank (lower a)<rank (higher a)
  single : Set.InjOn higher (E.filter (fun a=>ends a⊆active b c M))

private theorem active_mono {W M : Finset (Sym2 α)} (b c : α) (sub : W⊆M) :
    active b c W⊆active b c M := by
  intro x hx
  rcases Finset.mem_union.mp hx with pole|used
  · exact Finset.mem_union_left _ pole
  · obtain ⟨w,hw,atw⟩:=Finset.mem_biUnion.mp used
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w,sub hw,atw⟩)

private theorem chord_of_port {E M W : Finset (Sym2 α)} {b c x : α} (p : Packing E M b c)
    (sub : W⊆M) {d : Sym2 α} (hm : d∈M) (inc : x∈ends d) (here : x∈active b c W) : d∈W := by
  rcases Finset.mem_union.mp here with pole|ux
  · exact (Finset.disjoint_left.mp (p.away d hm) pole inc).elim
  · obtain ⟨w,hw,port⟩ := Finset.mem_biUnion.mp ux
    by_cases eqv : d=w
    · exact eqv ▸ hw
    · exact (Finset.disjoint_left.mp (p.paired hm (sub hw) eqv) inc port).elim

/-- If the adjacency graph on remote extra chords is a forest, no
spanning path can use even one of those chords. The conclusion covers
arbitrary numbers of chords and all spanning paths supported there. -/
theorem remote_forest_exclusion {E M : Finset (Sym2 α)} {b c : α} (p : Packing E M b c)
    (g : ForestOrder E M b c) (Q : List α) (nd : Q.Nodup) (pop : Q≠[])
    (balance : E.card=Q.length+1) (allowed : (edges Q).toFinset⊆E ∪ M) :
    (edges Q).toFinset⊆E := by
  apply no_extra_of_sparse_subsets p _ Q nd pop balance allowed
  intro W sub ne
  obtain ⟨u,hu,least⟩:=W.exists_min_image g.rank ne
  let K := E.filter (fun a=>ends a⊆active b c W)
  have incl : K⊆E.filter (fun a=>ends a⊆active b c M) := fun a h=>Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2.trans (active_mono b c sub)⟩
  have into (a : Sym2 α) (ha : a∈K) : g.higher a∈W.erase u := by
    obtain ⟨old,loc⟩:=Finset.mem_filter.mp (incl ha)
    obtain ⟨x,y,form,hi,lo,top,bot,less⟩:=g.connects a old loc
    have small:= (Finset.mem_filter.mp ha).2
    have hx : x∈active b c W := small (by simp [form])
    have hy : y∈active b c W := small (by simp [form])
    refine Finset.mem_erase.mpr ⟨?_,chord_of_port p sub hi top hx⟩
    intro eqv
    have low := least (g.lower a) (chord_of_port p sub lo bot hy)
    exact (Nat.not_lt_of_ge low) (eqv ▸ less)
  exact (Finset.card_le_card_of_injOn g.higher into (fun _ ha _ hb eq=>g.single (incl ha) (incl hb) eq)).trans_lt
    (Finset.card_erase_lt_of_mem hu)

end CubicTrap.PentagonFactor.ThetaChords
#print axioms CubicTrap.PentagonFactor.ThetaChords.matching_witness
#print axioms CubicTrap.PentagonFactor.ThetaChords.no_extra_of_sparse_subsets
#print axioms CubicTrap.PentagonFactor.ThetaChords.matching_and_two
#print axioms CubicTrap.PentagonFactor.ThetaChords.remote_forest_exclusion
