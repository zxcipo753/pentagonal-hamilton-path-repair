import MeetingRepair
import ClosedStrandTarget
import PentEscapeFrame

open private CubicTrap.PentEscape.listing from PentEscapeFrame

namespace CubicTrap.PentagonFactor.CrossedContacts

open Posa PosaExchange Alternating SharpRepair PentEscape MeetingRoutes
open private CubicTrap.HaarPentagon.last_guard from ProtectedDrop
open private CubicTrap.PentagonFactor.guarded_chain from ClosedStrandTarget

variable {α ι : Type} {e : α → α → Bool}

/-- The three corridor interiors are all read from the first junction to the second. -/
def layout (b c : α) (S : Fin 3 → List α) (i m j : Fin 3) : List α :=
  (S i).reverse ++ (b :: S m) ++ (c :: (S j).reverse)

structure ContactData (k : α → α → Bool) (b c : α) (S : Fin 3 → List α) where
  first : Fin 3 → α
  last : Fin 3 → α
  front (i) : (S i).head? = some (first i)
  back (i) : (S i).getLast? = some (last i)
  atFirst (i) : k (first i) b = true
  atLast (i) : k (last i) c = true

private theorem layout_ends {b c : α} {S : Fin 3 → List α} (d : ContactData e b c S)
    (i m j : Fin 3) :
    (layout b c S i m j).head?=some (d.last i) ∧
    (layout b c S i m j).getLast?=some (d.first j) := by
  have ne (t) : S t ≠ [] := by intro h; have := d.front t; simp [h] at this
  constructor
  · simp [layout,List.head?_append,d.back]
  · rw [layout,List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    change ([c] ++ (S j).reverse).getLast? = _
    rw [List.getLast?_append_of_ne_nil _ (List.reverse_ne_nil_iff.mpr (ne j))]
    simpa using d.front j

private theorem swap_right {b c : α} {S : Fin 3 → List α} (d : ContactData e b c S)
    (i m j : Fin 3) :
    layout b c S i j m ∈ rightMoves e (layout b c S i m j) := by
  rw [rightMoves,(layout_ends d i m j).2]
  apply turnsFrom_iff.mpr
  refine ⟨(S i).reverse,b,S m ++ c::(S j).reverse,?_,d.atFirst j,?_⟩ <;>
    simp [layout,List.reverse_append,List.append_assoc]

private theorem swap_left {b c : α} {S : Fin 3 → List α} (d : ContactData e b c S)
    (i m j : Fin 3) :
    (layout b c S m i j).reverse ∈ rightMoves e (layout b c S i m j).reverse := by
  have tip : (layout b c S i m j).reverse.getLast?=some (d.last i) := by
    simpa using (layout_ends d i m j).1
  rw [rightMoves,tip]
  apply turnsFrom_iff.mpr
  refine ⟨S j,c,(S m).reverse ++ b::S i,?_,d.atLast i,?_⟩ <;>
    simp [layout,List.reverse_append,List.append_assoc]

theorem arrange {b c : α} {S : Fin 3 → List α} (d : ContactData e b c S)
    (i m j : Fin 3) (im : i≠m) (mj : m≠j) (ij : i≠j) :
    ∃n≤(if i=2 ∧ j=0 then 3 else 2), Rotations e n (layout b c S 0 1 2) (layout b c S i m j) := by
  have left {a t z n} (s : Rotations e n (layout b c S 0 1 2) (layout b c S a t z)) :
      Rotations e (n+1) (layout b c S 0 1 2) (layout b c S t a z) := by
    simpa using Rotations.left s (swap_left d a t z)
  have right {a t z n} (s : Rotations e n (layout b c S 0 1 2) (layout b c S a t z)) :
      Rotations e (n+1) (layout b c S 0 1 2) (layout b c S a z t) :=
    Rotations.right s (swap_right d a t z)
  have r : Rotations e 0 (layout b c S 0 1 2) (layout b c S 0 1 2) := .start
  fin_cases i <;> fin_cases m <;> fin_cases j <;> first
    | exact (im rfl).elim
    | exact (mj rfl).elim
    | exact (ij rfl).elim
    | exact ⟨_,by decide,r⟩
    | exact ⟨_,by decide,left r⟩
    | exact ⟨_,by decide,right r⟩
    | exact ⟨_,by decide,right (left r)⟩
    | exact ⟨_,by decide,left (right r)⟩
    | exact ⟨_,by decide,left (right (left r))⟩

/-- Every choice of two distinct cut corridors is realized. The sole pair
potentially requiring three rotations is the one interchanging the original cuts. -/
theorem coordinated_cuts {b c : α} {S : Fin 3 → List α} (d : ContactData e b c S)
    (i j : Fin 3) (distinct : i ≠ j) :
    ∃ m n, n ≤ (if i=2 ∧ j=0 then 3 else 2) ∧
      Rotations e n (layout b c S 0 1 2) (layout b c S i m j) ∧
      (layout b c S i m j).head?=some (d.last i) ∧
      (layout b c S i m j).getLast?=some (d.first j) := by
  obtain ⟨m,im,mj⟩ := (show ∀i j:Fin 3,i≠j → ∃m,i≠m ∧ m≠j by decide) i j distinct
  obtain ⟨n,bnd,r⟩ := arrange d i m j im mj distinct
  exact ⟨m,n,bnd,r,layout_ends d ..⟩

/-- Read the six allowed incidences from the four joins in the original order
and the two actual external chords. -/
def readContacts (k : α → α → Bool) (b c : α) (S : Fin 3 → List α)
    (first last : Fin 3 → α) (front : ∀i,(S i).head?=some (first i))
    (back : ∀i,(S i).getLast?=some (last i))
    (sym : ∀u v,k u v=true → k v u=true) (leg : EdgeChain k (layout b c S 0 1 2))
    (leftChord : k (last 0) c=true) (rightChord : k (first 2) b=true) : ContactData k b c S := by
  have outer := List.chain'_append.mp leg
  have inner := List.chain'_append.mp outer.1
  have first₀ : k (first 0) b=true := inner.2.2 _ (by simp [front]) _ (by simp)
  have first₁ : k b (first 1)=true := (List.chain'_cons'.mp inner.2.1).1 _ (front 1)
  have last₁ : k (last 1) c=true := outer.2.2 _ (by
    have ne : S 1 ≠ [] := by intro h; have := back 1; simp [h] at this
    simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    change ([b] ++ S 1).getLast? = _
    rw [List.getLast?_append_of_ne_nil _ ne,back]) _ (by simp)
  have last₂ : k c (last 2)=true := (List.chain'_cons'.mp outer.2.1).1 _ (by simp [back])
  exact ⟨first,last,front,back,(by intro i; fin_cases i <;> first | exact first₀ | exact sym _ _ first₁ | exact rightChord),
    (by intro i; fin_cases i <;> first | exact leftChord | exact last₁ | exact sym _ _ last₂)⟩

private theorem disjoint_ends {b c : α} {S : Fin 3 → List α} {F : Fin 3 → α}
    (mem : ∀i,F i ∈ S i) (nd : (layout b c S 0 1 2).Nodup) : Function.Injective F := by
  have q := List.nodup_append.mp nd
  have t := List.nodup_append.mp q.1
  have n01 : F 0≠F 1 := by
    intro h
    exact t.2.2 (List.mem_reverse.mpr (mem 0)) (.tail b (h ▸ mem 1))
  have n02 : F 0≠F 2 := by
    intro h
    exact q.2.2 (List.mem_append_left _ (List.mem_reverse.mpr (mem 0)))
      (.tail c (List.mem_reverse.mpr (h ▸ mem 2)))
  have n12 : F 1≠F 2 := by
    intro h
    exact q.2.2 (List.mem_append_right _ (.tail b (mem 1)))
      (.tail c (List.mem_reverse.mpr (h ▸ mem 2)))
  intro i j h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact (n01 h).elim
    | exact (n02 h).elim
    | exact (n12 h).elim
    | exact (n01 h.symm).elim
    | exact (n02 h.symm).elim
    | exact (n12 h.symm).elim

private theorem almost_all (g : Frame α ι e) (C : Rim e g.mate) (s : Fin 5)
    {F : Fin 3 → α} (inj : Function.Injective F) (adj : ∀i,e (C.f s) (F i)=true)
    (i j : Fin 3) (ne : i≠j) : F i ∈ Set.range C.f ∨ F j ∈ Set.range C.f := by
  have opt (v) : F v ∈ Set.range C.f ∨ F v = g.mate (C.f s) := by
    rcases (C.adj s _).mp (adj v) with h|h|h
    · exact .inl ⟨_,h.symm⟩
    · exact .inl ⟨_,h.symm⟩
    · exact .inr h
  rcases opt i with good|x
  · exact .inl good
  rcases opt j with good|y
  · exact .inr good
  · exact (ne (inj (x.trans y.symm))).elim

private theorem choose_pair {A B : Fin 3 → Prop}
    (manyA : ∀i j,i≠j → A i ∨ A j) (manyB : ∀i j,i≠j → B i ∨ B j) :
    ∃i j, i≠j ∧ ¬(i=2 ∧ j=0) ∧ A i ∧ B j := by
  rcases manyA 0 1 (by decide) with a|a
  · rcases manyB 1 2 (by decide) with b|b
    · exact ⟨0,1,by decide,by decide,a,b⟩
    · exact ⟨0,2,by decide,by decide,a,b⟩
  · rcases manyB 0 2 (by decide) with b|b
    · exact ⟨1,0,by decide,by decide,a,b⟩
    · exact ⟨1,2,by decide,by decide,a,b⟩

/-- Both contacts have their pivots in the target rim. Each pole has at most one
corridor end outside that rim. This holds independently of the intervening port orders. -/
theorem meeting_at_internal_pivots [DecidableEq α] (G : SimpleGraph α) (g : Frame α ι e)
    (C : Rim e g.mate) (s t : Fin 5) (S : Fin 3 → List α) (f h : α) (exit : Fin 5)
    (first last : Fin 3 → α) (front : ∀i,(S i).head?=some (first i))
    (back : ∀i,(S i).getLast?=some (last i))
    (rep : ∀x y,e x y=true ↔ G.Adj x y)
    (nd : (layout (C.f s) (C.f t) S 0 1 2).Nodup)
    (leg : EdgeChain e (layout (C.f s) (C.f t) S 0 1 2))
    (span : ∀x,x∈layout (C.f s) (C.f t) S 0 1 2 ↔ x≠h)
    (cover : ∀i,C.f i∈layout (C.f s) (C.f t) S 0 1 2)
    (sees : e (g.mate (C.f exit)) h = true)
    (safe : ¬Uses (layout (C.f s) (C.f t) S 0 1 2) f (g.mate f))
    (leftChord : withoutEdge e f (g.mate f) (last 0) (C.f t)=true)
    (rightChord : withoutEdge e f (g.mate f) (first 2) (C.f s)=true) :
    (∃n≤2, ∃Q i j, Rotations (withoutEdge e f (g.mate f)) n
      (layout (C.f s) (C.f t) S 0 1 2) Q ∧ Q.head?=some (C.f i) ∧ Q.getLast?=some (C.f j)) ∧
    HoleSubdivision.HoleGraph.ExchangeRepair G h 2 (layout (C.f s) (C.f t) S 0 1 2) := by
  let k := withoutEdge e f (g.mate f)
  have sym (a b) (ok : k a b=true) : k b a=true := by
    simp only [k,withoutEdge,Bool.and_eq_true,decide_eq_true_eq] at ok ⊢
    exact ⟨g.symm _ _ ok.1,fun h => ok.2 ((show s(b,a)=s(a,b) from Sym2.eq_swap).trans h)⟩
  let d := readContacts k (C.f s) (C.f t) S first last front back sym
    (CubicTrap.PentagonFactor.guarded_chain _ _ leg safe) leftChord rightChord
  have qa := almost_all g C t (disjoint_ends (fun i => List.mem_of_getLast? (d.back i)) nd)
    (fun i => g.symm _ _ (withoutEdge_le _ _ _ (d.atLast i)))
  have qb := almost_all g C s (disjoint_ends (F:=d.first) (fun i=>List.mem_of_mem_head? (by simp [d.front i])) nd)
    (fun i => g.symm _ _ (withoutEdge_le _ _ _ (d.atFirst i)))
  obtain ⟨i,j,ne,fast,⟨a,ha⟩,⟨z,hz⟩⟩ := choose_pair qa qb
  obtain ⟨m,n,lim,rot,hd,tl⟩ := coordinated_cuts d i j ne
  have head := hd.trans (congrArg some ha.symm)
  have tail := tl.trans (congrArg some hz.symm)
  have trace := shielded_trace safe rot.reach
  exact ⟨⟨n,by simpa [fast] using lim,_,a,z,rot,head,tail⟩,
    full_repair_after_meeting G g C rep nd leg span trace.reach
      (fun l => (reach_perm trace.reach).mem_iff.mpr (cover l)) head tail sees
      (CubicTrap.HaarPentagon.last_guard safe trace)⟩

private theorem all_neighbours (g : Frame α ι e) (p : α) {F : Fin 3 → α}
    (inj : Function.Injective F) (adj : ∀i,e p (F i)=true) {x : α} (hit : e p x=true) :
    ∃i,F i=x := by
  rcases CubicTrap.SwitchGeometry.frame_subcubic g p (F 0) (F 1) (F 2) x
      (adj 0) (adj 1) (adj 2) hit with h|h|h|h|h|h
  · exact ((by decide : (0:Fin 3)≠1) (inj h)).elim
  · exact ((by decide : (0:Fin 3)≠2) (inj h)).elim
  · exact ⟨0,h⟩
  · exact ((by decide : (1:Fin 3)≠2) (inj h)).elim
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩

private theorem pick_other (i : Fin 3) {B : Fin 3 → Prop} (many : ∀u v,u≠v → B u ∨ B v) :
    ∃j,i≠j ∧ B j := by
  fin_cases i
  · exact (many 1 2 (by decide)).elim (fun h=>⟨1,by decide,h⟩) (fun h=>⟨2,by decide,h⟩)
  · exact (many 0 2 (by decide)).elim (fun h=>⟨0,by decide,h⟩) (fun h=>⟨2,by decide,h⟩)
  · exact (many 0 1 (by decide)).elim (fun h=>⟨0,by decide,h⟩) (fun h=>⟨1,by decide,h⟩)

/-- If precisely one pivot is in the target and the other has a neighbour in it,
the two contact turns can still be coordinated; a third turn may be used. -/
theorem meeting_at_neighbouring_pivots [DecidableEq α] (G : SimpleGraph α) (g : Frame α ι e)
    (C : Rim e g.mate) {b c f h : α} {exit : Fin 5} {S : Fin 3 → List α}
    (d : ContactData (withoutEdge e f (g.mate f)) b c S)
    (rep : ∀x y,e x y=true ↔ G.Adj x y)
    (nd : (layout b c S 0 1 2).Nodup) (leg : EdgeChain e (layout b c S 0 1 2))
    (span : ∀x,x∈layout b c S 0 1 2 ↔ x≠h) (cover : ∀i,C.f i∈layout b c S 0 1 2)
    (sees : e (g.mate (C.f exit)) h=true) (safe : ¬Uses (layout b c S 0 1 2) f (g.mate f))
    (nearby : (b∈Set.range C.f ∧ ∃t,e c (C.f t)=true) ∨
      (c∈Set.range C.f ∧ ∃t,e b (C.f t)=true)) :
    (∃n≤3, ∃Q i j, Rotations (withoutEdge e f (g.mate f)) n (layout b c S 0 1 2) Q ∧
      Q.head?=some (C.f i) ∧ Q.getLast?=some (C.f j)) ∧
    HoleSubdivision.HoleGraph.ExchangeRepair G h 2 (layout b c S 0 1 2) := by
  have li := disjoint_ends (fun i => List.mem_of_getLast? (d.back i)) nd
  have ri := disjoint_ends (F:=d.first) (fun i=>List.mem_of_mem_head? (by simp [d.front i])) nd
  have ea (i) := g.symm _ _ (withoutEdge_le _ _ _ (d.atLast i))
  have eb (i) := g.symm _ _ (withoutEdge_le _ _ _ (d.atFirst i))
  have pair : ∃i j,i≠j ∧ d.last i∈Set.range C.f ∧ d.first j∈Set.range C.f := by
    rcases nearby with ⟨⟨s,hs⟩,t,ok⟩|⟨⟨s,hs⟩,t,ok⟩
    · obtain ⟨i,hi⟩ := all_neighbours g c li ea ok
      obtain ⟨j,ne,hj⟩ := pick_other i (almost_all g C s ri (hs ▸ eb))
      exact ⟨_,_,ne,⟨t,hi.symm⟩,hj⟩
    · obtain ⟨j,hj⟩ := all_neighbours g b ri eb ok
      obtain ⟨i,ne,hi⟩ := pick_other j (almost_all g C s li (hs ▸ ea))
      exact ⟨_,_,ne.symm,hi,⟨t,hj.symm⟩⟩
  obtain ⟨i,j,ne,⟨a,ha⟩,⟨z,hz⟩⟩ := pair
  obtain ⟨m,n,lim,rot,hd,tl⟩ := coordinated_cuts d i j ne
  have head := hd.trans (congrArg some ha.symm)
  have tail := tl.trans (congrArg some hz.symm)
  have trace := shielded_trace safe rot.reach
  exact ⟨⟨n,by split at lim <;> omega,_,a,z,rot,head,tail⟩,
    full_repair_after_meeting G g C rep nd leg span trace.reach
      (fun l => (reach_perm trace.reach).mem_iff.mpr (cover l)) head tail sees
      (CubicTrap.HaarPentagon.last_guard safe trace)⟩

/-- With both crossing contacts established, every neighbour of either pivot,
in the original cubic graph, is an attainable endpoint in at most two turns. -/
theorem expose_any_pivot_neighbour [DecidableEq α] (g : Frame α ι e) {b c f : α}
    {S : Fin 3 → List α} (d : ContactData (withoutEdge e f (g.mate f)) b c S)
    (nd : (layout b c S 0 1 2).Nodup) {w : α} (neighbour : e b w=true ∨ e c w=true) :
    ∃n≤2, ∃Q, Rotations (withoutEdge e f (g.mate f)) n (layout b c S 0 1 2) Q ∧ IsEnd Q w := by
  have chooseFirst (j : Fin 3) : ∃i : Fin 3,i≠j ∧ ¬(i=2 ∧ j=0) := by
    fin_cases j <;> first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩
  have chooseLast (i : Fin 3) : ∃j : Fin 3,i≠j ∧ ¬(i=2 ∧ j=0) := by
    fin_cases i <;> first | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩
  rcases neighbour with eb|ec
  · have inj := disjoint_ends (F:=d.first) (fun i=>List.mem_of_mem_head? (by simp [d.front i])) nd
    obtain ⟨j,jw⟩ := all_neighbours g b inj (fun i=>g.symm _ _ (withoutEdge_le _ _ _ (d.atFirst i))) eb
    obtain ⟨i,ne,quick⟩ := chooseFirst j
    obtain ⟨_,_,lim,r,_,en⟩ := coordinated_cuts d i j ne
    exact ⟨_,by simpa [quick] using lim,_,r,.inr (en.trans (congrArg some jw))⟩
  · have inj := disjoint_ends (fun i=>List.mem_of_getLast? (d.back i)) nd
    obtain ⟨i,iw⟩ := all_neighbours g c inj (fun i=>g.symm _ _ (withoutEdge_le _ _ _ (d.atLast i))) ec
    obtain ⟨j,ne,quick⟩ := chooseLast i
    obtain ⟨_,_,lim,r,en,_⟩ := coordinated_cuts d i j ne
    exact ⟨_,by simpa [quick] using lim,_,r,.inl (en.trans (congrArg some iw))⟩

/-- A labelled network includes the legal spanning-support ordering before
a choice of cuts. All edge tests can use the relation deleting the shield. -/
structure Network (k : α → α → Bool) where
  b : α
  c : α
  S : Fin 3 → List α
  ports : ContactData k b c S
  legal : EdgeChain k (layout b c S 0 1 2)

abbrev Network.start (N : Network e) := layout N.b N.c N.S 0 1 2

/-- In the middle corridor U,z,V the new cut replaces c by z. The third
corridor absorbs the old pole and the reverse of the remaining tail. -/
def slid (c : α) (A K U V : List α) : Fin 3 → List α := ![A,U,K ++ c::V.reverse]

private theorem same_layout {b c z : α} {S : Fin 3 → List α} {i m j : Fin 3}
    {U V : List α} (split : S m=U++z::V) :
    layout b c S i m j = layout b z (slid c (S i) (S j) U V) 0 1 2 := by
  simp [layout,slid,split,List.reverse_append,List.append_assoc]

/-- A chord from the c-neighbour of corridor i to an interior point z of
another corridor moves the second pole to z. Only the three preparations
that select the cut corridors can cost rotations. -/
theorem slide_pole (sym : ∀u v,e u v=true → e v u=true) (N : Network e)
    (i m j : Fin 3) (im : i≠m) (mj : m≠j) (ij : i≠j)
    (U V : List α) (z : α) (split : N.S m=U++z::V) (un : U≠[])
    (chord : e (N.ports.last i) z=true) :
    ∃N' : Network e,N'.b=N.b ∧ N'.c=z ∧ N'.S=slid N.c (N.S i) (N.S j) U V ∧
      ∃n≤3,Rotations e n N.start N'.start := by
  let T:=slid N.c (N.S i) (N.S j) U V
  have ne (t) : N.S t≠[] := by intro h; have := N.ports.front t; simp [h] at this
  have qt (a : Fin 3) : T a≠[] := by
    fin_cases a <;> simp [T,slid,ne,un]
  let first (a : Fin 3) := (T a).head (qt a)
  let last (a : Fin 3) := (T a).getLast (qt a)
  have hd (a) : (T a).head?=some (first a) := List.head?_eq_head (qt a)
  have tl (a) : (T a).getLast?=some (last a) := List.getLast?_eq_getLast (qt a)
  obtain ⟨n,lim,turn⟩ := arrange N.ports i m j im mj ij
  have form := same_layout (b:=N.b) (c:=N.c) (i:=i) (j:=j) split
  have moved : Rotations e n N.start (layout N.b z T 0 1 2) := form ▸ turn
  have legal := reach_path sym N.legal moved.reach
  have li : last 0=N.ports.last i := Option.some.inj ((tl 0).symm.trans (N.ports.back i))
  have rj : first 2=N.ports.first j := Option.some.inj ((hd 2).symm.trans (by
    change (N.S j ++ _).head?=_
    rw [List.head?_append_of_ne_nil _ (ne j),N.ports.front]))
  let next := readContacts e N.b z T first last hd tl sym legal (li ▸ chord) (rj ▸ N.ports.atFirst j)
  exact ⟨⟨N.b,z,T,next,legal⟩,rfl,rfl,rfl,n,by split at lim <;> omega,moved⟩

/-- Reachability bounds compose for a sequence of such changes, including when
the number of changes and the corridor lengths are unbounded. -/
inductive Slides (k : α → α → Bool) : ℕ → Network k → Network k → Prop where
  | nil (N) : Slides k 0 N N
  | snoc {n N M M' i m j U V z} (before : Slides k n N M)
      (im : i≠m) (mj : m≠j) (ij : i≠j) (split : M.S m=U++z::V) (un : U≠[])
      (chord : k (M.ports.last i) z=true) (b : M'.b=M.b) (c : M'.c=z)
      (strands : M'.S=slid M.c (M.S i) (M.S j) U V) : Slides k (n+1) N M'

theorem realize_slides {n : ℕ} {N M : Network e} (chain : Slides e n N M) :
    ∃k≤3*n,Rotations e k N.start M.start := by
  induction chain with
  | nil => exact ⟨0,by omega,.start⟩
  | @snoc n N M M' i m j U V z _ im mj ij split _ _ b c strands ih =>
    obtain ⟨k,kb,r⟩ := ih
    obtain ⟨t,lim,h⟩ := arrange M.ports i m j im mj ij
    have form : layout M.b M.c M.S i m j = M'.start := by
      rw [Network.start,b,c,strands]; exact same_layout split
    exact ⟨k+t,by split at lim <;> omega,r.trans (form ▸ h)⟩

/-- If there is no nonempty initial portion U, orienting one additional turn
leaves two adjacent ends. Every vertex of the original support can be exposed. -/
theorem adjacent_poles_expose (sym : ∀u v,e u v=true → e v u=true) (N : Network e)
    (i m j : Fin 3) (im : i≠m) (mj : m≠j) (ij : i≠j)
    (z : α) (V : List α) (split : N.S m=z::V) (chord : e (N.ports.last i) z=true)
    {w : α} (mem : w∈N.start) :
    ∃n≤N.start.length+3,∃Q,Rotations e n N.start Q ∧ IsEnd Q w := by
  obtain ⟨k,lim,r⟩ := arrange N.ports i m j im mj ij
  let T := ((N.b :: N.S i) ++ z :: V) ++ N.c :: (N.S j).reverse
  have tip : (layout N.b N.c N.S i m j).reverse.getLast?=some (N.ports.last i) := by
    simpa using (layout_ends N.ports i m j).1
  have move : T.reverse∈rightMoves e (layout N.b N.c N.S i m j).reverse := by
    rw [rightMoves,tip]
    apply turnsFrom_iff.mpr
    refine ⟨(N.S j ++ [N.c]) ++ V.reverse,z,N.b :: N.S i,?_,chord,?_⟩ <;>
      simp [T,layout,split,List.reverse_append,List.append_assoc]
  have go : Rotations e (k+1) N.start T := by simpa using Rotations.left r move
  have head : T.head?=some N.b := by simp [T]
  have tail : T.getLast?=some (N.ports.first j) := by
    have ne : N.S j≠[] := by intro h; have := N.ports.front j; simp [h] at this
    rw [show T=(((N.b :: N.S i) ++ z :: V) ++ [N.c]) ++ (N.S j).reverse by simp [T],
      List.getLast?_append_of_ne_nil _ (List.reverse_ne_nil_iff.mpr ne)]
    simpa using N.ports.front j
  have pm := reach_perm go.reach
  obtain ⟨Q,t,bnd,fin,en⟩ := closed_expose_bounded (reach_path sym N.legal go.reach) head tail
    (N.ports.atFirst j) (pm.mem_iff.mpr mem)
  exact ⟨_,by have := pm.length_eq; split at lim <;> omega,_,go.trans fin,en⟩

end CubicTrap.PentagonFactor.CrossedContacts

#print axioms CubicTrap.PentagonFactor.CrossedContacts.coordinated_cuts
#print axioms CubicTrap.PentagonFactor.CrossedContacts.meeting_at_internal_pivots
#print axioms CubicTrap.PentagonFactor.CrossedContacts.meeting_at_neighbouring_pivots
#print axioms CubicTrap.PentagonFactor.CrossedContacts.expose_any_pivot_neighbour
#print axioms CubicTrap.PentagonFactor.CrossedContacts.slide_pole
#print axioms CubicTrap.PentagonFactor.CrossedContacts.realize_slides
#print axioms CubicTrap.PentagonFactor.CrossedContacts.adjacent_poles_expose

namespace CubicTrap.PentagonFactor.CrossedContacts
open Posa PosaExchange Alternating PentEscape
open private CubicTrap.HoleSubdivision.HoleGraph.triangle CubicTrap.HoleSubdivision.HoleGraph.square from HoleGraph
variable {α ι : Type} {e : α → α → Bool}

/-- Positions of two neighbours of the tip are separated by at least three along
the path before that tip; shorter separations would close a triangle or a square. -/
private theorem neighbour_spacing (G : SimpleGraph α) (large : 5 ≤ G.egirth)
    {v : ℕ → α} {n i j : ℕ} (inj : ∀{r s},r≤n → s≤n → v r=v s → r=s)
    (step : ∀r,r<n → G.Adj (v r) (v (r+1)))
    (ij : i<j) (jn : j<n) (a : G.Adj (v n) (v i)) (b : G.Adj (v n) (v j)) : i+3≤j := by
  by_contra small
  have alt : j=i+1 ∨ j=i+2 := by omega
  rcases alt with rfl|rfl
  · exact CubicTrap.HoleSubdivision.HoleGraph.triangle G large a (step i (by omega)) b.symm
  · exact CubicTrap.HoleSubdivision.HoleGraph.square G large a (step i (by omega)) (step (i+1) (by omega))
      b.symm (fun h => by have := inj (r:=n) (s:=i+1) (by omega) (by omega) h; omega)
      (fun h => by have := inj (r:=i) (s:=i+2) (by omega) (by omega) h; omega)

private theorem pivot_excludes_tip (g : Frame α ι e) (v : ℕ → α) {k n : ℕ}
    (inj : ∀{r s},r≤n → s≤n → v r=v s → r=s)
    (step : ∀r,r<n → e (v r) (v (r+1))=true) (cut : 1<k) (later : k+1<n)
    (chord : e (v 0) (v k)=true) : e (v n) (v k)≠true := by
  intro hit
  have prev : e (v k) (v (k-1))=true := by
    have h:=g.symm _ _ (step (k-1) (by omega)); rwa [show k-1+1=k by omega] at h
  rcases CubicTrap.SwitchGeometry.frame_subcubic g (v k) (v 0) (v (k-1)) (v (k+1)) (v n)
      (g.symm _ _ chord) prev (step k (by omega)) (g.symm _ _ hit) with h|h|h|h|h|h
  all_goals have := inj (by omega) (by omega) h; omega

private theorem rim_neighbours (g : Frame α ι e) (x : α) :
    ∃N : Fin 3 → α, Function.Injective N ∧ ∀i,e x (N i)=true := by
  let C:=frameRim g x
  have cen : C.f 0=x := by simp [C,frameRim,CubicTrap.PentEscape.listing]
  let N : Fin 3 → α := ![C.f 1,C.f 4,g.mate (C.f 0)]
  have a : C.f 1≠C.f 4 := fun h => (by decide : (1:Fin 5)≠4) (C.f.injective h)
  have b := C.external 0 1
  have c := C.external 0 4
  refine ⟨N,?_,?_⟩
  · intro i j eqv
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact (a eqv).elim
      | exact (a eqv.symm).elim
      | exact (b eqv).elim
      | exact (b eqv.symm).elim
      | exact (c eqv).elim
      | exact (c eqv.symm).elim
  · rw [←cen]
    intro i
    fin_cases i
    · exact (C.adj 0 _).mpr (.inr (.inl rfl))
    · exact (C.adj 0 _).mpr (.inl rfl)
    · exact (C.adj 0 _).mpr (.inr (.inr rfl))

/-- When the opposite end is not adjacent to the hole, a contact within seven
edges of it forces a second chord on the earlier side of the first pivot. -/
theorem short_suffix_forces_crossing (G : SimpleGraph α) (g : Frame α ι e)
    (rep : ∀x y,e x y=true ↔ G.Adj x y) (large : 5≤G.egirth)
    (v : ℕ → α) {n k : ℕ} {h : α} (inj : ∀{r s},r≤n → s≤n → v r=v s → r=s)
    (step : ∀r,r<n → e (v r) (v (r+1))=true)
    (span : ∀x,x≠h → ∃i≤n,v i=x) (far : e (v n) h≠true)
    (cut : 1<k) (kn : k<n) (short : n≤k+7) (contact : e (v 0) (v k)=true) :
    ∃i<k,e (v n) (v i)=true := by
  classical
  by_contra! avoid
  obtain ⟨N,ni,adj⟩ := rim_neighbours g (v n)
  have pos (i : Fin 3) : ∃t≤n,v t=N i :=
    span _ (fun eqv => far (eqv ▸ adj i))
  let q (i : Fin 3) := (pos i).choose
  have qn (i) : q i≤n := (pos i).choose_spec.1
  have qx (i) : v (q i)=N i := (pos i).choose_spec.2
  have arc (i) : e (v n) (v (q i))=true := (qx i).symm ▸ adj i
  have lo (i) : k≤q i := by by_contra! lt; exact avoid (q i) lt (arc i)
  have hi (i) : q i<n := by
    by_contra! le
    have eqv:=Nat.le_antisymm (qn i) le
    exact (rep .. |>.mp (arc i)).ne (congrArg v eqv.symm)
  have qi : Function.Injective q := fun i j eqv => ni ((qx i).symm.trans ((congrArg v eqv).trans (qx j)))
  have sep (i j) (dij:i≠j) : q i+3≤q j ∨ q j+3≤q i := by
    have diff : q i≠q j := fun h => dij (qi h)
    rcases lt_trichotomy (q i) (q j) with lt|eqv|gt
    · exact .inl (neighbour_spacing G large inj (fun r hr=>(rep ..).mp (step r hr)) lt (hi j)
        ((rep ..).mp (arc i)) ((rep ..).mp (arc j)))
    · exact (diff eqv).elim
    · exact .inr (neighbour_spacing G large inj (fun r hr=>(rep ..).mp (step r hr)) gt (hi i)
        ((rep ..).mp (arc j)) ((rep ..).mp (arc i)))
  have s01 := sep 0 1 (by decide)
  have s02 := sep 0 2 (by decide)
  have s12 := sep 1 2 (by decide)
  have l0 := lo 0
  have l1 := lo 1
  have l2 := lo 2
  have h0 := hi 0
  have h1 := hi 1
  have h2 := hi 2
  have further : k+1<n := by omega
  have notK (i) : q i≠k := fun eqv => pivot_excludes_tip g v inj step cut further contact (eqv ▸ arc i)
  have h₀ := notK 0
  have h₁ := notK 1
  have h₂ := notK 2
  omega

private theorem allowed_if_not_mate [DecidableEq α] (g : Frame α ι e) {f d u : α}
    (ed : e d u=true) (other : u≠g.mate d) : withoutEdge e f (g.mate f) d u=true := by
  simp only [withoutEdge,ed,Bool.true_and,decide_eq_true_eq]
  rintro eqv
  rcases Sym2.eq_iff.mp eqv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact other (g.invol _).symm
  · exact other rfl

/-- If the opposite endpoint lies on the forbidden matching edge, the same
argument still forces an allowed second chord for a suffix of at most four
edges. Off both ends of the forbidden edge the seven-edge bound applies. -/
theorem short_suffix_protected [DecidableEq α] (G : SimpleGraph α) (g : Frame α ι e)
    (rep : ∀x y,e x y=true ↔ G.Adj x y) (large : 5≤G.egirth)
    (v : ℕ → α) {n k : ℕ} {f h : α} (inj : ∀{r s},r≤n → s≤n → v r=v s → r=s)
    (step : ∀r,r<n → e (v r) (v (r+1))=true)
    (span : ∀x,x≠h → ∃i≤n,v i=x) (far : e (v n) h≠true)
    (cut : 1<k) (kn : k<n) (short : n≤k+4 ∨ (n≤k+7 ∧ v n≠f ∧ v n≠g.mate f))
    (contact : withoutEdge e f (g.mate f) (v 0) (v k)=true) :
    ∃i<k,withoutEdge e f (g.mate f) (v n) (v i)=true := by
  have orig := withoutEdge_le _ _ _ contact
  rcases short with short|⟨short,sa,sb⟩
  swap
  · obtain ⟨i,lt,ed⟩ := short_suffix_forces_crossing G g rep large v inj step span far cut kn short orig
    refine ⟨i,lt,?_⟩
    simp only [withoutEdge,ed,Bool.true_and,decide_eq_true_eq]
    intro same
    exact (Sym2.eq_iff.mp same).elim (fun h=>sb h.2) (fun h=>sa h.2)
  classical
  by_contra! avoid
  obtain ⟨N,ni,adj⟩ := rim_neighbours g (v n)
  have away (i j : Fin 3) (d : i≠j) : N i≠g.mate (v n) ∨ N j≠g.mate (v n) := by
    by_contra! both; exact d (ni (both.1.trans both.2.symm))
  have pair : ∃i j : Fin 3,i≠j ∧ N i≠g.mate (v n) ∧ N j≠g.mate (v n) := by
    rcases away 0 1 (by decide) with a|a
    · rcases away 1 2 (by decide) with b|b
      · exact ⟨0,1,by decide,a,b⟩
      · exact ⟨0,2,by decide,a,b⟩
    · rcases away 0 2 (by decide) with b|b
      · exact ⟨1,0,by decide,a,b⟩
      · exact ⟨1,2,by decide,a,b⟩
  obtain ⟨i,j,ij,ai,aj⟩ := pair
  have pos (q : Fin 3) (a : N q≠g.mate (v n)) : ∃t,k≤t ∧ t<n ∧ v t=N q := by
    obtain ⟨t,tn,eqv⟩ := span _ (fun eqv => far (eqv ▸ adj q))
    have lo : k≤t := by
      by_contra! lt
      exact avoid t lt (eqv ▸ allowed_if_not_mate g (f:=f) (adj q) a)
    have ne : t≠n := by
      rintro rfl
      exact ((rep ..).mp (adj q)).ne eqv
    exact ⟨t,lo,lt_of_le_of_ne tn ne,eqv⟩
  obtain ⟨r,lr,hr,vr⟩ := pos i ai
  obtain ⟨s,ls,hs,vs⟩ := pos j aj
  have edr := vr ▸ adj i
  have eds := vs ▸ adj j
  have diff : r≠s := fun rs=>ij (ni (vr.symm.trans ((congrArg v rs).trans vs)))
  have sep : r+3≤s ∨ s+3≤r := by
    rcases lt_trichotomy r s with lt|eqv|gt
    · exact .inl (neighbour_spacing G large inj (fun t ht=>(rep ..).mp (step t ht)) lt hs
        ((rep ..).mp edr) ((rep ..).mp eds))
    · contradiction
    · exact .inr (neighbour_spacing G large inj (fun t ht=>(rep ..).mp (step t ht)) gt hr
        ((rep ..).mp eds) ((rep ..).mp edr))
  have further : k+1<n := by omega
  have exclude := pivot_excludes_tip g v inj step cut further orig
  have nr : r≠k := fun eqv=>exclude (eqv ▸ edr)
  have ns : s≠k := fun eqv=>exclude (eqv ▸ eds)
  omega

end CubicTrap.PentagonFactor.CrossedContacts

#print axioms CubicTrap.PentagonFactor.CrossedContacts.short_suffix_protected
