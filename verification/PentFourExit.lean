import PentAscent

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape
open private PosaExchange.join_edges PosaExchange.joins from DoubleShortcut
open private CubicTrap.PentEscape.Next CubicTrap.PentEscape.can_turn from PentEscape
variable {α ι : Type} {e : α → α → Bool} {g : Frame α ι e}

/-- The portion of a path between two visits to a block through matching
edges. In a simple path its displayed ends and all their mates are distinct. -/
def excursion (m : α → α) (x : α) (inside : List α) (y : α) :=
  [x,m x] ++ inside ++ [m y,y]

private theorem rev_exc (m : α → α) (x y : α) (s : List α) :
    (excursion m x s y).reverse = excursion m y s.reverse x := by
  simp [excursion,List.reverse_append,List.append_assoc]

private theorem last_exc (m : α → α) (x y : α) (s : List α) :
    (excursion m x s y).getLast?=some y  := by
  unfold excursion
  rw [List.getLast?_append_of_ne_nil _ (by simp)]
  rfl

private theorem head_exc (m : α → α) (x y : α) (s : List α) :
    (excursion m x s y).head?=some x := by simp [excursion]

private theorem two_joins {A B C : List α} {a b c d f : α}
    (ha : A.getLast?=some a) (hb : B.head?=some b) (hc : B.getLast?=some c)
    (hd : C.head?=some d) (hf : C.getLast?=some f) :
    let common := edges A + edges B + edges C
    edges (A ++ B ++ C) = common + ({s(a,b)} + {s(c,d)}) ∧
    edges (A ++ B.reverse ++ C.reverse) = common + ({s(a,c)} + {s(b,f)}) := by
  have ne : B ≠ [] := by rintro rfl; simp at hb
  have mid : (A++B).getLast?=some c := (List.getLast?_append_of_ne_nil A ne).trans hc
  have mrev : (A++B.reverse).getLast?=some b := by
    rw [List.getLast?_append_of_ne_nil _ (by simpa using ne),List.getLast?_reverse]; exact hb
  constructor
  · rw [PosaExchange.join_edges mid hd,PosaExchange.join_edges ha hb]; abel
  · rw [PosaExchange.join_edges mrev (show C.reverse.head?=some f by simpa using hf),
      PosaExchange.join_edges ha (show B.reverse.head?=some c by simpa using hc),reverse_edges,reverse_edges]
    abel

private theorem reverse_chunks_legal (g : Frame α ι e) {A B C : List α} {a b c d f}
    (ha : A.getLast?=some a) (hb : B.head?=some b) (hc : B.getLast?=some c)
    (_hd : C.head?=some d) (hf : C.getLast?=some f)
    (path : (A++B++C).Chain' (fun x y => e x y=true)) (join₁ : e a c=true) (join₂ : e b f=true) :
    (A++B.reverse++C.reverse).Chain' (fun x y => e x y=true) := by
  obtain ⟨ab,cc,_⟩ := List.chain'_append.mp path
  obtain ⟨aa,bb,_⟩ := List.chain'_append.mp ab
  have sy := fun {t : List α} (h : t.Chain' (fun x y => e x y=true)) =>
    List.chain'_reverse.mpr (h.imp (fun _ _ v => g.symm _ _ v))
  have mid := PosaExchange.joins aa (sy bb) ha (by simpa using hc) join₁
  have ne : B.reverse≠[] := by
    intro z
    have h₁ : B=[] := by simpa using z
    rw [h₁] at hb
    contradiction
  apply PosaExchange.joins mid (sy cc) _ (by simpa using hf) join₂
  rw [List.getLast?_append_of_ne_nil _ ne,List.getLast?_reverse]; exact hb

/-- A single right rotation through a given port, recording its exact
destination and the loss of one matching edge. -/
def PortExit (g : Frame α ι e) (p : List α) (u : α) : Prop :=
  ∃ t, t ∈ rightMoves e p ∧ t.getLast?=some (g.mate u) ∧ matchCount g.mate p=matchCount g.mate t+1

private theorem exit_of_next {p : List α} (B : Rim e g.mate) {i j : Fin 5}
    (last : p.getLast?=some (B.f j)) (adj : e (B.f j) (B.f i)=true)
    (nx : CubicTrap.PentEscape.Next p (B.f i) (g.mate (B.f i))) : PortExit g p (B.f i) := by
  obtain ⟨q,step,hz,bal⟩ := CubicTrap.PentEscape.can_turn last adj nx
  exact ⟨q,step,hz,matchCount_gain g.mate g.invol bal.symm rfl (B.external i j)⟩

private theorem outer_exits (g : Frame α ι e) (B : Rim e g.mate) (A X Y : List α)
    (a b c d : Fin 5) (left : e (B.f d) (B.f a)=true) (right : e (B.f d) (B.f c)=true) :
    let first := excursion g.mate (B.f a) X (B.f b)
    let second := excursion g.mate (B.f c) Y (B.f d)
    PortExit g (A++first++second) (B.f a) ∧ PortExit g (A++first++second) (B.f c) := by
  dsimp only
  let first := excursion g.mate (B.f a) X (B.f b)
  let second := excursion g.mate (B.f c) Y (B.f d)
  have last : (A++first++second).getLast?=some (B.f d) := by
    rw [List.getLast?_append_of_ne_nil _ (by simp [second,excursion])]
    exact last_exc ..
  constructor
  · apply exit_of_next B last left
    exact ⟨A,X ++ [g.mate (B.f b),B.f b] ++ second,by simp [first,excursion,List.append_assoc]⟩
  · apply exit_of_next B last right
    exact ⟨A++first,Y ++ [g.mate (B.f d),B.f d],by simp [second,excursion,List.append_assoc]⟩

/-- In the outside pairing 14|23 with root-linked port 0, the simultaneous
two-rim switch 01,43 to 04,12 exposes all four non-root ports as distinct
one-rotation exits across the two states. -/
theorem two_rim_four_exits (g : Frame α ι e) (B : Rim e g.mate) (A X Y : List α)
    (ha : A.getLast?=some (B.f 0)) :
    let b := excursion g.mate (B.f 1) X (B.f 4)
    let c := excursion g.mate (B.f 3) Y (B.f 2)
    let p := A++b++c
    let q := A++b.reverse++c.reverse
    p.Nodup → p.Chain' (fun x y => e x y=true) →
    p.Perm q ∧ q.Nodup ∧ q.Chain' (fun x y => e x y=true) ∧ AtMost 2 p q ∧
      matchingEdges g.mate p=matchingEdges g.mate q ∧
      PortExit g p (B.f 1) ∧ PortExit g p (B.f 3) ∧
      PortExit g q (B.f 4) ∧ PortExit g q (B.f 2) := by
  intro b c p q nd legal
  have hb : b.head?=some (B.f 1) := head_exc ..
  have eb : b.getLast?=some (B.f 4) := last_exc ..
  have hc : c.head?=some (B.f 3) := head_exc ..
  have ec : c.getLast?=some (B.f 2) := last_exc ..
  have e04 : e (B.f 0) (B.f 4)=true := (B.adj ..).mpr (.inl rfl)
  have e12 : e (B.f 1) (B.f 2)=true := (B.adj ..).mpr (.inr (.inl rfl))
  have perm : p.Perm q := (b.reverse_perm.symm.append_left A).append c.reverse_perm.symm
  have leg := reverse_chunks_legal g ha hb eb hc ec legal e04 e12
  obtain ⟨old,new⟩ := two_joins ha hb eb hc ec
  have bd : AtMost 2 p q := ⟨_,_,_,old,new,by simp,by simp⟩
  have sig : matchingEdges g.mate p=matchingEdges g.mate q := by
    classical
    unfold matchingEdges
    change (edges (A++b++c)).filter _ = (edges (A++b.reverse++c.reverse)).filter _
    rw [old,new]
    have unmarked (i j : Fin 5) : ¬marked g.mate s(B.f i,B.f j) := fun h =>
      B.external i j ((marked_pair _ g.invol ..).mp h)
    simp [Multiset.filter_add,Multiset.filter_singleton,unmarked]
  have fwd := outer_exits g B A X Y 1 4 3 2 ((B.adj ..).mpr (.inl rfl)) ((B.adj ..).mpr (.inr (.inl rfl)))
  have alt := outer_exits g B A X.reverse Y.reverse 4 1 2 3 ((B.adj ..).mpr (.inr (.inl rfl))) ((B.adj ..).mpr (.inl rfl))
  refine ⟨perm,perm.nodup_iff.mp nd,leg,bd,sig,fwd.1,fwd.2,?_⟩
  simpa only [q,b,c,rev_exc] using alt

/-- The two joins both change; even allowing an arbitrary simultaneous
rearrangement, these very two orderings are more than one edge apart. -/
theorem two_rim_switch_exact (g : Frame α ι e) (B : Rim e g.mate) (A X Y : List α)
    (ha : A.getLast?=some (B.f 0)) :
    let b := excursion g.mate (B.f 1) X (B.f 4)
    let c := excursion g.mate (B.f 3) Y (B.f 2)
    ¬ AtMost 1 (A++b++c) (A++b.reverse++c.reverse) := by
  classical
  intro b c bad
  obtain ⟨common,oldOnly,newOnly,hp,hq,small,_⟩ := bad
  obtain ⟨old,new⟩ := two_joins ha (head_exc _ _ _ X) (last_exc _ _ _ X)
    (head_exc _ _ _ Y) (last_exc _ _ _ Y)
    (B := b) (C := c)
  let f (u : Sym2 α) := u=s(B.f 0,B.f 1) ∨ u=s(B.f 4,B.f 3)
  have diff (a b c d : Fin 5) (ne : s(a,b) ≠ s(c,d)) : s(B.f a,B.f b) ≠ s(B.f c,B.f d) := by
    intro eqv
    apply ne
    apply Sym2.eq_iff.mpr
    exact (Sym2.eq_iff.mp eqv).imp
      (fun h => ⟨B.f.injective h.1,B.f.injective h.2⟩)
      (fun h => ⟨B.f.injective h.1,B.f.injective h.2⟩)
  have noz₁ : ¬ f s(B.f 0,B.f 4) := fun h => h.elim (diff _ _ _ _ (by decide)) (diff _ _ _ _ (by decide))
  have noz₂ : ¬ f s(B.f 1,B.f 2) := fun h => h.elim (diff _ _ _ _ (by decide)) (diff _ _ _ _ (by decide))
  have yes₁ : f s(B.f 0,B.f 1) := Or.inl rfl
  have yes₂ : f s(B.f 4,B.f 3) := Or.inr rfl
  have upper := Multiset.countP_le_card f oldOnly
  have a := congrArg (Multiset.countP f) (old.symm.trans hp)
  have b₂ := congrArg (Multiset.countP f) (new.symm.trans hq)
  have one (x : Sym2 α) : ({x} : Multiset (Sym2 α)).countP f = if f x then 1 else 0 := by
    change (x ::ₘ 0).countP f = _
    rw [Multiset.countP_cons,Multiset.countP_zero]
    simp
  simp only [Multiset.countP_add,one,yes₁,yes₂,noz₁,noz₂,ite_true,ite_false] at a b₂
  omega

/-- Two distinct port exits account for both possible proper right rotations.
Consequently none of the neutral right rotations leaves this ordering. -/
theorem quiet_singleton_of_two_exits (g : Frame α ι e) {p : List α} {z u v}
    (nd : p.Nodup) (legal : p.Chain' (fun x y => e x y=true)) (last : p.getLast?=some z)
    (size : 2≤p.length) (present : ∀ x, e z x=true → x∈p)
    (ne : u≠v) (port₁ : PortExit g p u) (port₂ : PortExit g p v) :
    ∀ {q}, Quiet g p q → q=p := by
  obtain ⟨a,b,_,_,_,_,_,all⟩ := proper_right_two_frame g nd legal last size present
  obtain ⟨s,sm,st,sc⟩ := port₁
  obtain ⟨t,tm,tt,tc⟩ := port₂
  have s₁ : s≠p := by rintro rfl; omega
  have t₁ : t≠p := by rintro rfl; omega
  have varying : s≠t := by
    rintro rfl
    exact ne (g.invol.injective (Option.some.inj (st.symm.trans tt)))
  have choices {w} (mem : w∈rightMoves e p) : w=p ∨ w=s ∨ w=t := by
    have sa := (all s sm).resolve_left s₁
    have ta := (all t tm).resolve_left t₁
    rcases all w mem with h|h|h
    · exact .inl h
    · rcases sa with sa|sa <;> rcases ta with ta|ta
      · exact (varying (sa.trans ta.symm)).elim
      · exact .inr (.inl (h.trans sa.symm))
      · exact .inr (.inr (h.trans ta.symm))
      · exact (varying (sa.trans ta.symm)).elim
    · rcases sa with sa|sa <;> rcases ta with ta|ta
      · exact (varying (sa.trans ta.symm)).elim
      · exact .inr (.inr (h.trans ta.symm))
      · exact .inr (.inl (h.trans sa.symm))
      · exact (varying (sa.trans ta.symm)).elim
  intro q quiet
  induction quiet with
  | refl => rfl
  | tail _ mv ih =>
    obtain ⟨edge,signature⟩ := mv
    rw [ih] at edge signature
    have eqv := congrArg Multiset.card signature
    simp only [matching_card] at eqv
    rcases choices edge with eq|eq|eq
    · exact eq
    · rw [eq] at eqv; omega
    · rw [eq] at eqv; omega

/-- The four actual exits give a repair if any of the four destination
vertices touches the prescribed missing vertex. -/
theorem four_port_completion (g : Frame α ι e) (B : Rim e g.mate) (A X Y : List α)
    (ha : A.getLast?=some (B.f 0)) (h : α) :
    let b := excursion g.mate (B.f 1) X (B.f 4)
    let c := excursion g.mate (B.f 3) Y (B.f 2)
    let p := A++b++c
    p.Nodup → p.Chain' (fun x y => e x y=true) → h∉p →
    (∃ i : Fin 5, i≠0 ∧ e (g.mate (B.f i)) h=true) →
    ∃ q t, p.Perm q ∧ AtMost 2 p q ∧ q.Chain' (fun x y => e x y=true) ∧
      t∈rightMoves e q ∧ (t++[h]).Nodup ∧ (t++[h]).Chain' (fun x y => e x y=true) := by
  intro b c p nd legal hole incident
  obtain ⟨perm,_,chain,cost,_,p1,p3,q4,q2⟩ := two_rim_four_exits g B A X Y ha nd legal
  obtain ⟨i,nz,near⟩ := incident
  have finish {q : List α} (same : p.Perm q) (budget : AtMost 2 p q)
      (path : q.Chain' (fun x y => e x y=true)) (ok : PortExit g q (B.f i)) :
      ∃ q t, p.Perm q ∧ AtMost 2 p q ∧ q.Chain' (fun x y => e x y=true) ∧
        t∈rightMoves e q ∧ (t++[h]).Nodup ∧ (t++[h]).Chain' (fun x y => e x y=true) := by
    obtain ⟨t,move,tip,_⟩ := ok
    have run : Reach e q t := .right .start move
    have eqv := same.trans (reach_perm run).symm
    have fresh : h∉t := fun mem => hole (eqv.mem_iff.mpr mem)
    have nod := eqv.nodup_iff.mp nd
    exact ⟨q,t,same,budget,path,move,(List.nodup_append.mpr ⟨nod,by simp,by
      intro a ha hb
      exact fresh ((List.mem_singleton.mp hb) ▸ ha)⟩),
      PosaExchange.joins (reach_path g.symm path run) (by simp) tip rfl near⟩
  have noop : AtMost 2 p p := ⟨edges p,0,0,by simp,by simp,by simp,by simp⟩
  fin_cases i
  · exact (nz rfl).elim
  · exact finish (.refl _) noop legal p1
  · exact finish perm cost chain q2
  · exact finish (.refl _) noop legal p3
  · exact finish perm cost chain q4

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.two_rim_four_exits

#print axioms CubicTrap.PentagonFactor.two_rim_switch_exact
#print axioms CubicTrap.PentagonFactor.quiet_singleton_of_two_exits
#print axioms CubicTrap.PentagonFactor.four_port_completion
