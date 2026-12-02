import AdverseExchange
import PentFourExit

namespace CubicTrap.PentagonFactor.SaturatedRouting
open Posa PosaExchange Alternating SharpRepair PentEscape
open private PosaExchange.join_edges PosaExchange.joins from DoubleShortcut
open private CubicTrap.PentagonFactor.exit_of_next CubicTrap.PentagonFactor.head_exc
  CubicTrap.PentagonFactor.last_exc CubicTrap.PentagonFactor.rev_exc from PentFourExit
variable {α ι : Type} {e : α → α → Bool}

abbrev Port := Fin 5
abbrev Pair := Port × Port
abbrev Choice := Bool × Bool × Bool

/-- First choose the order of the two excursions, then orient each one. -/
def order {β : Type} (flip : β → β) (s : Choice) (I J : β) : β × β :=
  let first := if s.1 then J else I
  let second := if s.1 then I else J
  (if s.2.1 then flip first else first, if s.2.2 then flip second else second)

def rim (a b : Port) : Bool := decide (b=a-1 ∨ b=a+1)
def legal (k : Port) (p q : Pair) := rim k p.1 && rim p.2 q.1

/-- Numeric descriptions of the two kinds of local exposure. -/
def tip (k : Port) (I J : Pair) (t : Port) : Bool :=
  [false,true].any fun s => [false,true].any fun i => [false,true].any fun j =>
    let x := order Prod.swap (s,i,j) I J
    legal k x.1 x.2 && x.2.2 == t

def exitPort (k : Port) (I J : Pair) (t : Port) : Bool :=
  [false,true].any fun s => [false,true].any fun i => [false,true].any fun j =>
    let x := order Prod.swap (s,i,j) I J
    legal k x.1 x.2 && rim x.2.2 t && (t == x.1.1 || t == x.2.1)

theorem tip_witness {k t I J} (h : tip k I J t=true) :
    ∃s : Choice, let x := order Prod.swap s I J; legal k x.1 x.2=true ∧ x.2.2=t := by
  simp only [tip,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨s,_,i,_,j,_,a,b⟩ := h
  exact ⟨(s,i,j),a,b⟩

theorem exit_witness {k t I J} (h : exitPort k I J t=true) :
    ∃s : Choice, let x := order Prod.swap s I J
                 legal k x.1 x.2=true ∧ rim x.2.2 t=true ∧ (t=x.1.1 ∨ t=x.2.1) := by
  simp only [exitPort,List.any_eq_true,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  obtain ⟨s,_,i,_,j,_,⟨a,b⟩,c⟩ := h
  exact ⟨(s,i,j),a,b,c⟩

structure Strand (α : Type) where
  pair : Pair
  inside : List α

def Strand.flip (a : Strand α) : Strand α := ⟨a.pair.swap,a.inside.reverse⟩

def Strand.verts {m : α→α} (a : Strand α) (B : Rim e m) : List α :=
  excursion m (B.f a.pair.1) a.inside (B.f a.pair.2)

def path {m : α→α} (B : Rim e m) (A : List α) (I J : Strand α) :=
  A++I.verts B++J.verts B

private theorem rim_adj {m : α→α} (B : Rim e m) {i j : Port} (r : rim i j=true) :
    e (B.f i) (B.f j)=true := by
  have d : j=i-1 ∨ j=i+1 := by simpa [rim] using r
  apply (B.adj ..).mpr
  rcases d with rfl|rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)

private theorem Strand.rev {m : α→α} (B : Rim e m) (a : Strand α) :
    a.flip.verts B=(a.verts B).reverse :=
  (CubicTrap.PentagonFactor.rev_exc ..).symm

private theorem share {m : α→α} (B : Rim e m) (I J : Strand α) (s : Choice) :
    let u := order Strand.flip s I J
    ((I.verts B++J.verts B).Perm (u.1.verts B++u.2.verts B)) ∧
      edges (I.verts B)+edges (J.verts B)=edges (u.1.verts B)+edges (u.2.verts B) ∧
      (u.1.pair,u.2.pair)=order Prod.swap s I.pair J.pair := by
  have pairs (a : Strand α) : a.flip.pair=a.pair.swap := rfl
  rcases s with ⟨s,i,j⟩
  cases s <;> cases i <;> cases j <;> simp only [order,Bool.false_eq_true,if_false,if_true,
    Strand.rev,reverse_edges,add_comm (edges (J.verts B)) (edges (I.verts B)),true_and,and_true,
    pairs, List.Perm.refl]
  all_goals first
    | exact List.perm_append_comm
    | exact (List.Perm.refl _).append (List.reverse_perm _).symm
    | exact (List.reverse_perm _).symm.append (List.Perm.refl _)
    | exact (List.reverse_perm _).symm.append (List.reverse_perm _).symm
    | exact List.perm_append_comm.trans ((List.Perm.refl _).append (List.reverse_perm _).symm)
    | exact List.perm_append_comm.trans ((List.reverse_perm _).symm.append (List.Perm.refl _))
    | exact List.perm_append_comm.trans ((List.reverse_perm _).symm.append (List.reverse_perm _).symm)

private theorem shape_legal (g : Frame α ι e) (B : Rim e g.mate) (A : List α) (I J : Strand α)
    (s : Choice) (lg : EdgeChain e (path B A I J)) : let u := order Strand.flip s I J
    EdgeChain e A ∧ EdgeChain e (u.1.verts B) ∧ EdgeChain e (u.2.verts B) := by
  have h := List.chain'_append.mp lg
  have g₀ := List.chain'_append.mp h.1
  have reverse {V : List α} (v : EdgeChain e V) : EdgeChain e V.reverse :=
    List.chain'_reverse.mpr (v.imp (fun _ _ ed => g.symm _ _ ed))
  rcases s with ⟨s,i,j⟩
  cases s <;> cases i <;> cases j <;> simp only [order,if_false,if_true,Bool.false_eq_true,Strand.rev]
    <;> exact ⟨g₀.1,by first | exact h.2.1 | exact g₀.2.1 | exact reverse h.2.1 | exact reverse g₀.2.1,
      by first | exact h.2.1 | exact g₀.2.1 | exact reverse h.2.1 | exact reverse g₀.2.1⟩

private theorem joinData {m : α→α} (B : Rim e m) (A : List α) (I J : Strand α) {k : Port}
    (head : A.getLast?=some (B.f k)) :
    edges (path B A I J)=edges A+edges (I.verts B)+edges (J.verts B)+
      ({s(B.f k,B.f I.pair.1)}+{s(B.f I.pair.2,B.f J.pair.1)}) ∧
    (path B A I J).getLast?=some (B.f J.pair.2) := by
  have hl : (A++I.verts B).getLast?=some (B.f I.pair.2) :=
    (List.getLast?_append_of_ne_nil _ (by simp [Strand.verts,excursion])).trans (CubicTrap.PentagonFactor.last_exc ..)
  have hi : (I.verts B).head?=some (B.f I.pair.1) := CubicTrap.PentagonFactor.head_exc ..
  have hj : (J.verts B).head?=some (B.f J.pair.1) := CubicTrap.PentagonFactor.head_exc ..
  constructor
  · rw [path,PosaExchange.join_edges hl hj,
        PosaExchange.join_edges head hi]
    abel
  · exact (List.getLast?_append_of_ne_nil _ (by simp [Strand.verts,excursion])).trans (CubicTrap.PentagonFactor.last_exc ..)

theorem rewire (g : Frame α ι e) (B : Rim e g.mate) (A : List α) (I J : Strand α)
    {k : Port} (head : A.getLast?=some (B.f k)) (lg : EdgeChain e (path B A I J)) (s : Choice)
    (joins : let x := order Prod.swap s I.pair J.pair; legal k x.1 x.2=true) :
    let u := order Strand.flip s I J
    let P := path B A I J
    let Q := path B A u.1 u.2
    P.Perm Q ∧ AtMost 2 P Q ∧ EdgeChain e Q ∧ Q.getLast?=some (B.f u.2.pair.2) ∧
      matchingEdges g.mate P=matchingEdges g.mate Q := by
  let u := order Strand.flip s I J
  obtain ⟨pm,add,ports⟩ := share B I J s
  have valid : legal k u.1.pair u.2.pair=true := by simpa only [←ports] using joins
  simp only [legal,Bool.and_eq_true] at valid
  obtain ⟨n₁,n₂⟩ := valid
  obtain ⟨ca,cb,cc⟩ := shape_legal g B A I J s lg
  have hh := joinData B A I J head
  have hn := joinData B A u.1 u.2 head
  have add' := congrArg (edges A + ·) add
  simp only [←add_assoc] at add'
  refine ⟨by simpa only [path,List.append_assoc] using pm.append_left A,
    ⟨_,_,({s(B.f k,B.f u.1.pair.1)}+{s(B.f u.1.pair.2,B.f u.2.pair.1)}),hh.1,?_,by simp,by simp⟩,?_,hn.2,?_⟩
  · change edges (path B A u.1 u.2)=_
    rw [hn.1,add']
  · have first := PosaExchange.joins ca cb head (CubicTrap.PentagonFactor.head_exc ..) (rim_adj B n₁)
    apply PosaExchange.joins first cc _ (CubicTrap.PentagonFactor.head_exc ..) (rim_adj B n₂)
    exact (List.getLast?_append_of_ne_nil _ (by simp [Strand.verts,excursion])).trans (CubicTrap.PentagonFactor.last_exc ..)

  · classical
    have no (i j : Port) : ¬marked g.mate s(B.f i,B.f j) := fun x =>
      B.external i j ((marked_pair _ g.invol ..).mp x)
    change (edges (path B A I J)).filter _=(edges (path B A u.1 u.2)).filter _
    rw [hh.1,hn.1,add']
    simp [Multiset.filter_add,Multiset.filter_singleton,no,u]

/-- The one-step exit goes through the head of a forward excursion. -/
private theorem exit_at (g : Frame α ι e) (B : Rim e g.mate) (A : List α) (I J : Strand α)
    {t : Port} (r : rim J.pair.2 t=true) (sel : t=I.pair.1 ∨ t=J.pair.1) :
    PortExit g (path B A I J) (B.f t) := by
  have last : (path B A I J).getLast?=some (B.f J.pair.2) :=
    (List.getLast?_append_of_ne_nil _ (by simp [Strand.verts,excursion])).trans (CubicTrap.PentagonFactor.last_exc ..)
  apply CubicTrap.PentagonFactor.exit_of_next B last (rim_adj B r)
  rcases sel with rfl|rfl
  · exact ⟨A,I.inside ++ [g.mate (B.f I.pair.2),B.f I.pair.2] ++ J.verts B,by simp [path,Strand.verts,excursion,List.append_assoc]⟩
  · exact ⟨A++I.verts B,J.inside ++ [g.mate (B.f J.pair.2),B.f J.pair.2],by simp [path,Strand.verts,excursion,List.append_assoc]⟩

/-- Every entrance in the local table yields a real path and a matching-set
preserving exchange, independently of all lengths of the exterior strands. -/
theorem realize_at_root (g : Frame α ι e) (B : Rim e g.mate) (A : List α) (I J : Strand α)
    {k t : Port} (head : A.getLast?=some (B.f k)) (lg : EdgeChain e (path B A I J)) :
    let P := path B A I J
    (tip k I.pair J.pair t=true →
      ∃Q, P.Perm Q ∧ Q.head?=P.head? ∧ AtMost 2 P Q ∧ EdgeChain e Q ∧ matchingEdges g.mate P=matchingEdges g.mate Q ∧ Q.getLast?=some (B.f t)) ∧
    (exitPort k I.pair J.pair t=true →
      ∃Q, P.Perm Q ∧ Q.head?=P.head? ∧ AtMost 2 P Q ∧ EdgeChain e Q ∧ matchingEdges g.mate P=matchingEdges g.mate Q ∧ PortExit g Q (B.f t)) := by
  have an : A≠[] := by rintro rfl; simp at head
  have hd (U V : Strand α) : (path B A U V).head?=A.head? := by
    rw [path,List.head?_append_of_ne_nil _ (by simp [an]),List.head?_append_of_ne_nil _ an]
  have same (U V : Strand α) := (hd U V).trans (hd I J).symm
  constructor
  · intro ok
    obtain ⟨s,adm,last⟩ := tip_witness ok
    obtain ⟨pm,cost,legal,last',matching⟩ := rewire g B A I J head lg s adm
    have p := (share B I J s).2.2
    rw [←p] at last
    exact ⟨_,pm,same _ _,cost,legal,matching,last ▸ last'⟩
  · intro ok
    obtain ⟨s,adm,adj,which⟩ := exit_witness ok
    obtain ⟨pm,cost,legal,_,matching⟩ := rewire g B A I J head lg s adm
    have p := (share B I J s).2.2
    rw [←p] at adj which
    exact ⟨_,pm,same _ _,cost,legal,matching,exit_at g B A _ _ adj which⟩

theorem realize (g : Frame α ι e) (B : Rim e g.mate) (A : List α) (I J : Strand α)
    {k t : Port} (head : A.getLast?=some (B.f k)) (lg : EdgeChain e (path B A I J)) :
    let P := path B A I J
    (tip k I.pair J.pair t=true →
      ∃Q, P.Perm Q ∧ AtMost 2 P Q ∧ EdgeChain e Q ∧ matchingEdges g.mate P=matchingEdges g.mate Q ∧ Q.getLast?=some (B.f t)) ∧
    (exitPort k I.pair J.pair t=true →
      ∃Q, P.Perm Q ∧ AtMost 2 P Q ∧ EdgeChain e Q ∧ matchingEdges g.mate P=matchingEdges g.mate Q ∧ PortExit g Q (B.f t)) := by
  have both := realize_at_root g B A I J (t:=t) head lg
  exact ⟨fun ok => by obtain ⟨Q,p,_,c,l,m,h⟩ := both.1 ok; exact ⟨Q,p,c,l,m,h⟩,
    fun ok => by obtain ⟨Q,p,_,c,l,m,h⟩ := both.2 ok; exact ⟨Q,p,c,l,m,h⟩⟩

end CubicTrap.PentagonFactor.SaturatedRouting
#print axioms CubicTrap.PentagonFactor.SaturatedRouting.realize
