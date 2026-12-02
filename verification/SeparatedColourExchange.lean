import AlternatingTip
import SwitchNormal
import HaarGirth

namespace CubicTrap.SwitchGeometry
open Posa PosaExchange SharpRepair Alternating ExchangeGeometry
variable {α : Type}

/-- Distinct disjoint members cannot be joined by a single graph edge. -/
def SeparatedEdges (E : α → α → Prop) (F : Sym2 α → Prop) : Prop :=
  ∀ a b c d : α, [a,b,c,d].Nodup → E b c → F s(a,b) → ¬ F s(c,d)

private theorem filtered_pair (F : Sym2 α → Prop) [DecidablePred F]
    {u v : Sym2 α} (never : F u → ¬F v) :
    (({u}+{v} : Multiset (Sym2 α)).filter F).card ≤ 1 := by
  by_cases x : F u <;> by_cases y : F v <;> simp_all [Multiset.filter_add,Multiset.filter_singleton]

/-- When a square-free subcubic host forces a common end, its alternating
four-edge exchange can lose at most one edge of a separated family. -/
theorem retained_separated_loss {E : α → α → Prop} (sym : Symmetric E)
    (noLoop : ∀ x, ¬E x x) (tri : ∀ a b c, E a b → E b c → ¬E c a)
    (F : Sym2 α → Prop) [DecidablePred F] (sep : SeparatedEdges E F)
    {P Q : List α} {r z y : α} (perm : P.Perm Q) (lp : P.Chain' E) (lq : Q.Chain' E)
    (pe : endBag P={r}+{z}) (qe : endBag Q={r}+{y}) (moved : z≠y)
    (budget : AtMost 2 P Q) :
    ((edges P).filter F).card ≤ ((edges Q).filter F).card + 1 := by
  classical
  by_cases unit : AtMost 1 P Q
  · obtain ⟨s,d,a,hp,hq,hd,_⟩ := unit
    have h := (Multiset.card_le_card (Multiset.filter_le F d)).trans hd
    rw [hp,hq,Multiset.filter_add,Multiset.filter_add,Multiset.card_add,Multiset.card_add]
    omega
  obtain ⟨a,b,c,common,nd,_,_,bc,_,hp,hq⟩ :=
    tip_exchange_four sym noLoop tri perm lp lq pe qe moved budget unit
  have h := filtered_pair F (sep a b c y (List.nodup_cons.mp nd).2 bc)
  rw [hp,hq]
  simp only [Multiset.filter_add,Multiset.card_add] at h ⊢
  omega

/-- A two-edge exchange crossing rotation components loses at most one edge
of an induced matching. Reversing the choice of source and target gives
the corresponding gain bound. -/
theorem component_separated_loss {e : α → α → Bool}
    (sym : ∀ u v, e u v=true → e v u=true) (sub : Subcubic e)
    (ir : ∀ z,e z z=false) (tri : ∀ a b c,e a b=true → e b c=true → ¬e c a=true)
    (sq : SquareFree (fun u v=>e u v=true)) (F : Sym2 α → Prop) [DecidablePred F]
    (sep : SeparatedEdges (fun u v=>e u v=true) F)
    {P Q : List α} {a b c d : α} (nd : P.Nodup) (lp : P.Chain' (fun u v=>e u v=true))
    (lq : Q.Chain' (fun u v=>e u v=true)) (perm : P.Perm Q) (cost : AtMost 2 P Q)
    (pa : P.head?=some a) (pb : P.getLast?=some b) (qc : Q.head?=some c) (qd : Q.getLast?=some d)
    (ab : a≠b) (cd : c≠d) (outside : ¬∃ n,UpTo e n P Q) :
    ((edges P).filter F).card ≤ ((edges Q).filter F).card+1 := by
  obtain ⟨w,⟨old,new⟩,only⟩ := component_change_keeps_one sym sub ir sq nd lp lq perm cost pa pb qc qd ab cd outside
  have pbag : endBag P={a}+{b} := by simp [endBag,pa,pb]
  have qbag : endBag Q={c}+{d} := by simp [endBag,qc,qd]
  have finish {r z y : α} (p : endBag P={r}+{z}) (q : endBag Q={r}+{y})
      (ez : IsEnd P z) (ey : IsEnd Q y) (ne : z≠w) :
      ((edges P).filter F).card ≤ ((edges Q).filter F).card+1 :=
    retained_separated_loss (fun {_ _} h=>sym _ _ h) (fun x=>by simp [ir x]) tri F sep perm lp lq p q
      (fun eqv=>ne (only z ⟨ez,eqv ▸ ey⟩)) cost
  rcases old with x|x <;> rcases new with y|y
  · obtain rfl := Option.some.inj (pa.symm.trans x)
    obtain rfl := Option.some.inj (qc.symm.trans y)
    exact finish pbag qbag (.inr pb) (.inr qd) ab.symm
  · obtain rfl := Option.some.inj (pa.symm.trans x)
    obtain rfl := Option.some.inj (qd.symm.trans y)
    exact finish pbag (qbag.trans (add_comm _ _)) (.inr pb) (.inl qc) ab.symm
  · obtain rfl := Option.some.inj (pb.symm.trans x)
    obtain rfl := Option.some.inj (qc.symm.trans y)
    exact finish (pbag.trans (add_comm _ _)) qbag (.inl pa) (.inr qd) ab
  · obtain rfl := Option.some.inj (pb.symm.trans x)
    obtain rfl := Option.some.inj (qd.symm.trans y)
    exact finish (pbag.trans (add_comm _ _)) (qbag.trans (add_comm _ _)) (.inl pa) (.inl qc) ab

end CubicTrap.SwitchGeometry
namespace CubicTrap.HaarPentagon
open SwitchGeometry
variable {p : ℕ}

/-- The matching edges carried by the specified physical port colours. -/
def matchingPalette (r : ZMod p) (C : Set (Fin 5)) (edge : Sym2 (Vertex p)) : Prop :=
  ∃ x : Vertex p, x.2∈C ∧ edge=s(x,mate r x)

private theorem palette_at (r : ZMod p) (C : Set (Fin 5)) {a b : Vertex p}
    (h : matchingPalette r C s(a,b)) : a.2∈C ∧ b.2∈C ∧ a=mate r b := by
  obtain ⟨x,col,eqv⟩ := h
  rcases Sym2.eq_iff.mp eqv with h|h
  · obtain ⟨rfl,rfl⟩ := h
    exact ⟨col,col,((frame r).invol _).symm⟩
  · obtain ⟨rfl,rfl⟩ := h
    exact ⟨col,col,rfl⟩

/-- One colour, or two nonconsecutive colours, gives a separated matching
in every member of the pentagonal dihedrant family. -/
theorem separated_palette (r : ZMod p) (C : Set (Fin 5))
    (indep : ∀ i∈C, i+1∉C) : SeparatedEdges (fun u v=>adj r u v=true) (matchingPalette r C) := by
  intro a b c d nd bc ab cd
  obtain ⟨_,ib,am⟩ := palette_at r C ab
  obtain ⟨ic,_,_⟩ := palette_at r C cd
  rcases (frame r).adj b c |>.mp bc with matchEdge|⟨_,h|h⟩
  · have eqv : a=c := am.trans matchEdge.symm
    have ne : a≠c := fun ac => (List.nodup_cons.mp nd).1 (by simp [ac])
    exact ne eqv
  · apply indep b.2 ib
    simpa [show c.2=b.2+1 from h] using ic
  · apply indep c.2 ic
    simpa [show b.2=c.2+1 from h] using ib

open private short_paths from HaarGirth

/-- Across distinct rotation components, a single allowed exchange can decrease
the total use of any independent set of matching colours by at most one. -/
theorem prime_exchange_palette_loss [Fact p.Prime] (r : ZMod p) (ord : orderOf r=5)
    (C : Set (Fin 5)) [DecidablePred (matchingPalette r C)] (indep : ∀ i∈C, i+1∉C)
    {P Q : List (Vertex p)} {a b c d : Vertex p}
    (nd : P.Nodup) (lp : P.Chain' (fun u v=>adj r u v=true))
    (lq : Q.Chain' (fun u v=>adj r u v=true)) (perm : P.Perm Q)
    (cost : PosaExchange.AtMost 2 P Q)
    (pa : P.head?=some a) (pb : P.getLast?=some b) (qc : Q.head?=some c) (qd : Q.getLast?=some d)
    (ab : a≠b) (cd : c≠d) (out : ¬∃ n,UpTo (adj r) n P Q) :
    ((SharpRepair.edges P).filter (matchingPalette r C)).card ≤
      ((SharpRepair.edges Q).filter (matchingPalette r C)).card+1 := by
  have ir (v : Vertex p) : adj r v v=false := by
    cases h : adj r v v
    · rfl
    · exact ((graph r).loopless v h).elim
  have sub : Subcubic (adj r) := by
    rintro x a b c d aa bb cc dd
    have alt (v : Vertex p) (h : adj r x v=true) := (moves r x v).mp h
    rcases alt a aa with rfl|rfl|rfl <;> rcases alt b bb with rfl|rfl|rfl <;>
      rcases alt c cc with rfl|rfl|rfl <;> rcases alt d dd with rfl|rfl|rfl <;> simp
  have tri (x y z : Vertex p) (xy : adj r x y=true) (yz : adj r y z=true) : ¬adj r z x=true := by
    by_cases eq : z=x
    · simp [eq,ir]
    · exact (short_paths r ord xy yz eq).1
  have sq : ExchangeGeometry.SquareFree (fun x y=>adj r x y=true) := by
    intro x y z w xy yz zw wx
    by_cases xz : x=z
    · exact Or.inl xz
    · by_cases yw : y=w
      · exact Or.inr yw
      · exact ((short_paths r ord xy yz (Ne.symm xz)).2 w zw (Ne.symm yw) wx).elim
  exact component_separated_loss (frame r).symm sub ir tri sq _ (separated_palette r C indep)
    nd lp lq perm cost pa pb qc qd ab cd out

end CubicTrap.HaarPentagon
#print axioms CubicTrap.SwitchGeometry.component_separated_loss
#print axioms CubicTrap.HaarPentagon.separated_palette

#print axioms CubicTrap.HaarPentagon.prime_exchange_palette_loss
