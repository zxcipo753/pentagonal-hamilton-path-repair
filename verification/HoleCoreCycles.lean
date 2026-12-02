import HoleEndProjection
import HoleNeighborhood
import PentDifference

namespace CubicTrap.HoleSubdivision.HoleGraph
open Posa PosaExchange Alternating SharpRepair PentagonFactor
open private triangle square between_pair from HoleGraph
open private from_mark from HoleCoverage
open scoped Classical
variable {V : Type} (G : SimpleGraph V) (h : V)

private theorem unmarked_adj {a b : Old G h} (ab : core G h a b=true) (lab : mark G h s(a,b)=none) :
    G.Adj a.val b.val := of_decide_eq_true (chord_lift G h a b ab (by rwa [Sym2.eq_swap]))

private theorem ordinary_next [Fintype V] [DecidableRel G.Adj] (cub : ∀v,G.degree v=3)
    (large : 5≤G.egirth) {a b c : Old G h} {m : New G h}
    (tag : mark G h s(a,b)=some m) (bc : b≠c) (arc : core G h a c=true) : G.Adj a.val c.val := by
  cases lab : mark G h s(a,c) with
  | none => exact unmarked_adj G h arc lab
  | some n =>
    obtain rfl := marks_disjoint G h large tag lab
    have eqv := unique_mark G h cub _ _ m tag lab
    rcases Sym2.eq_iff.mp eqv with pair|pair
    · exact (bc pair.2).elim
    · exact (bc (pair.2.trans pair.1)).elim

/-- Suppression of the three neighbours of a vertex in a cubic graph of
girth at least five never creates a triangle. -/
theorem core_no_triangle [Fintype V] [DecidableRel G.Adj] (cub : ∀v,G.degree v=3)
    (large : 5≤G.egirth) (a b c : Old G h)
    (ab : core G h a b=true) (bc : core G h b c=true) (ca : core G h c a=true) : False := by
  have sym {u v : Old G h} (arc : core G h u v=true) : core G h v u=true := by
    classical simpa [core,Sym2.eq_swap,G.adj_comm] using arc
  have ne {u v : Old G h} (arc : core G h u v=true) : u≠v := by
    rintro rfl
    rw [loopless] at arc
    contradiction
  have bad {x y z : Old G h} {m : New G h} (xy : core G h x y=true)
      (yz : core G h y z=true) (zx : core G h z x=true) (lab : mark G h s(x,y)=some m) : False := by
    have rlab : mark G h s(y,x)=some m := by rwa [Sym2.eq_swap]
    have zu := ordinary_next G h cub large lab (ne yz) (sym zx)
    have yv := ordinary_next G h cub large rlab (ne zx).symm yz
    have spec := (between_pair G h x y m).mp (from_mark G h lab)
    have diff : m.val ≠ z.val := fun eqv => z.property.2 (eqv ▸ m.property)
    exact square G large spec.2.1 spec.2.2.symm yv zu.symm (fun eqv => (ne xy) (Subtype.ext eqv)) diff
  cases abm : mark G h s(a,b) with
  | some m => exact bad ab bc ca abm
  | none =>
    cases bcm : mark G h s(b,c) with
    | some m => exact bad bc ca ab bcm
    | none =>
      cases cam : mark G h s(c,a) with
      | some m => exact bad ca ab bc cam
      | none => exact triangle G large (unmarked_adj G h ab abm) (unmarked_adj G h bc bcm) (unmarked_adj G h ca cam)

/-- Every genuine square of the core contains a marked edge. -/
theorem core_square_has_mark (large : 5≤G.egirth) (a b c d : Old G h)
    (ab : core G h a b=true) (bc : core G h b c=true) (cd : core G h c d=true) (da : core G h d a=true)
    (ac : a≠c) (bd : b≠d) :
    (mark G h s(a,b)).isSome ∨ (mark G h s(b,c)).isSome ∨
      (mark G h s(c,d)).isSome ∨ (mark G h s(d,a)).isSome := by
  by_contra! none
  have empty (m : Option (New G h)) (h₁ : m.isSome≠true) : m=Option.none := by cases m <;> simp_all
  exact square G large (unmarked_adj G h ab (empty _ none.1)) (unmarked_adj G h bc (empty _ none.2.1))
    (unmarked_adj G h cd (empty _ none.2.2.1)) (unmarked_adj G h da (empty _ none.2.2.2))
    (fun eqv => ac (Subtype.ext eqv)) (fun eqv => bd (Subtype.ext eqv))

open private CubicTrap.HoleSubdivision.same_marked from HoleFullProtocol
open private raw_adj from HoleProjection
open private CubicTrap.PentagonFactor.list_of_edges from PentagonRigidity

/-- At cost two, fixing both oriented ends forces the entire ordering in the
sealed core. Reversing the target gives the unordered version. -/
theorem sealed_fixed_ends [Fintype V] [DecidableRel G.Adj] (cub : ∀v,G.degree v=3)
    (large : 5≤G.egirth) {p q : List (Old G h)} (np : p.Nodup) (perm : p.Perm q)
    (lp : p.Chain' (fun a b => core G h a b=true)) (lq : q.Chain' (fun a b => core G h a b=true))
    (cp : Covers (mark G h) p) (cq : Covers (mark G h) q) (cost : AtMost 2 p q)
    (head : p.head?=q.head?) (last : p.getLast?=q.getLast?) : p=q := by
  let m := mark G h
  have nq := perm.nodup_iff.mp np
  have ep := expand_nodup (unique_mark G h cub) np
  have eq := expand_nodup (unique_mark G h cub) nq
  have cc := expand_budget (mark G h) (CubicTrap.HoleSubdivision.same_marked np nq cp cq) cost
  have pp : (expand m p).Perm (expand m q) := by
    apply (List.perm_ext_iff_of_nodup ep eq).mpr
    rintro (v|i)
    · simpa only [old_occurs] using perm.mem_iff (a:=v)
    · rw [tag_occurs,tag_occurs]
      exact ⟨fun ⟨f,_,lab⟩ => ⟨f,cq _ (by simp [lab]),lab⟩,
        fun ⟨f,_,lab⟩ => ⟨f,cp _ (by simp [lab]),lab⟩⟩
  have lifthead (u : List (Old G h)) : (expand m u).head? = u.head?.map Sum.inl := by
    cases u with
    | nil => rfl
    | cons a t => cases t <;> rfl
  let E (x y : Tag (Old G h) (New G h)) := raw G h x y=true
  have sy : Symmetric E := fun x y hx => raw_adj.mpr (raw_adj.mp hx).symm
  have sq : ExchangeGeometry.SquareFree E := by
    intro a b c d ab bc cd da
    by_contra! no
    exact square G large (raw_adj.mp ab) (raw_adj.mp bc) (raw_adj.mp cd) (raw_adj.mp da)
      (fun o => no.1 (vertex_inj G h o)) (fun o => no.2 (vertex_inj G h o))
  have hh : (expand m p).head?=(expand m q).head? := by rw [lifthead,lifthead,head]
  have tt : (expand m p).getLast?=(expand m q).getLast? := by rw [expand_last,expand_last,last]
  have rawEdges := ExchangeGeometry.same_ends_same_edges sy sq (expand_legal G h lp) (expand_legal G h lq)
    pp cc (by unfold ExchangeGeometry.endBag; rw [hh,tt])
  have orders := CubicTrap.PentagonFactor.list_of_edges ep eq pp hh rawEdges
  simpa only [project_expand] using congrArg project orders

end CubicTrap.HoleSubdivision.HoleGraph
#print axioms CubicTrap.HoleSubdivision.HoleGraph.core_no_triangle
#print axioms CubicTrap.HoleSubdivision.HoleGraph.core_square_has_mark
#print axioms CubicTrap.HoleSubdivision.HoleGraph.sealed_fixed_ends
