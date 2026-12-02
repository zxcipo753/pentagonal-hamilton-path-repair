import AdverseExchange
import CrossedTerminalExchange
import ArmInsertion

namespace CubicTrap.PentagonFactor
open Posa PosaExchange SharpRepair Alternating PentEscape RootMoves
open private CubicTrap.PentagonFactor.PortApproach.pivot_front
  CubicTrap.PentagonFactor.PortApproach.pivot_tail from CrossedTerminalExchange
variable {α : Type} {e : α → α → Bool}

/-- In a path consisting of a left arm A followed by a cycle opened at b,
a chord from the left tip v to any internal cycle vertex u moves the bridge
to vu. One front turn at u and one rear turn at b leave the left arm intact
and open the same cycle at u. -/
theorem switched_cycle_reroot (A M N : List α) (v a b u z : α)
    (first : A.head?=some v) (last : A.getLast?=some a) (tip : (u::N).getLast?=some z)
    (bridge : e v u=true) (close : e z b=true) :
    let P := A++b::(M++u::N)
    let Q := M.reverse++b::(A.reverse++u::N)
    let Y := u::(N++b::M)
    Rotations e 1 P Q ∧ Rotations e 1 Q (Y.reverse++A) := by
  intro P Q Y
  have has : (b::M).getLast?≠none := by simp
  obtain ⟨t,ht⟩ := Option.ne_none_iff_exists'.mp has
  have mv := CubicTrap.PentagonFactor.PortApproach.pivot_front (A++b::M) N u v t
    (by simp [List.head?_append,first]) (by simp [List.getLast?_append,ht]) bridge
  have back := CubicTrap.PentagonFactor.PortApproach.pivot_tail M.reverse (A.reverse++u::N) b z a
    (by simp [List.getLast?_append,tip]) (by simp [List.head?_append,List.head?_reverse,last]) close
  constructor
  · simpa [P,Q,List.reverse_append,List.reverse_cons,List.append_assoc] using mv
  · simpa [Q,Y,List.reverse_append,List.reverse_cons,List.append_assoc] using back

/-- The two-turn rerooting can follow the one permitted exchange. Any
right-side rooted rotation sequence exposing a neighbour of the hole on
the opened cycle completes the entire original path. -/
theorem switched_cycle_reroot_repairs (G : SimpleGraph α) (h : α)
    (rep : ∀x y,e x y=true ↔ G.Adj x y) {P U : List α}
    (nd : P.Nodup) (span : ∀w,w∈P ↔ w≠h)
    (A M N : List α) (v a b u z : α)
    (first : A.head?=some v) (last : A.getLast?=some a) (tip : (u::N).getLast?=some z)
    (bridge : e v u=true) (close : e z b=true) :
    let V := A++b::(M++u::N)
    let Y := u::(N++b::M)
    Reach e P U → U.Perm V → AtMost 2 U V → EdgeChain e V →
    ∀W, Rooted e Y W → ∀x, W.getLast?=some x → e x h=true →
    HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P := by
  intro V Y pre pm cost law W later x endW touch
  obtain ⟨one,two⟩ := switched_cycle_reroot A M N v a b u z first last tip bridge close
  have lift := join_rooted_arms Y [] A W A later .refl
  have both : Reach e V (W.reverse++A) := tailReach (one.trans two).reach (by simpa [Y,List.reverse_append,List.reverse_cons,List.append_assoc] using lift)
  apply TwoExchangeExposure.full G h rep nd span
  refine ⟨U,V,pre,pm,cost,law,_,x,both,.inl ?_,touch⟩
  simp [List.head?_append,List.head?_reverse,endW]

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.switched_cycle_reroot_repairs
