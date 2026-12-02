import TipCatalogue
import SwitchUnit

namespace CubicTrap.SwitchGeometry
open Posa PosaExchange Alternating SharpRepair
open private CubicTrap.PentagonFactor.list_of_edges from PentagonRigidity

/-- Fix three successive vertices after the old moving endpoint in an
alternating four-edge switch. Varying the last deletion can only change
the result by one rotation at the new moving end. -/
theorem same_prefix_targets {α : Type} {e : α → α → Bool}
    {p q t : List α} {z a b c y v r : α} {K J : Multiset (Sym2 α)}
    (nd : p.Nodup) (pq : p.Perm q) (pt : p.Perm t)
    (qh : q.head?=some r) (th : t.head?=some r)
    (qy : q.getLast?=some y) (tv : t.getLast?=some v) (yc : e y c=true)
    (pk : edges p=K+({s(a,b)}+{s(c,y)})) (qk : edges q=K+({s(z,a)}+{s(b,c)}))
    (pj : edges p=J+({s(a,b)}+{s(c,v)})) (tj : edges t=J+({s(z,a)}+{s(b,c)})) :
    q=t ∨ t∈rightMoves e q := by
  have common : K+{s(c,y)} = J+{s(c,v)} := by
    apply add_right_cancel (b:={s(a,b)})
    simpa only [add_comm,add_assoc,add_left_comm] using pk.symm.trans pj
  have qt := pq.symm.trans pt
  by_cases eqv : y=v
  · subst v
    obtain rfl := add_right_cancel common
    exact .inl (CubicTrap.PentagonFactor.list_of_edges (pq.nodup_iff.mp nd) (pt.nodup_iff.mp nd)
      qt (qh.trans th.symm) (qk.trans tj.symm))
  · apply Or.inr
    apply single_root_move (pq.nodup_iff.mp nd) qt (qh.trans th.symm) qy tv eqv _ yc
    rw [qk,tj,show s(y,c)=s(c,y) from Sym2.eq_swap,show s(v,c)=s(c,v) from Sym2.eq_swap]
    calc
      _ = (K+{s(c,y)})+({s(z,a)}+{s(b,c)}) := add_right_comm K _ _
      _ = (J+{s(c,v)})+({s(z,a)}+{s(b,c)}) := congrArg (· + _) common
      _ = _ := add_right_comm J _ _

end CubicTrap.SwitchGeometry
#print axioms CubicTrap.SwitchGeometry.same_prefix_targets
