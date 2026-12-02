import RestrictedSwitches
import HoleCoreCycles
import HoleDegree

namespace CubicTrap.HoleSubdivision.HoleGraph
open Posa PosaExchange SharpRepair Alternating ExchangeGeometry SwitchGeometry
open private CubicTrap.SwitchGeometry.orient_retained from SwitchCatalogue
variable {V : Type} (G : SimpleGraph V) (h : V)
open scoped Classical

private theorem geometry [Fintype V] [DecidableRel G.Adj] (cub : ∀ v,G.degree v=3) (large : 5≤G.egirth) :
    Subcubic (core G h) ∧ ∃ neighbors : Old G h → List (Old G h),
      (∀ x t, t∈neighbors x ↔ core G h x t=true) ∧ ∀ x, (neighbors x).length≤3 := by
  classical
  let N (x : Old G h) := Finset.univ.filter fun y => core G h x y=true
  have size (x) : (N x).card=3 := by
    have card := core_cubic G h cub large x
    simpa [N,Nat.card_eq_fintype_card,Fintype.card_subtype] using card
  refine ⟨?_,fun x => (N x).toList,fun x y => by simp [N],fun x => by simp [size]⟩
  intro x a b c d xa xb xc xd
  by_contra! bad
  have incl : ({a,b,c,d} : Finset _) ⊆ N x := by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl <;> simpa [N] using (by assumption : core G h x y=true)
  have bound := Finset.card_le_card incl
  have count : ({a,b,c,d} : Finset _).card=4 := by simp [bad.1,bad.2.1,bad.2.2.1,bad.2.2.2.1,
    bad.2.2.2.2.1,bad.2.2.2.2.2]
  rw [count,size] at bound
  omega

/-- A covered core Hamilton path also has at most four covered exchange
representatives outside its rotation component, even though the core
can have four-cycles. -/
theorem sealed_core_four [Fintype V] [DecidableRel G.Adj] (cub : ∀ v,G.degree v=3)
    (large : 5≤G.egirth) {p : List (Old G h)} {a b u v : Old G h}
    (nd : p.Nodup) (lp : p.Chain' (fun x y => core G h x y=true))
    (cp : Covers (mark G h) p) (pa : p.head?=some a) (pb : p.getLast?=some b)
    (ab : a≠b) (left : Uses p a u) (right : Uses p b v) :
    RestrictedFour (core G h) (Covers (mark G h)) p := by
  classical
  have sy (s t : Old G h) (ed : core G h s t=true) : core G h t s=true := by
    simpa [core,Sym2.eq_swap,G.adj_comm] using ed
  obtain ⟨sub,neighbors,nb,degree⟩ := geometry G h cub large
  apply four_restricted_switches (Covers (mark G h)) (fun _ => covers_reverse.mpr)
    sy sub (loopless G h) (core_no_triangle G h cub large) neighbors nb degree nd lp pa pb left right
  intro q c d qc qd cd pm lq cost cq outside
  have noBoth (ha : IsEnd q a) (hb : IsEnd q b) : False := by
    simp only [IsEnd,qc,qd,Option.some.injEq] at ha hb
    rcases ha with ac|ad <;> rcases hb with bc|bd
    · exact ab (ac.symm.trans bc)
    · have eqv := sealed_fixed_ends G h cub large nd pm lp lq cp cq cost
          (pa.trans (ac ▸ qc).symm) (pb.trans (bd ▸ qd).symm)
      exact outside ⟨0,.inl (eqv ▸ Rotations.start)⟩
    · have eqv := sealed_fixed_ends G h cub large nd (pm.trans (List.reverse_perm _).symm) lp
          (List.chain'_reverse.mpr (lq.imp (fun _ _ x => sy _ _ x))) cp (covers_reverse.mpr cq)
          (by simpa only [AtMost,reverse_edges] using cost)
          (by simpa only [List.head?_reverse] using pa.trans (ad ▸ qd).symm)
          (by simpa only [List.getLast?_reverse] using pb.trans (bc ▸ qc).symm)
      exact outside ⟨0,.inr (eqv ▸ Rotations.start)⟩
    · exact ab (ad.symm.trans bd)
  have must (r : Old G h) (endsP : IsEnd p r) (endsQ : IsEnd q r) : ¬AtMost 1 p q := by
    intro one
    obtain ⟨n,_,m⟩ := unit_share sy nd pm one lq endsP endsQ
    exact outside ⟨n,m⟩
  by_cases ha : IsEnd q a
  · have fork := CubicTrap.SwitchGeometry.orient_retained sy pm lq cost (must a (.inl pa) ha) qc qd ha (noBoth ha)
    exact fork.elim (fun v => .inl (.inl v)) (fun v => .inr (.inl v))
  · have hb : IsEnd q b := by
      apply Classical.byContradiction
      intro absent
      have na : a≠c ∧ a≠d := by
        simp only [IsEnd,qc,qd,Option.some.injEq,not_or] at ha
        exact ⟨Ne.symm ha.1,Ne.symm ha.2⟩
      have nb' : b≠c ∧ b≠d := by
        simp only [IsEnd,qc,qd,Option.some.injEq,not_or] at absent
        exact ⟨Ne.symm absent.1,Ne.symm absent.2⟩
      obtain ⟨n,_,m⟩ := disjoint_switch sy sub (loopless G h) nd lp lq pm cost pa pb qc qd ab cd
        na.1 na.2 nb'.1 nb'.2
      exact outside ⟨n,m⟩
    have fork := CubicTrap.SwitchGeometry.orient_retained sy pm lq cost (must b (.inr pb) hb) qc qd hb ha
    exact fork.elim (fun v => .inl (.inr v)) (fun v => .inr (.inr v))

end CubicTrap.HoleSubdivision.HoleGraph
#print axioms CubicTrap.HoleSubdivision.HoleGraph.sealed_core_four
