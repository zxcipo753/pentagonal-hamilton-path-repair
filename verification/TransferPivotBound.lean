import CrossingInsertion
namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open private CubicTrap.PentagonFactor.forced_two from PentSaturation
open private CubicTrap.PentagonFactor.rim_surject from PuncturedDensity
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
open private CubicTrap.PentagonFactor.SaturatedRouting.center from FourGateTargets
open private CubicTrap.PentagonFactor.recut from CrossingInsertion
variable {α ι : Type} {e : α → α → Bool}

private theorem inserted_tip (g : Frame α ι e) {A R : List α} {u p x : α}
    (au : A.head?=some u) (ap : A.getLast?=some p) (loc : g.block p=g.block (g.mate u))
    (cross : g.mate u∈R) (notRoot : R.head?≠some (g.mate u)) (notTip : R.getLast?≠some (g.mate u))
    (nd : (A.reverse++(x::R)).Nodup) (leg : EdgeChain e (A.reverse++(x::R))) :
    let C:=frameRim g (g.mate u)
    p=C.f 2 ∨ p=C.f 3 := by
  let w:=g.mate u
  let C:=frameRim g w
  have center : C.f 0=w := CubicTrap.PentagonFactor.SaturatedRouting.center g w
  have clean := List.nodup_append.mp nd
  have dis {z : α} (az : z∈A) (rz : z∈R) := clean.2.2 (List.mem_reverse.mpr az) (.tail x rz)
  have um := List.mem_of_mem_head? (show u∈A.head? by simp [au])
  have pm := List.mem_of_getLast? ap
  obtain ⟨left,right⟩ : Uses R w (C.f 4) ∧ Uses R w (C.f 1) := by
    apply CubicTrap.PentagonFactor.forced_two (List.nodup_cons.mp clean.2.1).2 cross
      (fun endz => endz.elim notRoot notTip)
    intro z used
    have touch := uses_legal g.symm (List.chain'_append.mp leg).2.1.tail used
    change e w z=true at touch
    rw [←center] at touch
    rcases (C.adj 0 z).mp touch with rim|rim|external
    · exact .inl rim
    · exact .inr rim
    · rw [center,show g.mate w=u from g.invol u] at external
      exact (dis um (external ▸ uses_mem_right used)).elim
  obtain ⟨i,rfl⟩ := CubicTrap.PentagonFactor.rim_surject g C
    (loc.trans ((congrArg g.block center).symm.trans (CubicTrap.PentagonFactor.rim_blocks g C 0)))
  fin_cases i
  · exact (dis pm (center ▸ cross)).elim
  · exact (dis pm (uses_mem_right right)).elim
  · exact .inl rfl
  · exact .inr rfl
  · exact (dis pm (uses_mem_right left)).elim

/-- The successor of a port in a given donor ordering, if present. -/
def portSuccessor [DecidableEq α] (U : List α) (p : α) := U[U.idxOf p+1]?

private theorem successor_split [DecidableEq α] (A B : List α) {p q : α}
    (tip : A.getLast?=some p) (nd : (A++q::B).Nodup) : portSuccessor (A++q::B) p=some q := by
  obtain ⟨D,rfl⟩:=List.getLast?_eq_some_iff.mp tip
  rw [List.append_assoc] at nd ⊢
  have absent := fun h => (List.nodup_append.mp nd).2.2 h (show p∈[p]++q::B by simp)
  unfold portSuccessor
  rw [List.idxOf_append_of_not_mem absent,List.getElem?_append_right (by omega)]
  simp

/-- With an internal root mate the successful donor pivots belong to a set
of at most two vertices, identified in the donor order before the recipient
is rotated. The bound holds simultaneously over all recipient orders. -/
theorem two_transfer_pivots [DecidableEq α] (g : Frame α ι e) (A B V : List α)
    {x u q y z : α} (head : A.head?=some u) (tip : A.getLast?=some y)
    (loc : g.block y=g.block (g.mate u)) (own : g.mate u∈q::B)
    (interior : (A++q::B).getLast?≠some (g.mate u)) (last : V.getLast?=some z)
    (other : V.head?≠some (g.mate u)) (contact : e z q=true)
    (nd : ((A++q::B).reverse++(x::V)).Nodup) (lg : EdgeChain e ((A++q::B).reverse++(x::V))) :
    let C:=frameRim g (g.mate u); let U:=A++q::B
    portSuccessor U (C.f 2)=some q ∨ portSuccessor U (C.f 3)=some q := by
  have run:=Reach.right Reach.start (CubicTrap.PentagonFactor.recut A B V (x:=x) last contact)
  have na := List.nodup_reverse.mp ((reach_perm run).nodup_iff.mpr nd)
  have lb := (List.chain'_reverse.mp (reach_path g.symm lg run)).imp (fun _ _ ed => g.symm _ _ ed)
  have vn : V≠[] := by rintro rfl; simp at last
  have int : (V++q::B).getLast?≠some (g.mate u) := by
    simpa only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] using interior
  have h := inserted_tip g head tip loc (List.mem_append_right V own)
    (by rwa [List.head?_append_of_ne_nil _ vn]) int na lb
  have nod := List.nodup_reverse.mp (List.nodup_append.mp nd).1
  have next := successor_split A B tip nod
  rcases h with h|h
  · exact .inl (h ▸ next)
  · exact .inr (h ▸ next)

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.two_transfer_pivots
