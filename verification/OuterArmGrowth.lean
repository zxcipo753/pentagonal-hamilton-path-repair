import SeparatedPostTurn
import ShieldPacking
namespace CubicTrap.PentagonFactor.ShieldPort
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
variable {α ι : Type} {e : α → α → Bool}

/-- At a separated cut, any ordinary exterior contact of the arm not
containing the inner far port completes the full path, even when the only
available crossing is the shield itself. -/
theorem ordinary_outer_growth_repairs [DecidableEq α] (G : SimpleGraph α) (g : Frame α ι e)
    (rep : ∀x y,e x y=true ↔ G.Adj x y) (H : Rim e g.mate) {h : α} {i : Fin 5}
    (center : g.mate (H.f 0)=h) (far : i=2 ∨ i=3) {K S : List α}
    (nd : (K++S).Nodup) (legal : EdgeChain e (K++S)) (span : ∀v,v∈K++S ↔ v≠h)
    (safe : ¬Uses (K++S) (H.f i) (g.mate (H.f i))) (absent : H.f i∉S)
    (barrier : AvoidsPrefix (withoutEdge e (H.f i) (g.mate (H.f i))) S K)
    (growth : CanGrowRight e S) : HoleSubdivision.HoleGraph.ExchangeRepair G h 2 (K++S) := by
  let f := H.f i
  obtain ⟨Q,z,x,run,tip,out,ed⟩ := growth
  have guardAll {T : List α} (rt : Rooted e S T) : ShieldRoot g f S T := by
    induction rt with
    | refl => exact .refl
    | @tail R T prev step ih =>
      exact ih.tail ⟨step,fun used=>absent ((reach_perm (Rooted.reach (prev.tail step))).mem_iff.mp (uses_mem used))⟩
  have guarded := guardAll run
  have lift := (rooted_prefix K guarded.deleted).reach
  have qn : Q≠[] := by rintro rfl; cases tip
  have endTip := (List.getLast?_append_of_ne_nil K qn).trans tip
  by_cases hole : x=h
  · apply LongTail.terminal_full G h rep nd span
    have raw := (rooted_prefix K run).reach
    exact ⟨K++Q,K++Q,raw,.refl _,⟨edges (K++Q),0,0,by simp,by simp,by simp,by simp⟩,
      reach_path g.symm legal raw,z,.inr endTip,hole ▸ ed⟩
  have xk := (List.mem_append.mp ((span x).mpr hole)).resolve_right out
  have blocked := barrier Q z guarded.deleted tip x xk
  simp only [withoutEdge,ed,Bool.true_and,decide_eq_false_iff_not,not_not] at blocked
  have zm : z∈S := (reach_perm run.reach).mem_iff.mp (List.mem_of_getLast? tip)
  have nz : z≠f := fun same=>absent (show f∈S from same ▸ zm)
  have outer : z=g.mate f := by
    rcases Sym2.eq_iff.mp blocked with same|swap
    · exact same.2
    · exact (nz swap.2).elim
  exact ShieldEndpoint.reached_outer_completes G g rep H center far nd legal span safe lift
    (.inr (outer ▸ endTip))

end CubicTrap.PentagonFactor.ShieldPort
#print axioms CubicTrap.PentagonFactor.ShieldPort.ordinary_outer_growth_repairs
