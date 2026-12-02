import RotationProduct
namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair RootMoves
open CubicTrap.HaarPentagon
open private PosaExchange.join_edges from DoubleShortcut
variable {α : Type} [DecidableEq α] {e : α → α → Bool} {a b : α}

private theorem protected_right {P Q : List α} (m : Q∈rightMoves e P) (safe : ¬Uses Q a b) :
    P=Q ∨ Q∈rightMoves (withoutEdge e a b) P := by
  cases last : P.getLast? with
  | none => simp [rightMoves,last] at m
  | some z =>
    rw [rightMoves,last] at m
    obtain ⟨l,x,t,hp,arc,hq⟩ := turnsFrom_iff.mp m
    cases t with
    | nil => exact .inl (hp.trans hq.symm)
    | cons y t =>
      have last' : (y::t).getLast?=some z := by
        rw [hp, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at last
        exact last
      have edge : s(x,z)∈edges Q := by
        rw [hq]
        change s(x,z)∈edges (l++([x]++(y::t).reverse))
        rw [←List.append_assoc]
        rw [PosaExchange.join_edges (show (l++[x]).getLast?=some x by simp)
          (show (y::t).reverse.head?=some z by simpa only [List.head?_reverse] using last')]
        simp
      have ne : s(x,z)≠s(a,b) := fun k => safe (show s(a,b)∈edges Q from k ▸ edge)
      right
      rw [rightMoves,last]
      exact turnsFrom_iff.mpr ⟨l,x,y::t,hp,by simp [withoutEdge,arc,ne],hq⟩

/-- Deleting the shield edge from the pivot relation gives the full component
of rotations preserving its absence, provided it is absent initially. -/
theorem protected_iff_deleted {P Q : List α} (unused : ¬Uses P a b) :
    GuardedTurns e (fun T => ¬Uses T a b) P Q ↔ Reach (withoutEdge e a b) P Q := by
  refine ⟨?_,shielded_trace unused⟩
  intro r
  induction r with
  | refl => exact .start
  | tail _ step ih =>
    rcases step.1 with m|m
    · rcases protected_right m step.2 with rfl|s
      · exact ih
      · exact .right ih s
    · have s := protected_right m (by simpa only [Uses,reverse_edges] using step.2)
      rcases s with h|s
      · simpa only [←List.reverse_inj.mp h] using ih
      · simpa using Reach.left ih s

theorem guarded_rotation_product (L M R : List α) (nl : L≠[]) (nr : R≠[])
    (sl : AvoidsPrefix (withoutEdge e a b) L (R++M))
    (sr : AvoidsPrefix (withoutEdge e a b) R (L++M))
    (safe : ¬Uses ((L.reverse++M)++R) a b) (T : List α) :
    GuardedTurns e (fun Q => ¬Uses Q a b) ((L.reverse++M)++R) T ↔
      ∃ U V, Rooted (withoutEdge e a b) L U ∧ Rooted (withoutEdge e a b) R V ∧
        T=(U.reverse++M)++V :=
  (protected_iff_deleted safe).trans (rotation_product L M R nl nr sl sr T)
end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.guarded_rotation_product
