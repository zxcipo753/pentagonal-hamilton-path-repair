import ArmDescent
namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair RootMoves
open CubicTrap.HaarPentagon
variable {α : Type} {e k : α → α → Bool}

/-- The rotation graph with one specified chord forbidden. -/
def withoutEdge [DecidableEq α] (e : α → α → Bool) (a b z x : α) : Bool :=
  e z x && decide (s(x,z)≠s(a,b))

theorem withoutEdge_le [DecidableEq α] (e : α → α → Bool) (a b : α) {u v : α}
    (ok : withoutEdge e a b u v=true) : e u v=true := by
  simp only [withoutEdge,Bool.and_eq_true] at ok
  exact ok.1

theorem Reach.change_relation {P Q : List α} (r : Posa.Reach k P Q)
    (sub : ∀x y,k x y=true → e x y=true) : Posa.Reach e P Q := by
  induction r with
  | start => exact .start
  | right _ mv ih => exact .right ih (right_change_relation mv (fun z _ x _ => sub z x))
  | left _ mv ih => exact .left ih (right_change_relation mv (fun z _ x _ => sub z x))

private theorem safe_step [DecidableEq α] {a b : α} {P Q : List α}
    (mv : Q∈rightMoves (withoutEdge e a b) P) (unused : ¬Uses P a b) : ¬Uses Q a b := by
  cases last : P.getLast? with
  | none => simp [rightMoves,last] at mv
  | some z =>
    rw [rightMoves,last] at mv
    obtain ⟨l,x,t,hp,arc,hq⟩ := turnsFrom_iff.mp mv
    cases t with
    | nil => exact (hp.trans hq.symm) ▸ unused
    | cons y t =>
      have pv : Pivot (withoutEdge e a b) P z x y Q := ⟨last,arc,l,t,hp,hq⟩
      simp only [withoutEdge,Bool.and_eq_true,decide_eq_true_eq] at arc
      exact pv.keeps_absent unused arc.2.symm

/-- Every intermediate ordering, in the original graph, keeps the edge unused. -/
theorem shielded_trace [DecidableEq α] {a b : α} {P Q : List α}
    (unused : ¬Uses P a b) (r : Posa.Reach (withoutEdge e a b) P Q) :
    GuardedTurns e (fun T => ¬Uses T a b) P Q := by
  suffices GuardedTurns e (fun T => ¬Uses T a b) P Q ∧ ¬Uses Q a b from this.1
  induction r with
  | start => exact ⟨.refl,unused⟩
  | right _ mv ih =>
    have safe := safe_step mv ih.2
    exact ⟨ih.1.tail ⟨.inl (right_change_relation mv (fun _ _ _ _ h => withoutEdge_le _ _ _ h)),safe⟩,safe⟩
  | left _ mv ih =>
    have safe' := safe_step mv (by simpa only [Uses,reverse_edges] using ih.2)
    have m := right_change_relation (k:=e) mv (fun _ _ _ _ h => withoutEdge_le _ _ _ h)
    exact ⟨ih.1.tail ⟨.inr (by simpa only [List.reverse_reverse] using m),by simpa only [Uses,reverse_edges] using safe'⟩,
      by simpa only [Uses,reverse_edges] using safe'⟩

theorem withoutEdge_external [DecidableEq α] (e : α → α → Bool) (M : List α)
    {a b : α} (inside : a∈M) :
    ∀z,z∉M → ∀x,x∉M → e z x=true → withoutEdge e a b z x=true := by
  intro z nz x nx yes
  simp only [withoutEdge,yes,Bool.true_and,decide_eq_true_eq]
  intro eqv
  rcases Sym2.eq_iff.mp eqv with h|h
  · exact nx (h.1 ▸ inside)
  · exact nz (h.2 ▸ inside)

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.shielded_trace
