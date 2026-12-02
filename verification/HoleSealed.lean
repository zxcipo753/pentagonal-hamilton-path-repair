import HoleSubdivision

namespace CubicTrap.HoleSubdivision
open Posa
variable {α β : Type} {μ : Sym2 α → Option β}
def old? : Tag α β → Option α
  | .inl x => some x
  | .inr _ => none

def project (p : List (Tag α β)) := p.filterMap old?

theorem project_expand (μ : Sym2 α → Option β) : ∀ p : List α, project (expand μ p) = p
  | [] => rfl
  | [_] => rfl
  | x::y::t => by
    change (Sum.inl x :: (link μ x y ++ expand μ (y::t))).filterMap old? = _
    have empty : (link μ x y).filterMap old?=[] := by unfold link; cases μ s(x,y) <;> rfl
    simp only [List.filterMap_cons,List.filterMap_append,empty,List.nil_append,old?]
    exact congrArg (x::·) (project_expand μ (y::t))

/-- Local adjacency of a graph obtained by subdividing marked edges. The
last field identifies the old edge whenever a path passes through a new
degree-two vertex. -/
structure Subdivided (μ : Sym2 α → Option β) (raw : Tag α β → Tag α β → Bool) : Prop where
  ordinary : ∀ a b, raw (.inl a) (.inl b)=true → μ s(a,b)=none
  independent : ∀ i j, raw (.inr i) (.inr j)=false
  through : ∀ a i b, a ≠ b → raw (.inl a) (.inr i)=true →
    raw (.inr i) (.inl b)=true → μ s(a,b)=some i

/-- Recover an actual simple ordering of the subdivided graph from its
projection whenever its two ends are old vertices. -/
theorem recover_old {raw : Tag α β → Tag α β → Bool} (model : Subdivided μ raw) (a : α)
    (tail : List (Tag α β)) (nd : (Sum.inl a :: tail).Nodup)
    (legal : (Sum.inl a :: tail).Chain' (fun x y => raw x y=true)) {z : α}
    (last : (Sum.inl a :: tail).getLast?=some (.inl z)) :
    expand μ (project (Sum.inl a::tail)) = Sum.inl a::tail := by
  cases tail with
  | nil => rfl
  | cons b t =>
    have leg := List.chain'_cons.mp legal
    have nod := List.nodup_cons.mp nd
    cases b with
    | inl b =>
      have step := (List.chain'_cons.mp legal).1
      have free := model.ordinary a b step
      have rec := recover_old model b t nod.2 leg.2 last
      change Sum.inl a :: (link μ a b ++ expand μ (project (Sum.inl b::t))) = _
      rw [rec]; simp [link,free]
    | inr m =>
      cases t with
      | nil => simp at last
      | cons b t =>
        cases b with
        | inr n =>
          have edge := (List.chain'_cons.mp leg.2).1
          rw [model.independent] at edge
          contradiction
        | inl b =>
          have ne : a≠b := by rintro rfl; exact nod.1 (by simp)
          have marked := model.through a m b ne (List.chain'_cons.mp legal).1
            (List.chain'_cons.mp leg.2).1
          have rec := recover_old model b t (List.nodup_cons.mp nod.2).2 (List.chain'_cons.mp leg.2).2 last
          change Sum.inl a :: (link μ a b ++ expand μ (project (Sum.inl b::t))) = _
          rw [rec]; simp [link,marked]
termination_by tail.length

theorem recover {raw : Tag α β → Tag α β → Bool} (model : Subdivided μ raw) {p : List (Tag α β)}
    (nd : p.Nodup) (legal : p.Chain' (fun x y => raw x y=true)) {a z : α}
    (first : p.head?=some (.inl a)) (last : p.getLast?=some (.inl z)) :
    expand μ (project p)=p := by
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp first
  exact recover_old model a t nd legal last

end CubicTrap.HoleSubdivision
#print axioms CubicTrap.HoleSubdivision.recover
