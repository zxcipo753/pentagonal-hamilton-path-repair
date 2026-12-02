import ExchangeAfter
import Mathlib.Data.List.Basic

namespace CubicTrap.HoleSubdivision
open Posa PosaExchange Alternating
variable {α β : Type} (μ : Sym2 α → Option β)

abbrev Tag (α β : Type) := Sum α β

def link (a b : α) : List (Tag α β) :=
  ((μ s(a,b)).map Sum.inr).toList

@[simp] theorem link_symm (a b : α) : link μ a b = link μ b a := by
  unfold link; rw [Sym2.eq_swap]

@[simp] theorem link_reverse (a b : α) : (link μ a b).reverse = link μ a b := by
  unfold link; cases μ s(a,b) <;> rfl

/-- Insert the new vertex at each edge that is marked for subdivision. -/
def expand : List α → List (Tag α β)
  | [] => []
  | [x] => [.inl x]
  | x::y::t => Sum.inl x :: (link μ x y ++ expand (y::t))

private theorem start (x : α) (xs : List α) :
    (expand μ (x::xs)).head?=some (.inl x) := by cases xs <;> rfl

private theorem nonempty (x : α) (xs : List α) : expand μ (x::xs)≠[] := by
  intro empty
  have h := start μ x xs
  simp [empty] at h

theorem expand_last : ∀ (p : List α), (expand μ p).getLast? = p.getLast?.map Sum.inl
  | [] => rfl
  | [x] => rfl
  | x::y::xs => by
    change (([Sum.inl x] ++ link μ x y) ++ expand μ (y::xs)).getLast? = _
    rw [List.getLast?_append_of_ne_nil _ (nonempty μ y xs),expand_last (y::xs)]
    rfl

private theorem split (l : List α) (x : α) :
    ∃ front, ∀ t, expand μ (l++x::t) = front ++ expand μ (x::t) := by
  induction l with
  | nil => exact ⟨[],fun _ => rfl⟩
  | cons a l ih =>
    obtain ⟨front,f⟩ := ih
    cases l with
    | nil =>
      exact ⟨Sum.inl a :: link μ a x,fun _ => rfl⟩
    | cons b l =>
      refine ⟨Sum.inl a :: (link μ a b ++ front),?_⟩
      intro t
      change Sum.inl a :: (link μ a b ++ expand μ ((b::l)++x::t)) = _
      rw [f]; simp only [List.cons_append,List.append_assoc]

private theorem append_single (p : List α) (x y : α) :
    expand μ (p++[x,y]) = expand μ (p++[x]) ++ link μ x y ++ [Sum.inl y] := by
  obtain ⟨front,f⟩ := split μ p x
  rw [f [y],f []]
  simp [expand,List.append_assoc]

@[simp] theorem expand_reverse (p : List α) : expand μ p.reverse = (expand μ p).reverse := by
  induction p with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t =>
      rw [List.reverse_cons,List.reverse_cons]
      change expand μ (t.reverse ++ [b] ++ [a]) = ((Sum.inl a)::(link μ a b ++ expand μ (b::t))).reverse
      rw [List.append_assoc]
      change expand μ (t.reverse ++ [b,a]) = _
      rw [append_single,←List.reverse_cons,ih]
      simp only [List.reverse_cons,List.reverse_append,link_reverse,List.append_assoc]
      rw [link_symm μ b a]

/-- The rotation in the subdivided graph retraces the core rotation, with
the subdivider of the cut edge becoming a new endpoint if that edge is marked. -/
theorem lift_pivot (raw : Tag α β → Tag α β → Bool) (l : List α) (a b z : α) (t : List α)
    (last : (b::t).getLast?=some z) (free : μ s(a,z)=none)
    (arc : raw (.inl z) (.inl a)=true) :
    expand μ (l ++ a::(b::t).reverse) ++ link μ a b ∈
      rightMoves raw (expand μ (l ++ a::b::t)) := by
  obtain ⟨f,w⟩ := split μ l a
  have tail : (expand μ (l ++ a::b::t)).getLast? = some (.inl z) := by
    rw [expand_last,List.getLast?_append_of_ne_nil l (by simp)]
    simpa using congrArg (Option.map (Sum.inl : α → Tag α β)) last
  obtain ⟨u,rev⟩ := List.head?_eq_some_iff.mp (show (b::t).reverse.head?=some z by
    rw [List.head?_reverse]; exact last)
  have term : expand μ (a::(b::t).reverse) = Sum.inl a :: (expand μ (b::t)).reverse := by
    rw [← expand_reverse,rev]
    simp [expand,link,free]
  rw [rightMoves,tail,w (b::t),w (b::t).reverse,term]
  apply turnsFrom_iff.mpr
  refine ⟨f,.inl a,link μ a b ++ expand μ (b::t),rfl,arc,?_⟩
  simp only [List.reverse_append,link_reverse,List.append_assoc,List.cons_append]

theorem lift_pivot_exposes (raw : Tag α β → Tag α β → Bool) (l : List α) (a b z : α) (t : List α)
    (last : (b::t).getLast?=some z) (free : μ s(a,z)=none)
    (arc : raw (.inl z) (.inl a)=true) {mark : β} (cut : μ s(a,b)=some mark) :
    ∃ q ∈ rightMoves raw (expand μ (l ++ a::b::t)), q.getLast?=some (.inr mark) := by
  refine ⟨_,lift_pivot μ raw l a b z t last free arc,?_⟩
  simp [link,cut]

end CubicTrap.HoleSubdivision
#print axioms CubicTrap.HoleSubdivision.lift_pivot_exposes
