import HoleHamilton

namespace CubicTrap.HoleSubdivision
variable {α β : Type}

/-- The tagged subdivision vertex at an endpoint, if present. -/
def endTag : Option (Tag α β) → Option β
  | some (.inr i) => some i
  | _ => none

/-- Insert an optional subdivision vertex at one terminal position. -/
def cap (i : Option β) : List (Tag α β) := (i.map Sum.inr).toList

private theorem cap_rev (o : Option β) : (cap (α:=α) o).reverse=cap o := by
  cases o <;> rfl

private theorem projection_caps (l r : Option β) (s : List (Tag α β)) :
    project (cap l++s++cap r)=project s := by
  have no (o : Option β) : (cap (α:=α) o).filterMap old?=[] := by cases o <;> rfl
  simp [project,List.filterMap_append,no]

private theorem trimFront {E : Tag α β → Tag α β → Prop}
    (independent : ∀ i j, ¬E (.inr i) (.inr j)) {p : List (Tag α β)}
    (legal : p.Chain' E) {x : α} (inside : Sum.inl x ∈ p) :
    ∃ a s, p=cap (endTag p.head?) ++ Sum.inl a :: s := by
  cases p with
  | nil => simp at inside
  | cons v s =>
    cases v with
    | inl a => exact ⟨a,s,rfl⟩
    | inr m =>
      cases s with
      | nil => simp at inside
      | cons w t =>
        cases w with
        | inl b => exact ⟨b,t,rfl⟩
        | inr n => exact (independent m n (List.chain'_cons.mp legal).1).elim

/-- Any simple path meeting even a single old vertex has a canonical capped
expansion. Both caps are exactly the original subdivision endpoints. -/
theorem capped_projection {μ : Sym2 α → Option β} {raw : Tag α β → Tag α β → Bool}
    (model : Subdivided μ raw) {p : List (Tag α β)} (nd : p.Nodup)
    (legal : p.Chain' (fun x y => raw x y=true)) {x : α} (inside : Sum.inl x ∈ p) :
    p=cap (endTag p.head?) ++ expand μ (project p) ++ cap (endTag p.getLast?) := by
  let E := fun u v => raw u v=true
  have independent (i j : β) : ¬E (.inr i) (.inr j) := by simp [E,model.independent]
  obtain ⟨a,t,front⟩ := trimFront independent legal inside
  let first := cap (α:=α) (endTag p.head?)
  let s : List (Tag α β) := Sum.inl a :: t
  have front' : p=first++s := front
  have sl : s.Chain' E := (List.chain'_append.mp (front' ▸ legal)).2.1
  have revl : s.reverse.Chain' (fun u v => E v u) := List.chain'_reverse.mpr sl
  have memb : Sum.inl a ∈ s.reverse := by simp [s]
  obtain ⟨z,w,last⟩ := trimFront (fun i j => independent j i) revl memb
  let mid : List (Tag α β) := (Sum.inl z :: w).reverse
  have revHead : s.reverse.head?=p.getLast? := by
    rw [List.head?_reverse,front',List.getLast?_append_of_ne_nil first (by simp [s])]
  let finalCap := cap (α:=α) (endTag p.getLast?)
  have back : s=mid++finalCap := by
    simpa only [List.reverse_reverse,List.reverse_append,revHead,cap_rev,mid,finalCap]
      using congrArg List.reverse last
  have full : p=first++mid++finalCap := by rw [front',back,List.append_assoc]
  have keep : mid.Nodup := (List.nodup_append.mp (List.nodup_append.mp (full ▸ nd)).1).2.1
  have good : mid.Chain' E := (List.chain'_append.mp (List.chain'_append.mp (full ▸ legal)).1).2.1
  have nonempty : mid≠[] := by simp [mid]
  have head : mid.head?=some (.inl a) := by
    have original : s.head?=some (.inl a) := rfl
    rwa [back,List.head?_append_of_ne_nil mid nonempty] at original
  have tail : mid.getLast?=some (.inl z) := by simp [mid]
  have rec := recover model keep good head tail
  have proj : project p=project mid := full ▸ projection_caps _ _ _
  change p=first++expand μ (project p)++finalCap
  rwa [proj,rec]

namespace HoleGraph
open private from_mark from HoleCoverage
variable {V : Type} (G : SimpleGraph V) (h : V)

/-- Legality of the expansion implies legality of the core ordering. -/
theorem legal_of_expand : ∀ {p : List (Old G h)},
    (expand (mark G h) p).Chain' (fun x y => raw G h x y=true) →
    p.Chain' (fun x y => core G h x y=true) := by
  rintro (_|⟨x,_|⟨y,t⟩⟩) leg
  · trivial
  · exact List.chain'_singleton _
  · classical
    obtain ⟨r,hr⟩ : ∃ r, expand (mark G h) (y::t)=Sum.inl y::r := by cases t <;> exact ⟨_,rfl⟩
    change (Sum.inl x :: (link (mark G h) x y ++ expand (mark G h) (y::t))).Chain' _ at leg
    have tailLegal : (expand (mark G h) (y::t)).Chain' (fun u v => raw G h u v=true) := by
      exact (List.chain'_append.mp (List.Chain'.tail leg)).2.1
    apply List.chain'_cons.mpr
    refine ⟨?_,legal_of_expand tailLegal⟩
    cases lab : mark G h s(x,y) with
    | some i => exact decide_eq_true (.inr ⟨i,from_mark G h lab⟩ : G.Adj x.val y.val ∨ _)
    | none =>
      rw [show link (mark G h) x y=[] by simp [link,lab],List.nil_append,hr] at leg
      have xy : G.Adj x.val y.val := of_decide_eq_true (List.chain'_cons.mp leg).1
      exact decide_eq_true (.inl xy : G.Adj x.val y.val ∨ _)
termination_by p => p.length

/-- The canonical capped representation has a legal underlying core path. -/
theorem cap_normal_form (large : 5 ≤ G.egirth) {p : List (Tag (Old G h) (New G h))}
    (nd : p.Nodup) (legal : p.Chain' (fun x y => raw G h x y=true))
    {x : Old G h} (inside : Sum.inl x∈p) :
    p=cap (endTag p.head?) ++ expand (mark G h) (project p) ++ cap (endTag p.getLast?) ∧
    (project p).Chain' (fun u v => core G h u v=true) := by
  have repr := capped_projection (model G h large) nd legal inside
  refine ⟨repr,legal_of_expand G h ?_⟩
  exact (List.chain'_append.mp (List.chain'_append.mp (repr ▸ legal)).1).2.1

end HoleGraph
end CubicTrap.HoleSubdivision
#print axioms CubicTrap.HoleSubdivision.HoleGraph.cap_normal_form
