import HoleMarkedTest
import HoleFullProtocol

namespace CubicTrap.HoleSubdivision.HoleGraph
open SharpRepair
open private start from HoleSubdivision
variable {α β : Type}

private theorem cap_nodup {s : List (Tag α β)} (nd : s.Nodup) (l r : Option β) :
    (cap l++s++cap r).Nodup ↔
      (∀ i, l=some i → Sum.inr i∉s) ∧ (∀ i, r=some i → Sum.inr i∉s) ∧
      (∀ i, l=some i → r≠some i) := by
  cases l <;> cases r <;> simp [cap,List.nodup_append,nd]
  all_goals aesop

private theorem cap_incidence {K : α → α → Bool} {μ : Sym2 α → Option β}
    {s : List (Tag α β)} {a z : α} (first : s.head?=some (.inl a))
    (last : s.getLast?=some (.inl z)) (good : s.Chain' (MarkedAdjacent K μ)) (l r : Option β) :
    (cap l++s++cap r).Chain' (MarkedAdjacent K μ) ↔
      (∀ i, l=some i → ∃ u, μ s(a,u)=some i) ∧ (∀ i, r=some i → ∃ u, μ s(z,u)=some i) := by
  have nonempty : s≠[] := by rintro rfl; contradiction
  cases l <;> cases r <;>
    simp [cap,List.chain'_append,List.chain'_cons',first,last,good,nonempty,MarkedAdjacent,
      List.getLast?_append_of_ne_nil,List.head?_append_of_ne_nil]

/-- The omitted labels occur exactly once among the two optional caps, and
each chosen label is incident in the core with its assigned endpoint. -/
def Assigned (μ : Sym2 α → Option β) (b : List α) (a z : α) (l r : Option β) : Prop :=
  (∀ i, (¬ ∃ f, f∈edges b ∧ μ f=some i) ↔ l=some i ∨ r=some i) ∧
  (∀ i, l=some i → r≠some i) ∧
  (∀ i, l=some i → ∃ u, μ s(a,u)=some i) ∧
  (∀ i, r=some i → ∃ u, μ s(z,u)=some i)

/-- The decorated Hamilton path conditions reduce to coverage, distinctness
and incidence conditions on the missing labels and the two core endpoints. -/
theorem assignment_iff {K : α → α → Bool} {μ : Sym2 α → Option β}
    {b : List α} {a z : α} (first : b.head?=some a) (last : b.getLast?=some z)
    (spans : ∀ x, x∈b) (nd : (expand μ b).Nodup) (legal : (expand μ b).Chain' (MarkedAdjacent K μ))
    (l r : Option β) :
    ((decorate μ b l r).Nodup ∧ (decorate μ b l r).Chain' (MarkedAdjacent K μ) ∧
      ∀ t, t∈decorate μ b l r) ↔ Assigned μ b a z l r := by
  have head : (expand μ b).head?=some (.inl a) := by
    obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp first
    exact start μ a t
  have tail : (expand μ b).getLast?=some (.inl z) := by simp [expand_last,last]
  have ends (i : β) (u : Option β) : (Sum.inr i : Tag α β)∈cap u ↔ u=some i := by
    cases u <;> simp [cap,eq_comm]
  have present (i : β) : Sum.inr i ∈ decorate μ b l r ↔
      (∃ f, f∈edges b ∧ μ f=some i) ∨ l=some i ∨ r=some i := by
    simp only [decorate,List.mem_append,ends,tag_occurs]
    rw [@or_comm (l=some i) (∃ f, f∈edges b ∧ μ f=some i),or_assoc]
  have old (x : α) : Sum.inl x ∈ decorate μ b l r := List.mem_append_left _
    (List.mem_append_right _ ((old_occurs b x).mpr (spans x)))
  change ((_++expand μ b++_).Nodup ∧ (_++expand μ b++_).Chain' _ ∧ _) ↔ _
  rw [cap_nodup nd,cap_incidence head tail legal]
  unfold Assigned
  constructor
  · rintro ⟨⟨left,right,separate⟩,incident,all⟩
    refine ⟨fun i => ⟨fun missing => (present i).mp (all _) |>.resolve_left missing,?_⟩,separate,incident⟩
    rintro (atL|atR) used
    · exact left i atL ((tag_occurs b i).mpr used)
    · exact right i atR ((tag_occurs b i).mpr used)
  · rintro ⟨exactly,separate,incident⟩
    refine ⟨⟨fun i h used => (exactly i).mpr (.inl h) ((tag_occurs b i).mp used),
      fun i h used => (exactly i).mpr (.inr h) ((tag_occurs b i).mp used),separate⟩,incident,?_⟩
    rintro (x|i)
    · exact old x
    · apply (present i).mpr
      by_cases covered : ∃ f, f∈edges b ∧ μ f=some i
      · exact .inl covered
      · exact .inr ((exactly i).mp covered)

/-- For a Hamilton ordering of the cubic suppressed core, assignment is the
only additional condition for its decoration to span the punctured graph. -/
theorem core_assignment_iff {V : Type} (G : SimpleGraph V) (h : V)
    [Fintype V] [DecidableRel G.Adj] (cub : ∀ v,G.degree v=3) (large : 5≤G.egirth)
    {b : List (Old G h)} {a z : Old G h} (first : b.head?=some a) (last : b.getLast?=some z)
    (spans : ∀ x,x∈b) (nd : b.Nodup) (legal : b.Chain' (fun x y => core G h x y=true))
    (l r : Option (New G h)) :
    let d := decorate (mark G h) b l r
    (d.Nodup ∧ d.Chain' (MarkedAdjacent (core G h) (mark G h)) ∧ ∀ t,t∈d) ↔
      Assigned (mark G h) b a z l r :=
  assignment_iff first last spans (expand_nodup (unique_mark G h cub) nd)
    ((expand_legal G h legal).imp (fun x y adj => (marked_adjacent_iff G h cub large x y).mpr adj)) l r

end CubicTrap.HoleSubdivision.HoleGraph
#print axioms CubicTrap.HoleSubdivision.HoleGraph.core_assignment_iff
