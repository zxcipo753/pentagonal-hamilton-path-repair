import HoleOriginal
import HoleAssignments

namespace CubicTrap.HoleSubdivision.HoleGraph
open Posa PosaExchange
open private start from HoleSubdivision
variable {α β : Type}

/-- The rotation--exchange criterion uses only the smaller graph, its edge
labels, and assignments of missing labels to the two core endpoints. -/
def AssignedTest (K : α → α → Bool) (μ : Sym2 α → Option β) (k : ℕ) (s : List α) : Prop :=
  Drops K μ s ∨ ∃ (a b : List α) (x z : α) (l r : Option β),
    Reach K s a ∧ Covers μ a ∧ a.Perm b ∧ b.Chain' (fun u v => K u v=true) ∧
    AtMost k a b ∧ b.head?=some x ∧ b.getLast?=some z ∧ Assigned μ b x z l r ∧
    ((l.isSome || r.isSome)=true ∨ Drops K μ b)

private theorem cap_test {b : List α} {x z : α} {μ : Sym2 α → Option β}
    (fx : b.head?=some x) (lz : b.getLast?=some z) (l r : Option β) :
    markedEnd (decorate μ b l r) ↔ (l.isSome || r.isSome)=true := by
  have head : (expand μ b).head?=some (.inl x) := by
    obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp fx
    exact start μ x t
  have last : (expand μ b).getLast?=some (.inl z) := by simp [expand_last,lz]
  have nonempty : expand μ b≠[] := by rintro emp; simp [emp] at head
  cases l <;> cases r <;>
    simp [markedEnd,decorate,cap,head,last,nonempty,List.head?_append_of_ne_nil,List.getLast?_append_of_ne_nil]

variable {V : Type} (G : SimpleGraph V) (h : V)
theorem core_test_iff_assigned [Fintype V] [DecidableRel G.Adj]
    (cub : ∀ v,G.degree v=3) (large : 5≤G.egirth) {k : ℕ} {s : List (Old G h)}
    (nd : s.Nodup) (span : ∀ x,x∈s) (ne : s≠[]) :
    CoreTest (core G h) (mark G h) k s ↔ AssignedTest (core G h) (mark G h) k s := by
  apply or_congr_right
  constructor
  · rintro ⟨a,b,l,r,before,keep,perm,leg,cost,dn,dl,ds,endpos⟩
    have ps := (reach_perm before).symm.trans perm
    have bn := ps.nodup_iff.mp nd
    have bs (x : Old G h) := ps.mem_iff.mp (span x)
    have bne : b≠[] := by rintro rfl; exact ne (List.perm_nil.mp ps)
    obtain ⟨x,fx⟩ := Option.isSome_iff_exists.mp (List.isSome_head?.mpr bne)
    obtain ⟨z,lz⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr bne)
    exact ⟨a,b,x,z,l,r,before,keep,perm,leg,cost,fx,lz,
      (core_assignment_iff G h cub large fx lz bs bn leg l r).mp ⟨dn,dl,ds⟩,
      endpos.imp_left (cap_test fx lz l r).mp⟩
  · rintro ⟨a,b,x,z,l,r,before,keep,perm,leg,cost,fx,lz,assignment,endpos⟩
    have ps := (reach_perm before).symm.trans perm
    obtain ⟨dn,dl,ds⟩ := (core_assignment_iff G h cub large fx lz (fun u => ps.mem_iff.mp (span u))
      (ps.nodup_iff.mp nd) leg l r).mpr assignment
    exact ⟨a,b,l,r,before,keep,perm,leg,cost,dn,dl,ds,endpos.imp_left (cap_test fx lz l r).mpr⟩

/-- Exact assignment-only criterion for the original path. -/
theorem original_protocol_iff_assigned [Fintype V] [DecidableRel G.Adj]
    (cub : ∀ v,G.degree v=3) (large : 5≤G.egirth) {k : ℕ} {p : List V}
    (nd : p.Nodup) (leg : p.Chain' G.Adj) (support : ∀ v,v∈p ↔ v≠h)
    {x z : V} (fx : p.head?=some x) (lz : p.getLast?=some z)
    (outsideX : ¬G.Adj h x) (outsideZ : ¬G.Adj h z) :
    ExchangeRepair G h k p ↔ AssignedTest (core G h) (mark G h) k (suppressedOrder G h p) := by
  classical
  apply (original_protocol_iff G h cub large nd leg support fx lz outsideX outsideZ).trans
  apply core_test_iff_assigned G h cub large
  · apply List.Nodup.filterMap _ nd
    intro a b c ha hb
    split at ha <;> split at hb <;> simp_all
    exact congrArg Subtype.val (ha.trans hb.symm)
  · intro v
    exact List.mem_filterMap.mpr ⟨v.val,(support v.val).mpr v.property.1,by simp [v.property]⟩
  · have xm : x∈p := by obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp fx; simp
    have xen : x≠h := (support x).mp xm
    have inside : (⟨x,xen,outsideX⟩ : Old G h) ∈ suppressedOrder G h p :=
      List.mem_filterMap.mpr ⟨x,xm,by simp [xen,outsideX]⟩
    rintro empty
    simp [empty] at inside

end CubicTrap.HoleSubdivision.HoleGraph
#print axioms CubicTrap.HoleSubdivision.HoleGraph.original_protocol_iff_assigned
