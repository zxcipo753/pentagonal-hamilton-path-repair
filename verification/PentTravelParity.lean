import PentTravel

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating
open scoped Classical
variable {α ι : Type} {e : α → α → Bool} {g : Frame α ι e}

/-- The quotient edges of a block itinerary, in their order of traversal. -/
def blockEdges (start : ι) : List ι → List (Sym2 ι)
  | [] => []
  | b :: bs => s(start,b) :: blockEdges b bs

@[simp] theorem blockEdges_length (start : ι) (bs : List ι) :
    (blockEdges start bs).length = bs.length := by
  induction bs generalizing start with
  | nil => rfl
  | cons a as ih => simp [blockEdges,ih]

/-- The matching edges used by an ordering, projected to the quotient with multiplicities. -/
noncomputable def projectedMatching (g : Frame α ι e) (p : List α) : Multiset (Sym2 ι) :=
  (matchingEdges g.mate p).map (Sym2.map g.block)

private theorem cross_project {p q u} (cross : Cross g p q u) :
    let f := s(g.block u,g.block (g.mate u))
    projectedMatching g q = projectedMatching g p + {f} ∨
      projectedMatching g p = projectedMatching g q + {f} := by
  dsimp only
  rcases cross.kind with ⟨y,_,_,he,_⟩ | ⟨y,_,_,he,_⟩
  · left
    simp [projectedMatching,he]
  · right
    rw [g.invol u] at he
    simp [projectedMatching,he,Sym2.eq_swap]

/-- The parity of the crossing count of a quotient edge is its net change
of multiplicity in the projected matching signature, modulo two. -/
theorem Travel.blockEdges_parity {avoid p bs q} (h : Travel g avoid p bs q)
    (legal : p.Chain' (fun a b => e a b=true)) {z : α} (last : p.getLast? = some z)
    (f : Sym2 ι) :
    ((projectedMatching g p).count f + (blockEdges (g.block z) bs).count f) % 2 =
      (projectedMatching g q).count f % 2 := by
  induction h generalizing z with
  | done => simp [blockEdges]
  | @go avoid p r t q u bs quiet cross _ _ ih =>
    have blocks := cross_blocks cross
    have src := (quiet.block g legal).trans blocks.1
    rw [last] at src
    have source : g.block z = g.block u := Option.some.inj src
    obtain ⟨y,ly,dst⟩ : ∃ y, t.getLast? = some y ∧ g.block y = g.block (g.mate u) := by
      cases lt : t.getLast? with
      | none => simp [lt] at blocks
      | some y => exact ⟨y,rfl,by simpa [lt] using blocks.2⟩
    have lt := reach_path g.symm legal (Rooted.reach (quiet.root.tail cross.move))
    have tail := ih lt ly
    rw [dst] at tail
    have eqv : projectedMatching g p = projectedMatching g r :=
      congrArg (Multiset.map (Sym2.map g.block)) quiet.signature
    rw [eqv,source]
    simp only [blockEdges,List.count_cons]
    rcases cross_project cross with sig|sig <;>
      have ct := congrArg (Multiset.count f) sig <;>
      simp only [Multiset.count_add,Multiset.count_singleton] at ct <;>
      by_cases same : s(g.block u,g.block (g.mate u)) = f <;>
      first
      | subst f; simp only [beq_self_eq_true,if_true,↓reduceIte,add_zero,ite_true] at ct ⊢; omega
      | have back := Ne.symm same; simp [same,back] at ct ⊢; omega

/-- A block itinerary that restores its initial matching signature crosses
each individual quotient edge an even number of times. -/
theorem Travel.even_blockEdges {avoid p bs q} (h : Travel g avoid p bs q)
    (legal : p.Chain' (fun a b => e a b=true)) {z : α} (last : p.getLast?=some z)
    (sig : matchingEdges g.mate p = matchingEdges g.mate q) (f : Sym2 ι) :
    (blockEdges (g.block z) bs).count f % 2 = 0 := by
  have eqv := congrArg (Multiset.map (Sym2.map g.block)) sig
  have parity := h.blockEdges_parity legal last f
  change projectedMatching g p = projectedMatching g q at eqv
  rw [eqv] at parity
  omega

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.Travel.even_blockEdges
