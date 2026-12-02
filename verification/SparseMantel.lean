import FarTriangle
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace CubicTrap.HaarPentagon
open PentagonFactor PentagonFactor.ShieldPort Posa PosaExchange Alternating SharpRepair PentEscape

/-- A triangle-free family of distinct two-element subsets of a finite set. -/
private theorem mantel_pairs {V : Type} [DecidableEq V] (D : Finset V) (E : Finset (Finset V))
    (pairs : ∀ e ∈ E, e ∈ D.powersetCard 2)
    (triangle : ∀ x y z : V, {x,y} ∈ E → {y,z} ∈ E → {z,x} ∈ E → False) :
    4*E.card ≤ D.card^2 := by
  classical
  by_cases empty : D = ∅
  · subst D
    have no : E = ∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro e he
      have := pairs e he
      obtain ⟨sub,card⟩ := Finset.mem_powersetCard.mp this
      have eq := Finset.subset_empty.mp sub
      simp [eq] at card
    simp [no]
  let N (x : V) := D.filter (fun y => ({x,y} : Finset V) ∈ E)
  obtain ⟨x,xd,big⟩ := Finset.exists_max_image D (fun u => (N u).card) (Finset.nonempty_iff_ne_empty.mpr empty)
  let F := D \ N x
  let star (u : V) := (N u).image (fun y => ({u,y} : Finset V))
  have cover : E ⊆ F.biUnion star := by
    intro e he
    obtain ⟨sub, two⟩ := Finset.mem_powersetCard.mp (pairs e he)
    obtain ⟨u,v,_,rfl⟩ := Finset.card_eq_two.mp two
    have ud := sub (show u ∈ ({u,v} : Finset V) by simp)
    have vd := sub (show v ∈ ({u,v} : Finset V) by simp)
    by_cases un : u ∈ N x
    · have vn : v ∉ N x := by
        intro hv
        exact triangle x u v (Finset.mem_filter.mp un).2 he (Finset.pair_comm x v ▸ (Finset.mem_filter.mp hv).2)
      refine Finset.mem_biUnion.mpr ⟨v,Finset.mem_sdiff.mpr ⟨vd,vn⟩,?_⟩
      exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨ud,Finset.pair_comm u v ▸ he⟩,Finset.pair_comm v u⟩
    · refine Finset.mem_biUnion.mpr ⟨u,Finset.mem_sdiff.mpr ⟨ud,un⟩,?_⟩
      exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨vd,he⟩,rfl⟩
  have count := (Finset.card_le_card cover).trans (Finset.card_biUnion_le_card_mul F star (N x).card
    (fun u hu => Finset.card_image_le.trans (big u (Finset.mem_sdiff.mp hu).1)))
  have split : F.card + (N x).card = D.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  calc
    4*E.card ≤ 4*(F.card*(N x).card) := Nat.mul_le_mul_left 4 count
    _ ≤ (F.card+(N x).card)^2 := by simpa only [Nat.mul_assoc] using four_mul_le_sq_add F.card (N x).card
    _ = D.card^2 := by rw [split]

/-- Away from 11 and 31, the sparse attained blocks have a triangle-free
destination graph on the nonsparse blocks, giving a sharp Mantel counting bound
for that graph. -/
theorem sparse_mantel_bound {p : ℕ} [Fact p.Prime] (r : ZMod p) (ord : orderOf r=5)
    (no11 : p≠11) (no31 : p≠31) {f a : Vertex p} {A : List (Vertex p)}
    (nd : A.Nodup) (law : EdgeChain (adj r) A) (long : 2≤A.length)
    (absent : mate r f∉A) (stuck : ¬UsableGrowth (frame r) f A) (root : A.head?=some a) :
    let S := shieldBlocks (frame r) f A
    let sparse := SparseTerminal (frame r) f A a
    4*(S ∩ {b | sparse b}).ncard ≤ (S \ {b | sparse b}).ncard^2 := by
  classical
  intro S sparse
  let C := S ∩ {b | sparse b}
  let D := S \ {b | sparse b}
  obtain ⟨f,inj,hs⟩ := sparse_pair_assignment r ord nd law long absent stuck root
  let E := Finset.univ.image (f : C → Finset (Block p))
  have pair (e) (he : e ∈ E) : e ∈ D.toFinset.powersetCard 2 := by
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp he
    exact (hs b).1
  have dest (x y : Block p) (he : {x,y} ∈ E) : x≠y ∧ ∃b, FarDestinations r b {x,y} := by
    obtain ⟨b,_,eqv⟩ := Finset.mem_image.mp he
    refine ⟨?_,⟨b.val,eqv ▸ (hs b).2⟩⟩
    rintro rfl
    have := (Finset.mem_powersetCard.mp (pair _ he)).2
    simp at this
  have bound := mantel_pairs D.toFinset E pair (by
    intro x y z hxy hyz hzx
    obtain ⟨xy,u,hu⟩ := dest x y hxy
    obtain ⟨yz,v,hv⟩ := dest y z hyz
    obtain ⟨zx,w,hw⟩ := dest z x hzx
    exact (far_destination_triangle r ord xy yz zx hu hv hw).elim no11 no31)
  have ec : E.card=C.ncard := by
    rw [show E=Finset.univ.image f from rfl, Finset.card_image_of_injective _ inj,Finset.card_univ,←Nat.card_eq_fintype_card]
    rfl
  rw [ec,←Set.ncard_eq_toFinset_card'] at bound
  exact bound

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.sparse_mantel_bound
