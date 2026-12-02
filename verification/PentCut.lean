import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

namespace CubicTrap.PentagonFactor

/-- A finite region of a graph of degree two cannot have a unique oriented
edge leaving it. Only degrees and symmetry within the region are needed. -/
theorem second_boundary {α : Type} (s : Finset α) (N : α → Finset α)
    (sym : ∀ x ∈ s, ∀ y ∈ s, y ∈ N x → x ∈ N y)
    (loopless : ∀ x ∈ s, x ∉ N x) (two : ∀ x ∈ s, (N x).card = 2)
    {a b : α} (ha : a ∈ s) (hb : b ∉ s) (edge : b ∈ N a) :
    ∃ x ∈ s, ∃ y ∉ s, y ∈ N x ∧ (x,y) ≠ (a,b) := by
  classical
  by_contra h
  have unique {x y} (hx : x ∈ s) (hy : y ∉ s) (ex : y ∈ N x) : (x,y)=(a,b) := by
    by_contra hn
    exact h ⟨x,hx,y,hy,ex,hn⟩
  let G : SimpleGraph (↥s) := {
    Adj := fun x y => y.val ∈ N x.val
    symm := fun {x y} => sym x.val x.property y.val y.property
    loopless := fun x => loopless x.val x.property }
  have neighbors (v : ↥s) : (G.neighborFinset v).map (Function.Embedding.subtype (· ∈ s)) =
      (N v.val).filter (· ∈ s) := by
    ext y
    simp only [Finset.mem_map,Finset.mem_filter,SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨ht,t.property⟩
    · rintro ⟨ht,hs⟩
      exact ⟨⟨y,hs⟩,ht,rfl⟩
  have deg (v : ↥s) : G.degree v = ((N v.val).filter (· ∈ s)).card := by
    rw [←neighbors,Finset.card_map,SimpleGraph.card_neighborFinset_eq_degree]
  let v : ↥s := ⟨a,ha⟩
  have at_a : G.degree v = 1 := by
    have equal : (N a).filter (· ∈ s) = (N a).erase b := by
      ext u
      simp only [Finset.mem_filter,Finset.mem_erase]
      constructor
      · rintro ⟨he,hu⟩; exact ⟨fun eq => hb (eq ▸ hu), he⟩
      · rintro ⟨ne,he⟩; refine ⟨he,?_⟩
        by_contra miss
        exact ne (congrArg Prod.snd (unique ha miss he))
    rw [deg]
    change ((N a).filter (· ∈ s)).card = 1
    rw [equal,Finset.card_erase_of_mem edge,two a ha]
  have odds : (Finset.univ.filter fun w : ↥s => Odd (G.degree w)) = {v} := by
    ext w
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    by_cases eq : w=v
    · subst w; simp [at_a]
    · have inside : ∀ t ∈ N w.val, t ∈ s := by
        intro t ht
        by_contra out
        exact eq (Subtype.ext (congrArg Prod.fst (unique w.property out ht)))
      have dg : G.degree w = 2 := by rw [deg,Finset.filter_true_of_mem inside,two _ w.property]
      simp [dg,eq]
  have hh := G.even_card_odd_degree_vertices
  rw [odds,Finset.card_singleton] at hh
  obtain ⟨n,hn⟩ := hh
  omega

end CubicTrap.PentagonFactor
