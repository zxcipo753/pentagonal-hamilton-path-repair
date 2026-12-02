import FrontFactor

namespace CubicTrap.Alternating

/-- The vertex set of a four-cycle. Other edges inside the set are permitted. -/
def IsSquareSupport {α : Type} (G : SimpleGraph α) (s : Set α) : Prop :=
  ∃ f : Fin 4 ↪ α, Set.range f = s ∧ ∀ j, G.Adj (f j) (f (j+1))

/-- The family of square supports is nonempty and different supports are
disjoint. Vertex transitivity makes this family a spanning square factor. -/
noncomputable def SquareSystem.ofDisjointSquares {α : Type} [Fintype α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (cubic : ∀ x, G.degree x = 3)
    (transitive : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (existsSquare : ∃ s, IsSquareSupport G s)
    (overlap : ∀ s t, IsSquareSupport G s → IsSquareSupport G t →
      ∀ x, x ∈ s → x ∈ t → s = t) : SquareSystem (fun x y => decide (G.Adj x y)) := by
  classical
  let Blocks := {s : Set α // IsSquareSupport G s}
  let index (s : Blocks) : Fin 4 ↪ α := Classical.choose s.property
  have spec (s : Blocks) : Set.range (index s) = s.val ∧ ∀ j, G.Adj (index s j) (index s (j+1)) :=
    Classical.choose_spec s.property
  let read (p : Blocks × Fin 4) : α := index p.1 p.2
  have inject : Function.Injective read := by
    rintro ⟨s,i⟩ ⟨t,j⟩ eqv
    change index s i = index t j at eqv
    have same : s = t := by
      apply Subtype.ext
      apply overlap s.val t.val s.property t.property (index s i)
      · rw [←(spec s).1]; exact ⟨i,rfl⟩
      · rw [←(spec t).1]; exact ⟨j,eqv.symm⟩
    subst t
    exact Prod.ext rfl ((index s).injective eqv)
  have cover : Function.Surjective read := by
    intro x
    obtain ⟨_,f,_,around⟩ := existsSquare
    obtain ⟨φ,place⟩ := transitive (f 0) x
    let f' : Fin 4 ↪ α := f.trans φ.toEquiv.toEmbedding
    let s : Blocks := ⟨Set.range f',f',rfl,fun j => φ.map_adj_iff.mpr (around j)⟩
    have hx : x ∈ s.val := ⟨0,place⟩
    rw [←(spec s).1] at hx
    obtain ⟨j,hj⟩ := hx
    exact ⟨(s,j),hj⟩
  exact SquareSystem.ofSquareFactor G (Equiv.ofBijective read ⟨inject,cover⟩) cubic
    (fun s j => (spec s).2 j)

end CubicTrap.Alternating
#print axioms CubicTrap.Alternating.SquareSystem.ofDisjointSquares
