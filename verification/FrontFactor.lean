import FrontSquareModel
import Mathlib.Combinatorics.SimpleGraph.Finite

namespace CubicTrap.Alternating

private def hCorner (j : Fin 4) : Fin 4 :=
  if j = 0 then 1 else if j = 1 then 0 else if j = 2 then 3 else 2

private def vCorner (j : Fin 4) : Fin 4 :=
  if j = 0 then 3 else if j = 1 then 2 else if j = 2 then 1 else 0

private def onSquare {α ι : Type} (label : ι × Fin 4 ≃ α) (f : Fin 4 → Fin 4) (x : α) : α :=
  label ((label.symm x).1, f (label.symm x).2)

private theorem onLabel {α ι : Type} (label : ι × Fin 4 ≃ α)
    (f : Fin 4 → Fin 4) (i : ι) (j : Fin 4) :
    onSquare label f (label (i,j)) = label (i,f j) := by simp [onSquare]

private theorem third {α : Type} [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (x a b : α) (degree : G.degree x = 3)
    (ha : G.Adj x a) (hb : G.Adj x b) (sep : a ≠ b) :
    ∃! y, G.Adj x y ∧ y ≠ a ∧ y ≠ b := by
  classical
  let s := G.neighborFinset x
  have ain : a ∈ s := (G.mem_neighborFinset x a).mpr ha
  have bin : b ∈ s.erase a := Finset.mem_erase.mpr ⟨sep.symm,(G.mem_neighborFinset x b).mpr hb⟩
  have card : ((s.erase a).erase b).card = 1 := by
    rw [Finset.card_erase_of_mem bin,Finset.card_erase_of_mem ain]
    change G.degree x - 1 - 1 = 1
    rw [degree]
  obtain ⟨y,hy⟩ := Finset.card_eq_one.mp card
  have inSet (z : α) : z ∈ (s.erase a).erase b ↔ G.Adj x z ∧ z ≠ a ∧ z ≠ b := by
    simp only [s,Finset.mem_erase,G.mem_neighborFinset]
    tauto
  refine ⟨y,(inSet y).mp (by simp [hy]),?_⟩
  intro z hz
  have hz' := (inSet z).mpr hz
  simpa [hy] using hz'

/-- In any simple cubic graph whose vertices are partitioned into cyclically
labelled squares, deleting the square edges leaves the required involutive
matching. Chords joining opposite vertices in the same square are allowed. -/
noncomputable def SquareSystem.ofSquareFactor {α ι : Type} [Fintype α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (label : ι × Fin 4 ≃ α)
    (cubic : ∀ x, G.degree x = 3)
    (rim : ∀ i (j : Fin 4), G.Adj (label (i,j)) (label (i,j+1))) :
    SquareSystem (fun x y => decide (G.Adj x y)) := by
  let H := onSquare label hCorner
  let V := onSquare label vCorner
  have lift (f : Fin 4 → Fin 4) (edges : ∀ j, f j = j+1 ∨ j = f j+1) (x : α) :
      G.Adj x (onSquare label f x) := by
    obtain ⟨⟨i,j⟩,rfl⟩ := label.surjective x
    rw [onLabel]
    rcases edges j with p|q
    · rw [p]; exact rim i j
    · simpa only [← q] using (rim i (f j)).symm
  have hEdge := lift hCorner (by decide)
  have vEdge := lift vCorner (by decide)
  have involH : Function.Involutive H := by
    have eqv : ∀ j, hCorner (hCorner j) = j := by decide
    intro x
    obtain ⟨⟨i,j⟩,rfl⟩ := label.surjective x
    simp only [H,onLabel,eqv]
  have involV : Function.Involutive V := by
    have eqv : ∀ j, vCorner (vCorner j) = j := by decide
    intro x
    obtain ⟨⟨i,j⟩,rfl⟩ := label.surjective x
    simp only [V,onLabel,eqv]
  have comm : Function.Commute H V := by
    have eqv : ∀ j, hCorner (vCorner j) = vCorner (hCorner j) := by decide
    intro x
    obtain ⟨⟨i,j⟩,rfl⟩ := label.surjective x
    simp only [H,V,onLabel,eqv]
  have sep (x : α) : H x ≠ V x := by
    have eqv : ∀ j, hCorner j ≠ vCorner j := by decide
    obtain ⟨⟨i,j⟩,rfl⟩ := label.surjective x
    simp only [H,V,onLabel]
    exact fun h => eqv j (congrArg Prod.snd (label.injective h))
  have ex (x : α) := third G x (H x) (V x) (cubic x) (hEdge x) (vEdge x) (sep x)
  let M := fun x => Classical.choose (ex x).exists
  have spec (x : α) : G.Adj x (M x) ∧ M x ≠ H x ∧ M x ≠ V x :=
    Classical.choose_spec (ex x).exists
  have unique (x z : α) (adj : G.Adj x z) (h : z ≠ H x) (v : z ≠ V x) :
      z = M x := (ex x).unique ⟨adj,h,v⟩ (spec x)
  have involM : Function.Involutive M := by
    intro x
    symm
    apply unique (M x) x (spec x).1.symm
    · intro eqv
      exact (spec x).2.1 ((involH (M x)).symm.trans (congrArg H eqv).symm)
    · intro eqv
      exact (spec x).2.2 ((involV (M x)).symm.trans (congrArg V eqv).symm)
  refine ⟨H,V,M,involH,involV,involM,comm,?_,?_,?_,sep,
      fun x => (spec x).2.1,fun x => (spec x).2.2,?_⟩
  · exact fun x => (hEdge x).ne.symm
  · exact fun x => (vEdge x).ne.symm
  · exact fun x => (spec x).1.ne.symm
  · intro x y
    simp only [decide_eq_true_eq]
    constructor
    · intro h
      by_cases a : y = H x
      · exact .inl a
      by_cases b : y = V x
      · exact .inr (.inl b)
      exact .inr (.inr (unique x y h a b))
    · rintro (rfl|rfl|rfl)
      · exact hEdge x
      · exact vEdge x
      · exact (spec x).1

end CubicTrap.Alternating
#print axioms CubicTrap.Alternating.SquareSystem.ofSquareFactor
