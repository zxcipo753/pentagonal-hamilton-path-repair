import PentCore
import PentRootedSharp

namespace CubicTrap.Pentagon.RootedWitness
open PentagonFactor

abbrev Block := Bool × Fin 5

private def coords : V ≃ Block × Fin 5 where
  toFun v := if v.2.2 then ((true,v.2.1),v.1) else ((false,v.1),v.2.1)
  invFun b := if b.1.1 then (b.2,b.1.2,true) else (b.1.2,b.2,false)
  left_inv := by rintro ⟨i,j,f⟩; cases f <;> rfl
  right_inv := by rintro ⟨⟨f,i⟩,j⟩; cases f <;> rfl

/-- The two families of pentagons are the five rows and the five columns. -/
def frame : Frame V Block adj where
  coord := coords
  mate := mate
  invol := by rintro ⟨i,j,b⟩; cases b <;> rfl
  outside := by decide
  adj := by decide +kernel

theorem simple_ports : frame.simplePorts := by
  unfold Frame.simplePorts
  decide +kernel

theorem quotient_adj (a b : Block) : frame.quotientGraph.Adj a b ↔ a.1 ≠ b.1 := by
  change (∃ u : V, frame.block u=a ∧ frame.block (frame.mate u)=b) ↔ _
  revert a b
  decide +kernel

private theorem no_triangle (a b c : Block) (h₁ : frame.quotientGraph.Adj a b)
    (h₂ : frame.quotientGraph.Adj b c) : ¬ frame.quotientGraph.Adj c a := by
  rw [quotient_adj] at h₁ h₂ ⊢
  exact (show ∀ i j k : Bool, i≠j → j≠k → ¬ k≠i by decide) _ _ _ h₁ h₂

private def square : frame.quotientGraph.Walk (false,0) (false,0) :=
  .cons (v:=(true,0)) ((quotient_adj ..).mpr (by decide))
    (.cons (v:=(false,1)) ((quotient_adj ..).mpr (by decide))
      (.cons (v:=(true,1)) ((quotient_adj ..).mpr (by decide))
        (.cons ((quotient_adj ..).mpr (by decide)) .nil)))

private theorem square_cycle : square.IsCycle := by
  unfold square
  apply (SimpleGraph.Walk.cons_isCycle_iff _ _).mpr
  exact ⟨.mk' (by decide),by decide⟩

theorem quotient_girth : frame.quotientGraph.girth = 4 := by
  let Q := frame.quotientGraph
  have bound : (4 : ℕ∞) ≤ Q.egirth := by
    apply SimpleGraph.le_egirth.mpr
    intro a w c
    suffices 4 ≤ w.length by exact_mod_cast this
    have h3 := c.three_le_length
    by_contra! h
    have eqv : w.length=3 := by omega
    have x := w.adj_getVert_succ (show 0 < w.length by omega)
    have y := w.adj_getVert_succ (show 1 < w.length by omega)
    have z := w.adj_getVert_succ (show 2 < w.length by omega)
    apply no_triangle _ _ _ x y
    simpa [←eqv] using z
  have ub := (SimpleGraph.le_egirth.mp (le_refl Q.egirth)) _ square square_cycle
  have eqv : Q.egirth=4 := le_antisymm ub bound
  change Q.girth=4
  simp [SimpleGraph.girth,eqv]

/-- The labels used by the finite rooted certificate encode the actual
quotient vertices. -/
def label (b : Block) : ℕ := if b.1 then 5+b.2.val else b.2.val

theorem encode_block (v : V) : label (frame.block v) = blockId v := by
  rcases v with ⟨i,j,b⟩; cases b <;> rfl

private theorem label_injective : Function.Injective label := by
  change ∀ x y : Block, label x = label y → x=y
  decide

private def fourBlocks : Finset Block :=
  {(false,1),(false,3),(true,1),(true,3)}

theorem tip_set : frame.tipBlocks start = (fourBlocks : Set Block) := by
  ext b
  have coding : ∀ z : Block, label z ∈ ({1,3,6,8} : Finset ℕ) ↔ z ∈ fourBlocks := by decide
  constructor
  · rintro ⟨q,z,hr,hq,rfl⟩
    apply (coding _).mp
    change label (frame.block z) ∈ (↑({1,3,6,8} : Finset ℕ) : Set ℕ)
    rw [←reachable_blocks,encode_block]
    exact ⟨q,z,hr,hq,rfl⟩
  · intro hb
    have hh : label b ∈ tips := by rw [reachable_blocks]; exact (coding b).mpr hb
    obtain ⟨q,z,hr,hq,eqv⟩ := hh
    exact ⟨q,z,hr,hq,label_injective ((encode_block z).trans eqv)⟩

/-- The lower bound by quotient girth is attained by this rooted orbit. -/
theorem four_tip_blocks : Nat.card (frame.tipBlocks start) = 4 := by
  rw [tip_set,Nat.card_eq_fintype_card]
  change Fintype.card {x // x ∈ fourBlocks} = 4
  rw [Fintype.card_coe]
  decide

theorem sharp_quotient_girth : Nat.card (frame.tipBlocks start) = frame.quotientGraph.girth :=
  four_tip_blocks.trans quotient_girth.symm

end CubicTrap.Pentagon.RootedWitness
#print axioms CubicTrap.Pentagon.RootedWitness.sharp_quotient_girth
