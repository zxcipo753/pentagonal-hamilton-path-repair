import PentTruncation
import Mathlib.FieldTheory.Finite.Basic

namespace CubicTrap.HaarPentagon
open PentagonFactor
abbrev Block (p : ℕ) := Bool × ZMod p
abbrev Vertex (p : ℕ) := Block p × Fin 5
variable {p : ℕ}
def port (r : ZMod p) (i : Fin 5) : ZMod p := r^i.val
def cross (r : ZMod p) (b : Block p) (i : Fin 5) : Block p :=
  (!b.1, if b.1 then b.2-port r i else b.2+port r i)
def mate (r : ZMod p) (v : Vertex p) : Vertex p := (cross r v.1 v.2,v.2)
theorem cross_invol (r : ZMod p) (b : Block p) (i : Fin 5) : cross r (cross r b i) i=b := by
  rcases b with ⟨s,x⟩; cases s <;> simp [cross]
theorem cross_ne (r : ZMod p) (b : Block p) (i : Fin 5) : cross r b i≠b := by
  rcases b with ⟨s,x⟩; cases s <;> simp [cross]
theorem port_inj (r : ZMod p) (ord : orderOf r=5) : Function.Injective (port r) := by
  intro a b eqv
  exact Fin.ext (pow_injOn_Iio_orderOf (x:=r) (by simp [ord])
    (by simp [ord]) eqv)
def adj (r : ZMod p) (x y : Vertex p) : Bool :=
  decide (y=mate r x ∨ x.1=y.1 ∧ (y.2=x.2+1 ∨ x.2=y.2+1))
def frame (r : ZMod p) : Frame (Vertex p) (Block p) (adj r) where
  coord := Equiv.refl _
  mate := mate r
  invol := by rintro ⟨b,i⟩; simp [mate,cross_invol]
  outside := fun x => cross_ne r x.1 x.2
  adj _ _ := decide_eq_true_iff
theorem simple_ports (r : ZMod p) (ord : orderOf r=5) : (frame r).simplePorts := by
  rintro ⟨⟨s,x⟩,i⟩ ⟨b,j⟩ same dest
  change (s,x) = b at same
  subst b
  change cross r (s,x) i=cross r (s,x) j at dest
  have inj := port_inj r ord
  change ((s,x),i) = ((s,x),j)
  cases s <;> simp [cross] at dest <;> rw [inj dest]
def graph (r : ZMod p) : SimpleGraph (Vertex p) where
  Adj x y := adj r x y = true
  symm := fun {x y} => (frame r).symm x y
  loopless := by
    intro x h
    rcases ((frame r).adj x x).mp h with eqv|⟨_,h|h⟩
    · exact cross_ne r x.1 x.2 (congrArg Prod.fst eqv.symm)
    · exact (show ∀ i : Fin 5,i≠i+1 by decide) _ h
    · exact (show ∀ i : Fin 5,i≠i+1 by decide) _ h
instance (r : ZMod p) : DecidableRel (graph r).Adj := fun _ _ => inferInstanceAs (Decidable (_=true))
theorem graph_adj (r : ZMod p) (x y : Vertex p) : (graph r).Adj x y ↔
    y=mate r x ∨ x.1=y.1 ∧ (y.2=x.2+1 ∨ x.2=y.2+1) := decide_eq_true_iff

end CubicTrap.HaarPentagon
