import Transfer110
import ShieldArrival
namespace CubicTrap.HaarPentagon.Transfer110
open Posa PosaExchange SharpRepair Alternating PentagonFactor
open WrongWay110 TargetSwitch110
open private CubicTrap.HaarPentagon.Saturated110.vertex from Saturated110
private abbrev vertex := CubicTrap.HaarPentagon.Saturated110.vertex
private abbrev F := frame (4 : ZMod 11)

def firstArm := (path.take 81).reverse
def secondArm := path.drop 82
def targets : Finset (Block 11) := {(true,1),(true,5),(true,0),(true,9),(true,4),(false,3)}
def firstCycle : Fin 4 → Block 11 := ![(false,1),(true,6),(false,5),(true,10)]
def secondCycle : Fin 4 → Block 11 := ![(false,9),(true,2),(false,10),(true,3)]

set_option maxRecDepth 48000
set_option maxHeartbeats 14000000

private theorem realized (A : List (Vertex 11)) (root : Vertex 11) (t : Fin 4 → Block 11) (c : Fin 4 → Fin 5)
    (inj : Function.Injective t) (present : ∀i,∀j : Fin 5,(t i,j)∈A)
    (miss : ∀i,t i∉targets) (edges : ∀i,cross (4 : ZMod 11) (t i) (c i)=t (i+1)) :
    ¬(F.quotientGraph.induce (denseComplement F A root (↑targets))).IsAcyclic := by
  let S:=denseComplement F A root (↑targets)
  let H:=F.quotientGraph.induce S
  have mem (i) : t i∈S := by
    refine ⟨.inr ⟨⟨fun j => (t i,j.castSucc),fun a b h => Fin.ext (congrArg (fun z : Vertex 11 => z.2.val) h)⟩,?_⟩,
      miss i⟩
    intro j
    exact ⟨present _ _,rfl⟩
  let u (i : Fin 4) : S := ⟨t i,mem i⟩
  have ui : Function.Injective u := fun _ _ eqv => inj (congrArg Subtype.val eqv)
  have edge (i : Fin 4) : H.Adj (u i) (u (i+1)) := ⟨(t i,c i),rfl,edges i⟩
  let w : H.Walk (u 0) (u 0) := .cons (edge 0) (.cons (edge 1) (.cons (edge 2) (.cons (edge 3) .nil)))
  have cy : w.IsCycle := by
    apply (SimpleGraph.Walk.cons_isCycle_iff _ _).mpr
    exact ⟨.mk' (by simp [SimpleGraph.Walk.support,ui.eq_iff]),by simp [SimpleGraph.Walk.support,ui.eq_iff]⟩
  exact fun ac => ac w cy

/-- Both arm-specific forest tests fail on the very same normalized input.
Their surviving cycles are vertex-disjoint even after all six named blocks
are removed. Each of the eight blocks is fully present in its respective arm. -/
theorem both_residual_cycles :
    path=firstArm.reverse++(vertex 76::secondArm) ∧
    firstArm.head?=some (vertex 75) ∧ secondArm.head?=some (vertex 77) ∧
    (∀b,b∈targets ↔ b=(vertex 75).1 ∨ b=(vertex 15).1 ∨ ∃j,b=target j) ∧
    (∀i j,firstCycle i≠secondCycle j) ∧
    (∀i,∀j : Fin 5,(firstCycle i,j)∈firstArm) ∧
    (∀i,∀j : Fin 5,(secondCycle i,j)∈secondArm) ∧
    ¬(F.quotientGraph.induce (denseComplement F firstArm (vertex 75) (↑targets))).IsAcyclic ∧
    ¬(F.quotientGraph.induce (denseComplement F secondArm (vertex 77) (↑targets))).IsAcyclic := by
  have done₁ : ∀i,∀j : Fin 5,(firstCycle i,j)∈firstArm := by decide +kernel
  have done₂ : ∀i,∀j : Fin 5,(secondCycle i,j)∈secondArm := by decide +kernel
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    done₁,done₂,
    realized firstArm _ firstCycle ![2,0,2,3] (by decide +kernel) done₁ (by decide +kernel) (by decide +kernel),
    realized secondArm _ secondCycle ![1,4,1,2] (by decide +kernel) done₂ (by decide +kernel) (by decide +kernel)⟩

end CubicTrap.HaarPentagon.Transfer110
#print axioms CubicTrap.HaarPentagon.Transfer110.both_residual_cycles
