import NativeCell
import PortDomainSearch

namespace NativeCell.Bridge
open CubicTrap.HaarPentagon.DenseEleven
open private CubicTrap.HaarPentagon.DenseEleven.Work CubicTrap.HaarPentagon.DenseEleven.Work.mk CubicTrap.HaarPentagon.DenseEleven.Work.dom CubicTrap.HaarPentagon.DenseEleven.Work.todo CubicTrap.HaarPentagon.DenseEleven.revise
  CubicTrap.HaarPentagon.DenseEleven.propagate CubicTrap.HaarPentagon.DenseEleven.portWord from PortDomainPropagate
open private CubicTrap.HaarPentagon.DenseEleven.pivot CubicTrap.HaarPentagon.DenseEleven.decoded
  CubicTrap.HaarPentagon.DenseEleven.branchAll from PortDomainSearch

private abbrev original := CubicTrap.HaarPentagon.DenseEleven.Work
private def convert (w : NativeCell.Work) : original := CubicTrap.HaarPentagon.DenseEleven.Work.mk w.dom w.todo

private theorem revise_equal (r : Nat) (b : Fin 22) (w : NativeCell.Work) (c : Fin 5) :
  (NativeCell.revise r b w c).map convert=CubicTrap.HaarPentagon.DenseEleven.revise r b (convert w) c := by
  rcases w with ⟨dom,todo⟩
  unfold NativeCell.revise CubicTrap.HaarPentagon.DenseEleven.revise
  dsimp only [convert]
  simp only [show NativeCell.portWord=CubicTrap.HaarPentagon.DenseEleven.portWord from rfl,
    show NativeCell.step=CubicTrap.HaarPentagon.ElevenAtlasCoverage.step from rfl]
  by_cases az : dom.getD b.val 0 &&& CubicTrap.HaarPentagon.DenseEleven.portWord c true=0
  · simp only [if_pos az]
    split <;> first | rfl | split <;> rfl
  · by_cases bz : dom.getD b.val 0 &&& CubicTrap.HaarPentagon.DenseEleven.portWord c false=0
    · simp only [if_neg az,if_pos bz]
      split <;> first | rfl | split <;> rfl
    · simp only [if_neg az,if_neg bz]
      rfl

private theorem sweep_equal (r : Nat) (b : Fin 22) (L : List (Fin 5)) (w : NativeCell.Work) :
  (L.foldlM (NativeCell.revise r b) w).map convert =
    L.foldlM (CubicTrap.HaarPentagon.DenseEleven.revise r b) (convert w) := by
  induction L generalizing w with
  | nil => rfl
  | cons c L ih =>
    simp only [List.foldlM_cons]
    rw [←revise_equal]
    cases mv : NativeCell.revise r b w c with
    | none=>rfl
    | some z=>exact ih z

private theorem prop_equal (r n : Nat) (w : NativeCell.Work) :
    NativeCell.propagate r n w=CubicTrap.HaarPentagon.DenseEleven.propagate r n (convert w) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rcases w with ⟨dom,_|⟨b,rest⟩⟩
    · rfl
    · simp only [NativeCell.propagate,CubicTrap.HaarPentagon.DenseEleven.propagate,convert]
      change (_ : Option (Array Nat))=(do
        let z ← (List.finRange 5).foldlM _ (convert ⟨dom,rest⟩)
        CubicTrap.HaarPentagon.DenseEleven.propagate r n z)
      rw [←sweep_equal]
      cases mv : (List.finRange 5).foldlM (NativeCell.revise r b) ⟨dom,rest⟩ with
      | none=>rfl
      | some z=>exact ih z

theorem domain_equal (r : Nat) (leaf : Array Nat→Bool) (initial : Array Nat) :
    NativeCell.allAssignments r initial leaf=CubicTrap.HaarPentagon.DenseEleven.allAssignments r initial leaf := by
  have piv (D : Array Nat) : NativeCell.pivot D=CubicTrap.HaarPentagon.DenseEleven.pivot D := by rfl
  have dec (D : Array Nat) : NativeCell.decoded D=CubicTrap.HaarPentagon.DenseEleven.decoded D := by rfl
  have pd (D : Array Nat) (todo : List (Fin 22)) : NativeCell.propagateDomains r D todo=CubicTrap.HaarPentagon.DenseEleven.propagateDomains r D todo := prop_equal r 128 _
  have go (n : Nat) (D : Array Nat) (todo : List (Fin 22)) :
      NativeCell.branchAll r leaf n D todo=CubicTrap.HaarPentagon.DenseEleven.branchAll r leaf n D todo := by
    induction n generalizing D todo with
    | zero =>
      rw [NativeCell.branchAll,CubicTrap.HaarPentagon.DenseEleven.branchAll,pd]
      simp only [piv,dec]
      rfl
    | succ n ih =>
      rw [NativeCell.branchAll,CubicTrap.HaarPentagon.DenseEleven.branchAll,pd]
      simp only [piv,dec]
      cases u : CubicTrap.HaarPentagon.DenseEleven.propagateDomains r D todo with
      | none => rfl
      | some U =>
        dsimp only
        cases v : CubicTrap.HaarPentagon.DenseEleven.pivot U with
        | none => rfl
        | some j =>
          dsimp only
          apply congrArg (fun f=> (List.finRange 32).all f)
          funext i
          rw [ih]
  exact go 22 initial (List.finRange 22)
end NativeCell.Bridge
