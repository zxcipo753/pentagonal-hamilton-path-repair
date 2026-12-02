import ElevenAtlasCoverage
import PaletteDistance
import PentMatchingMove

namespace CubicTrap.HaarPentagon.DenseEleven
open Posa PosaExchange Alternating SharpRepair ElevenAtlasCoverage
open private CubicTrap.PaletteDistance.internal from PaletteDistance
open private CubicTrap.HaarPentagon.ElevenAtlasCoverage.fol_mem CubicTrap.HaarPentagon.ElevenAtlasCoverage.fol_cons from ElevenAtlasCoverage
open private CubicTrap.Alternating.peel_uses from LadderDegree
private def leftEdge (s c i : Nat) : Sym2 Nat := s(5*i+c,step s (5*i+c) 2)

private theorem orientations {x y : Nat} : ∀L : List Nat,Uses L x y → Follows L x y ∨ Follows L y x
  | [],u => by simp [Uses,edges] at u
  | [_],u => by simp [Uses,edges] at u
  | a::b::T,u => by
    rcases (CubicTrap.Alternating.peel_uses ..).mp u with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|rest
    · exact .inl (CubicTrap.HaarPentagon.ElevenAtlasCoverage.fol_cons.mpr (.inl ⟨rfl,rfl⟩))
    · exact .inr (CubicTrap.HaarPentagon.ElevenAtlasCoverage.fol_cons.mpr (.inl ⟨rfl,rfl⟩))
    · exact (orientations (b::T) rest).imp (fun z=>CubicTrap.HaarPentagon.ElevenAtlasCoverage.fol_cons.mpr (.inr z))
        (fun z=>CubicTrap.HaarPentagon.ElevenAtlasCoverage.fol_cons.mpr (.inr z))

private theorem matching_pairs (s x y : Nat) (hr : s∈[3,4,5,9]) (hx : x<110) (c : Nat)
    (colour : x%5=c) (cy : y%5=c) (adj : y∈nbhd s x) :
    ∃i : Fin 11,s(x,y)=leftEdge s c i := by
  subst c
  have test : ∀(s : Fin 11),s.val∈[3,4,5,9] → ∀(x : Fin 110)(j : Fin 3),
      (step s.val x.val j.val)%5=x.val%5 →
      ∃i : Fin 11,s(x.val,step s.val x.val j.val)=leftEdge s.val (x.val%5) i := by decide +kernel
  have sr : s<11 := by simp at hr; omega
  have go (j : Fin 3) (eqv : y=step s x j.val) := eqv ▸ test ⟨s,sr⟩ hr ⟨x,hx⟩ j (eqv ▸ cy)
  simp only [nbhd,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at adj
  rcases adj with hf|hf|hf
  · exact go 0 hf
  · exact go 1 hf
  · exact go 2 hf

/-- Counts of equal-colour edges force a hit on every small set of left
matching locations, with endpoint colours requiring one fewer matching edge. -/
theorem hits_of_floor {s hh miss : Nat} {L : List Nat} (hr : s∈[3,4,5,9]) (p : Physical s hh miss L)
    {d : Nat} (last : L.getLast?=some d)
    (den : ∀c : Fin 5,let C := fun n : Nat=>decide (n%5=c.val)
      17 ≤ 2*PaletteDistance.internalCount C L + PaletteDistance.tips C L)
    (c : Nat) (hc : c<5) (I : List Nat) (nd : I.Nodup) (small : ∀i∈I,i<11)
    (length : I.length=(if c=0 ∨ c=d%5 then 4 else 3)) :
    ∃i∈I,Follows L (5*i+c) (step s (5*i+c) 2) ∨ Follows L (step s (5*i+c) 2) (5*i+c) := by
  classical
  by_contra no
  let C := fun n : Nat=>decide (n%5=c)
  let E := (edges L).filter (fun t=>CubicTrap.PaletteDistance.internal C t=true)
  let A : Finset (Sym2 Nat) := ⟨E,(CubicTrap.PentagonFactor.edges_nodup p.nodup).filter _⟩
  let B := Finset.range 11 \ I.toFinset
  have subset : A ⊆ B.image (leftEdge s c) := by
    intro a ha
    change a∈E at ha
    obtain ⟨used,inter⟩ := Multiset.mem_filter.mp ha
    induction a using Sym2.inductionOn with
    | _ x y =>
      change ((decide (x%5=c)) && decide (y%5=c))=true at inter
      obtain ⟨xc,yc⟩ := Bool.and_eq_true_iff.mp inter
      have ux := of_decide_eq_true xc
      have uy := of_decide_eq_true yc
      have u : Uses L x y := used
      rcases orientations L u with f|b
      · obtain ⟨i,eqv⟩ := matching_pairs s x y hr ((p.span _).mp (CubicTrap.HaarPentagon.ElevenAtlasCoverage.fol_mem f).1).1 c ux uy (p.legal _ _ f)
        apply Finset.mem_image.mpr
        refine ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr i.isLt,?_⟩,eqv.symm⟩
        intro hi
        have uf : Uses L (5*i+c) (step s (5*i+c) 2) := by
          change leftEdge s c i∈edges L
          rw [←eqv]; exact used
        exact no ⟨i,List.mem_toFinset.mp hi,orientations L uf⟩
      · obtain ⟨i,eqv⟩ := matching_pairs s y x hr ((p.span _).mp (CubicTrap.HaarPentagon.ElevenAtlasCoverage.fol_mem b).1).1 c uy ux (p.legal _ _ b)
        have eqv' : s(x,y)=leftEdge s c i := Sym2.eq_swap.trans eqv
        apply Finset.mem_image.mpr
        refine ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr i.isLt,?_⟩,eqv'.symm⟩
        intro hi
        have uf : Uses L (5*i+c) (step s (5*i+c) 2) := by
          change leftEdge s c i∈edges L
          rw [←eqv']; exact used
        exact no ⟨i,List.mem_toFinset.mp hi,orientations L uf⟩
  have cap := (Finset.card_le_card subset).trans Finset.card_image_le
  have small' : I.toFinset⊆Finset.range 11 := fun x hx=>Finset.mem_range.mpr (small x (List.mem_toFinset.mp hx))
  have cardB : B.card=11-I.length := by
    change (Finset.range 11 \ I.toFinset).card = _
    rw [Finset.card_sdiff small',Finset.card_range,List.toFinset_card_of_nodup nd]
  have count : PaletteDistance.internalCount C L=A.card := by
    change (edges L).countP _=E.card
    exact Multiset.countP_eq_card_filter _ _
  have h := den ⟨c,hc⟩
  change 17≤2*PaletteDistance.internalCount C L+PaletteDistance.tips C L at h
  rw [count] at h
  rw [cardB] at cap
  have tip : PaletteDistance.tips C L=(decide (0=c)).toNat+(decide (d%5=c)).toNat := by
    simp [PaletteDistance.tips,p.head,last,C]
  rw [tip] at h
  by_cases spec : c=0 ∨ c=d%5
  · rw [if_pos spec] at length
    have bl : (decide (0=c)).toNat≤1 := by cases decide (0=c) <;> decide
    have br : (decide (d%5=c)).toNat≤1 := by cases decide (d%5=c) <;> decide
    omega
  · rw [if_neg spec] at length
    have l : 0≠c := fun t=>spec (.inl t.symm)
    have t : d%5≠c := fun h=>spec (.inr h.symm)
    simp [l,t] at h
    omega
end CubicTrap.HaarPentagon.DenseEleven
