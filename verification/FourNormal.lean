import FourMateCharge
import JointFour

namespace CubicTrap.HaarPentagon
open Posa PosaExchange SharpRepair Alternating PentEscape PentagonFactor
variable {p : ℕ}

/-- After at most two rotations either an endpoint sees the hole or both
the punctured rim and the mate rim are traversed in fixed orders. -/
theorem four_colour_normal_form (r : ZMod p) (ord : orderOf r=5) (h : Vertex p)
    (i : Fin 5) (rev : Bool) (hole : h.2=portNumber i rev 1) {P : List (Vertex p)}
    (nd : P.Nodup) (lg : P.Chain' (graph r).Adj) (sup : ∀v,v∈P ↔ v≠h)
    (clean : ∀v : Vertex p,v.2=portNumber i rev 4 → ¬Uses P v (mate r v)) :
    let A := numberedRim r h.1 i rev
    let B := numberedRim r (mate r h).1 i rev
    Uses P (B.f 3) (mate r (B.f 3)) →
    ∃Q, JointStages (frame r) B P Q ∧
      ((∃z, IsEnd Q z ∧ (graph r).Adj z h) ∨ (ThroughHole (frame r) A Q ∧ ThroughMate (frame r) B Q)) := by
  intro A B on
  have a1 : A.f 1=h := (numbered_val ..).trans (Prod.ext rfl hole.symm)
  have b1 : B.f 1=mate r h := (numbered_val ..).trans (Prod.ext rfl hole.symm)
  have mb : mate r (B.f 1)=A.f 1 := (congrArg (mate r) b1).trans (((frame r).invol h).trans a1.symm)
  have see : (graph r).Adj (B.f 1) h := by
    exact (B.adj 1 _).mpr (.inr (.inr (mb.trans a1).symm))
  by_cases easy : IsEnd P (B.f 1)
  · exact ⟨P,⟨P,0,0,by decide,by decide,.start,.start,on,on,on,fun _ u => u,fun _ u => u⟩,.inl ⟨_,easy,see⟩⟩
  have split := clean_mate_shape r h i rev hole nd lg sup clean on easy
  have bn (b : Block p) (t : Fin 5) :
      (frame r).block ((numberedRim r b i rev).f t)=b := congrArg Prod.fst (numbered_val ..)
  have sep := joint_separation (frame r) A B (simple_ports r ord)
    (fun t => (bn _ t).trans (bn _ 1).symm) (fun t => (bn _ t).trans (bn _ 1).symm)
    ((congrArg (mate r) a1).trans b1.symm)
  have off := clean (A.f 4) (congrArg Prod.snd (numbered_val r h.1 i rev 4))
  obtain ⟨Q,rot,res⟩ := joint_four_stages (frame r) A B nd lg (fun v => a1 ▸ sup v)
    mb off split sep.1 sep.2
  refine ⟨Q,rot,?_⟩
  rcases res with ex|ex|ex|norm
  · exact .inl ⟨_,ex,see⟩
  · exact .inl ⟨_,ex,(A.adj 0 _).mpr (.inr (.inl a1.symm))⟩
  · exact .inl ⟨_,ex,(A.adj 2 _).mpr (.inl a1.symm)⟩
  · exact .inr norm

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.four_colour_normal_form
