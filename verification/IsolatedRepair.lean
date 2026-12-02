import MaskPath
import LayoutRepair
import HaarReferenceExchange
import HaarRepair

namespace CubicTrap.HaarPentagon.Isolated
open Posa PosaExchange Alternating SharpRepair PentagonFactor HoleSubdivision HoleSubdivision.HoleGraph
variable {p : ℕ} [Fact p.Prime]

/-- At most one preliminary rotation and a single two-edge exchange already
expose the hole. The path after the exchange extends immediately. -/
theorem isolated_repair_bounded (r : ZMod p) (ord : orderOf r=5) (h : Vertex p)
    {P : List (Vertex p)} (nd : P.Nodup) (leg : P.Chain' (graph r).Adj)
    (sup : ∀v,v∈P ↔ v≠h) {i : Fin 5} (palette : ThreeUsed r P i) :
    ∃ n≤1, ∃ Q s, Rotations (adj r) n P Q ∧ Q.Perm s ∧ AtMost 2 Q s ∧
      s.Chain' (graph r).Adj ∧ ∃z, IsEnd s z ∧ (graph r).Adj z h := by
  have same : AtMost 2 P P := ⟨edges P,0,0,by simp,by simp,by simp,by simp⟩
  by_cases first : IsEnd P (up h)
  · exact ⟨0,by decide,P,P,.start,.refl _,same,leg,up h,first,((moves r h _).mpr (.inr (.inl rfl))).symm⟩
  by_cases last : IsEnd P (down h)
  · exact ⟨0,by decide,P,P,.start,.refl _,same,leg,down h,last,((moves r h _).mpr (.inr (.inr rfl))).symm⟩
  have len := path_long r h sup
  have nz : P≠[] := by rintro rfl; simp at len
  obtain ⟨x,fx⟩ := Option.isSome_iff_exists.mp (List.isSome_head?.mpr nz)
  obtain ⟨z,lz⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr nz)
  have tips (w) : IsEnd P w ↔ w=x ∨ w=z := by simp [IsEnd,fx,lz,eq_comm]
  let M (B : Block p) := Classical.choice (maskAt_exists r nd leg sup palette B)
  obtain ⟨L⟩ := layout_of_masks ord M tips first last
  obtain ⟨n,b,Q,steps,exc⟩ := layout_normalized nd leg palette L
  have perm := reach_perm steps.reach
  obtain ⟨s,sh,budget,chain,tip⟩ := reference_target r ord i h (perm.nodup_iff.mpr nd)
    (fun v => perm.mem_iff.trans (sup v)) _ _ exc
  exact ⟨n,b,Q,s,steps,sh,budget,chain,tip⟩

/-- The same sufficient condition in the full original-vertex protocol. -/
theorem isolated_full_repair (r : ZMod p) (ord : orderOf r=5) (h : Vertex p)
    {P : List (Vertex p)} (nd : P.Nodup) (leg : P.Chain' (graph r).Adj)
    (sup : ∀v,v∈P ↔ v≠h) {i : Fin 5} (palette : ThreeUsed r P i) :
    ExchangeRepair (graph r) h 2 P := by
  obtain ⟨_,_,Q,s,steps,perm,budget,chain,z,tip,touch⟩ := isolated_repair_bounded r ord h nd leg sup palette
  have eqv : edge (graph r)=adj r := by
    funext a b
    by_cases yes : (graph r).Adj a b
    · simp [edge,yes,show adj r a b=true from yes]
    · simp [edge,yes,show adj r a b=false from Bool.eq_false_iff.mpr yes]
  have same := perm.symm.trans (reach_perm steps.reach)
  refine ⟨Q,s,eqv.symm ▸ steps.reach,perm,budget,chain,?_⟩
  apply exposure_hamilton (graph r) h (e:=adj r) (fun _ _ => Iff.rfl)
    (same.nodup_iff.mpr nd) chain (fun v => same.mem_iff.trans (sup v))
  exact ⟨s,z,.start,tip,touch⟩

/-- On this class the marked core can reach a component that drops a mark. -/
theorem isolated_marked_component (r : ZMod p) (ord : orderOf r=5) (h : Vertex p)
    {P : List (Vertex p)} (nd : P.Nodup) (leg : P.Chain' (graph r).Adj)
    (sup : ∀v,v∈P ↔ v≠h) {i : Fin 5} (palette : ThreeUsed r P i)
    {x z : Vertex p} (fx : P.head?=some x) (lz : P.getLast?=some z)
    (away : ¬(graph r).Adj h x) (far : ¬(graph r).Adj h z) :
    SealedTest (core (graph r) h) (mark (graph r) h) 2 (suppressedOrder (graph r) h P) :=
  (original_protocol_iff_sealed (graph r) h (cubic r) (egirth_five r ord).ge nd leg sup fx lz away far).mp
    (isolated_full_repair r ord h nd leg sup palette)

/-- Among three-element initial matching palettes, only consecutive triples
can support a failure under the full two-edge protocol. -/
theorem failed_three_consecutive (r : ZMod p) (ord : orderOf r=5) (h : Vertex p)
    {P : List (Vertex p)} (nd : P.Nodup) (leg : P.Chain' (graph r).Adj)
    (sup : ∀v,v∈P ↔ v≠h) (S : Finset (Fin 5)) (three : S.card=3)
    (allowed : ∀v, Uses P v (mate r v) → v.2∈S)
    (stuck : ¬ExchangeRepair (graph r) h 2 P) :
    ∃i : Fin 5, S={i,i+1,i+2} := by
  have classify (T : Finset (Fin 5)) (card : T.card=3) :
      (∃i : Fin 5,T={i,i+1,i+2}) ∨ (∃i : Fin 5,T={i,i+1,i+3}) := by
    exact (show ∀U : Finset (Fin 5), U.card=3 →
      (∃i : Fin 5,U={i,i+1,i+2}) ∨ (∃i : Fin 5,U={i,i+1,i+3}) by decide) T card
  rcases classify S three with good|⟨i,eqv⟩
  · exact good
  · apply False.elim
    apply stuck (isolated_full_repair r ord h nd leg sup (i:=i) ?_)
    intro v used
    simpa only [eqv,Finset.mem_insert,Finset.mem_singleton] using allowed v used

end CubicTrap.HaarPentagon.Isolated
#print axioms CubicTrap.HaarPentagon.Isolated.isolated_repair_bounded
#print axioms CubicTrap.HaarPentagon.Isolated.isolated_full_repair
#print axioms CubicTrap.HaarPentagon.Isolated.isolated_marked_component
#print axioms CubicTrap.HaarPentagon.Isolated.failed_three_consecutive
