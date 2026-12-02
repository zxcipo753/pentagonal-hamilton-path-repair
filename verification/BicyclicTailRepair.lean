import RankTwoLabel
import RankTwoTerminal
import SquareRouteDisagreement
import HaarAdverseTailRank

namespace CubicTrap.PentagonFactor.ShieldPort
open Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.PentagonFactor.rim_surject from PuncturedDensity
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
variable {α ι : Type} {e : α → α → Bool}

/-- A labelled chordless square exhausting the attained blocks forces repair
when the marked pentagon has only its two square neighbours as resident ports. -/
theorem adverse_repair_from_square [DecidableEq α] [Finite ι] (G : SimpleGraph α)
    (g : Frame α ι e) (simple : g.simplePorts) (rep : ∀x y,e x y=true ↔ G.Adj x y)
    (H D : Rim e g.mate) {h : α} {i : Fin 5} (center : g.mate (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : g.mate (H.f i)=D.f 2) (K R : List α)
    (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) (nz : R≠[]) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    P.Nodup → EdgeChain e P → (∀v,v∈P ↔ v≠h) → ¬Uses P (H.f i) (g.mate (H.f i)) →
    (∃b : Fin 4 → ι, Function.Injective b ∧ b 0=g.block (H.f i) ∧
        (∀j,g.quotientGraph.Adj (b j) (b (j+1))) ∧
        (∀j,¬g.quotientGraph.Adj (b j) (b (j+2))) ∧
        (∀v,v∈shieldBlocks g (H.f i) (D.f 4::R) ↔ ∃j,b j=v) ∧
        (∀x,g.block x=b 0 → x∈R) ∧
        (∀x,g.block x=b 0 → g.mate x∈D.f 4::R →
          g.block (g.mate x)=b 1 ∨ g.block (g.mate x)=b 3) ∧ g.mate (H.f i)∉D.f 4::R) → HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P := by
  classical
  intro P nd law span safe square
  by_contra bad
  obtain ⟨b,inj,b0,edge,diag,attain,whole,ports,absent⟩ := square
  let A := D.f 4::R
  have stuck := (adverse_tail_core G g simple rep H D center far outer K R head last nz nd law span safe bad).1
  have form : (K++[D.f 2,D.f 3])++A=P := by simp [A,P]
  have na := (List.nodup_append.mp (form.symm ▸ nd)).2.1
  have la := (List.chain'_append.mp (form.symm ▸ law)).2.1
  have sa : ¬Uses A (H.f i) (g.mate (H.f i)) := fun use=>absent (uses_mem_right use)
  have long : 2≤A.length := by
    cases R <;> simp_all [A]
  have hloc (j) : g.block (H.f j)=b 0 :=
    (CubicTrap.PentagonFactor.rim_blocks g H j).trans
      ((CubicTrap.PentagonFactor.rim_blocks g H i).symm.trans b0.symm)
  have getPort (k) (adj : g.quotientGraph.Adj (b 0) (b k)) :
      ∃a : Fin 5,g.block (g.mate (H.f a))=b k := by
    obtain ⟨x,xb,mb⟩ := adj
    obtain ⟨v,rfl⟩ := CubicTrap.PentagonFactor.rim_surject g H (xb.trans (hloc 0).symm)
    exact ⟨v,mb⟩
  obtain ⟨a,ap⟩ := getPort 1 (edge 0)
  obtain ⟨c,cp⟩ := getPort 3 (edge 3).symm
  have pair (j : Fin 4) (u) (uR : u∈shieldBlocks g (H.f i) A) (ed : g.quotientGraph.Adj (b j) u) :
      u=b (j-1) ∨ u=b (j+1) := by
    obtain ⟨k,rfl⟩ := (attain u).mp uR
    have self : k≠j := fun he=>g.quotientGraph.loopless _ (he ▸ ed)
    have opp : k≠j+2 := fun he=>diag j (he ▸ ed)
    rcases (show ∀j k:Fin 4,k≠j → k≠j+2 → k=j-1 ∨ k=j+1 by decide) j k self opp with h|h
    · exact .inl (congrArg b h)
    · exact .inr (congrArg b h)
  obtain ⟨Q,U,z,u,rQ,rU,endQ,endU,bz,bu,flip⟩ :=
    square_route_disagreement simple na la long absent stuck b inj b0.symm
      ((attain (b 1)).mpr ⟨1,rfl⟩) pair (hloc a) ap
  obtain ⟨s,rfl⟩ := CubicTrap.PentagonFactor.rim_surject g H (bz.trans (hloc 0).symm)
  obtain ⟨t,rfl⟩ := CubicTrap.PentagonFactor.rim_surject g H (bu.trans (hloc 0).symm)
  have off : g.block (D.f 4)≠g.block (H.f 0) := by
    have neq := g.outside (H.f i)
    rw [outer] at neq
    exact fun eqv=>neq ((CubicTrap.PentagonFactor.rim_blocks g D 2).trans
      ((CubicTrap.PentagonFactor.rim_blocks g D 4).symm.trans
      (eqv.trans (CubicTrap.PentagonFactor.rim_blocks g H i).symm)))
  have ac : a≠c := fun he=>(by decide : (1:Fin 4)≠3)
    (inj (ap.symm.trans ((congrArg (fun j=>g.block (g.mate (H.f j))) he).trans cp)))
  have resident (j : Fin 5) (m : g.mate (H.f j)∈A) : j=a ∨ j=c := by
    rcases ports _ (hloc j) m with h|h
    · exact .inl (H.f.injective (simple _ _ ((hloc j).trans (hloc a).symm) (h.trans ap.symm)))
    · exact .inr (H.f.injective (simple _ _ ((hloc j).trans (hloc c).symm) (h.trans cp.symm)))
  have fixed := terminal_attachment_rigidity g H na la sa stuck (r:=D.f 4) rfl off
    (fun j=>List.mem_cons_of_mem _ (whole _ (hloc j))) rQ endQ rU endU ac resident
  by_cases used : Uses Q (H.f a) (g.mate (H.f a))
  · exact (flip.mp used) (fixed.mp used)
  · exact used (flip.mpr (fun other=>used (fixed.mpr other)))

/-- In a simple quotient of girth at least four, a strict tail of cycle rank
at most two guarantees a physical repair of the adverse four-port order. -/
theorem bicyclic_adverse_repairs [DecidableEq α] [Finite ι] (G : SimpleGraph α)
    (g : Frame α ι e) (simple : g.simplePorts) (rep : ∀x y,e x y=true ↔ G.Adj x y)
    (H D : Rim e g.mate) {h : α} {i : Fin 5} (center : g.mate (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : g.mate (H.f i)=D.f 2) (K R : List α)
    (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) (nz : R≠[])
    (girth : 4≤g.quotientGraph.girth) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    let O := tailOccupancy g R
    P.Nodup → EdgeChain e P → (∀v,v∈P ↔ v≠h) → ¬Uses P (H.f i) (g.mate (H.f i)) →
    Nat.card (g.quotientGraph.induce O).edgeSet+1-Nat.card O≤2 →
    HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P := by
  classical
  intro P O nd law span safe rank
  by_contra bad
  have budget : Nat.card (g.quotientGraph.induce O).edgeSet≤Nat.card O+1 := by omega
  exact bad (adverse_repair_from_square G g simple rep H D center far outer K R head last nz
    nd law span safe ((adverse_square_structure G g simple rep H D center far outer K R head last nz girth
      nd law span safe budget).resolve_left bad))

end CubicTrap.PentagonFactor.ShieldPort

namespace CubicTrap.HaarPentagon
open PentagonFactor PentagonFactor.ShieldPort Posa PosaExchange Alternating SharpRepair PentEscape
variable {p : ℕ} [Fact p.Prime]

/-- The same two-cycle guarantee holds at every admissible prime, including
eleven where the quotient contains squares. -/
theorem prime_bicyclic_adverse_repairs (r : ZMod p) (ord : orderOf r=5)
    (H D : Rim (adj r) (mate r)) {h : Vertex p} {i : Fin 5} (center : mate r (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : mate r (H.f i)=D.f 2) (K R : List (Vertex p))
    (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) (nz : R≠[]) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    let O := tailOccupancy (frame r) R
    P.Nodup → EdgeChain (adj r) P → (∀v,v∈P ↔ v≠h) → ¬Uses P (H.f i) (mate r (H.f i)) →
    Nat.card ((frame r).quotientGraph.induce O).edgeSet+1-Nat.card O≤2 →
    HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 P := by
  have floor := contact_quotient_girth_floor r ord
  apply bicyclic_adverse_repairs (graph r) (frame r) (simple_ports r ord) (fun _ _=>Iff.rfl)
    H D center far outer K R head last nz
  split at floor <;> omega

end CubicTrap.HaarPentagon
#print axioms CubicTrap.PentagonFactor.ShieldPort.adverse_repair_from_square
#print axioms CubicTrap.PentagonFactor.ShieldPort.bicyclic_adverse_repairs
#print axioms CubicTrap.HaarPentagon.prime_bicyclic_adverse_repairs
