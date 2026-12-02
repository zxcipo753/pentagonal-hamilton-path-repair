import NonsparseSpineRepair
import SpineParity
import SpineSeam

namespace CubicTrap.HaarPentagon
open PentagonFactor PentagonFactor.ShieldPort PentagonFactor.CycleFlow Posa PosaExchange Alternating SharpRepair PentEscape
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

/-- Every adverse order with no sparse attained block, strict-tail rank
at most six, and an even number of occupied blocks admits full repair. -/
theorem nonsparse_even_occupancy_repairs (r : ZMod p) (ord : orderOf r=5) (away : p ≠ 11)
    (H D : Rim (adj r) (mate r)) {h : Vertex p} {i : Fin 5} (center : mate r (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : mate r (H.f i)=D.f 2) (K R : List (Vertex p))
    (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) (nz : R≠[]) :
    let g := frame r
    let P := K++D.f 2::D.f 3::D.f 4::R
    let O := tailOccupancy g R
    let T := D.f 4::R
    let S := shieldBlocks g (H.f i) T
    P.Nodup → EdgeChain (adj r) P → (∀v,v∈P ↔ v≠h) →
    Nat.card (g.quotientGraph.induce O).edgeSet + 1 - Nat.card O ≤ 6 →
    (∀v∈S,¬SparseTerminal g (H.f i) T (D.f 4) v) →
    Nat.card O%2=0 → HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 P := by
  classical
  intro g P O T S nd law span rank dense even
  by_contra bad
  obtain ⟨L,z,run,pm,lastL,bz,simple,cover,_⟩ := nonsparse_failure_spine r ord away H D center far outer K R
    head last nz nd law span rank dense bad
  have nonempty : L≠[] := fun empty=>nz ((empty ▸ pm : [].Perm R).nil_eq).symm
  cases L with
  | nil => exact nonempty rfl
  | cons x xs =>
    have lastQ : (D.f 4::x::xs).getLast?=some z := lastL
    obtain ⟨hx,_,_⟩ := rooted_trace_seam g D K R (x::xs) head nz nd law run.ordinary lastQ
    obtain ⟨_,_,same⟩ := strict_trace_same_shore r H D outer K R (x::xs) head nz nd law run.ordinary lastQ bz
    have eqv : x=mate r (D.f 4) := Option.some.inj hx
    have startEnd : (g.block x).1=(g.block z).1 := by rw [eqv,bz]; exact same
    have seq : (K++[D.f 2,D.f 3])++T=P := by simp [T,P]
    have tl := (List.chain'_append.mp (seq.symm ▸ law)).2.1
    have legal := (List.chain'_cons.mp (reach_path g.symm tl run.ordinary.reach)).2
    have evenCross := crossing_parity g Prod.fst (fun _=>rfl) x xs lastL legal
    rw [if_pos startEnd] at evenCross
    have size : (blockTrace g (x::xs)).length = Nat.card O := by
      rw [←List.toFinset_card_of_nodup simple,cover]
      exact (Set.ncard_eq_toFinset_card' O).symm
    change (changes g x xs).length+1=Nat.card O at size
    omega

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.nonsparse_even_occupancy_repairs
