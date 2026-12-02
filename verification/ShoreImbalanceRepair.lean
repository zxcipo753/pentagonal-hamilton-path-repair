import TraceShoreCardinality
import NonsparseSpineRepair
import SpineSeam

namespace CubicTrap.PentagonFactor.ShieldPort
open Posa PosaExchange Alternating SharpRepair
variable {α ι : Type} {e : α → α → Bool}

/-- Successive entries in the compressed trace of a physical path lie on
opposite shores whenever every matching edge changes shore. -/
theorem trace_alternates [DecidableEq ι] (g : Frame α ι e) (shore : ι → Bool)
    (flip : ∀v,shore (g.block (g.mate v))= !(shore (g.block v))) (L : List α) (law : EdgeChain e L) :
    (blockTrace g L).Chain' (fun x y=>shore x≠shore y) := by
  induction L with
  | nil => trivial
  | cons x t ih =>
    cases t with
    | nil => simp [blockTrace,changes]
    | cons y ys =>
      obtain ⟨xy,tail⟩ := List.chain'_cons.mp law
      have rest := ih tail
      change (g.block y::changes g y ys).Chain' _ at rest
      change (g.block x::(if g.block x=g.block y then _ else _)).Chain' _
      by_cases same : g.block x=g.block y
      · simpa only [if_pos same,same] using rest
      · rw [if_neg same,List.chain'_cons]
        have cross := ((g.adj x y).mp xy).resolve_right (fun h=>same h.1)
        have neq : shore (g.block x)≠shore (g.block y) := by
          rw [cross,flip]
          cases shore (g.block x) <;> decide
        exact ⟨neq,rest⟩

end CubicTrap.PentagonFactor.ShieldPort

namespace CubicTrap.HaarPentagon
open PentagonFactor PentagonFactor.ShieldPort PentagonFactor.CycleFlow Posa PosaExchange Alternating SharpRepair PentEscape
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

/-- A nonsparse adverse order of rank at most six is repairable unless
there is precisely one more occupied block on the shield's shore. -/
theorem nonsparse_shore_imbalance_repairs (r : ZMod p) (ord : orderOf r=5) (away : p ≠ 11)
    (H D : Rim (adj r) (mate r)) {h : Vertex p} {i : Fin 5} (center : mate r (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : mate r (H.f i)=D.f 2) (K R : List (Vertex p))
    (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) (nz : R≠[]) :
    let g := frame r
    let P := K++D.f 2::D.f 3::D.f 4::R
    let O := tailOccupancy g R
    let T := D.f 4::R
    let S := shieldBlocks g (H.f i) T
    let s := (g.block (H.f i)).1
    P.Nodup → EdgeChain (adj r) P → (∀v,v∈P ↔ v≠h) →
    Nat.card (g.quotientGraph.induce O).edgeSet + 1 - Nat.card O ≤ 6 →
    (∀v∈S,¬SparseTerminal g (H.f i) T (D.f 4) v) →
    (O.toFinset.filter (fun v=>v.1=s)).card≠(O.toFinset.filter (fun v=>v.1= !s)).card+1 →
    HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 P := by
  classical
  intro g P O T S s nd law span rank dense mismatch
  by_contra bad
  obtain ⟨L,z,run,pm,lastL,bz,unique,cover,_⟩ := nonsparse_failure_spine r ord away H D center far outer K R
    head last nz nd law span rank dense bad
  have form : (K++[D.f 2,D.f 3])++T=P := by simp [T,P]
  have tailLegal := (List.chain'_append.mp (form.symm ▸ law)).2.1
  have reachedLegal := reach_path g.symm tailLegal run.ordinary.reach
  have tailEnd : (D.f 4::L).getLast?=some z := by
    cases L with
    | nil => exact (nz pm.nil_eq.symm).elim
    | cons x xs => exact lastL
  have ll : EdgeChain (adj r) L := by
    cases L with
    | nil => trivial
    | cons x xs => exact (List.chain'_cons.mp reachedLegal).2
  obtain ⟨hd,tl,same⟩ := strict_trace_same_shore r H D outer K R L head nz nd law run.ordinary tailEnd bz
  apply mismatch
  apply occupied_shore_cardinality g L O Prod.fst s unique cover
  · rw [hd]; exact congrArg some same
  · rw [tl]; rfl
  · exact trace_alternates g Prod.fst (fun _=>rfl) L ll

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.nonsparse_shore_imbalance_repairs
