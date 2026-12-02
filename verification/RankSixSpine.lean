import OccupiedSpine
import HexagonRimRuns

namespace CubicTrap.PentagonFactor.CycleFlow
open Posa PosaExchange SharpRepair Alternating PentEscape ShieldPort
open scoped Classical
variable {α ι : Type} {e : α → α → Bool}

private theorem side_witness (b : Fin 6 → ι) {d : Sym2 ι} (h : d∈sixSides b) :
    ∃j,d=s(b j,b (j+1)) := by
  classical
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
  exact ⟨j,rfl⟩

/-- At rank six a failed nonsparse hexagon forces one reachable ordering
whose strict tail traverses each occupied block exactly once and uses
every occupied quotient edge except the six hexagon sides. -/
theorem rank_six_physical_spine [DecidableEq α] [DecidableEq ι] [Fintype ι] (G : SimpleGraph α)
    (g : Frame α ι e) (simple : g.simplePorts) (rep : ∀x y,e x y=true ↔ G.Adj x y)
    (H D : Rim e g.mate) {h : α} {i : Fin 5} (center : g.mate (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : g.mate (H.f i)=D.f 2) (K R : List α)
    (head : K.head?=some (D.f 0)) (lastK : K.getLast?=some (D.f 1)) (nz : R≠[]) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    let T := D.f 4::R
    let S := shieldBlocks g (H.f i) T
    let O := tailOccupancy g R
    P.Nodup → EdgeChain e P → (∀v,v∈P ↔ v≠h) → ¬Uses P (H.f i) (g.mate (H.f i)) →
    ¬HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P →
    Nat.card (g.quotientGraph.induce O).edgeSet+1-Nat.card O=6 →
    ∀ b : Fin 6 → ι, Function.Injective b → b 0=g.block (H.f i) →
    (∀j,∀v∈S,g.quotientGraph.Adj (b j) v → v=b (j-1) ∨ v=b (j+1)) →
    ∀port : Fin 6 → α, (∀j,g.block (port j)=b j) → (∀j,g.block (g.mate (port j))=b (j+1)) →
    (∀j,b j∈S) → (∀j,j≠0 → ¬SparseTerminal g (H.f i) T (D.f 4) (b j)) →
    ∃ L, Arrived g (H.f i) T b 0 (D.f 4::L) ∧ L.Perm R ∧
      sideMask g port (D.f 4::L)=(fun _=>false) ∧
      (blockTrace g L).Nodup ∧ (blockTrace g L).toFinset=O.toFinset ∧
      (edges (blockTrace g L)).toFinset=occupiedEdges g O \ sixSides b ∧
      ∀j,j≠0 → ∀B : Rim e g.mate, g.block (B.f 0)=b j →
        ∃ U V t, (D.f 4::L)=U++([t,t+1,t+2,t+3,t+4].map B.f)++V ∨
          (D.f 4::L)=U++([t,t-1,t-2,t-3,t-4].map B.f)++V := by
  classical
  intro P T S O nd law span safe bad rank b inj shield pair port src dst inc dense
  obtain ⟨Q,arr,mask,rims⟩ := rank_six_consecutive_rims G g simple rep H D center far outer K R
    head lastK nz nd law span safe bad rank.le b inj shield pair port src dst inc dense
  obtain ⟨run,z,last,atF⟩ := arr
  obtain ⟨L,rfl⟩ := List.head?_eq_some_iff.mp (show Q.head?=some (D.f 4) from run.ordinary.head)
  have pm : L.Perm R := (reach_perm run.ordinary.reach).cons_inv
  have form : (K++[D.f 2,D.f 3])++T=P := by simp [P,T]
  have nt := (List.nodup_append.mp (form.symm ▸ nd)).2.1
  have lt := (List.chain'_append.mp (form.symm ▸ law)).2.1
  have nL := pm.nodup_iff.mpr (List.nodup_cons.mp nt).2
  have lL : EdgeChain e L := by
    have fullLaw := reach_path g.symm lt run.ordinary.reach
    cases L with
    | nil => trivial
    | cons x xs => exact (List.chain'_cons.mp fullLaw).2
  have nonempty : L≠[] := by
    intro q
    subst L
    exact nz (List.length_eq_zero_iff.mp pm.length_eq.symm)
  have covers (v) : v∈O ↔ ∃x∈L,g.block x=v := by
    constructor
    · rintro ⟨x,hx,bx⟩
      exact ⟨x,pm.mem_iff.mpr hx,bx⟩
    · rintro ⟨x,hx,bx⟩
      exact ⟨x,pm.mem_iff.mp hx,bx⟩
  have cap : Nat.card (g.quotientGraph.induce O).edgeSet≤Nat.card O+5 := by omega
  obtain ⟨into,_,_⟩ := adverse_weight_budget_general 5 G g simple rep H D center far outer K R
    head lastK nz nd law span safe bad cap
  have inO (j) : b j∈O := into (inc j)
  have sub : sixSides b ⊆ occupiedEdges g O := by
    intro d hd
    obtain ⟨j,rfl⟩ := side_witness b hd
    exact occupied_edge g (inO j) (inO (j+1)) ⟨port j,src j,dst j⟩
  have avoid : ∀d∈sixSides b,d∉edges (blockTrace g L) := by
    intro d hd used
    obtain ⟨j,rfl⟩ := side_witness b hd
    have cross : s(g.block (port j),g.block (g.mate (port j)))∈edges (blockTrace g L) := by
      rw [src,dst]
      exact used
    have u := (trace_edge_port g simple lL (port j)).mp cross
    have u' : Uses (D.f 4::L) (port j) (g.mate (port j)) := by
      cases L with
      | nil => simp [Uses,edges] at u
      | cons x xs => exact Multiset.mem_add.mpr (Or.inr u)
    have no := congrFun mask j
    simp [sideMask,u'] at no
  have k := sixSides_card b inj
  obtain ⟨q1,q2,q3⟩ := unused_edges_force_spine g simple nonempty nL lL O covers (sixSides b) sub avoid (by omega)
  exact ⟨L,⟨run,z,last,atF⟩,pm,mask,q1,q2,q3,rims⟩

end CubicTrap.PentagonFactor.CycleFlow
#print axioms CubicTrap.PentagonFactor.CycleFlow.rank_six_physical_spine
