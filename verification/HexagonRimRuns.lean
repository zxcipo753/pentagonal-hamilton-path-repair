import LowOrderBlock
import UniformHexagonMasks

namespace CubicTrap.PentagonFactor.CycleFlow
open Posa PosaExchange SharpRepair Alternating PentEscape ShieldPort
open scoped Classical
open private CubicTrap.PentagonFactor.ShieldPort.live_in_block from AdverseTailRank
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
variable {α ι : Type} {e : α → α → Bool}

/-- A failed rank-six nonsparse hexagon has a single reachable shield
ordering in which all five ordinary pentagons are consecutive, complete
rim traversals. The same ordering avoids the entire matching hexagon. -/
theorem rank_six_consecutive_rims [DecidableEq α] [DecidableEq ι] [Finite ι] (G : SimpleGraph α)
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
    Nat.card (g.quotientGraph.induce O).edgeSet+1-Nat.card O≤6 →
    ∀ b : Fin 6 → ι, Function.Injective b → b 0=g.block (H.f i) →
    (∀j,∀v∈S,g.quotientGraph.Adj (b j) v → v=b (j-1) ∨ v=b (j+1)) →
    ∀port : Fin 6 → α, (∀j,g.block (port j)=b j) → (∀j,g.block (g.mate (port j))=b (j+1)) →
    (∀j,b j∈S) → (∀j,j≠0 → ¬SparseTerminal g (H.f i) T (D.f 4) (b j)) →
    ∃Q, Arrived g (H.f i) T b 0 Q ∧ sideMask g port Q=(fun _=>false) ∧
      ∀j,j≠0 → ∀B : Rim e g.mate, g.block (B.f 0)=b j →
        ∃ L U t, Q=L++([t,t+1,t+2,t+3,t+4].map B.f)++U ∨
          Q=L++([t,t-1,t-2,t-3,t-4].map B.f)++U := by
  classical
  intro P T S O nd law span safe bad rank b inj shield pair port src dst inc dense
  obtain ⟨_,whole,_⟩ := adverse_tail_core G g simple rep H D center far outer K R head lastK nz nd law span safe bad
  have occ (j : Fin 6) : b j∈O := by
    obtain ⟨v,hit,live⟩ := CubicTrap.PentagonFactor.ShieldPort.live_in_block g (b j) h
    exact ⟨v,(whole _ (inc j)).2 v hit live,hit⟩
  let v (j : Fin 6) : O := ⟨b j,occ j⟩
  have along (j : Fin 6) : g.quotientGraph.Adj (b j) (b (j+1)) := ⟨port j,src j,dst j⟩
  obtain ⟨degree,_⟩ := rank_six_hexagon_degrees G g simple rep H D center far outer K R head lastK nz
    nd law span safe bad rank b inj shield along (fun j _=>pair j) inc dense
  let d (z : O) := ((g.quotientGraph.induce O).neighborSet z).ncard+(if z.val=g.block (g.mate (D.f 4)) then 1 else 0)
  have four (j : Fin 6) (hj : j≠0) : d (v j)≤4 := by
    have exactD := degree j (v j) rfl
    change d (v j) = if j=0 then 3 else 4 at exactD
    rw [if_neg hj] at exactD
    omega
  have missing (j : Fin 6) (hj : j≠0) : ∃u,g.block u=b j ∧ g.mate u∉T :=
    degree_four_missing_partner g simple R (D.f 4) (v j) (port j) (src j) (four j hj)
  obtain ⟨⟨Q,qr,mask⟩,⟨V,vr,up⟩,_,noHole⟩ := nonsaturated_hexagon_extremes G g simple rep H D center far outer K R head lastK nz
    nd law span safe bad b inj shield pair port src dst (inc 0) (inc 1) missing
  refine ⟨Q,qr,mask,?_⟩
  obtain ⟨reach,z,last,zF⟩ := qr
  obtain ⟨rv,_,_,_⟩ := vr
  have form : (K++[D.f 2,D.f 3])++T=P := by simp [P,T]
  have nt := (List.nodup_append.mp (form.symm ▸ nd)).2.1
  have lt := (List.chain'_append.mp (form.symm ▸ law)).2.1
  have pm := reach_perm reach.ordinary.reach
  have low (j) : ¬Uses Q (port j) (g.mate (port j)) := by
    have bit := congrFun mask j
    simpa [sideMask] using bit
  have high (j) : Uses V (port j) (g.mate (port j)) := by
    have bit := congrFun up j
    simpa [sideMask] using bit
  intro j away B atB
  have jprev : j-1+1=j := by simp
  have bx : g.block (g.mate (port (j-1)))=b j := by rw [dst,jprev]
  have off : g.block (D.f 4)≠b j := fun eqv=>(whole _ (inc j)).1 (eqv.symm.trans (CubicTrap.PentagonFactor.rim_blocks g D 4))
  have other : g.block z≠b j := fun eqv=>away (inj (eqv.symm.trans zF))
  have neq : port j ≠ g.mate (port (j-1)) := by
    intro eqv
    have h := congrArg (fun x=>g.block (g.mate x)) eqv
    change g.block (g.mate (port j))=g.block (g.mate (g.mate (port (j-1)))) at h
    rw [dst,g.invol,src] at h
    exact (by decide : ∀i : Fin 6,i+1≠i-1) j (inj h)
  have rx := (reach_perm rv.ordinary.reach).mem_iff.mp (uses_mem_right (high j))
  have ry := (reach_perm rv.ordinary.reach).mem_iff.mp (uses_mem (high (j-1)))
  have fullQ (u : Fin 5) : B.f u∈Q := by
    apply pm.mem_iff.mpr
    apply List.mem_cons_of_mem
    have loc := (CubicTrap.PentagonFactor.rim_blocks g B u).trans atB
    apply (whole _ (inc j)).2 _ loc
    intro eqv
    apply noHole
    rw [(congrArg g.block eqv).symm.trans loc]
    exact inc j
  have absentOld : ¬Uses Q (g.mate (port (j-1))) (g.mate (g.mate (port (j-1)))) := by
    rw [g.invol]
    exact fun used=>low (j-1) (uses_symm used)
  exact two_absent_spokes_force_rim_run g simple (D.f 4) R (v j) B atB (four j away) Q
    (pm.nodup_iff.mpr nt) (reach_path g.symm lt reach.ordinary.reach) (fun _ h=>pm.mem_iff.mp h)
    fullQ (reach.ordinary.head.trans rfl) last off other (src j) bx neq rx
    (by rw [g.invol]; exact ry) (low j) absentOld
end CubicTrap.PentagonFactor.CycleFlow
#print axioms CubicTrap.PentagonFactor.CycleFlow.rank_six_consecutive_rims
