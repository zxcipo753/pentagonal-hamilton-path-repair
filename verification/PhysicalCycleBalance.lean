import CyclePhysicalSigns
import CycleSignBalance
import ShieldPartnerCount

namespace CubicTrap.PentagonFactor.CycleFlow
open Posa PosaExchange SharpRepair Alternating PentEscape ShieldPort
open private bit_used from SparseShieldCycle
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
open scoped Classical
variable {α ι : Type} {e : α → α → Bool} {n : ℕ}

/-- Along a cycle whose ordinary vertices have only its two sides as attained
exits, every sparse block costs a distinct saturated ordinary block. Two arcs
also force a third resident partner in the shield, for every strict-tail rank. -/
theorem cycle_sparse_balance [DecidableEq α] [Finite ι] (G : SimpleGraph α)
    (g : Frame α ι e) (simple : g.simplePorts) (rep : ∀x y,e x y=true ↔ G.Adj x y)
    (H D : Rim e g.mate) {h : α} {i : Fin 5} (center : g.mate (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : g.mate (H.f i)=D.f 2) (K R : List α)
    (head : K.head?=some (D.f 0)) (lastK : K.getLast?=some (D.f 1)) (nz : R≠[]) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    let T := D.f 4::R
    let S := shieldBlocks g (H.f i) T
    P.Nodup → EdgeChain e P → (∀v,v∈P ↔ v≠h) → ¬Uses P (H.f i) (g.mate (H.f i)) →
    ¬HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P →
    ∀ b : Fin (n+3) → ι, Function.Injective b → b 0=g.block (H.f i) →
    (∀j,g.quotientGraph.Adj (b j) (b (j+1))) →
    (∀j,j≠0 → ∀v∈S,g.quotientGraph.Adj (b j) v → v=b (j-1) ∨ v=b (j+1)) →
    b 0∈S → b 1∈S →
    (Finset.univ.filter (fun j=>SparseTerminal g (H.f i) T (D.f 4) (b j))).card ≤
      (Finset.univ.filter (fun j=>j≠0 ∧ ∀v,g.block v=b j → g.mate v∈T)).card ∧
    ∃C : Finset (Fin 5),3≤C.card ∧ ∀j∈C,g.mate (H.f j)∈T := by
  classical
  intro P T S nd law span safe bad b inj shield along pair hit0 hit1
  obtain ⟨stuck,whole,_⟩ := adverse_tail_core G g simple rep H D center far outer K R head lastK nz nd law span safe bad
  have F : g.block (H.f i)∈S := shield ▸ hit0
  have form : (K++[D.f 2,D.f 3])++T=P := by simp [P,T]
  have tn := (List.nodup_append.mp (form.symm ▸ nd)).2.1
  have tl := (List.chain'_append.mp (form.symm ▸ law)).2.1
  have long : 2≤T.length := Nat.succ_le_succ (List.length_pos_iff.mpr nz)
  have absent : g.mate (H.f i)∉T := by
    rw [outer]
    exact (List.nodup_append.mp (form.symm ▸ nd)).2.2 (by simp)
  have row (j : Fin 5) : g.block (H.f j)=g.block (H.f 0) := CubicTrap.PentagonFactor.rim_blocks g H j
  have off : g.block (H.f 0)≠g.block (D.f 4) := fun eqv=>
    (whole _ F).1 (((row i).trans eqv).trans (CubicTrap.PentagonFactor.rim_blocks g D 4))
  have full (j : Fin 5) : H.f j∈T := by
    apply List.mem_cons_of_mem
    apply (whole _ F).2 _ ((row j).trans (row i).symm)
    intro eqv
    exact g.outside (H.f 0) ((congrArg g.block center).trans ((congrArg g.block eqv.symm).trans (row j)))
  have hole : g.mate (H.f 0)∉T := by
    rw [center]
    exact fun hm=>(span h).mp (form ▸ List.mem_append_right _ hm) rfl
  have noHole : h∉T := center ▸ hole
  choose port src dst using along
  let At := MaskAt g (H.f i) T b port
  obtain ⟨Q,z,run,tip,loc⟩ := hit1
  let x := sideMask g port Q
  have hx : At 1 x := ⟨Q,⟨run,z,tip,loc⟩,rfl⟩
  have turns := physical_toggle_steps g simple tn tl long absent stuck (show T.head?=some (D.f 4) from rfl)
    b inj shield.symm (fun j a {_} mem=>pair j a _ mem) port src dst
  have step : ∀ j u, At j u → j≠0 → At (j+1) (flip u j) ∧ At (j-1) (flip u (j-1)) :=
    fun j u reached away=>⟨(turns j u reached away).1,(turns j u reached away).2.1⟩
  have atF := shield.trans (row i)
  have lastPort : g.block (g.mate (port (last n)))=b 0 := by
    rw [dst,show last n+1=0 from Fin.last_add_one _]
  have noIncom : ¬∃ u v, At 0 u ∧ At 0 v ∧ u 0=true ∧ u (last n)=false ∧ v 0=false ∧ v (last n)=true := by
    rintro ⟨u,v,ru,rv,u0,uL,v0,vL⟩
    obtain lr|rl := comparable_side_masks g H far tn tl (show T.head?=some (D.f 4) from rfl)
      off full hole absent stuck b port atF (src 0) lastPort u v ru rv
    · have imp := lr.1 u0
      simp [v0] at imp
    · have imp := rl.2 vL
      simp [uL] at imp
  constructor
  · let thin (j : Fin (n+3)) := SparseTerminal g (H.f i) T (D.f 4) (b j)
    let charged (j : Fin (n+3)) := ∀v,g.block v=b j → g.mate v∈T
    apply sparse_le_charged At thin charged step ⟨x,hx⟩ noIncom
    · rintro j ⟨_,_,_,away,_⟩ rfl
      exact away shield
    · exact fun j u reached away sp=>(turns j u reached away).2.2 sp
    · intro j u reached away uR uL
      by_contra missing
      change ¬∀v,g.block v=b j → g.mate v∈T at missing
      push_neg at missing
      have reachCopy := reached
      obtain ⟨W,⟨rw',t,tipW,blockW⟩,_⟩ := reachCopy
      have touched : b j∈S := ⟨W,t,rw',tipW,blockW⟩
      obtain ⟨notRoot,covered⟩ := whole _ touched
      have rootOff : g.block (D.f 4)≠b j := fun he=>notRoot (he.symm.trans
        (CubicTrap.PentagonFactor.rim_blocks g D 4))
      have shieldOff : b j≠g.block (H.f i) := fun he=>away (inj (he.trans shield.symm))
      have miss := nonsaturation_misses_side g simple tn tl (show T.head?=some (D.f 4) from rfl)
        absent stuck b port src dst shieldOff rootOff noHole
        (fun v bv nh=>List.mem_cons_of_mem _ (covered v bv nh)) (pair j away) reached missing
      simp [uR,uL] at miss
  · obtain ⟨_,u,v,_,⟨U,⟨rU,zU,tU,bU⟩,mU⟩,⟨V,⟨rV,zV,tV,bV⟩,mV⟩,_,u0,_,v0,_⟩ :=
      two_arc_masks At step x hx
    apply shield_three_from_disagreement g H far tn tl (show T.head?=some (D.f 4) from rfl)
      off full hole absent stuck rU rV tU tV (bU.trans atF) (bV.trans atF) ((src 0).trans atF)
    rw [←bit_used g port mU 0,←bit_used g port mV 0,u0,v0]
    cases x 0 <;> simp

end CubicTrap.PentagonFactor.CycleFlow
#print axioms CubicTrap.PentagonFactor.CycleFlow.cycle_sparse_balance
