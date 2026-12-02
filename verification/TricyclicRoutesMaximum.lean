import TricyclicRoutes
import ElevenCoreHole

namespace CubicTrap.PentagonFactor.ShieldPort
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open private CubicTrap.PentagonFactor.ShieldPort.rim_reach_quiet from TricyclicRoutes
open private matching accessible valid directions local_data clockwise counter from RankTwoTerminal
open private CubicTrap.PentagonFactor.shield_lift_missing CubicTrap.PentagonFactor.mark_mem from SquareRouteDisagreement
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
open private CubicTrap.PentagonFactor.rim_surject from PuncturedDensity
open private CubicTrap.PentagonFactor.prefix_uses from ArmFive
open private CubicTrap.PentEscape.Next from PentEscape
open private CubicTrap.PentEscape.listing from PentEscapeFrame
open private CubicTrap.Alternating.pivot_balance_right from FrontGain
variable {α ι : Type} {e : α → α → Bool}

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem saturated_table : ∀(s : Fin 5 → Fin 3) (t : Fin 5),valid s t →
    (∀j,accessible s t j → matching s t j) → ∀j,matching s t j := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem shield_table : ∀(s : Fin 5 → Fin 3) (t i : Fin 5), i=2 ∨ i=3 → valid s t →
    ¬matching s t 0 → ¬matching s t i → (∀j,accessible s t j → matching s t j ∨ j=i) →
    t=i ∧ (∀j,matching s t j ↔ j≠0 ∧ j≠i) ∧
      (i=2 → s 4=1 ∧ s 0=1 ∧ s 2=2) ∧ (i=3 → s 0=2 ∧ s 4=2 ∧ s 2=1) := by decide

/-- The directed rim edges in a maximizing ordering ending at the protected
port. For port 2 the two oriented segments are 4,0,1 and 3,2. Reflection
gives 1,0,4 and 2,3 for port 3. -/
def ShieldRimOrder (H : Rim e m) (i : Fin 5) (Q : List α) :=
  (i=2 → (∃L T,Q=L++H.f 4::H.f 0::T) ∧ (∃L T,Q=L++H.f 0::H.f 1::T) ∧
    (∃L T,Q=L++H.f 3::H.f 2::T)) ∧
  (i=3 → (∃L T,Q=L++H.f 1::H.f 0::T) ∧ (∃L T,Q=L++H.f 0::H.f 4::T) ∧
    (∃L T,Q=L++H.f 2::H.f 3::T))

private abbrev Top (g : Frame α ι e) (f : α) (A Q : List α) :=
  ∀V,ShieldRoot g f A V → matchCount g.mate V≤matchCount g.mate Q

private theorem maximum_tip (g : Frame α ι e) {f z : α} {A Q : List α}
    (absent : g.mate f∉A) (stuck : ¬UsableGrowth g f A) (run : ShieldRoot g f A Q)
    (last : Q.getLast?=some z) (maximal : Top g f A Q) : Uses Q z (g.mate z) ∨ z=f := by
  classical
  by_cases same : z=f
  · exact .inr same
  left
  have pm := reach_perm run.ordinary.reach
  have zm : z∈A := pm.mem_iff.mp (List.mem_of_getLast? last)
  have ed := (g.adj z (g.mate z)).mpr (.inl rfl)
  have live : g.mate z∈Q := by
    apply pm.mem_iff.mpr
    by_contra no
    apply stuck ⟨Q,z,g.mate z,run,last,no,ed,?_⟩
    intro pair
    rcases Sym2.eq_iff.mp pair with h|h
    · exact same h.1
    · exact absent (h.1 ▸ zm)
  by_contra unused
  obtain ⟨U,y,mv,uy,bal⟩ := CubicTrap.Alternating.pivot_balance_right last live
    (fun eqv=>g.outside z (congrArg g.block eqv)) ed
  have gain := matchCount_gain g.mate g.invol bal (g.invol z) (by
    rw [g.invol z]; rintro rfl; exact unused (uses_symm uy))
  have high := maximal U (CubicTrap.PentagonFactor.shield_lift_missing absent (run.ordinary.tail mv))
  omega

private theorem maximum_local (g : Frame α ι e) (B : Rim e g.mate)
    {f r : α} {A Q : List α} {t : Fin 5} (nd : A.Nodup) (leg : EdgeChain e A)
    (safe : ¬Uses A f (g.mate f)) (absent : g.mate f∉A) (stuck : ¬UsableGrowth g f A)
    (root : A.head?=some r) (off : g.block r≠g.block (B.f 0)) (full : ∀j,B.f j∈A)
    (run : ShieldRoot g f A Q) (last : Q.getLast?=some (B.f t)) (maximum : Top g f A Q) :
    let s := directions Q B
    valid s t ∧ (∀j, matching s t j ↔ Uses Q (B.f j) (g.mate (B.f j))) ∧
    ∀j,accessible s t j → matching s t j ∨ B.f j=f := by
  intro s
  have pm := reach_perm run.ordinary.reach
  have nq := pm.nodup_iff.mpr nd
  have lq := reach_path g.symm leg run.ordinary.reach
  have data := local_data g B nq lq (run.ordinary.head.trans root) off (fun j=>pm.mem_iff.mpr (full j)) last
  refine ⟨⟨(data t).1 rfl,fun j=>⟨(data j).2.1,(data j).2.2.1⟩,fun j=>(data j).2.2.2.1⟩,
    fun j=>(data j).2.2.2.2,?_⟩
  intro j acc
  obtain ⟨V,reach,quiet,tip⟩ := CubicTrap.PentagonFactor.ShieldPort.rim_reach_quiet g B nq lq safe run last acc
  have sig := quiet.signature
  have card : matchCount g.mate Q=matchCount g.mate V := by
    rw [←matching_card,←matching_card,sig]
  rcases maximum_tip g absent stuck reach tip (fun U ru=>(maximum U ru).trans_eq card) with used|endf
  · left
    apply (data j).2.2.2.2.mpr
    rw [←CubicTrap.PentagonFactor.mark_mem g, sig, CubicTrap.PentagonFactor.mark_mem]
    exact used
  · exact .inr endf

/-- At every cycle rank a failed adverse path has a matching-count maximum
with a fully matched ordinary terminal block or the prescribed terminal
ordering at the inner shield pentagon. -/
theorem adverse_maximum_alternative [DecidableEq α] [Finite ι] (G : SimpleGraph α)
    (g : Frame α ι e) (simple : g.simplePorts) (rep : ∀x y,e x y=true ↔ G.Adj x y)
    (H D : Rim e g.mate) {h : α} {i : Fin 5} (center : g.mate (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : g.mate (H.f i)=D.f 2) (K R : List α)
    (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) (nz : R≠[]) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    let A := D.f 4::R
    P.Nodup → EdgeChain e P → (∀v,v∈P ↔ v≠h) → ¬Uses P (H.f i) (g.mate (H.f i)) →
    ¬HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P →
    ∃Q z,ShieldRoot g (H.f i) A Q ∧ Q.getLast?=some z ∧
      (∀U,ShieldRoot g (H.f i) A U → matchCount g.mate U≤matchCount g.mate Q) ∧
      ((g.block z≠g.block (H.f i) ∧ ∀j, Uses Q ((frameRim g z).f j) (g.mate ((frameRim g z).f j))) ∨
        (z=H.f i ∧ (∀j,Uses Q (H.f j) (g.mate (H.f j)) ↔ j≠0 ∧ j≠i) ∧ ShieldRimOrder H i Q)) := by
  classical
  intro P A nd law span safe bad
  have seq : (K++[D.f 2,D.f 3])++A=P := by simp [P,A]
  have na := (List.nodup_append.mp (seq.symm ▸ nd)).2.1
  have la := (List.chain'_append.mp (seq.symm ▸ law)).2.1
  have dis := (List.nodup_append.mp (seq.symm ▸ nd)).2.2
  have absent : g.mate (H.f i)∉A := fun m=>dis (show D.f 2∈K++[D.f 2,D.f 3] by simp) (outer ▸ m)
  have noHole : h∉A := fun mem=>(span h).mp (seq ▸ List.mem_append_right _ mem) rfl
  have sa : ¬Uses A (H.f i) (g.mate (H.f i)) := fun use=>absent (uses_mem_right use)
  obtain ⟨stuck,whole,_,_⟩ := adverse_tail_core G g simple rep H D center far outer K R head last nz nd law span safe bad
  let states := A.permutations.toFinset.filter (ShieldRoot g (H.f i) A)
  have member (V) : V∈states ↔ ShieldRoot g (H.f i) A V := by
    simp only [states,Finset.mem_filter,List.mem_toFinset,List.mem_permutations]
    exact ⟨And.right,fun run=>⟨reach_perm run.ordinary.reach,run⟩⟩
  obtain ⟨Q,mq,maxQ⟩ := states.exists_max_image (matchCount g.mate) ⟨A,(member A).mpr .refl⟩
  have run := (member Q).mp mq
  have top : Top g (H.f i) A Q := fun V a=>maxQ V ((member V).mpr a)
  have pm := reach_perm run.ordinary.reach
  have nzQ : Q≠[] := by intro eqv; have h₁ := run.ordinary.head; simp [eqv,A] at h₁
  let z := Q.getLast nzQ
  have tip : Q.getLast?=some z := List.getLast?_eq_getLast nzQ
  refine ⟨Q,z,run,tip,top,?_⟩
  have hit : g.block z∈shieldBlocks g (H.f i) A := ⟨Q,z,run,tip,rfl⟩
  obtain ⟨away,coverage⟩ := whole _ hit
  have off : g.block (D.f 4)≠g.block z := fun eqv=>away (eqv.symm.trans (CubicTrap.PentagonFactor.rim_blocks g D 4))
  have nh : g.block z≠g.block h := by
    intro same
    have notF : z≠H.f i := fun eqv=>g.outside (H.f 0)
      ((congrArg g.block center).trans (same.symm.trans ((congrArg g.block eqv).trans
        (CubicTrap.PentagonFactor.rim_blocks g H i))))
    have used := (maximum_tip g absent stuck run tip top).resolve_right notF
    exact (hole_terminal_ports g (pm.nodup_iff.mpr na) (reach_path g.symm la run.ordinary.reach)
      (run.ordinary.head.trans (show A.head?=some (D.f 4) from rfl)) tip (same ▸ off) same
      (fun m=>noHole (pm.mem_iff.mp m)) (fun x xb ne=>pm.mem_iff.mpr (List.mem_cons_of_mem _
        (coverage x (xb.trans same.symm) ne))) (fun ed=>stuck ⟨Q,z,h,run,tip,noHole,ed,same_block_unmarked g same⟩)).2.1 used
  have complete (x) (xb : g.block x=g.block z) : x∈A := List.mem_cons_of_mem _
    (coverage x xb (fun eqv=>nh (xb.symm.trans (congrArg g.block eqv))))
  by_cases atH : g.block z=g.block (H.f i)
  · right
    have row (j) : g.block (H.f j)=g.block z := (CubicTrap.PentagonFactor.rim_blocks g H j).trans
      ((CubicTrap.PentagonFactor.rim_blocks g H i).symm.trans atH.symm)
    obtain ⟨t,eqv⟩ := CubicTrap.PentagonFactor.rim_surject g H (row 0).symm
    have caught : Q.getLast?=some (H.f t) := eqv.symm ▸ tip
    obtain ⟨val,use,available⟩ := maximum_local g H na la sa absent stuck (r:=D.f 4) rfl
      (fun he=>off (he.trans (row 0))) (fun j=>complete _ (row j)) run caught top
    have shield := shield_table (directions Q H) t i far val
      (fun used=>noHole (center ▸ pm.mem_iff.mp (uses_mem_right ((use 0).mp used))))
      (fun used=>absent (pm.mem_iff.mp (uses_mem_right ((use i).mp used))))
      (fun j acc=>(available j acc).imp id (fun he=>H.f.injective he))
    obtain ⟨loc,signature,seq2,seq3⟩ := shield
    refine ⟨eqv.symm.trans (congrArg H.f loc),fun j=>(use j).symm.trans (signature j),?_⟩
    refine ⟨fun sc=>?_,fun sc=>?_⟩
    · obtain ⟨a,b,c⟩ := seq2 sc
      exact ⟨(clockwise Q H 4).mp a,(clockwise Q H 0).mp b,(counter Q (pm.nodup_iff.mpr na) H 2).mp c⟩
    · obtain ⟨a,b,c⟩ := seq3 sc
      exact ⟨(counter Q (pm.nodup_iff.mpr na) H 0).mp a,(counter Q (pm.nodup_iff.mpr na) H 4).mp b,
        (clockwise Q H 2).mp c⟩
  · left
    let B := frameRim g z
    have zero : B.f 0=z := by simp [B,frameRim,CubicTrap.PentEscape.listing]
    have row (j) : g.block (B.f j)=g.block z := (CubicTrap.PentagonFactor.rim_blocks g B j).trans (congrArg g.block zero)
    obtain ⟨val,use,access⟩ := maximum_local g B na la sa absent stuck (r:=D.f 4) rfl
      (fun he=>off (he.trans (row 0))) (fun j=>complete _ (row j)) run (zero.symm ▸ tip) top
    exact ⟨atH,fun j=>(use j).mp (saturated_table _ _ val (fun k hk=>(access k hk).resolve_right
      (fun he=>atH ((row k).symm.trans (congrArg g.block he)))) j)⟩

end CubicTrap.PentagonFactor.ShieldPort
#print axioms CubicTrap.PentagonFactor.ShieldPort.adverse_maximum_alternative
