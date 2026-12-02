import FourPortOrientation
import MeetingRepair

namespace CubicTrap.PentagonFactor.ShieldPort
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
open private CubicTrap.PentagonFactor.rim_surject from PuncturedDensity
open private CubicTrap.SwitchGeometry.pivot_used from SwitchSimulation
open private CubicTrap.PentagonFactor.impossible_end CubicTrap.PentagonFactor.ends_separate from PentSaturation

variable {α ι : Type} {e : α → α → Bool}

private theorem adverse_turn [DecidableEq α] (g : Frame α ι e) (D : Rim e g.mate)
    {P L R : List α} {j k b : Fin 5} {f : α}
    (first : P.head?=some (D.f 0)) (form : P=L++D.f j::D.f k::D.f b::R)
    (chord : e (D.f 0) (D.f b)=true) :
    let Q := D.f k::D.f j::(L.reverse++D.f b::R)
    Rotations (withoutEdge e f (g.mate f)) 1 P Q ∧ Q.getLast?=P.getLast? := by
  let cut := withoutEdge e f (g.mate f)
  let U := R.reverse++D.f b::(D.f k::D.f j::L.reverse).reverse
  have step : Pivot cut P.reverse (D.f 0) (D.f b) (D.f k) U := by
    refine ⟨by simpa using first,?_,R.reverse,D.f j::L.reverse,?_,rfl⟩
    · simp only [cut,withoutEdge,chord,Bool.true_and,decide_eq_true_eq]
      exact same_block_unmarked g (CubicTrap.PentagonFactor.rim_blocks g D b)
    · simp [form,List.reverse_append,List.append_assoc]
  have flip : U.reverse=D.f k::D.f j::(L.reverse++D.f b::R) := by
    simp [U,List.reverse_append,List.append_assoc]
  exact ⟨flip ▸ Rotations.left .start step.move,by
    rw [←flip]; simpa using (right_change step.move).1.symm⟩

/-- At the adverse rim orientation, two turns of the opposite end enter
the adjacent pentagon at a rim neighbour of the mate of port k. The
original far edge remains absent and the other end stays fixed. The two
orientations of the four-port corollary correspond to (j,k,b)=(2,3,4)
and (3,2,1). -/
theorem adverse_third_arrival [DecidableEq α] (g : Frame α ι e) (D : Rim e g.mate)
    {P L R : List α} {f : α} {j k b : Fin 5} (outer : g.mate f=D.f j) (different : k≠j)
    (first : P.head?=some (D.f 0)) (form : P=L++D.f j::D.f k::D.f b::R)
    (chord : e (D.f 0) (D.f b)=true) (nd : P.Nodup) (law : EdgeChain e P)
    (present : g.mate (D.f k)∈P) :
    ∃ T y, Rotations (withoutEdge e f (g.mate f)) 2 P T ∧ T.head?=some y ∧
      T.getLast?=P.getLast? ∧ g.block y=g.block (g.mate (D.f k)) ∧ e (g.mate (D.f k)) y=true := by
  let cut := withoutEdge e f (g.mate f)
  let Q := D.f k::D.f j::(L.reverse++D.f b::R)
  have pre := adverse_turn (f:=f) g D first form chord
  have go : Rotations cut 1 P Q := pre.1
  have perm := reach_perm go.reach
  have ordinary := CubicTrap.PentagonFactor.Reach.change_relation go.reach (fun _ _=>withoutEdge_le _ _ _)
  have nq := perm.nodup_iff.mpr nd
  have lq := reach_path g.symm law ordinary
  have vf : D.f k≠f := fun eqv => D.external j k (by rw [←outer,g.invol]; exact eqv.symm)
  have vk : D.f k≠g.mate f := fun eqv => different (D.f.injective (eqv.trans outer))
  have cross : cut (D.f k) (g.mate (D.f k))=true := by
    have ed := (D.adj k _).mpr (.inr (.inr rfl))
    simp only [cut,withoutEdge,ed,Bool.true_and,decide_eq_true_eq]
    intro eqv
    rcases Sym2.eq_iff.mp eqv with ⟨_,eqv⟩|⟨eqv,_⟩
    · exact vk eqv
    · exact vf ((g.invol _).symm.trans ((congrArg g.mate eqv).trans (g.invol _)))
  obtain ⟨y,U,piv⟩ := pivot_at (e:=cut) (p:=Q.reverse) (z:=D.f k) (by rw [List.getLast?_reverse]; rfl)
    (List.mem_reverse.mpr (perm.mem_iff.mpr present)) (D.external k k) cross
  have used : Uses Q (g.mate (D.f k)) y := by
    simpa only [Uses,reverse_edges] using CubicTrap.SwitchGeometry.pivot_used piv
  have ed := uses_legal g.symm lq used
  have away : y≠g.mate (g.mate (D.f k)) := by
    rw [g.invol]; rintro rfl
    exact CubicTrap.PentagonFactor.impossible_end nq (D.external k j)
      (uses_symm used) (show Uses Q (D.f k) (D.f j) by simp [Q,Uses,edges]) (.inl rfl)
  have ends : U.reverse.getLast?=Q.getLast? := by simpa using (right_change piv.move).1.symm
  exact ⟨U.reverse,y,.left go piv.move,by simpa using piv.last,ends.trans pre.2,
    ((g.adj _ _).mp ed |>.resolve_left away).1.symm,ed⟩

/-- If the opposite tip lies in the hole-facing pentagon of the new
crossing, two protected turns produce the needed two-ended meeting. -/
theorem adverse_third_facing_repair [DecidableEq α] (G : SimpleGraph α) (g : Frame α ι e)
    (rep : ∀x y,e x y=true ↔ G.Adj x y) (D E : Rim e g.mate)
    {P L R : List α} {f h : α} {j k b t n : Fin 5} (outer : g.mate f=D.f j)
    (different : k≠j) (first : P.head?=some (D.f 0)) (form : P=L++D.f j::D.f k::D.f b::R)
    (chord : e (D.f 0) (D.f b)=true) (nd : P.Nodup) (law : EdgeChain e P)
    (span : ∀x,x∈P ↔ x≠h) (safe : ¬Uses P f (g.mate f))
    (third : g.block (g.mate (D.f k))=g.block (E.f 0))
    (full : ∀p,E.f p≠h) (fix : P.getLast?=some (E.f n)) (sees : e (g.mate (E.f t)) h=true) :
    HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P := by
  obtain ⟨i,idx⟩ := CubicTrap.PentagonFactor.rim_surject g E third
  have present := (span _).mpr (idx ▸ full i)
  obtain ⟨T,y,run,hd,tl,loc,_⟩ := adverse_third_arrival g D outer different first form chord nd law present
  obtain ⟨p,ep⟩ := CubicTrap.PentagonFactor.rim_surject g E (loc.trans third)
  have go := CubicTrap.PentagonFactor.Reach.change_relation run.reach (fun _ _=>withoutEdge_le _ _ _)
  have perm := reach_perm go
  have clean : ¬Uses T f (g.mate f) := by
    cases shielded_trace safe run.reach with
    | refl => exact safe
    | tail _ step => exact step.2
  exact MeetingRoutes.full_repair_after_meeting G g E rep nd law span go
    (fun z=>perm.mem_iff.mpr ((span _).mpr (full z))) (ep ▸ hd) (tl.trans fix) sees clean

/-- In the punctured hole pentagon, two distinct tips either see the hole
directly or are adjacent on the rim. In the latter case rotating the cut
around the support cycle exposes a neighbour of the hole. -/
theorem hole_pentagon_meeting (G : SimpleGraph α) (g : Frame α ι e) (E : Rim e g.mate)
    {h : α} {P T : List α} {i j : Fin 5} (rep : ∀x y,e x y=true ↔ G.Adj x y)
    (nd : P.Nodup) (law : EdgeChain e P) (span : ∀x,x∈P ↔ x≠h)
    (center : E.f 0=h) (run : Reach e P T) (long : 2≤T.length)
    (hd : T.head?=some (E.f i)) (tl : T.getLast?=some (E.f j)) :
    HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P := by
  have pm := reach_perm run
  have lT := reach_path g.symm law run
  have notH {x : α} (mem : x∈T) : x≠h := (span _).mp (pm.mem_iff.mp mem)
  have i0 : i≠0 := fun eqv => notH (List.mem_of_mem_head? (Option.mem_def.mpr hd)) (eqv ▸ center)
  have j0 : j≠0 := fun eqv => notH (List.mem_of_getLast? tl) (eqv ▸ center)
  have sep := CubicTrap.PentagonFactor.ends_separate (pm.nodup_iff.mpr nd) long hd tl
  have table : ∀ a b : Fin 5,a≠0 → b≠0 → a≠b → StrandRoutes.near a 0=true ∨
      StrandRoutes.near b 0=true ∨ StrandRoutes.near b a=true := by decide
  have live {a b} (c : StrandRoutes.near a b=true) : e (E.f a) (E.f b)=true := by
    rcases of_decide_eq_true c with one|two
    · exact (E.adj ..).mpr (.inr (.inl (congrArg E.f one)))
    · exact (E.adj ..).mpr (.inl (congrArg E.f two))
  have repair {U x} (rr : Reach e T U) (endp : IsEnd U x) (touch : e x h=true) :
      HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P := by
    have tr := tailReach run rr
    exact TwoExchangeExposure.full G h rep nd span ⟨U,U,tr,.refl _,
      ⟨edges U,0,0,by simp,by simp,by simp,by simp⟩,reach_path g.symm law tr,U,x,.start,endp,touch⟩
  rcases table i j i0 j0 (fun eqv=>sep (congrArg E.f eqv)) with a|b|cl
  · exact repair .start (.inl hd) (center ▸ live a)
  · exact repair .start (.inr tl) (center ▸ live b)
  · have mem := pm.mem_iff.mpr ((span _).mpr (show E.f 1≠h from fun eqv =>
      (by decide : (1:Fin 5)≠0) (E.f.injective (eqv.trans center.symm))))
    obtain ⟨U,n,_,rr,en⟩ := closed_expose_bounded lT hd tl (live cl) mem
    exact repair rr.reach en (center ▸ live (a:=1) (b:=0) (by decide))

/-- If the opposite endpoint lies in the hole pentagon and the new crossing
leads to that pentagon, the original adverse path is repaired by rotations. -/
theorem adverse_third_hole_repair [DecidableEq α] (G : SimpleGraph α) (g : Frame α ι e)
    (rep : ∀x y,e x y=true ↔ G.Adj x y) (D E : Rim e g.mate)
    {P L R : List α} {f h : α} {j k b n : Fin 5} (outer : g.mate f=D.f j)
    (different : k≠j) (first : P.head?=some (D.f 0)) (form : P=L++D.f j::D.f k::D.f b::R)
    (chord : e (D.f 0) (D.f b)=true) (nd : P.Nodup) (law : EdgeChain e P)
    (span : ∀x,x∈P ↔ x≠h) (center : E.f 0=h)
    (third : g.block (g.mate (D.f k))=g.block (E.f 0)) (fix : P.getLast?=some (E.f n)) :
    HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P := by
  by_cases hit : g.mate (D.f k)=h
  · have rot := (adverse_turn (f:=f) g D first form chord).1
    have rr := CubicTrap.PentagonFactor.Reach.change_relation rot.reach (fun _ _=>withoutEdge_le _ _ _)
    have ed : e (D.f k) h=true := (D.adj ..).mpr (.inr (.inr hit.symm))
    exact TwoExchangeExposure.full G h rep nd span ⟨_,_,rr,.refl _,
      ⟨edges (D.f k::D.f j::(L.reverse++D.f b::R)),0,0,by simp,by simp,by simp,by simp⟩,
      reach_path g.symm law rr,_,_,.start,.inl rfl,ed⟩
  · obtain ⟨T,y,run,hd,tl,loc,_⟩ := adverse_third_arrival g D outer different first form chord nd law ((span _).mpr hit)
    obtain ⟨p,ep⟩ := CubicTrap.PentagonFactor.rim_surject g E (loc.trans third)
    have go := CubicTrap.PentagonFactor.Reach.change_relation run.reach (fun _ _=>withoutEdge_le _ _ _)
    have ln : 2 ≤ P.length := by simp [form]; omega
    exact hole_pentagon_meeting G g E rep nd law span center go ((reach_perm go).length_eq ▸ ln)
      (ep ▸ hd) (tl.trans fix)

end CubicTrap.PentagonFactor.ShieldPort
#print axioms CubicTrap.PentagonFactor.ShieldPort.hole_pentagon_meeting
#print axioms CubicTrap.PentagonFactor.ShieldPort.adverse_third_hole_repair
#print axioms CubicTrap.PentagonFactor.ShieldPort.adverse_third_arrival
#print axioms CubicTrap.PentagonFactor.ShieldPort.adverse_third_facing_repair
namespace CubicTrap.PentagonFactor.MeetingRoutes
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open StrandRoutes (near)
open private CubicTrap.PentagonFactor.MeetingRoutes.marked from MeetingCounts
open private CubicTrap.PentagonFactor.MeetingRoutes.member from MeetingTable
open private CubicTrap.PentagonFactor.MeetingRoutes.turn_phys from MeetingRoutes
open private CubicTrap.PentagonFactor.guarded_chain CubicTrap.PentagonFactor.clear_rim from ClosedStrandTarget

/-- Endpoints of the exterior excursions of a two-ended meeting. -/
def excursions (s : Layout Bool) : List (Port × Port) :=
  [(s.a,s.b,s.u),(s.b,s.c,s.v),(s.c,s.d,s.w),(s.d,s.z,s.x)].filterMap
    (fun (a,b,used) => if used then some (a,b) else none)

/-- A single exterior strand has adjacent ports. For two exterior strands,
neither can join the two neighbours of the unused port. These are precisely
the pairings that the pentagon rim can join into one cycle. -/
def cycleCompatible (s : Layout Bool) : Bool :=
  match excursions s with
  | [] => true
  | [(a,b)] => near a b
  | [(a,b),(c,d)] => (List.finRange 5).any (fun u =>
      u != a && u != b && u != c && u != d &&
      !(near u a && near u b) && !(near u c && near u d))
  | _ => false

private def closes (s : Layout Bool) : Bool := near s.a s.z

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2400000 in
private theorem closure_table : CubicTrap.PentagonFactor.MeetingRoutes.marked.all (fun row =>
    let s := row.1
    !cycleCompatible s || closes s || neutral s closes || neutral (s.flip id) closes)=true := by
  decide +kernel

private theorem no_excursion_closes (s : Layout Bool) (ad : Input s)
    (none : ¬ ∃t,crossing s t=true) : closes s=true := by
  have no (t : Port) : crossing s t=false := Bool.eq_false_iff.mpr fun yes=>none ⟨t,yes⟩
  have u : s.u=false := by
    cases eqv : s.u
    · rfl
    · simpa [crossing,eqv] using no s.a
  have v : s.v=false := by
    cases eqv : s.v
    · rfl
    · simpa [crossing,eqv] using no s.b
  have w : s.w=false := by
    cases eqv : s.w
    · rfl
    · simpa [crossing,eqv] using no s.c
  have x : s.x=false := by
    cases eqv : s.x
    · rfl
    · simpa [crossing,eqv] using no s.z
  have tab : ∀a b c d z : Port,Input ⟨a,b,c,d,z,false,false,false,false⟩ → near a z=true := by decide +kernel
  apply tab s.a s.b s.c s.d s.z
  simpa [Input,u,v,w,x] using ad

variable {α : Type} {e : α → α → Bool}

/-- A compatible exterior pairing makes the two ends rim-adjacent in at most
one rotation. The moving end inserts a rim edge and leaves all excursions
intact. Exterior strands have arbitrary lengths and contents. -/
theorem compatible_closes (f : Port → α) (m : α → α)
    (live : ∀i j,near i j=true → e (f i) (f j)=true) (s : Layout (Gaps α))
    (ad : Input (mask s)) (compatible : cycleCompatible (mask s)=true) :
    ∃Q n,n≤1 ∧ Rotations e n (expr f m s) Q ∧
      ∃i j,Q.head?=some (f i) ∧ Q.getLast?=some (f j) ∧ near i j=true := by
  classical
  by_cases use : ∃t,crossing (mask s) t=true
  rotate_left
  · exact ⟨_,0,by decide,.start,s.a,s.z,expr_head ..,expr_last ..,no_excursion_closes _ ad use⟩
  obtain ⟨t,used⟩ := use
  have tab := List.all_eq_true.mp closure_table (_,t)
    (CubicTrap.PentagonFactor.MeetingRoutes.member _ t ad used)
  simp only [compatible,Bool.not_true,Bool.false_or,Bool.or_eq_true] at tab
  have side (u : Layout (Gaps α)) (action : neutral (mask u) closes=true) :
      ∃Q,Q∈rightMoves e (expr f m u) ∧ ∃i j,Q.head?=some (f i) ∧ Q.getLast?=some (f j) ∧ near i j=true := by
    obtain ⟨k,_,ok⟩ := List.any_eq_true.mp action
    simp only [Bool.and_eq_true] at ok
    have tests := ok
    let a := u.turn rv k
    refine ⟨expr f m a,CubicTrap.PentagonFactor.MeetingRoutes.turn_phys live u k tests.1,
      a.a,a.z,expr_head ..,expr_last ..,?_⟩
    change closes (mask a)=true
    simpa only [a,mask_turn] using tests.2
  rcases tab with (closed|step)|back
  · exact ⟨_,0,by decide,.start,s.a,s.z,expr_head ..,expr_last ..,closed⟩
  · obtain ⟨Q,mv,i,j,hd,tl,adj⟩ := side s step
    exact ⟨Q,1,by decide,.right .start mv,i,j,hd,tl,adj⟩
  · obtain ⟨Q,mv,i,j,hd,tl,adj⟩ := side (s.flip rv) (by simpa only [mask_flip] using back)
    exact ⟨Q.reverse,1,by decide,.left .start (by simpa only [expr_flip] using mv),
      j,i,by simpa using tl,by simpa using hd,(show ∀ i j,near i j=true → near j i=true by decide) _ _ adj⟩

/-- With any exterior pairing of the compatible type, every vertex of the
path can be exposed by rotations after the prescribed meeting. -/
theorem compatible_exposes (f : Port → α) (m : α → α) {s : Layout (Gaps α)}
    (live : ∀i j,near i j=true → e (f i) (f j)=true)
    (symm : ∀x y,e x y=true → e y x=true)
    {P : List α} (order : P=expr f m s) (law : EdgeChain e P) (ad : Input (mask s))
    (compatible : cycleCompatible (mask s)=true) {v : α} (mem : v∈P) :
    ∃Q n,n≤P.length ∧ Rotations e n P Q ∧ IsEnd Q v := by
  obtain ⟨Q,n,n1,rot,i,j,hd,tl,edge⟩ := compatible_closes f m live s ad compatible
  rw [←order] at rot
  have perm := reach_perm rot.reach
  obtain ⟨T,k,bound,post,hit⟩ := closed_expose_bounded (reach_path symm law rot.reach)
    hd tl (symm _ _ (live _ _ edge)) (perm.mem_iff.mpr mem)
  exact ⟨T,n+k,by have len := perm.length_eq; omega,rot.trans post,hit⟩

/-- A compatible meeting reached from the original path repairs it by
rotations alone. The meeting pentagon may be anywhere in the quotient. -/
theorem compatible_meeting_repair [DecidableEq α] {ι : Type} (G : SimpleGraph α)
    (g : Frame α ι e) (C : Rim e g.mate) {P T : List α} {h f : α} {s : Layout (Gaps α)}
    (rep : ∀x y,e x y=true ↔ G.Adj x y) (nd : P.Nodup) (law : EdgeChain e P)
    (span : ∀x,x∈P ↔ x≠h) (safe : ¬Uses P f (g.mate f))
    (run : Reach (withoutEdge e f (g.mate f)) P T) (order : T=expr C.f g.mate s)
    (ad : Input (mask s)) (compatible : cycleCompatible (mask s)=true) :
    HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P := by
  let cut := withoutEdge e f (g.mate f)
  have live (i j : Port) (cl : near i j=true) : cut (C.f i) (C.f j)=true := by
    apply CubicTrap.PentagonFactor.clear_rim g
    · rcases of_decide_eq_true cl with one|two
      · exact (C.adj ..).mpr (.inr (.inl (congrArg C.f one)))
      · exact (C.adj ..).mpr (.inl (congrArg C.f two))
    · exact fun eqv=>C.external i j eqv.symm
  have sy (x y : α) (ed : cut x y=true) : cut y x=true := by
    simp only [cut,withoutEdge,Bool.and_eq_true,decide_eq_true_eq] at ed ⊢
    exact ⟨g.symm _ _ ed.1,fun eqv=>ed.2 (Sym2.eq_swap.trans eqv)⟩
  have hm : g.mate h≠h := fun eqv=>g.outside h (congrArg g.block eqv)
  obtain ⟨U,_,_,rot,hit⟩ := compatible_exposes C.f g.mate live sy order
    (reach_path sy (CubicTrap.PentagonFactor.guarded_chain _ _ law safe) run)
    ad compatible ((reach_perm run).mem_iff.mpr ((span _).mpr hm))
  have rr := CubicTrap.PentagonFactor.Reach.change_relation (tailReach run rot.reach)
    (fun _ _=>withoutEdge_le _ _ _)
  have touch : e (g.mate h) h=true := g.symm _ _ ((g.adj ..).mpr (.inl rfl))
  exact TwoExchangeExposure.full G h rep nd span ⟨U,U,rr,.refl _,
    ⟨edges U,0,0,by simp,by simp,by simp,by simp⟩,reach_path g.symm law rr,U,_,.start,hit,touch⟩

end CubicTrap.PentagonFactor.MeetingRoutes
#print axioms CubicTrap.PentagonFactor.MeetingRoutes.compatible_closes
#print axioms CubicTrap.PentagonFactor.MeetingRoutes.compatible_exposes
#print axioms CubicTrap.PentagonFactor.MeetingRoutes.compatible_meeting_repair
