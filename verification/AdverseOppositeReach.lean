import FourPortOrientation
import SealedPentagonCycle

namespace CubicTrap.PentagonFactor.ShieldPort
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open private CubicTrap.PentagonFactor.flip_reach from PentSaturation
open private CubicTrap.PentagonFactor.ShieldPort.expose_left from FourPortOrientation
open private CubicTrap.PentagonFactor.guarded_chain from ClosedStrandTarget
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
open private CubicTrap.PentagonFactor.protected_right from GuardedProduct
open private CubicTrap.PentagonFactor.ShieldPort.same_absence from SealedPentagonCycle
open private CubicTrap.PentagonFactor.forced_two from PentSaturation
open private CubicTrap.Alternating.first_uses CubicTrap.Alternating.split_uses from LadderDegree
open private CubicTrap.PentagonFactor.ShieldEndpoint.follows from SeparatedPostTurn
open private CubicTrap.PentagonFactor.ShieldRoot.safe from ShieldDepartures

variable {α ι : Type} {e : α → α → Bool}

/-- The middle port c of an adverse strip a,z,c,b can be entered from
either exterior arm. Entering from the left exposes z. Entering from the
right exposes b, whose edge to the opposite tip closes the path. -/
theorem opposite_mate_exposure {k : α → α → Bool} (sym : ∀x y,k x y=true → k y x=true)
    (L R : List α) {a z c b w m : α}
    (last : L.getLast?=some w) (leg : EdgeChain k (L.reverse++a::z::c::b::R))
    (enter : k m c=true) (close : k b w=true)
    (access : (∃A,Rooted k L A ∧ A.getLast?=some m) ∨ ∃A,Rooted k R A ∧ A.getLast?=some m) :
    ∃Q,Reach k (L.reverse++a::z::c::b::R) Q ∧ IsEnd Q z := by
  rcases access with ⟨A,run,hit⟩|⟨A,run,hit⟩
  · let strip := a::z::c::b::R
    have prep : Reach k (L.reverse++strip) (A.reverse++strip) := by
      simpa only [List.reverse_append,List.reverse_reverse] using
        CubicTrap.PentagonFactor.flip_reach (rooted_prefix strip.reverse run).reach
    have nn : A.reverse≠[] := by simpa using (show A≠[] by rintro rfl; cases hit)
    obtain ⟨Q,turn,tip⟩ := CubicTrap.PentagonFactor.ShieldPort.expose_left
      (P:=A.reverse++strip) (z:=z) (a:=c)
      ((List.head?_append_of_ne_nil _ nn).trans (by simpa using hit))
      (L:=A.reverse++[a]) (R:=b::R) (by simp [strip,List.append_assoc]) enter
    exact ⟨Q,tailReach prep turn.reach,.inl tip⟩
  · let K := L.reverse++[a,z,c,b]
    have form (S : List α) : K++S=L.reverse++a::z::c::b::S := by simp [K,List.append_assoc]
    have prep : Rooted k (L.reverse++a::z::c::b::R) (L.reverse++a::z::c::b::A) := by
      simpa only [form] using rooted_prefix K run
    let U := (L.reverse++[a,z])++c::(b::A).reverse
    have nn : A≠[] := by rintro rfl; cases hit
    have pv : Pivot k (L.reverse++a::z::c::b::A) m c b U :=
      ⟨form A ▸ (List.getLast?_append_of_ne_nil K nn).trans hit,enter,
       L.reverse++[a,z],A,by simp [List.append_assoc],rfl⟩
    have rr : Rooted k (L.reverse++a::z::c::b::R) U := prep.tail pv.move
    have nw : L.reverse≠[] := by simpa using (show L≠[] by rintro rfl; cases last)
    have head : (L.reverse++a::z::c::b::R).head?=some w :=
      (List.head?_append_of_ne_nil _ nw).trans (by simpa using last)
    have member : z∈U := by simp [U]
    obtain ⟨Q,_,_,turn,tip⟩ := closed_expose_bounded (reach_path sym leg rr.reach)
      (rr.head.trans head) pv.last close member
    exact ⟨Q,tailReach rr.reach turn.reach,tip⟩

/-- In a punctured nonroot target block, an attained trapped tip forces
the marked port either at this end after preparation or at the opposite
end before preparation. -/
private theorem trapped_mate_or_opposite (g : Frame α ι e) {K S : List α} {h r c : α}
    (nd : (K++S).Nodup) (law : EdgeChain e (K++S)) (span : ∀v,v≠h → v∈K++S)
    (live : g.mate c≠h) (head : S.head?=some r) (away : g.block r≠g.block (g.mate c))
    (missing : ∃v,g.block v=g.block (g.mate c) ∧ v∉S) (unused : ¬Uses S c (g.mate c))
    (stuck : ¬UsableGrowth g c S) (hit : g.block (g.mate c)∈shieldBlocks g c S) :
    (∃Q,ShieldRoot g c S Q ∧ Q.getLast?=some (g.mate c)) ∨ (K++S).head?=some (g.mate c) := by
  have ns := (List.nodup_append.mp nd).2.1
  have ls := (List.chain'_append.mp law).2.1
  by_cases mem : g.mate c∈S
  · obtain ⟨Q,z,run,tip,loc⟩ := hit
    have matchTip := trapped_arrival g head ns ls unused run tip stuck mem loc.symm
      (fun eqv=>away (eqv.trans loc)) (by simpa only [loc] using missing)
    exact .inl ⟨Q,run,matchTip ▸ tip⟩
  · have four := usable_four_in_trapped_block g head ns ls stuck hit (Ne.symm away)
    exact .inr ((missing_is_hole_or_tip g nd law span head away mem
      (fun v loc absent=>CubicTrap.PentagonFactor.ShieldPort.same_absence g four rfl loc mem absent)).resolve_left live)

/-- On an arm avoiding the protected port, every rooted rotation remains
valid after deleting its protected edge. -/
private theorem untouched_arm [DecidableEq α] {L A : List α} {f z : α}
    (out : z∉L) (run : Rooted e L A) : Rooted (withoutEdge e f z) L A := by
  induction run with
  | refl => exact .refl
  | @tail X Y prev step ih =>
    have avoid : ¬Uses Y f z := fun u=>out ((reach_perm (Rooted.reach (prev.tail step))).mem_iff.mp (uses_mem_right u))
    rcases CubicTrap.PentagonFactor.protected_right step avoid with eqv|next
    · exact eqv ▸ ih
    · exact ih.tail next

/-- Delete the block of the marked vertex's mate from both arms'
eligible regions. If they no longer contain two disjoint
cycles, either an exterior arm grows without crossing the marked edge,
or one exterior arm can expose that mate while the strip stays fixed. -/
theorem opposite_mate_separator [Finite ι] (g : Frame α ι e) (simple : g.simplePorts)
    (L J R : List α) {l r c h : α} (lc : L.head?=some l) (rc : R.head?=some r)
    (safeL : ¬Uses L c (g.mate c)) (safeR : ¬Uses R c (g.mate c)) (live : g.mate c≠h)
    (nd : ((L.reverse++J)++R).Nodup) (leg : EdgeChain e ((L.reverse++J)++R))
    (span : ∀v,v≠h → v∈(L.reverse++J)++R) (lenL : 2≤L.length) (lenR : 2≤R.length)
    (rootL : g.block l≠g.block (g.mate c)) (rootR : g.block r≠g.block (g.mate c))
    (missL : ∃v,g.block v=g.block (g.mate c) ∧ v∉L)
    (missR : ∃v,g.block v=g.block (g.mate c) ∧ v∉R)
    (packing : ¬HasCyclePair g.quotientGraph
      (denseComplement g L l {g.block (g.mate c)} ∪ denseComplement g R r {g.block (g.mate c)})) :
    UsableGrowth g c L ∨ UsableGrowth g c R ∨
      (∃A,ShieldRoot g c L A ∧ A.getLast?=some (g.mate c)) ∨ ∃A,ShieldRoot g c R A ∧ A.getLast?=some (g.mate c) := by
  classical
  let P := (L.reverse++J)++R
  have rev : P.reverse=(R.reverse++J.reverse)++L := by simp [P,List.reverse_append,List.append_assoc]
  have leftNd : ((R.reverse++J.reverse)++L).Nodup := rev ▸ List.nodup_reverse.mpr nd
  have leftLeg : EdgeChain e ((R.reverse++J.reverse)++L) :=
    rev ▸ List.chain'_reverse.mpr (leg.imp (fun _ _ hxy=>g.symm _ _ hxy))
  have leftSpan (v) (vh : v≠h) : v∈(R.reverse++J.reverse)++L := rev ▸ List.mem_reverse.mpr (span v vh)
  have allDis := (List.nodup_append.mp nd).2.2
  have dis : ∀{x},x∈L → x∈R → False := fun {_} xl xr=>allDis (List.mem_append_left _ (List.mem_reverse.mpr xl)) xr
  have roots := protected_two_arm_arrival g simple c {g.block (g.mate c)} lc rc dis
    leftNd.of_append_right nd.of_append_right (List.chain'_append.mp leftLeg).2.1
    (List.chain'_append.mp leg).2.1 lenL lenR safeL safeR packing
  by_cases growL : UsableGrowth g c L
  · exact .inl growL
  by_cases growR : UsableGrowth g c R
  · exact .inr (.inl growR)
  right; right
  rcases roots with left|right
  · obtain ⟨b,hit,rfl⟩ := left.resolve_left growL
    rcases trapped_mate_or_opposite g leftNd leftLeg leftSpan live lc rootL missL safeL growL hit with run|first
    · exact .inl run
    · have rn : R.reverse≠[] := by simpa using (show R≠[] by rintro rfl; cases rc)
      have endR : R.getLast?=some (g.mate c) := by
        simpa [List.append_assoc,List.head?_append_of_ne_nil _ rn] using first
      exact .inr ⟨R,.refl,endR⟩
  · obtain ⟨b,hit,rfl⟩ := right.resolve_left growR
    rcases trapped_mate_or_opposite g nd leg span live rc rootR missR safeR growR hit with run|first
    · exact .inr run
    · have ln : L.reverse≠[] := by simpa using (show L≠[] by rintro rfl; cases lc)
      have endL : L.getLast?=some (g.mate c) := by
        simpa [List.append_assoc,List.head?_append_of_ne_nil _ ln] using first
      exact .inl ⟨L,.refl,endL⟩

/-- For either cyclic direction of an adverse strip a,z,c,b, an exterior
arm exposing the matching partner of c repairs the original path while
preserving the edge budget for the final repair at z. -/
theorem adverse_mate_repairs [DecidableEq α] (G : SimpleGraph α) (g : Frame α ι e)
    (rep : ∀x y,e x y=true ↔ G.Adj x y) (H : Rim e g.mate) {h f z : α} {i : Fin 5}
    (inner : H.f i=f) (outer : g.mate f=z) (center : g.mate (H.f 0)=h) (far : i=2 ∨ i=3)
    (L R : List α) {a c b w : α} (first : L.getLast?=some w)
    (strip : g.block c=g.block z) (distinct : c≠z) (ring : e b w=true) (same : g.block w=g.block b)
    (nd : (L.reverse++a::z::c::b::R).Nodup) (leg : EdgeChain e (L.reverse++a::z::c::b::R))
    (span : ∀v,v∈L.reverse++a::z::c::b::R ↔ v≠h) (safe : ¬Uses (L.reverse++a::z::c::b::R) f z)
    (access : (∃A,Rooted e L A ∧ A.getLast?=some (g.mate c)) ∨
       ∃A,Rooted e R A ∧ A.getLast?=some (g.mate c)) :
    HoleSubdivision.HoleGraph.ExchangeRepair G h 2 (L.reverse++a::z::c::b::R) := by
  subst f; subst z
  let k := withoutEdge e (H.f i) (g.mate (H.f i))
  have outside : c≠H.f i := fun eqv=>g.outside (H.f i) (strip.symm.trans (congrArg g.block eqv))
  have enter : k (g.mate c) c=true := by
    simp only [k,withoutEdge,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨(g.adj _ _).mpr (.inl (g.invol c).symm),fun eqv=> (Sym2.eq_iff.mp eqv).elim
      (fun q=>outside q.1) (fun q=>distinct q.1)⟩
  have close : k b w=true := by
    simp only [k,withoutEdge,ring,Bool.true_and,decide_eq_true_eq]
    exact same_block_unmarked g same
  have sym : ∀x y,k x y=true → k y x=true := by
    intro x y ed
    simp only [k,withoutEdge,Bool.and_eq_true,decide_eq_true_eq] at ed ⊢
    exact ⟨g.symm _ _ ed.1,fun eqv=>ed.2 (Sym2.eq_swap.trans eqv)⟩
  have separate : ((L.reverse++[a,g.mate (H.f i),c,b])++R).Nodup := by simpa [List.append_assoc] using nd
  have xl : g.mate (H.f i)∉L := fun ins=>
    (List.nodup_append.mp separate.of_append_left).2.2 (List.mem_reverse.mpr ins) (by simp)
  have xr : g.mate (H.f i)∉R := (List.nodup_append.mp separate).2.2
    (List.mem_append_right _ (by simp))
  have go : (∃A,Rooted k L A ∧ A.getLast?=some (g.mate c)) ∨
      ∃A,Rooted k R A ∧ A.getLast?=some (g.mate c) := by
    rcases access with ⟨A,run,tip⟩|⟨A,run,tip⟩
    · exact .inl ⟨A,untouched_arm xl run,tip⟩
    · exact .inr ⟨A,untouched_arm xr run,tip⟩
  obtain ⟨Q,run,tip⟩ := opposite_mate_exposure sym L R first
    (CubicTrap.PentagonFactor.guarded_chain _ _ leg safe) enter close go
  exact ShieldEndpoint.reached_outer_completes G g rep H center far nd leg span safe run tip

/-- If c is internal and cannot use its matching edge, a rooted path
starting at the rim neighbour b must start b,c,z. Reaching the mate of
c then exposes z by a pivot fixing b. -/
private theorem anchored_turn [DecidableEq α] (g : Frame α ι e)
    {W : List α} {b c z f : α} (nd : W.Nodup) (leg : EdgeChain e W)
    (root : W.head?=some b) (tip : W.getLast?=some (g.mate c)) (here : c∈W)
    (bc : b≠c) (bz : b≠z) (free : ¬Uses W c (g.mate c))
    (only : ∀x,e c x=true → x=b ∨ x=z ∨ x=g.mate c)
    (enter : withoutEdge e f z (g.mate c) c=true) :
    ∃V,Rooted (withoutEdge e f z) W V ∧ V.getLast?=some z := by
  have both := CubicTrap.PentagonFactor.forced_two (a:=b) (b:=z) nd here
    (fun endpt=>endpt.elim (fun eqv=>bc (Option.some.inj (root.symm.trans eqv)))
      (fun eqv=>g.outside c (congrArg g.block (Option.some.inj (tip.symm.trans eqv))))) (by
      intro x use
      rcases only x (uses_legal g.symm leg use) with h|h|h
      · exact .inl h
      · exact .inr h
      · exact (free (h ▸ use)).elim)
  obtain ⟨T,rfl⟩ := List.head?_eq_some_iff.mp root
  obtain ⟨U,rfl⟩ := List.head?_eq_some_iff.mp
    ((CubicTrap.Alternating.first_uses (List.nodup_cons.mp nd).1).mp (uses_symm both.1))
  obtain ⟨T,rfl⟩ := CubicTrap.PentagonFactor.ShieldEndpoint.follows [] U nd both.2 bz
  have pv : Pivot (withoutEdge e f z) (b::c::z::T) (g.mate c) c z ([b]++c::(z::T).reverse) :=
    ⟨tip,enter,[b],T,rfl,rfl⟩
  exact ⟨_,.tail .refl pv.move,pv.last⟩

private theorem untouched_first [DecidableEq α] {A Q : List α} {f z : α} (out : f∉A) (run : Rooted e A Q) :
    Rooted (withoutEdge e f z) A Q := by
  induction run with
  | refl => exact .refl
  | @tail X Y prev step ih =>
    have avoid : ¬Uses Y f z := fun u => out ((reach_perm (Rooted.reach (prev.tail step))).mem_iff.mp (uses_mem u))
    rcases CubicTrap.PentagonFactor.protected_right step avoid with eqv|ok
    · exact eqv ▸ ih
    · exact ih.tail ok

/-- The whole outer pentagon belongs to the arm rooted at its closing
port. Removing the mate block from both eligible regions then yields
a repair, an exterior contact, or a pair of disjoint quotient cycles. -/
theorem anchored_pair_or_repair [Finite ι] [DecidableEq α] (G : SimpleGraph α)
    (g : Frame α ι e) (simple : g.simplePorts) (rep : ∀x y,e x y=true ↔ G.Adj x y)
    (H D : Rim e g.mate) {h : α} {i : Fin 5} (center : g.mate (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : g.mate (H.f i)=D.f 2) (L R : List α) {r : α}
    (first : L.getLast?=some (D.f 0)) (root : R.head?=some r) (long : 2≤R.length)
    (nd : (L.reverse++D.f 1::D.f 2::D.f 3::D.f 4::R).Nodup)
    (leg : EdgeChain e (L.reverse++D.f 1::D.f 2::D.f 3::D.f 4::R))
    (span : ∀v,v∈L.reverse++D.f 1::D.f 2::D.f 3::D.f 4::R ↔ v≠h)
    (safe : ¬Uses (L.reverse++D.f 1::D.f 2::D.f 3::D.f 4::R) (H.f i) (D.f 2))
    (apart : H.f i∉D.f 4::D.f 3::D.f 2::D.f 1::L)
    (away : g.block r≠g.block (g.mate (D.f 3)))
    (missL : ∃v,g.block v=g.block (g.mate (D.f 3)) ∧ v∉D.f 4::D.f 3::D.f 2::D.f 1::L)
    (missR : ∃v,g.block v=g.block (g.mate (D.f 3)) ∧ v∉R) :
    let W := D.f 4::D.f 3::D.f 2::D.f 1::L
    let m := g.mate (D.f 3)
    HoleSubdivision.HoleGraph.ExchangeRepair G h 2 (L.reverse++D.f 1::D.f 2::D.f 3::D.f 4::R) ∨
      UsableGrowth g (D.f 3) W ∨ UsableGrowth g (D.f 3) R ∨ HasCyclePair g.quotientGraph
        (denseComplement g W (D.f 4) {g.block m} ∪ denseComplement g R r {g.block m}) := by
  classical
  let W := D.f 4::D.f 3::D.f 2::D.f 1::L
  let c := D.f 3
  let m := g.mate c
  let k := withoutEdge e (H.f i) (D.f 2)
  have form : W.reverse++R=L.reverse++D.f 1::D.f 2::D.f 3::D.f 4::R := by simp [W,List.append_assoc]
  have wn : W.Nodup := List.nodup_reverse.mp (show (W.reverse++R).Nodup from form.symm ▸ nd).of_append_left
  have lw : EdgeChain e W := (List.chain'_reverse.mp (List.chain'_append.mp (show EdgeChain e (W.reverse++R)
      from form.symm ▸ leg)).1).imp (fun _ _ hxy=>g.symm _ _ hxy)
  have row := CubicTrap.PentagonFactor.rim_blocks g D
  have side (j : Fin 5) : D.f j≠m := fun eqv=>g.outside c
    ((congrArg g.block eqv.symm).trans ((row j).trans (row 3).symm))
  have cw : ¬Uses W c m := by
    intro used
    rcases (CubicTrap.Alternating.split_uses [D.f 4] (D.f 2::D.f 1::L) c m wn).mp used with u|u
    · exact side 4 (Option.some.inj u)
    · exact side 2 (Option.some.inj u)
  have cr : ¬Uses R c m := fun used=>(List.nodup_append.mp (form.symm ▸ nd)).2.2
    (List.mem_reverse.mpr (by simp [W,c])) (uses_mem used)
  have rootW : g.block (D.f 4)≠g.block m := fun eqv=>g.outside c
    (eqv.symm.trans ((row 4).trans (row 3).symm))
  have cfar : g.block c=g.block (D.f 2) := (row 3).trans (row 2).symm
  have innerAway : c≠H.f i := fun eqv=>g.outside (H.f i) ((congrArg g.block outer).trans
    (cfar.symm.trans (congrArg g.block eqv)))
  have live : m≠h := by
    intro eqv
    have eqc : c=H.f 0 := g.invol.injective (eqv.trans center.symm)
    exact g.outside (H.f i) ((congrArg g.block outer).trans (cfar.symm.trans
       ((congrArg g.block eqc).trans (CubicTrap.PentagonFactor.rim_blocks g H i).symm)))
  have diff {j t : Fin 5} (n : j≠t) : D.f j≠D.f t := fun h=>n (D.f.injective h)
  have enter : k m c=true := by
    simp only [k,withoutEdge,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨(g.adj ..).mpr (.inl (g.invol c).symm),fun eqv=>(Sym2.eq_iff.mp eqv).elim
      (fun q=>innerAway q.1) (fun q=>diff (by decide : (3:Fin 5)≠2) q.1)⟩
  by_cases packed : HasCyclePair g.quotientGraph
      (denseComplement g W (D.f 4) {g.block m} ∪ denseComplement g R r {g.block m})
  · exact .inr (.inr (.inr packed))
  rcases opposite_mate_separator g simple W [] R (c:=c) (h:=h) rfl root cw cr live
    (by simpa [form] using nd) (by simpa [form] using leg)
    (fun v vh=>by simpa [form] using (span v).mpr vh)
    (by simp [W]) long rootW away missL missR packed with grow|grow|⟨A,run,hit⟩|⟨A,run,hit⟩
  · exact .inr (.inl grow)
  · exact .inr (.inr (.inl grow))
  · left
    have perm := reach_perm run.ordinary.reach
    obtain ⟨V,turn,tip⟩ := anchored_turn g (perm.nodup_iff.mpr wn) (reach_path g.symm lw run.ordinary.reach)
      (run.ordinary.head.trans (show W.head?=some (D.f 4) from rfl)) hit
      (perm.mem_iff.mpr (by simp [W,c])) (diff (by decide : (4:Fin 5)≠3)) (diff (by decide : (4:Fin 5)≠2))
      (CubicTrap.PentagonFactor.ShieldRoot.safe run cw) (by
        intro x adj
        rcases (D.adj 3 x).mp adj with left|right|mt
        · exact .inr (.inl left)
        · exact .inl right
        · exact .inr (.inr mt)) enter
    have total : Rooted k W V := (untouched_first apart run.ordinary).trans turn
    have lift : Reach k (W.reverse++R) (V.reverse++R) := by
      simpa using CubicTrap.PentagonFactor.flip_reach (rooted_prefix R.reverse total).reach
    have vn : V.reverse≠[] := by simpa using (show V≠[] by rintro rfl; cases tip)
    have endV : (V.reverse++R).head?=some (D.f 2) := (List.head?_append_of_ne_nil _ vn).trans (by simpa using tip)
    exact ShieldEndpoint.reached_outer_completes G g rep H center far nd leg span (outer.symm ▸ safe)
      (form ▸ outer.symm ▸ lift) (.inl (outer.symm ▸ endV))
  · exact .inl (adverse_mate_repairs G g rep H rfl outer center far L R first cfar
      (diff (by decide : (3:Fin 5)≠2)) ((D.adj 4 _).mpr (.inr (.inl rfl))) (row 4).symm nd leg span safe
      (.inr ⟨A,run.ordinary,hit⟩))

end CubicTrap.PentagonFactor.ShieldPort
#print axioms CubicTrap.PentagonFactor.ShieldPort.opposite_mate_exposure
#print axioms CubicTrap.PentagonFactor.ShieldPort.opposite_mate_separator
#print axioms CubicTrap.PentagonFactor.ShieldPort.adverse_mate_repairs
#print axioms CubicTrap.PentagonFactor.ShieldPort.anchored_pair_or_repair
