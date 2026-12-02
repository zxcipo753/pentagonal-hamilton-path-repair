import CycleRankObstruction
import AdverseLocalGain

namespace CubicTrap.PentagonFactor.ShieldPort
open Posa PosaExchange SharpRepair Alternating PentEscape RootMoves
open private CubicTrap.PentagonFactor.shield_lift_missing from SquareRouteDisagreement
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
open private CubicTrap.Alternating.split_uses from LadderDegree
open private CubicTrap.SwitchGeometry.pivot_used from SwitchSimulation
open private CubicTrap.PentagonFactor.pivot_adds from MateHolePorts
variable {α ι : Type} {e : α → α → Bool}

/-- The three interior ports of an oriented five-vertex rim interval. -/
def interior (B : Rim e m) (j : Fin 3) := B.f (![1,2,3] j)

/-- The full physical order after the entering rotation and, at the third
interior port, the turn over the unused edge joining the ends of the rim.
The formula records the orientation of every unvisited block in the suffix. -/
def intervalTransferOrder (B : Rim e m) (L R : List α) (j : Fin 3) : List α :=
  ![((L++[B.f 0])++[B.f 1]++(B.f 4::R).reverse)++[B.f 3,B.f 2],
    ((L++[B.f 0,B.f 1])++[B.f 2]++R.reverse)++[B.f 4,B.f 3],
    (L++[B.f 0,B.f 4]++R++[B.f 3])++[B.f 2,B.f 1]] j

/-- A rotation entering a whole rim interval from its matching partner
exposes the next interior port in cyclic order. At the third port it takes
a second rotation, about the first vertex of the interval. The exposed tip
is joined to its predecessor by another rim edge. -/
theorem oriented_interval_transfer (g : Frame α ι e) (B : Rim e g.mate)
    (L R : List α) {Q : List α} (form : Q=L++B.f 0::B.f 1::B.f 2::B.f 3::B.f 4::R)
    (j : Fin 3) (tip : Q.getLast?=some (g.mate (interior B j))) :
    let U := intervalTransferOrder B L R j
    Rooted e Q U ∧ Rotations e (if j=2 then 2 else 1) Q U ∧
      ∃ A z, U=A++[z,interior B (j+1)] ∧ g.block z=g.block (B.f 0) := by
  have ed (i : Fin 5) : e (g.mate (B.f i)) (B.f i)=true :=
    g.symm _ _ ((g.adj _ _).mpr (.inl rfl))
  have direct {X : List α} {a b c d : α} (t : Q.getLast?=some a)
      (h : e a b=true) (T : List α) (pre : Q=X++b::c::d::T) :
      Rooted e Q ((X++[b]++T.reverse)++[d,c]) ∧
      Rotations e 1 Q ((X++[b]++T.reverse)++[d,c]) := by
    have pv : Pivot e Q a b c ((X++[b]++T.reverse)++[d,c]) :=
      ⟨t,h,X,d::T,pre,by simp [List.append_assoc]⟩
    exact ⟨(.refl : Rooted e Q Q).tail pv.move, .right .start pv.move⟩
  fin_cases j
  · let X := L++[B.f 0]
    have turns := direct (X:=X) tip (ed 1) (B.f 4::R) (by simpa [X] using form)
    refine ⟨turns.1,turns.2,_,B.f 3,rfl,?_⟩
    exact CubicTrap.PentagonFactor.rim_blocks g B 3
  · let X := L++[B.f 0,B.f 1]
    have turns := direct (X:=X) tip (ed 2) R (by simpa [X] using form)
    refine ⟨turns.1,turns.2,_,B.f 4,rfl,?_⟩
    exact CubicTrap.PentagonFactor.rim_blocks g B 4
  · let X := L++[B.f 0,B.f 1,B.f 2]
    let V := X++[B.f 3]++R.reverse++[B.f 4]
    have pv : Pivot e Q (g.mate (B.f 3)) (B.f 3) (B.f 4) V :=
      ⟨tip,ed 3,X,R,by simpa [X] using form,by simp [V,List.append_assoc]⟩
    let W := (L++[B.f 0,B.f 4]++R++[B.f 3])++[B.f 2,B.f 1]
    have back : e (B.f 4) (B.f 0)=true := (B.adj 4 _).mpr (.inr (.inl rfl))
    have qv : Pivot e V (B.f 4) (B.f 0) (B.f 1) W :=
      ⟨pv.last,back,L,[B.f 2,B.f 3]++R.reverse++[B.f 4],by simp [V,X,List.append_assoc],
        by simp [W,List.append_assoc]⟩
    exact ⟨((.refl : Rooted e Q Q).tail pv.move).tail qv.move,.right (.right .start pv.move) qv.move,
      _,B.f 2,rfl,
      CubicTrap.PentagonFactor.rim_blocks g B 2⟩

/-- The next interior port's matching partner is a forced attained block.
This uses the actual left-to-right order of the five vertices in the path. -/
theorem oriented_interval_destination (g : Frame α ι e) (B : Rim e g.mate)
    {A Q : List α} {f : α} (nd : A.Nodup) (law : EdgeChain e A)
    (absent : g.mate f∉A) (stuck : ¬UsableGrowth g f A) (run : ShieldRoot g f A Q)
    (off : g.block (B.f 0)≠g.block f) (L R : List α)
    (form : Q=L++B.f 0::B.f 1::B.f 2::B.f 3::B.f 4::R) (j : Fin 3)
    (tip : Q.getLast?=some (g.mate (interior B j))) :
    g.block (g.mate (interior B (j+1))) ∈ shieldBlocks g f A := by
  classical
  let x := interior B (j+1)
  let V := intervalTransferOrder B L R j
  obtain ⟨trace,_,J,y,split,atY⟩ := oriented_interval_transfer g B L R form j tip
  change V=J++[y,x] at split
  have rt := CubicTrap.PentagonFactor.shield_lift_missing (g:=g) (f:=f) absent (run.ordinary.trans trace)
  have pos : V.getLast?=some x := by rw [split]; simp [x]
  have pm := reach_perm rt.ordinary.reach
  have atX : g.block x=g.block (B.f 0) := CubicTrap.PentagonFactor.rim_blocks g B _
  have unused : ¬Uses V x (g.mate x) := by
    intro used
    have rep : V=(J++[y])++[x] := by simpa [x] using split
    have inc := (CubicTrap.Alternating.split_uses (J++[y]) [] x (g.mate x)
      (rep ▸ pm.nodup_iff.mpr nd)).mp (rep ▸ used)
    have same : y=g.mate x := by simpa using inc
    exact g.outside x ((congrArg g.block same.symm).trans (atY.trans atX.symm))
  have edge : e x (g.mate x)=true := (g.adj _ _).mpr (.inl rfl)
  have live : g.mate x∈A := by
    by_contra miss
    apply stuck ⟨V,x,g.mate x,rt,pos,miss,edge,?_⟩
    intro eqv
    rcases Sym2.eq_iff.mp eqv with eqv|eqv
    · exact off (atX.symm.trans (congrArg g.block eqv.1))
    · exact absent (eqv.1 ▸ pm.mem_iff.mp (List.mem_of_getLast? pos))
  obtain ⟨t,U,pv⟩ := pivot_at pos (pm.mem_iff.mpr live) (fun h=>g.outside _ (congrArg g.block h)) edge
  have actual : x≠t := by
    rintro rfl
    exact unused (uses_symm (CubicTrap.SwitchGeometry.pivot_used pv))
  have gain := CubicTrap.PentagonFactor.pivot_adds g (pm.nodup_iff.mpr nd)
    (reach_path g.symm law rt.ordinary.reach) pv actual
  have cross : Cross g V U x := ⟨pv.move,.inl gain⟩
  refine ⟨U,t,CubicTrap.PentagonFactor.shield_lift_missing absent (rt.ordinary.tail pv.move),pv.last,?_⟩
  simpa [pv.last] using (cross_blocks cross).2

/-- On a quotient cycle with just two attained exits at the target
block, entering an oriented full interval through one side determines the
actual vertex of its other side. The successor is taken among the three
interior vertices of the interval. -/
theorem oriented_interval_other_side (g : Frame α ι e) (simple : g.simplePorts) (B : Rim e g.mate)
    {A Q : List α} {f v : α} (nd : A.Nodup) (law : EdgeChain e A) (absent : g.mate f∉A)
    (stuck : ¬UsableGrowth g f A) (run : ShieldRoot g f A Q) (off : g.block (B.f 0)≠g.block f)
    (L R : List α) (form : Q=L++B.f 0::B.f 1::B.f 2::B.f 3::B.f 4::R) (j : Fin 3)
    (tip : Q.getLast?=some (g.mate (interior B j))) (side : g.block v=g.block (B.f 0))
    (two : ∀w∈shieldBlocks g f A, g.quotientGraph.Adj (g.block (B.f 0)) w →
      w=g.block (g.mate (interior B j)) ∨ w=g.block (g.mate v)) :
    interior B (j+1)=v := by
  have row (t : Fin 3) : g.block (interior B t)=g.block (B.f 0) :=
    CubicTrap.PentagonFactor.rim_blocks g B _
  have dest := oriented_interval_destination g B nd law absent stuck run off L R form j tip
  obtain back|next := two _ dest ⟨interior B (j+1),row _,rfl⟩
  · have eqv := simple _ _ ((row (j+1)).trans (row j).symm) back
    have eqp := B.f.injective eqv
    fin_cases j <;> contradiction
  · exact simple _ _ ((row _).trans side.symm) next

/-- With two attained exits, the ordered triple of interior ports cannot
be reversed at the same physical arrival. This applies to any two reachable
orders, even if the intervening excursions leave the target block. -/
theorem opposite_interval_orders_force_growth (g : Frame α ι e) (simple : g.simplePorts)
    (B C : Rim e g.mate) {A Q U : List α} {f v : α}
    (nd : A.Nodup) (law : EdgeChain e A) (absent : g.mate f∉A)
    (rq : ShieldRoot g f A Q) (ru : ShieldRoot g f A U)
    (off : g.block (B.f 0)≠g.block f)
    (L R L' R' : List α) (form : Q=L++B.f 0::B.f 1::B.f 2::B.f 3::B.f 4::R)
    (form' : U=L'++C.f 0::C.f 1::C.f 2::C.f 3::C.f 4::R') (j k : Fin 3)
    (tip : Q.getLast?=some (g.mate (interior B j))) (tip' : U.getLast?=some (g.mate (interior C k)))
    (enter : interior B j=interior C k) (disagree : interior B (j+1)≠interior C (k+1))
    (side : g.block v=g.block (B.f 0)) (two : ∀w∈shieldBlocks g f A,
      g.quotientGraph.Adj (g.block (B.f 0)) w →
      w=g.block (g.mate (interior B j)) ∨ w=g.block (g.mate v)) :
    UsableGrowth g f A := by
  by_contra stuck
  have row : g.block (C.f 0)=g.block (B.f 0) :=
    (CubicTrap.PentagonFactor.rim_blocks g C _).symm.trans
      ((congrArg g.block enter.symm).trans (CubicTrap.PentagonFactor.rim_blocks g B _))
  have x := oriented_interval_other_side g simple B nd law absent stuck rq off L R form j tip side two
  have y := oriented_interval_other_side g simple C nd law absent stuck ru (fun h=>off (row.symm.trans h))
    L' R' form' k tip' (side.trans row.symm) (by simpa only [row,←enter] using two)
  exact disagree (x.trans y.symm)

end CubicTrap.PentagonFactor.ShieldPort
#print axioms CubicTrap.PentagonFactor.ShieldPort.oriented_interval_transfer
#print axioms CubicTrap.PentagonFactor.ShieldPort.oriented_interval_destination
#print axioms CubicTrap.PentagonFactor.ShieldPort.oriented_interval_other_side
#print axioms CubicTrap.PentagonFactor.ShieldPort.opposite_interval_orders_force_growth
