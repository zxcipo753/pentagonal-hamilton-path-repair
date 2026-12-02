import AdverseBranchCycle
namespace CubicTrap.PentagonFactor.ShieldPort
open Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
open private CubicTrap.PentagonFactor.rim_surject from PuncturedDensity
open private CubicTrap.Alternating.pair_mem from LadderLocal
open private CubicTrap.PentEscape.listing from PentEscapeFrame
open private CubicTrap.PentagonFactor.forced_two CubicTrap.PentagonFactor.impossible_end from PentSaturation
variable {α ι : Type} {e : α → α → Bool}

/-- For a path ending in the pentagon of the hole, the two rim neighbours of
the hole and the far port distinct from the tip use their matching edges. -/
theorem hole_terminal_ports (g : Frame α ι e) {Q : List α} {r h z : α}
    (nd : Q.Nodup) (legal : EdgeChain e Q) (root : Q.head?=some r) (tip : Q.getLast?=some z)
    (outside : g.block r≠g.block h) (same : g.block z=g.block h) (absent : h∉Q)
    (all : ∀x,g.block x=g.block h → x≠h → x∈Q) (no : e z h≠true) :
    (z=(frameRim g h).f 2 ∨ z=(frameRim g h).f 3) ∧
      ¬Uses Q z (g.mate z) ∧ ¬Uses Q ((frameRim g h).f 2) ((frameRim g h).f 3) ∧
      ∀x,g.block x=g.block h → x≠h → x≠z → Uses Q x (g.mate x) := by
  let B := frameRim g h
  have zero : B.f 0=h := by simp [B,frameRim,CubicTrap.PentEscape.listing]
  have row (i : Fin 5) : g.block (B.f i)=g.block h :=
    (CubicTrap.PentagonFactor.rim_blocks g B i).trans (congrArg g.block zero)
  obtain ⟨i,ix⟩ := CubicTrap.PentagonFactor.rim_surject g B (same.trans (row 0).symm)
  have diff {j k : Fin 5} (d : j≠k) : B.f j≠B.f k := fun eqv=>d (B.f.injective eqv)
  have present (j : Fin 5) (d : j≠0) : B.f j∈Q := all _ (row j) (fun eqv=>diff d (eqv.trans zero.symm))
  have internal (j : Fin 5) (d : j≠i) : ¬IsEnd Q (B.f j) := by
    rintro (hd|tl)
    · exact outside ((congrArg g.block (Option.some.inj (root.symm.trans hd))).trans (row j))
    · exact diff d ((Option.some.inj (tl.symm.trans tip)).trans ix.symm)
  have far : i=2 ∨ i=3 := by
    fin_cases i
    · exact (absent (zero ▸ ix.symm ▸ List.mem_of_getLast? tip)).elim
    · exact (no (ix ▸ zero ▸ (B.adj 1 _).mpr (.inl rfl))).elim
    · exact .inl rfl
    · exact .inr rfl
    · exact (no (ix ▸ zero ▸ (B.adj 4 _).mpr (.inr (.inl rfl)))).elim
  have oneInt : (1:Fin 5)≠i := by rcases far with rfl|rfl <;> decide
  have fourInt : (4:Fin 5)≠i := by rcases far with rfl|rfl <;> decide
  have one := CubicTrap.PentagonFactor.forced_two (a:=B.f 2) (b:=g.mate (B.f 1)) nd
    (present 1 (by decide)) (internal 1 oneInt) (by
      intro x use
      rcases (B.adj 1 x).mp (uses_legal g.symm legal use) with eqv|eqv|eqv
      · exact (absent (zero ▸ eqv ▸ uses_mem_right use)).elim
      · exact .inl eqv
      · exact .inr eqv)
  have four := CubicTrap.PentagonFactor.forced_two (a:=B.f 3) (b:=g.mate (B.f 4)) nd
    (present 4 (by decide)) (internal 4 fourInt) (by
      intro x use
      rcases (B.adj 4 x).mp (uses_legal g.symm legal use) with eqv|eqv|eqv
      · exact .inl eqv
      · exact (absent (zero ▸ eqv ▸ uses_mem_right use)).elim
      · exact .inr eqv)
  have avoid23 : ¬Uses Q (B.f 2) (B.f 3) := by
    intro used
    rcases far with rfl|rfl
    · exact CubicTrap.PentagonFactor.impossible_end nd (diff (by decide : (1:Fin 5)≠3))
        (uses_symm one.1) used (.inr (ix.symm ▸ tip))
    · exact CubicTrap.PentagonFactor.impossible_end nd (diff (by decide : (4:Fin 5)≠2))
        (uses_symm four.1) (uses_symm used) (.inr (ix.symm ▸ tip))
  rcases far with rfl|rfl
  · have other : Uses Q (B.f 3) (g.mate (B.f 3)) := by
      apply (CubicTrap.PentagonFactor.forced_two (a:=B.f 4) (b:=g.mate (B.f 3)) nd
        (present 3 (by decide)) (internal 3 (by decide)) ?_).2
      intro x use
      rcases (B.adj 3 x).mp (uses_legal g.symm legal use) with eqv|eqv|eqv
      · exact (avoid23 (uses_symm (eqv ▸ use))).elim
      · exact .inl eqv
      · exact .inr eqv

    refine ⟨Or.inl ix.symm,?_,avoid23,?_⟩
    · intro used
      apply CubicTrap.PentagonFactor.impossible_end nd (a:=B.f 1) (b:=g.mate z) _ _ used (.inr tip)
      · intro eqv
        exact g.outside z ((congrArg g.block eqv.symm).trans ((row 1).trans same.symm))
      · exact ix ▸ uses_symm one.1
    · intro x xb xh xz
      obtain ⟨k,rfl⟩ := CubicTrap.PentagonFactor.rim_surject g B (xb.trans (row 0).symm)
      fin_cases k <;> first | exact one.2 | exact four.2 | exact other | exact (xh zero).elim | exact (xz ix).elim
  · have other : Uses Q (B.f 2) (g.mate (B.f 2)) := by
      apply (CubicTrap.PentagonFactor.forced_two (a:=B.f 1) (b:=g.mate (B.f 2)) nd
        (present 2 (by decide)) (internal 2 (by decide)) ?_).2
      intro x use
      rcases (B.adj 2 x).mp (uses_legal g.symm legal use) with eqv|eqv|eqv
      · exact .inl eqv
      · exact (avoid23 (eqv ▸ use)).elim
      · exact .inr eqv

    refine ⟨Or.inr ix.symm,?_,avoid23,?_⟩
    · intro used
      apply CubicTrap.PentagonFactor.impossible_end nd (a:=B.f 4) (b:=g.mate z) _ _ used (.inr tip)
      · intro eqv
        exact g.outside z ((congrArg g.block eqv.symm).trans ((row 4).trans same.symm))
      · exact ix ▸ uses_symm four.1
    · intro x xb xh xz
      obtain ⟨k,rfl⟩ := CubicTrap.PentagonFactor.rim_surject g B (xb.trans (row 0).symm)
      fin_cases k <;> first | exact one.2 | exact four.2 | exact other | exact (xh zero).elim | exact (xz ix).elim

/-- All four nonhole ports have resident mates in any trapped order with a
tip in the punctured pentagon, including the tip's own unused matching edge. -/
theorem punctured_four_residents (g : Frame α ι e) {A Q : List α} {r h z f : α}
    (nd : A.Nodup) (law : EdgeChain e A) (root : A.head?=some r)
    (run : ShieldRoot g f A Q) (tip : Q.getLast?=some z)
    (outside : g.block r≠g.block h) (same : g.block z=g.block h) (absent : h∉A)
    (all : ∀x,g.block x=g.block h → x≠h → x∈A) (stuck : ¬UsableGrowth g f A)
    (unmarked : s(z,g.mate z)≠s(f,g.mate f)) :
    ∀x,g.block x=g.block h → x≠h → g.mate x∈A := by
  have perm := reach_perm run.ordinary.reach
  have no : e z h≠true := fun sees=>stuck ⟨Q,z,h,run,tip,absent,sees,same_block_unmarked g same⟩
  have heavy := (hole_terminal_ports g (perm.nodup_iff.mpr nd) (reach_path g.symm law run.ordinary.reach)
    (run.ordinary.head.trans root) tip outside same (fun mem=>absent (perm.mem_iff.mp mem))
    (fun x xb xh=>perm.mem_iff.mpr (all x xb xh)) no).2.2.2
  intro x xb xh
  by_cases eqv : x=z
  · subst x
    exact Classical.byContradiction (fun away=>stuck ⟨Q,z,g.mate z,run,tip,away,
      (g.adj ..).mpr (.inl rfl),unmarked⟩)
  · exact perm.mem_iff.mp (uses_mem_right (heavy x xb xh eqv))

/-- The two matching edges at distance two from the hole both give actual
one-step departures from any trapped tip ordering in the hole pentagon. -/
theorem punctured_far_departures (g : Frame α ι e) {A Q : List α} {r h z f : α}
    (nd : A.Nodup) (law : EdgeChain e A) (root : A.head?=some r)
    (run : ShieldRoot g f A Q) (tip : Q.getLast?=some z)
    (outside : g.block r≠g.block h) (same : g.block z=g.block h) (absent : h∉A)
    (all : ∀x,g.block x=g.block h → x≠h → x∈A) (stuck : ¬UsableGrowth g f A)
    (shield : g.mate f∉A) (unmarked : s(z,g.mate z)≠s(f,g.mate f)) :
    ∀j : Fin 5,j=2 ∨ j=3 →
      ∃U u,U∈rightMoves e Q ∧ ShieldRoot g f A U ∧ U.getLast?=some u ∧
        g.block u=g.block (g.mate ((frameRim g h).f j)) := by
  let B := frameRim g h
  have zero : B.f 0=h := by simp [B,frameRim,CubicTrap.PentEscape.listing]
  have row (j : Fin 5) : g.block (B.f j)=g.block h :=
    (CubicTrap.PentagonFactor.rim_blocks g B j).trans (congrArg g.block zero)
  have perm := reach_perm run.ordinary.reach
  have legal := reach_path g.symm law run.ordinary.reach
  have no : e z h≠true := fun sees=>stuck ⟨Q,z,h,run,tip,absent,sees,same_block_unmarked g same⟩
  obtain ⟨far,unused,apart,_⟩ := hole_terminal_ports g (perm.nodup_iff.mpr nd) legal
    (run.ordinary.head.trans root) tip outside same (fun mem=>absent (perm.mem_iff.mp mem))
    (fun x xb xh=>perm.mem_iff.mpr (all x xb xh)) no
  have inside := punctured_four_residents g nd law root run tip outside same absent all stuck unmarked
  have lift {U} (mv : U∈rightMoves e Q) : ShieldRoot g f A U :=
    run.tail ⟨mv,fun use=>shield ((reach_perm (Rooted.reach (run.ordinary.tail mv))).mem_iff.mp (uses_mem_right use))⟩
  have adjacent {x y : α} {U} (pv : RootMoves.Pivot e Q z x y U) : Uses Q x y := by
    obtain ⟨_,_,l,t,form,_⟩ := pv
    exact form ▸ CubicTrap.Alternating.pair_mem l x y t
  have own {j : Fin 5} (loc : z=B.f j) :
      ∃U u,U∈rightMoves e Q ∧ ShieldRoot g f A U ∧ U.getLast?=some u ∧
        g.block u=g.block (g.mate (B.f j)) := by
    have live : z≠h := fun eqv=>absent (eqv ▸ perm.mem_iff.mp (List.mem_of_getLast? tip))
    have port := perm.mem_iff.mpr (inside z same live)
    obtain ⟨y,U,pv⟩ := RootMoves.pivot_at tip port (fun eqv=>g.outside z (congrArg g.block eqv))
      ((g.adj ..).mpr (.inl rfl))
    refine ⟨U,y,pv.move,lift pv.move,pv.last,?_⟩
    rcases (g.adj _ _).mp (uses_legal g.symm legal (adjacent pv)) with out|rim
    · have eqv : y=z := out.trans (g.invol z)
      have uy : Uses Q (g.mate z) y := adjacent pv
      rw [eqv] at uy
      exact (unused (uses_symm uy)).elim
    · exact rim.1.symm.trans (congrArg (fun a=>g.block (g.mate a)) loc)
  have other {j k n : Fin 5} (jk : k≠j) (loc : z=B.f j) (near : e z (B.f k)=true)
      (live : B.f k≠h) (target : ∀x,e (B.f k) x=true → x=B.f j ∨ x=B.f n ∨ x=g.mate (B.f k))
      (bad : ¬Uses Q (B.f k) (B.f j)) (touch : e (B.f n) h=true) :
      ∃U u,U∈rightMoves e Q ∧ ShieldRoot g f A U ∧ U.getLast?=some u ∧
        g.block u=g.block (g.mate (B.f k)) := by
    obtain ⟨u,U,pv⟩ := RootMoves.pivot_at tip (perm.mem_iff.mpr (all _ (row k) live))
      (fun eqv=>jk (B.f.injective (eqv.trans loc))) near
    obtain eqv|eqv|eqv := target u (uses_legal g.symm legal (adjacent pv))
    · exact (bad (eqv ▸ adjacent pv)).elim
    · exact (stuck ⟨U,u,h,lift pv.move,pv.last,absent,eqv.symm ▸ touch,
        same_block_unmarked g ((congrArg g.block eqv).trans (row n))⟩).elim
    · exact ⟨U,u,pv.move,lift pv.move,pv.last,congrArg g.block eqv⟩
  have live (k : Fin 5) (nz : k≠0) : B.f k≠h := fun eqv=>nz (B.f.injective (eqv.trans zero.symm))
  intro j jj
  rcases far with z2|z3 <;> rcases jj with rfl|rfl
  · exact own z2
  · apply other (j:=2) (n:=4) (by decide) z2
      (z2.symm ▸ (B.adj ..).mpr (.inr (.inl rfl))) (live _ (by decide))
      (fun _ adj=>(B.adj 3 _).mp adj) (fun used=>apart (uses_symm used))
    exact zero ▸ (B.adj ..).mpr (.inr (.inl rfl))
  · apply other (j:=3) (n:=1) (by decide) z3
      (z3.symm ▸ (B.adj ..).mpr (.inl rfl)) (live _ (by decide))
      (fun _ adj=>by
        rcases (B.adj 2 _).mp adj with aa|aa|aa
        · exact .inr (.inl aa)
        · exact .inl aa
        · exact .inr (.inr aa)) apart
    exact zero ▸ (B.adj ..).mpr (.inl rfl)
  · exact own z3

/-- If the punctured hole pentagon is reached in an adverse tail, every
nonhole port has its mate in the rooted suffix, and each far port leads
to an attained block. The two departures are available from the same order. -/
theorem adverse_hole_contacts [DecidableEq α] [Finite ι] (G : SimpleGraph α)
    (g : Frame α ι e) (simple : g.simplePorts) (rep : ∀x y,e x y=true ↔ G.Adj x y)
    (H D : Rim e g.mate) {h : α} {i : Fin 5} (center : g.mate (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : g.mate (H.f i)=D.f 2) (K R : List α)
    (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) (nz : R≠[]) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    let A := D.f 4::R
    P.Nodup → EdgeChain e P → (∀v,v∈P ↔ v≠h) → ¬Uses P (H.f i) (g.mate (H.f i)) →
    ¬HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P → g.block h∈shieldBlocks g (H.f i) A →
      (∀x,g.block x=g.block h → x≠h → g.mate x∈A) ∧
      ∀j : Fin 5,j=2 ∨ j=3 → g.block (g.mate ((frameRim g h).f j))∈shieldBlocks g (H.f i) A := by
  intro P A nd law span safe bad hit
  let L := K++[D.f 2,D.f 3]
  have form : L++A=P := by simp [P,A,L,List.append_assoc]
  have nt := (List.nodup_append.mp (form.symm ▸ nd)).2.1
  have lt := (List.chain'_append.mp (form.symm ▸ law)).2.1
  have nh : h∉A := fun mem=>(span h).mp (form ▸ List.mem_append_right L mem) rfl
  have shield : g.mate (H.f i)∉A := fun mem=>(List.nodup_append.mp (form.symm ▸ nd)).2.2
    (show D.f 2∈L by simp [L]) (outer ▸ mem)
  obtain ⟨stuck,whole,_,_⟩ := adverse_tail_core G g simple rep H D center far outer K R
    head last nz nd law span safe bad
  obtain ⟨off,full⟩ := whole _ hit
  obtain ⟨Q,z,run,tip,loc⟩ := hit
  have out : g.block (D.f 4)≠g.block h := fun eqv=>off (eqv.symm.trans (CubicTrap.PentagonFactor.rim_blocks g D 4))
  have all (x) (xb : g.block x=g.block h) (xh : x≠h) : x∈A := List.mem_cons_of_mem _ (full x xb xh)
  have clean : s(z,g.mate z)≠s(H.f i,g.mate (H.f i)) := by
    intro eqv
    rcases Sym2.eq_iff.mp eqv with aa|aa
    · exact g.outside (H.f 0) ((congrArg g.block center).trans (loc.symm.trans
        ((congrArg g.block aa.1).trans (CubicTrap.PentagonFactor.rim_blocks g H i))))
    · exact shield (aa.1 ▸ (reach_perm run.ordinary.reach).mem_iff.mp (List.mem_of_getLast? tip))
  refine ⟨punctured_four_residents g nt lt rfl run tip out loc nh all stuck clean,?_⟩
  intro j farj
  obtain ⟨U,u,_,access,lu,atb⟩ := punctured_far_departures g nt lt rfl run tip out loc nh
    all stuck shield clean j farj
  exact ⟨U,u,access,lu,atb⟩

end CubicTrap.PentagonFactor.ShieldPort
#print axioms CubicTrap.PentagonFactor.ShieldPort.punctured_four_residents
#print axioms CubicTrap.PentagonFactor.ShieldPort.adverse_hole_contacts
