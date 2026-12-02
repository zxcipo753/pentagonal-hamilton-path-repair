import PuncturedShieldPort
namespace CubicTrap.PentagonFactor.ShieldPort
open Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
open private CubicTrap.PentagonFactor.rim_surject from PuncturedDensity
open private CubicTrap.PentEscape.listing from PentEscapeFrame
open private CubicTrap.PentagonFactor.forced_two CubicTrap.PentagonFactor.impossible_end from PentSaturation
variable {α ι : Type} {e : α → α → Bool}

/-- A tip in the pentagon of an unavailable vertex either sees it or
forces three matching edges out of the pentagon. Consequently the
three matching partners all belong to the same rooted support. -/
theorem hole_tip_three_mates (g : Frame α ι e) {Q : List α} {r h z : α}
    (nd : Q.Nodup) (legal : EdgeChain e Q) (root : Q.head?=some r) (tip : Q.getLast?=some z)
    (outside : g.block r≠g.block h) (same : g.block z=g.block h) (absent : h∉Q)
    (all : ∀x,g.block x=g.block h → x≠h → x∈Q) (no : e z h≠true) :
    ∃F : Fin 3 ↪ α, ∀i,g.block (F i)=g.block h ∧ g.mate (F i)∈Q := by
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
  have triple {t : Fin 5} (td : t=2 ∨ t=3) (mt : Uses Q (B.f t) (g.mate (B.f t))) :
      ∃F : Fin 3 ↪ α, ∀j,g.block (F j)=g.block h ∧ g.mate (F j)∈Q := by
    let u : Fin 3 → Fin 5 := ![1,4,t]
    have inj : Function.Injective u := by rcases td with rfl|rfl <;> decide
    refine ⟨⟨fun j=>B.f (u j),B.f.injective.comp inj⟩,fun j=>⟨row _,?_⟩⟩
    fin_cases j
    · exact uses_mem_right one.2
    · exact uses_mem_right four.2
    · exact uses_mem_right mt
  rcases far with rfl|rfl
  · apply triple (t:=3) (.inr rfl)
    apply (CubicTrap.PentagonFactor.forced_two (a:=B.f 4) (b:=g.mate (B.f 3)) nd
      (present 3 (by decide)) (internal 3 (by decide)) ?_).2
    intro x use
    rcases (B.adj 3 x).mp (uses_legal g.symm legal use) with eqv|eqv|eqv
    · exact (avoid23 (uses_symm (eqv ▸ use))).elim
    · exact .inl eqv
    · exact .inr eqv
  · apply triple (t:=2) (.inl rfl)
    apply (CubicTrap.PentagonFactor.forced_two (a:=B.f 1) (b:=g.mate (B.f 2)) nd
      (present 2 (by decide)) (internal 2 (by decide)) ?_).2
    intro x use
    rcases (B.adj 2 x).mp (uses_legal g.symm legal use) with eqv|eqv|eqv
    · exact .inl eqv
    · exact (avoid23 (eqv ▸ use)).elim
    · exact .inr eqv

end CubicTrap.PentagonFactor.ShieldPort
#print axioms CubicTrap.PentagonFactor.ShieldPort.hole_tip_three_mates
