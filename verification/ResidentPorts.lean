import FourPortShieldArrival
import PaletteEnd

namespace CubicTrap.PentagonFactor.ShieldPort
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open private CubicTrap.PentEscape.Next from PentEscape
open private CubicTrap.PentEscape.listing from PentEscapeFrame
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
open private CubicTrap.PentagonFactor.forced_two CubicTrap.PentagonFactor.used_oriented
  CubicTrap.PentagonFactor.prior_edge CubicTrap.PentagonFactor.impossible_end from PentSaturation
open private CubicTrap.PentagonFactor.ShieldRoot.safe from ShieldDepartures
variable {α ι : Type} {e : α → α → Bool}

/-- The direction of an edge incident to the terminal vertex is forced. -/
private theorem next_into_last {P : List α} {x y : α} (nd : P.Nodup)
    (last : P.getLast?=some y) (use : Uses P x y) : CubicTrap.PentEscape.Next P x y := by
  rcases CubicTrap.PentagonFactor.used_oriented use with good|⟨L,R,rfl⟩
  · exact good
  · exfalso
    have tail : (x::R).getLast?=some y := by
      have last' : ((L++[y])++x::R).getLast?=some y := by simpa using last
      rwa [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x R)] at last'
    exact (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1 (List.mem_of_getLast? tail)

private theorem oriented_residents (g : Frame α ι e) (B : Rim e g.mate) {C Q : List α} {b : ι} {r f : α}
    (head : C.head?=some r) (nd : C.Nodup) (leg : EdgeChain e C) (safe : ¬Uses C f (g.mate f))
    (no : ¬UsableGrowth g f C) (arr : ShieldRoot g f C Q) (last : Q.getLast?=some (B.f 0))
    (row : ∀i,g.block (B.f i)=b) (nonroot : b≠g.block r) (left : b≠g.block f)
    (right : b≠g.block (g.mate f)) (full : ∀x,g.block x=b → x∈C)
    (unused : ¬Uses Q (B.f 0) (B.f 1)) :
    ∃F : Fin 3 ↪ α, ∀i, g.block (F i)=b ∧ g.mate (F i)∈C := by
  classical
  let M (i : Fin 5) := g.mate (B.f i)∈C
  have pm := reach_perm arr.ordinary.reach
  have nq := pm.nodup_iff.mpr nd
  have lq := reach_path g.symm leg arr.ordinary.reach
  have inside (i : Fin 5) (nz : i≠0) : ¬IsEnd Q (B.f i) := by
    rintro (atR|atZ)
    · exact nonroot ((row i).symm.trans (congrArg g.block (Option.some.inj (atR.symm.trans (arr.ordinary.head.trans head)))))
    · exact nz (B.f.injective (Option.some.inj (atZ.symm.trans last)))
  have both (i : Fin 5) (nz : i≠0) (absent : ¬M i) :
      Uses Q (B.f i) (B.f (i-1)) ∧ Uses Q (B.f i) (B.f (i+1)) := by
    refine CubicTrap.PentagonFactor.forced_two nq (pm.mem_iff.mpr (full _ (row i))) (inside i nz) ?_
    intro x use
    rcases (B.adj i x).mp (uses_legal g.symm lq use) with a|a|a
    · exact .inl a
    · exact .inr a
    · subst x
      exact (absent (pm.mem_iff.mp (uses_mem_right use))).elim
  have exposed {T : List α} {i : Fin 5} (run : ShieldRoot g f C T) (endAt : T.getLast?=some (B.f i)) : M i := by
    apply Classical.byContradiction
    intro out
    apply no ⟨T,B.f i,g.mate (B.f i),run,endAt,out,(g.adj _ _).mpr (.inl rfl),?_⟩
    intro eqv
    rcases Sym2.eq_iff.mp eqv with l|l
    · exact left ((row i).symm.trans (congrArg g.block l.1))
    · exact right ((row i).symm.trans (congrArg g.block l.1))
  have zero : M 0 := exposed arr last
  have one : M 1 := by
    apply Classical.byContradiction
    intro out
    exact unused (uses_symm (both 1 (by decide) out).1)
  have distinct {i j : Fin 5} (ne : i≠j) : B.f i≠B.f j := fun eqv=>ne (B.f.injective eqv)
  have extra : M 2 ∨ M 3 ∨ M 4 := by
    apply Classical.byContradiction
    intro out
    simp only [not_or] at out
    obtain ⟨a,b₂⟩ := both 2 (by decide) out.1
    obtain ⟨_,c⟩ := both 3 (by decide) out.2.1
    obtain ⟨_,d⟩ := both 4 (by decide) out.2.2
    have n₄ : CubicTrap.PentEscape.Next Q (B.f 4) (B.f 0) := next_into_last nq last d
    have n₃ := CubicTrap.PentagonFactor.prior_edge nq (distinct (by decide : (3:Fin 5)≠0)) (uses_symm c) n₄
    have n₂ := CubicTrap.PentagonFactor.prior_edge nq (distinct (by decide : (2:Fin 5)≠4)) (uses_symm b₂) n₃
    obtain ⟨L,R,shape⟩ := CubicTrap.PentagonFactor.prior_edge nq (distinct (by decide : (1:Fin 5)≠3)) a n₂
    let T := L++B.f 1::(B.f 2::R).reverse
    have pv : Pivot e Q (B.f 0) (B.f 1) (B.f 2) T :=
      ⟨last,(B.adj ..).mpr (.inr (.inl rfl)),L,R,shape,rfl⟩
    have clear := same_block_unmarked (f:=f) g ((row 0).trans (row 1).symm)
    exact out.1 (exposed (arr.tail ⟨pv.move,pv.keeps_absent (CubicTrap.PentagonFactor.ShieldRoot.safe arr safe)
      (fun eqv=>clear (Sym2.eq_swap.trans eqv.symm))⟩) pv.last)
  obtain ⟨j,d₀,d₁,yes⟩ : ∃j : Fin 5,j≠0 ∧ j≠1 ∧ M j := by
    rcases extra with x|x|x
    · exact ⟨2,by decide,by decide,x⟩
    · exact ⟨3,by decide,by decide,x⟩
    · exact ⟨4,by decide,by decide,x⟩
  let v : Fin 3 → Fin 5 := ![0,1,j]
  have inj : Function.Injective v := by intro i k eqv; fin_cases i <;> fin_cases k <;> simp_all [v]
  refine ⟨⟨fun k=>B.f (v k),B.f.injective.comp inj⟩,fun k=>⟨row _,?_⟩⟩
  fin_cases k <;> first | exact zero | exact one | exact yes

/-- Each fully resident, unshielded moving-end pentagon away from the
fixed root has at least three distinct ports whose mates remain in the arm. -/
theorem three_resident_ports (g : Frame α ι e) {C : List α} {r f : α} {b : ι}
    (head : C.head?=some r) (nd : C.Nodup) (leg : EdgeChain e C) (safe : ¬Uses C f (g.mate f))
    (no : ¬UsableGrowth g f C) (hit : b∈shieldBlocks g f C) (nonroot : b≠g.block r)
    (left : b≠g.block f) (right : b≠g.block (g.mate f)) (full : ∀x,g.block x=b → x∈C) :
    ∃F : Fin 3 ↪ α, ∀i,g.block (F i)=b ∧ g.mate (F i)∈C := by
  obtain ⟨Q,z,arr,tip,loc⟩ := hit
  let B := frameRim g z
  have zero : B.f 0=z := by simp [B,frameRim,CubicTrap.PentEscape.listing]
  have row (i : Fin 5) : g.block (B.f i)=b := (CubicTrap.PentagonFactor.rim_blocks g B i).trans ((congrArg g.block zero).trans loc)
  have last : Q.getLast?=some (B.f 0) := zero ▸ tip
  by_cases used : Uses Q (B.f 0) (B.f 1)
  · have other : ¬Uses Q (B.f 0) (B.f 4) := fun seen=>CubicTrap.PentagonFactor.impossible_end
      ((reach_perm arr.ordinary.reach).nodup_iff.mpr nd) (fun eqv=>(by decide : (1:Fin 5)≠4) (B.f.injective eqv))
      used seen (.inr last)
    exact oriented_residents g (rimMirror B) head nd leg safe no arr last (fun i=>row (-i)) nonroot left right full other
  · exact oriented_residents g B head nd leg safe no arr last row nonroot left right full used

end CubicTrap.PentagonFactor.ShieldPort
#print axioms CubicTrap.PentagonFactor.ShieldPort.three_resident_ports
