import CircuitColours
namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape
variable {α ι : Type} {e : α → α → Bool} {g : Frame α ι e} {f : α} {P : List α}

/-- When even-position colours occur at odd positions, nonbacktracking
forces the unique possible odd occurrence to be the opposite position. -/
theorem balanced_hexagon_period (c : Fin 6 → Fin 5) (nb : ∀t, c t≠c (t+1))
    (cover : ∀x, x∈[c 0,c 2,c 4] → x∈[c 1,c 3,c 5]) :
    c 0≠c 1 ∧ c 1≠c 2 ∧ c 0≠c 2 ∧
      ∀n : ℕ, c (n:Fin 6)=cycleColour (c 0) (c 1) (c 2) n := by
  have adj01 : c 0≠c 1 := nb 0
  have adj12 : c 1≠c 2 := nb 1
  have adj23 : c 2≠c 3 := nb 2
  have adj34 : c 3≠c 4 := nb 3
  have adj45 : c 4≠c 5 := nb 4
  have adj50 : c 5≠c 0 := nb 5
  have at0 := cover (c 0) (by simp)
  have at2 := cover (c 2) (by simp)
  have at4 := cover (c 4) (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at at0 at2 at4
  have e03 : c 0=c 3 := (at0.resolve_left adj01).resolve_right adj50.symm
  have e25 : c 2=c 5 := (at2.resolve_left adj12.symm).resolve_left adj23
  have e41 : c 4=c 1 := at4.resolve_right (fun h => h.elim adj34.symm adj45)
  refine ⟨adj01,adj12,fun eqv => adj23 (eqv.symm.trans e03),?_⟩
  have small (t : Fin 6) : c t=cycleColour (c 0) (c 1) (c 2) t.val := by
    fin_cases t <;> simp [cycleColour,e03.symm,e25.symm,e41]
  intro n
  have same : (((n:Fin 6).val:ℕ):Fin 3)=(n:Fin 3) := by
    apply Fin.ext
    change n%6%3=n%3
    omega
  simpa only [cycleColour,same] using small (n:Fin 6)

/-- For a cyclically nonbacktracking six-edge circuit, a certificate that
even-position colours belong to the odd triple supplies two complete
opposite pentagons in a trapped arm. -/
theorem three_colour_hexagon (a : ℕ → α) (c : Fin 6 → Fin 5) (nb : ∀t,c t≠c (t+1))
    (cover : ∀x, x∈[c 0,c 2,c 4] → x∈[c 1,c 3,c 5])
    (step : ∀m, g.block (g.mate (a m))=g.block (a (m+1)))
    (period : ∀m, g.block (a (m+6))=g.block (a m))
    (different : ∀m, g.block (a m)≠g.block (a (m+3)))
    (unique : ∀m t, 0<t → t<6 → s(a m,g.mate (a m))≠s(a (m+t),g.mate (a (m+t))))
    (tones : ∀m, (g.coord (a m)).2=c (m:Fin 6) ∧ (g.coord (g.mate (a m))).2=c (m:Fin 6))
    (narrow : ∀m, NarrowPort g f P (a m)) (base : g.block (a 0)∈shieldBlocks g f P)
    (nd : P.Nodup) (leg : EdgeChain e P) (long : 2≤P.length)
    (safe : ¬Uses P f (g.mate f)) (no : ¬UsableGrowth g f P) :
    ∃b d, b≠d ∧ (∀x, g.block x=b → x∈P) ∧ (∀x, g.block x=d → x∈P) := by
  obtain ⟨xy,yz,xz,col⟩ := balanced_hexagon_period c nb cover
  exact hexagon_complete_pair a _ _ _ xy yz xz step period different unique
    (fun m => ⟨(tones m).1.trans (col m),(tones m).2.trans (col m)⟩) narrow base nd leg long safe no

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.balanced_hexagon_period
#print axioms CubicTrap.PentagonFactor.three_colour_hexagon
