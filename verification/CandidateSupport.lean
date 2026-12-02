import TrappedExits
import SaturatedTargets
import FourTargetBlocks

namespace CubicTrap.PentagonFactor.SaturatedRouting
open Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.PentagonFactor.SaturatedRouting.ring_iff from FourGateTargets
variable {α ι : Type} {e : α → α → Bool}

/-- In the given decomposition, the predecessor of d excludes one of
its two target ports from every permutation of the other arm. -/
theorem predecessor_blocks_target (g : Frame α ι e) (B : Rim e g.mate) (K S : List α)
    (nd : ((K++farArc B)++S).Nodup) (lg : EdgeChain e K) (long : 2≤K.length)
    (last : K.getLast?=some (g.mate (B.f 3))) :
    ∃w∈K, RingNear g (g.mate (B.f 3)) w ∧
      ∀T : List α, T.Perm S → w∉T ∧ ¬Uses T (g.mate w) w := by
  obtain ⟨L,eqv⟩ := List.getLast?_eq_some_iff.mp last
  rcases List.eq_nil_or_concat L with rfl|⟨U,w,rfl⟩
  · simp [eqv] at long
  let d := g.mate (B.f 3)
  have form : K=U++[w,d] := by simpa [List.concat_eq_append,List.append_assoc,d] using eqv
  have mem : w∈K := by simp [form]
  have small : EdgeChain e [w,d] := (List.chain'_append.mp (show EdgeChain e (U++[w,d]) from form ▸ lg)).2.1
  have ed : e w d=true := (List.chain'_cons.mp small).1
  have dis := (List.nodup_append.mp nd).2.2
  have km := (List.nodup_append.mp (List.nodup_append.mp nd).1).2.2
  have other : w≠g.mate d := by
    rw [show g.mate d=B.f 3 from g.invol _]
    exact fun eqv => km mem (eqv ▸ (show B.f 3∈farArc B by simp [farArc]))
  refine ⟨w,mem,(CubicTrap.PentagonFactor.SaturatedRouting.ring_iff g d w other).mp ed,?_⟩
  intro T pm
  have absent : w∉T := fun use => dis (List.mem_append_left _ mem) (pm.mem_iff.mp use)
  exact ⟨absent,fun use => absent (uses_mem_right use)⟩

end CubicTrap.PentagonFactor.SaturatedRouting

namespace CubicTrap.HaarPentagon
open Posa PosaExchange Alternating SharpRepair PentagonFactor PentEscape
open CubicTrap.PentagonFactor.SaturatedRouting

variable {p : ℕ}
def SaturatedIn (r : ZMod p) (T : List (Vertex p)) (C : Block p) :=
  ∀i, Uses T (C,i) (mate r (C,i))

/-- If one of the target ring vertices lies outside the arm, its
neighbouring block cannot be saturated in any ordering of that arm. -/
theorem outside_blocks_saturation (r : ZMod p) {T S : List (Vertex p)} {w : Vertex p}
    (pm : T.Perm S) (absent : w∉S) : ¬SaturatedIn r T (mate r w).1 := by
  intro sat
  have use := sat w.2
  have ident : ((mate r w).1,w.2)=mate r w := rfl
  rw [ident,show mate r (mate r w)=w from (frame r).invol w] at use
  exact absent (pm.mem_iff.mp (uses_mem_right use))

/-- At most one of the two pivot-contact blocks can be saturated while
the same arm support is retained. The excluded block is uniform over all
rotations and exchanges within that arm. -/
theorem one_pivot_block_unavailable (r : ZMod p) (B : Rim (adj r) (mate r)) (K S : List (Vertex p))
    (nd : ((K++farArc B)++S).Nodup) (lg : EdgeChain (adj r) K) (long : 2≤K.length)
    (last : K.getLast?=some (mate r (B.f 3))) :
    let d := mate r (B.f 3)
    ∃i : Fin 5, (i=d.2-1 ∨ i=d.2+1) ∧
      ∀T : List (Vertex p), T.Perm S → ¬SaturatedIn r T (cross r d.1 i) := by
  intro d
  obtain ⟨w,wK,nbr,_⟩ := predecessor_blocks_target (frame r) B K S nd lg long last
  obtain ⟨i,nei,eqw⟩ : ∃i, (i=d.2-1 ∨ i=d.2+1) ∧ w=(d.1,i) := by
    rcases nbr with eqv|eqv
    · exact ⟨d.2+4,.inl ((by decide : ∀t:Fin 5,t+4=t-1) _),eqv⟩
    · exact ⟨d.2+1,.inr rfl,eqv⟩
  refine ⟨i,nei,fun T pm => ?_⟩
  have off := (List.nodup_append.mp nd).2.2 (List.mem_append_left _ wK)
  subst w
  exact outside_blocks_saturation r pm off

/-- Placing both rim neighbours of the hole on the opposite side of the
prescribed middle excludes both hole-contact blocks. In particular this
applies when the whole punctured-pentagon traversal is in K. -/
theorem opposite_hole_targets (r : ZMod p) (B : Rim (adj r) (mate r)) (K S : List (Vertex p))
    (h : Vertex p) (nd : ((K++farArc B)++S).Nodup)
    (inK : ∀i : Fin 5, i=h.2-1 ∨ i=h.2+1 → (h.1,i)∈K) :
    ∀T : List (Vertex p), T.Perm S → ∀i : Fin 5, i=h.2-1 ∨ i=h.2+1 →
      ¬SaturatedIn r T (cross r h.1 i) := by
  intro T pm i near
  exact outside_blocks_saturation r (w:=(h.1,i)) pm
    ((List.nodup_append.mp nd).2.2 (List.mem_append_left _ (inK i near)))

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.one_pivot_block_unavailable
#print axioms CubicTrap.HaarPentagon.opposite_hole_targets
