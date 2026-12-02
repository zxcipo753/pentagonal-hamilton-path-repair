import ShieldCycle
import PuncturedDensity
import ProtectedArmInsertion

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.PentEscape.listing from PentEscapeFrame
open private forced_two impossible_end from PentSaturation
open private rim_blocks from PentFourLocal
variable {α ι : Type} {e : α → α → Bool}

/-- Three consecutive vertices surrounding a trapped moving end cannot
be all of its block support, away from the fixed end. Otherwise both rim
neighbours would be forced to use their edge to the same terminal vertex. -/
theorem protected_four_in_trapped_block (g : Frame α ι e) {A : List α} {r : α} (head : A.head?=some r)
    (nd : A.Nodup) (legal : A.Chain' (fun x y => e x y=true)) {f : α} (bad : ¬ShieldGrowth g f A)
    {b : ι} (access : b∈shieldBlocks g f A) (nonroot : b≠g.block r) : FourIn g A b := by
  classical
  obtain ⟨q,z,run,last,eqv⟩ := access
  let B := frameRim g z
  have zero : B.f 0=z := by simp [B,frameRim,CubicTrap.PentEscape.listing]
  have row (i : Fin 5) : g.block (B.f i)=b := (rim_blocks g B i).trans ((congrArg g.block zero).trans eqv)
  have perm := reach_perm (ShieldRoot.ordinary run).reach
  have nq := perm.nodup_iff.mpr nd
  have lq := reach_path g.symm legal (ShieldRoot.ordinary run).reach
  have at₀ : q.getLast?=some (B.f 0) := zero ▸ last
  have nb (i : Fin 5) (adj : e (B.f 0) (B.f i)=true) : B.f i∈A := by
    by_contra no
    exact bad ⟨q,z,B.f i,run,last,no,zero ▸ adj⟩
  have m₀ := perm.mem_iff.mp (List.mem_of_getLast? at₀)
  have m₁ := nb 1 ((B.adj ..).mpr (.inr (.inl rfl)))
  have m₄ := nb 4 ((B.adj ..).mpr (.inl rfl))
  have int (i : Fin 5) (ne : i≠0) : ¬IsEnd q (B.f i) := by
    rintro (atR|atZ)
    · have eqr := Option.some.inj (atR.symm.trans ((ShieldRoot.ordinary run).head.trans head))
      exact nonroot ((row i).symm.trans (congrArg g.block eqr))
    · exact ne (B.f.injective (Option.some.inj (atZ.symm.trans at₀)))
  have either : B.f 2∈A ∨ B.f 3∈A := by
    by_contra! no
    have one := (forced_two (a:=B.f 0) (b:=g.mate (B.f 1)) nq (perm.mem_iff.mpr m₁) (int 1 (by decide)) (by
      intro u used
      rcases (B.adj 1 _).mp (uses_legal g.symm lq used) with h|h|h
      · exact .inl h
      · exact (no.1 (h ▸ perm.mem_iff.mp (uses_mem (uses_symm used)))).elim
      · exact .inr h)).1
    have four := (forced_two (a:=B.f 0) (b:=g.mate (B.f 4)) nq (perm.mem_iff.mpr m₄) (int 4 (by decide)) (by
      intro u used
      rcases (B.adj 4 _).mp (uses_legal g.symm lq used) with h|h|h
      · exact (no.2 (h ▸ perm.mem_iff.mp (uses_mem (uses_symm used)))).elim
      · exact .inl h
      · exact .inr h)).1
    exact impossible_end nq (fun t => (by decide : (1:Fin 5)≠4) (B.f.injective t))
      (uses_symm one) (uses_symm four) (.inr at₀)
  rcases either with m₂|m₃
  · let f : Fin 4 → Fin 5 := ![0,1,2,4]
    have inj : Function.Injective f := by decide
    refine ⟨⟨fun i => B.f (f i),B.f.injective.comp inj⟩,fun i => ⟨?_,row _⟩⟩
    fin_cases i <;> first | exact m₀ | exact m₁ | exact m₂ | exact m₄
  · let f : Fin 4 → Fin 5 := ![0,1,3,4]
    have inj : Function.Injective f := by decide
    refine ⟨⟨fun i => B.f (f i),B.f.injective.comp inj⟩,fun i => ⟨?_,row _⟩⟩
    fin_cases i <;> first | exact m₀ | exact m₁ | exact m₃ | exact m₄

/-- The region of blocks in which a nongrowing protected tip can avoid a target,
computed entirely from the starting support. -/
def denseComplement (g : Frame α ι e) (A : List α) (r : α) (D : Set ι) : Set ι :=
  {i | (i=g.block r ∨ FourIn g A i) ∧ i∉D}

/-- If removing the target leaves a forest among the root and four-port
blocks, a protected run exposes a fresh vertex or reaches the target. -/
theorem protected_first_arrival [Finite ι] (g : Frame α ι e) (simple : g.simplePorts) (f : α)
    {A : List α} {r : α} (hd : A.head?=some r) (nd : A.Nodup) (leg : EdgeChain e A)
    (long : 2≤A.length) (safe : ¬Uses A f (g.mate f)) (D : Set ι)
    (forest : (g.quotientGraph.induce (denseComplement g A r D)).IsAcyclic) :
    ShieldGrowth g f A ∨ ∃Q z, ShieldRoot g f A Q ∧ Q.getLast?=some z ∧ g.block z∈D := by
  classical
  by_cases grow : ShieldGrowth g f A
  · exact .inl grow
  right
  by_contra miss
  obtain ⟨⟨i,w,cy⟩,_⟩ := (protected_quotient_cycle g simple f nd leg long safe).resolve_left grow
  have incl : shieldBlocks g f A ⊆ denseComplement g A r D := by
    intro b hb
    refine ⟨or_iff_not_imp_left.mpr (fun diff => protected_four_in_trapped_block g hd nd leg grow hb diff),?_⟩
    obtain ⟨Q,z,run,last,blk⟩ := hb
    exact fun mem => miss ⟨Q,z,run,last,blk ▸ mem⟩
  let emb := g.quotientGraph.induceHomOfLE incl
  exact forest (w.map emb.toHom) (cy.map emb.injective)

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.protected_first_arrival
