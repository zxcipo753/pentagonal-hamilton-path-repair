import ShieldPacking
namespace CubicTrap.PentagonFactor.ShieldPort
open Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.PentEscape.listing from PentEscapeFrame
open private CubicTrap.PentagonFactor.forced_two CubicTrap.PentagonFactor.impossible_end from PentSaturation
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
open private CubicTrap.PentagonFactor.rim_surject from PuncturedDensity
open private CubicTrap.PentagonFactor.ShieldRoot.safe from ShieldDepartures

variable {α ι : Type} {e : α → α → Bool}

private theorem rim_table : ∀ (p u : Fin 5 → Bool) (s : Fin 5), p 0=true →
    p 1=true → p 4=true → (∃i,p i=false) → p s=true → u s=true → u (s-1)=true →
    (∀i,u i=true → p i=true ∧ p (i+1)=true) →
    (∀i,i≠0 → p i=true → u i=true ∨ u (i-1)=true) →
    ¬ (u 0=true ∧ u 4=true) → False := by decide +kernel

/-- In a punctured nonroot pentagon containing the protected port, an
attained tip is that port or has a rim edge leaving the current support. -/
theorem port_or_rim_exit (g : Frame α ι e) {P : List α} {r z s : α}
    (head : P.head?=some r) (tip : P.getLast?=some z)
    (nd : P.Nodup) (leg : EdgeChain e P) (safe : ¬Uses P s (g.mate s))
    (mem : s∈P) (loc : g.block s=g.block z) (root : g.block r≠g.block z)
    (missing : ∃w,g.block w=g.block z ∧ w∉P) :
    z=s ∨ ∃w,g.block w=g.block z ∧ w∉P ∧ e z w=true := by
  classical
  by_cases eqv : z=s
  · exact .inl eqv
  right
  by_contra no
  let B := frameRim g z
  have zero : B.f 0=z := by simp [B,frameRim,CubicTrap.PentEscape.listing]
  have row (i : Fin 5) : g.block (B.f i)=g.block z :=
    (CubicTrap.PentagonFactor.rim_blocks g B i).trans (congrArg g.block zero)
  obtain ⟨j,sj⟩ := CubicTrap.PentagonFactor.rim_surject g B (loc.trans (row 0).symm)
  have j0 : j≠0 := fun h => eqv (zero.symm.trans (h ▸ sj))
  have interior (i : Fin 5) (diff : i≠0) : ¬IsEnd P (B.f i) := by
    rintro (a|b)
    · exact root ((congrArg g.block (Option.some.inj (head.symm.trans a))).trans (row i))
    · exact diff (B.f.injective ((Option.some.inj (b.symm.trans tip)).trans zero.symm))
  let p (i : Fin 5) := decide (B.f i∈P)
  let u (i : Fin 5) := decide (Uses P (B.f i) (B.f (i+1)))
  have prev (i : Fin 5) : B.f (i-1+1)=B.f i := by rw [sub_add_cancel]
  have left (i : Fin 5) (used : Uses P (B.f i) (B.f (i-1))) : u (i-1)=true := by
    apply decide_eq_true
    rw [prev]
    exact uses_symm used
  have both := CubicTrap.PentagonFactor.forced_two nd (sj ▸ mem) (interior j j0)
    (a:=B.f (j-1)) (b:=B.f (j+1)) (by
      intro x used
      rcases (B.adj j x).mp (uses_legal g.symm leg used) with h|h|h
      · exact .inl h
      · exact .inr h
      · exact (safe (sj ▸ h ▸ used)).elim)
  apply rim_table p u j
  · exact decide_eq_true (zero ▸ List.mem_of_getLast? tip)
  · apply decide_eq_true
    by_contra away
    exact no ⟨_,row 1,away,zero ▸ (B.adj 0 _).mpr (.inr (.inl rfl))⟩
  · apply decide_eq_true
    by_contra away
    exact no ⟨_,row 4,away,zero ▸ (B.adj 0 _).mpr (.inl rfl)⟩
  · obtain ⟨w,loc',away⟩ := missing
    obtain ⟨i,hi⟩ := CubicTrap.PentagonFactor.rim_surject g B (loc'.trans (row 0).symm)
    exact ⟨i,decide_eq_false (hi ▸ away)⟩
  · exact decide_eq_true (sj ▸ mem)
  · exact decide_eq_true both.2
  · exact left j both.1
  · intro i h
    have used : Uses P (B.f i) (B.f (i+1)) := of_decide_eq_true h
    exact ⟨decide_eq_true (uses_mem used),decide_eq_true (uses_mem_right used)⟩
  · intro i diff hits
    obtain ⟨a,b,ab,ha,hb⟩ := interior_two nd (of_decide_eq_true hits : B.f i∈P)
      (fun h=>interior i diff (.inl h)) (fun h=>interior i diff (.inr h))
    have aux {x} (hx : Uses P (B.f i) x) : u i=true ∨ u (i-1)=true ∨ x=g.mate (B.f i) := by
      rcases (B.adj i x).mp (uses_legal g.symm leg hx) with h|h|h
      · exact .inr (.inl (left i (h ▸ hx)))
      · exact .inl (decide_eq_true (h ▸ hx))
      · exact .inr (.inr h)
    rcases aux ha with a|a|a
    · exact .inl a
    · exact .inr a
    rcases aux hb with b|b|b
    · exact .inl b
    · exact .inr b
    · exact (ab (a.trans b.symm)).elim
  · intro ⟨a,b⟩
    exact CubicTrap.PentagonFactor.impossible_end nd
      (fun h=> (by decide : (1:Fin 5)≠4) (B.f.injective h))
      (of_decide_eq_true a) (uses_symm (of_decide_eq_true b)) (.inr (zero ▸ tip))

/-- A trapped protected run attaining the punctured block containing the
far mate necessarily attains the mate itself in that very order. -/
theorem trapped_arrival (g : Frame α ι e) {S Q : List α} {r z f : α}
    (head : S.head?=some r) (nd : S.Nodup) (leg : EdgeChain e S)
    (safe : ¬Uses S f (g.mate f)) (run : ShieldRoot g f S Q) (tip : Q.getLast?=some z)
    (trapped : ¬UsableGrowth g f S) (mem : g.mate f∈S) (loc : g.block (g.mate f)=g.block z)
    (root : g.block r≠g.block z) (missing : ∃w,g.block w=g.block z ∧ w∉S) : z=g.mate f := by
  have perm := reach_perm run.ordinary.reach
  have edgeFree : ¬Uses Q (g.mate f) (g.mate (g.mate f)) := by
    rw [g.invol]
    exact fun h=>CubicTrap.PentagonFactor.ShieldRoot.safe run safe (uses_symm h)
  obtain ⟨w,hw,away⟩ := missing
  rcases port_or_rim_exit g (run.ordinary.head.trans head) tip
    (perm.nodup_iff.mpr nd) (reach_path g.symm leg run.ordinary.reach) edgeFree
    (perm.mem_iff.mpr mem) loc root ⟨w,hw,fun a=>away (perm.mem_iff.mp a)⟩ with good|ext
  · exact good
  · obtain ⟨x,hx,out,ed⟩ := ext
    exact (trapped ⟨Q,z,x,run,tip,fun a=>out (perm.mem_iff.mpr a),ed,
      same_block_unmarked g hx.symm⟩).elim

end CubicTrap.PentagonFactor.ShieldPort
#print axioms CubicTrap.PentagonFactor.ShieldPort.port_or_rim_exit
#print axioms CubicTrap.PentagonFactor.ShieldPort.trapped_arrival
