import StrandMetric
import SaturatedStrands
import ProtectedArm
namespace CubicTrap.PentagonFactor.StrandRoutes
open Posa PosaExchange Alternating SharpRepair PentEscape
open CubicTrap.HaarPentagon
variable {α ι : Type} {e : α → α → Bool}

def ExitIn (g : Frame α ι e) (n : ℕ) (p : List α) (u : α) :=
  ∃ q, QuietSteps g n p q ∧ PortExit g q u

theorem quiet_iff_steps {g : Frame α ι e} {p q} :
    Quiet g p q ↔ ∃n, QuietSteps g n p q := by
  constructor
  · intro qu
    induction qu using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0,.nil _⟩
    | head mv _ ih =>
      obtain ⟨n,st⟩ := ih
      exact ⟨n+1,.cons mv.1 mv.2 st⟩
  · rintro ⟨_,st⟩
    exact st.quiet

open private CubicTrap.PentagonFactor.rim_surject from PuncturedDensity

theorem ExitIn.port_in_ring {g : Frame α ι e} (B : Rim e g.mate) {n p u} (ex : ExitIn g n p u)
    (lp : p.Chain' (fun x y => e x y=true)) (last : p.getLast?=some (B.f 0)) :
    ∃i,B.f i=u := by
  obtain ⟨q,seq,t,move,tip,loss⟩ := ex
  obtain ⟨z,hz⟩ : ∃z,q.getLast?=some z := by
    apply Option.isSome_iff_exists.mp
    apply List.getLast?_isSome.mpr
    rintro rfl
    simp [rightMoves] at move
  have same := Quiet.block g lp seq.quiet
  rw [last,hz] at same
  rcases right_trichotomy g (reach_path g.symm lp seq.quiet.root.reach) move hz tip with
    ⟨_,h⟩|⟨_,h⟩|⟨bl,_⟩
  · have card := congrArg Multiset.card h
    simp only [matching_card] at card
    omega
  · have card := congrArg Multiset.card h
    simp only [Multiset.card_add,Multiset.card_singleton,matching_card] at card
    omega
  · rw [g.invol] at bl
    exact CubicTrap.PentagonFactor.rim_surject g B (bl.symm.trans (Option.some.inj same).symm)

/-- The two and only two possible first departures, with their exact distances,
for an arbitrary actual path saturated at its terminal pentagon. -/
theorem saturated_exit_metric (g : Frame α ι e) (B : Rim e g.mate) {p : List α}
    (nd : p.Nodup) (legal : p.Chain' (fun x y => e x y=true))
    (last : p.getLast?=some (B.f 0)) (sat : ∀i, Uses p (B.f i) (g.mate (B.f i))) :
    ∃ (s : Order) (A X Y : List α), s.z=0 ∧ s.valid=true ∧ A.getLast?=some (B.f s.k) ∧ p=s.path B A X Y ∧
      s.schedule.1.1≠s.schedule.2.1 ∧ s.schedule.1.2+s.schedule.2.2≤3 ∧
      (∀u, s.listed u=true → ExitIn g (s.cost u) p (B.f u)) ∧
      ∀(u : Fin 5) (n : ℕ), ExitIn g n p (B.f u) → s.listed u=true ∧ s.cost u≤n := by
  obtain ⟨k,a,b,c,A,X,Y,nodup,join₁,join₂,ha,shape⟩ := saturated_strands_of_last g B nd legal last sat
  let s : Order := ⟨k,a,b,c,0⟩
  have ok : s.valid=true := by simp [Order.valid,s,near,nodup,join₁.symm,join₂.symm]
  have form : p=s.path B A X Y := shape
  obtain ⟨dif,bound,left,right⟩ := two_scheduled_exits g B s A X Y ha (form ▸ legal) ok
  have low (u n) (x : ExitIn g n p (B.f u)) : s.listed u=true ∧ s.cost u≤n := by
    obtain ⟨q,run,ex⟩ := x
    exact exit_lower_bound g B run ex s A X Y ha ok form nd legal
  refine ⟨s,A,X,Y,rfl,ok,ha,form,dif,bound,?_,low⟩
  intro u h
  simp only [Order.listed,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with rfl|rfl
  · obtain ⟨n,cap,q,run,ex⟩ := left
    have r : ExitIn g n p (B.f s.schedule.1.1) := ⟨q,form ▸ run,ex⟩
    have kn : s.cost s.schedule.1.1=s.schedule.1.2 := by simp [Order.cost]
    have hn : s.cost s.schedule.1.1=n := le_antisymm (low _ _ r).2 (kn.symm ▸ cap)
    exact hn.symm ▸ r
  · obtain ⟨n,cap,q,run,ex⟩ := right
    have r : ExitIn g n p (B.f s.schedule.2.1) := ⟨q,form ▸ run,ex⟩
    have kn : s.cost s.schedule.2.1=s.schedule.2.2 := by simp [Order.cost,Ne.symm dif]
    have hn : s.cost s.schedule.2.1=n := le_antisymm (low _ _ r).2 (kn.symm ▸ cap)
    exact hn.symm ▸ r

private theorem absent_of_signature (g : Frame α ι e) {p q : List α} (v : α)
    (sub : matchingEdges g.mate q ≤ matchingEdges g.mate p) (old : ¬Uses p v (g.mate v)) :
    ¬ Uses q v (g.mate v) := by
  classical
  intro used
  have ed : s(v,g.mate v)∈matchingEdges g.mate q := Multiset.mem_filter.mpr
    ⟨used,(marked_pair g.mate g.invol ..).mpr rfl⟩
  exact old (Multiset.mem_filter.mp (Multiset.mem_of_le sub ed)).1

theorem QuietSteps.guarded {g : Frame α ι e} {p q : List α} {n : ℕ}
    (seq : QuietSteps g n p q) (v : α) (old : ¬Uses p v (g.mate v)) :
    GuardedTurns e (fun t => ¬Uses t v (g.mate v)) p q := by
  induction seq with
  | nil => exact .refl
  | cons m eqv _ ih =>
    have safe := absent_of_signature g v eqv.symm.le old
    exact (Relation.ReflTransGen.single ⟨.inl m,safe⟩).trans (ih safe)

/-- An initially missing matching edge can remain protected including the
final crossing. Each named adjacent port to the hole therefore certifies
a rotation-only completion. -/
theorem ExitIn.guarded {g : Frame α ι e} {n : ℕ} {p : List α} {u : α}
    (ex : ExitIn g n p u) (legal : p.Chain' (fun x y => e x y=true))
    (v : α) (old : ¬Uses p v (g.mate v)) :
    ∃t, GuardedTurns e (fun a => ¬Uses a v (g.mate v)) p t ∧ t.getLast?=some (g.mate u) := by
  classical
  obtain ⟨q,seq,t,move,tip,loss⟩ := ex
  have qt := (seq.quiet).root
  have legal' := reach_path g.symm legal qt.reach
  obtain ⟨z,hz⟩ : ∃z,q.getLast?=some z := by
    apply Option.isSome_iff_exists.mp
    apply List.getLast?_isSome.mpr
    rintro rfl
    simp [rightMoves] at move
  have safe := absent_of_signature g v seq.quiet.signature.symm.le old
  have keep : matchingEdges g.mate t≤matchingEdges g.mate q := by
    rcases right_trichotomy g legal' move hz tip with ⟨_,h⟩|⟨_,h⟩|⟨_,h⟩
    · exact h.symm.le
    · have card := congrArg Multiset.card h
      simp only [Multiset.card_add,Multiset.card_singleton,matching_card] at card
      omega
    · rw [h]; exact Multiset.le_add_right _ _
  exact ⟨t,(seq.guarded v old).tail ⟨.inl move,absent_of_signature g v keep safe⟩,tip⟩
end CubicTrap.PentagonFactor.StrandRoutes
#print axioms CubicTrap.PentagonFactor.StrandRoutes.saturated_exit_metric
#print axioms CubicTrap.PentagonFactor.StrandRoutes.ExitIn.guarded
