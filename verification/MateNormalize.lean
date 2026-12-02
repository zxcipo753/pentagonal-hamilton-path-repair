import MateForms
import SwitchSimulation
namespace CubicTrap.PentagonFactor.MateForms
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open private CubicTrap.SwitchGeometry.pivot_used from SwitchSimulation
open private CubicTrap.HaarPentagon.follow_arc from ArcTurn
variable {α ι : Type} {e : α → α → Bool}

def Guard (g : Frame α ι e) (B : Rim e g.mate) (P : List α) :=
  ¬Uses P (B.f 4) (g.mate (B.f 4)) ∧ Uses P (B.f 3) (g.mate (B.f 3))

/-- The only three chords this normalization may insert. -/
def Allowed (g : Frame α ι e) (B : Rim e g.mate) (d : Sym2 α) : Prop :=
  d=s(B.f 0,B.f 4) ∨ d=s(B.f 3,B.f 4) ∨ d=s(g.mate (B.f 2),B.f 2)

/-- A fixed-left-end run preserving both prescribed matching-edge statuses
at every ordering, including the initial and final ones. -/
inductive Safe (g : Frame α ι e) (B : Rim e g.mate) (P : List α) : ℕ → List α → Prop where
  | start : Guard g B P → Safe g B P 0 P
  | step {n Q S} : Safe g B P n Q → S∈rightMoves e Q → Guard g B S →
      (∀d∈edges S, d∈edges Q ∨ Allowed g B d) → Safe g B P (n+1) S

theorem Safe.run {g : Frame α ι e} {B : Rim e g.mate} {P Q : List α} {n}
    (s : Safe g B P n Q) : RightRun e g.mate 0 n P Q := by
  induction s with
  | start => exact .start (Nat.zero_le _)
  | step _ step _ _ ih => exact ih.step step (Nat.zero_le _)

theorem Safe.guard {g : Frame α ι e} {B : Rim e g.mate} {P Q : List α} {n}
    (s : Safe g B P n Q) : Guard g B Q := by
  cases s with
  | start ok => exact ok
  | step _ _ ok _ => exact ok

theorem Safe.edge_control {g : Frame α ι e} {B : Rim e g.mate} {P Q : List α} {n}
    (s : Safe g B P n Q) (d : Sym2 α) (used : d∈edges Q) :
    d∈edges P ∨ Allowed g B d := by
  induction s with
  | start => exact .inl used
  | step _ _ _ fresh ih =>
    rcases fresh d used with old|new
    · exact ih old
    · exact .inr new

private theorem pivot_control {g : Frame α ι e} {B : Rim e g.mate} {P Q : List α} {x y z : α}
    (p : Pivot e P z x y Q) (allowed : Allowed g B s(x,z)) :
    ∀d∈edges Q,d∈edges P ∨ Allowed g B d := by
  intro d hd
  have h : d∈edges Q+{s(x,y)} := Multiset.mem_add.mpr (.inl hd)
  rw [←p.balance] at h
  rcases Multiset.mem_add.mp h with old|new
  · exact .inl old
  · exact .inr ((Multiset.mem_singleton.mp new) ▸ allowed)

private theorem avoid_pivot {a b x y : α} (ax : a≠x) (bx : b≠x) : s(a,b)≠s(x,y) := by
  intro eqv
  exact (Sym2.eq_iff.mp eqv).elim (fun h => ax h.1) (fun h => bx h.2)

private theorem keep_used {P Q : List α} {x y z a b : α} (piv : Pivot e P z x y Q)
    (different : s(a,b)≠s(x,y)) (used : Uses P a b) : Uses Q a b := by
  have h : s(a,b) ∈ edges P+{s(x,z)} := Multiset.mem_add.mpr (.inl used)
  rw [piv.balance] at h
  exact (Multiset.mem_add.mp h).resolve_right (fun m => different (Multiset.mem_singleton.mp m))

private theorem keep_unused {P Q : List α} {x y z a b : α} (piv : Pivot e P z x y Q)
    (different : s(a,b)≠s(x,z)) (unused : ¬Uses P a b) : ¬Uses Q a b := by
  intro used
  have h : s(a,b) ∈ edges Q+{s(x,y)} := Multiset.mem_add.mpr (.inl used)
  rw [←piv.balance] at h
  exact unused ((Multiset.mem_add.mp h).resolve_right (fun m => different (Multiset.mem_singleton.mp m)))

private theorem inject_mate (g : Frame α ι e) : Function.Injective g.mate := by
  intro x y q
  exact (g.invol _).symm.trans ((congrArg g.mate q).trans (g.invol _))

/-- A turn about port 0 from the three-crossing pattern either exposes the
hole neighbour or sends the moving end outside the block. -/
theorem three_port_turn (g : Frame α ι e) (B : Rim e g.mate) {P : List α}
    (nd : P.Nodup) (all : ∀t,B.f t∈P) (last : P.getLast?=some (B.f 4))
    (pat : Pattern g B P 11 true true) (guard : Guard g B P) :
    ∃ Q, Safe g B P 1 Q ∧ (Q.getLast?=some (B.f 1) ∨ Q.getLast?=some (g.mate (B.f 0))) := by
  have diff {i j : Fin 5} (ne : i≠j) := fun eqv : B.f i=B.f j => ne (B.f.injective eqv)
  have first : Uses P (B.f 0) (B.f 1) := (pat.1 0).mpr (by decide)
  have across : Uses P (B.f 0) (g.mate (B.f 0)) := (pat.2 0).mpr (by decide)
  obtain ⟨y,Q,pivot⟩ := pivot_at last (all 0) (diff (by decide : (0:Fin 5)≠4)) ((B.adj 4 _).mpr (.inr (.inl rfl)))
  have sep := (B.external 0 1).symm
  have possible := neighbors_of_two nd sep first across (CubicTrap.SwitchGeometry.pivot_used pivot)
  have unused := keep_unused pivot (avoid_pivot (diff (by decide : (4:Fin 5)≠0)) (B.external 4 0)) guard.1
  have used := keep_used pivot (avoid_pivot (diff (by decide : (3:Fin 5)≠0)) (B.external 3 0)) guard.2
  exact ⟨Q,(Safe.start guard).step pivot.move ⟨unused,used⟩ (pivot_control pivot (.inl rfl)),
    possible.elim (fun v => .inl (v ▸ pivot.last)) (fun v => .inr (v ▸ pivot.last))⟩

private theorem leave_two (g : Frame α ι e) (B : Rim e g.mate) {P Q : List α} {n}
    (s : Safe g B P n Q) (legal : Q.Chain' (fun a b => e a b=true))
    (tail : Q.getLast?=some (B.f 2)) (missing : ¬Uses Q (B.f 2) (g.mate (B.f 2)))
    (available : g.mate (B.f 2)∈Q) :
    ∃ T, Safe g B P (n+1) T ∧ ∀i,T.getLast?≠some (B.f i) := by
  have diff {i j : Fin 5} (ne : i≠j) := fun eqv : B.f i=B.f j => ne (B.f.injective eqv)
  obtain ⟨y,T,step⟩ := pivot_at tail available (B.external 2 2) ((B.adj 2 _).mpr (.inr (.inr rfl)))
  have safe {i : Fin 5} (ne : i≠2) {w : α} :
      s(B.f i,g.mate (B.f i))≠s(g.mate (B.f 2),w) :=
    avoid_pivot (B.external 2 i).symm (fun eqv => diff ne (inject_mate g eqv))
  refine ⟨T,s.step step.move ⟨keep_unused step (safe (by decide)) s.guard.1,
    keep_used step (safe (by decide)) s.guard.2⟩ (pivot_control step (.inr (.inr rfl))),?_⟩
  intro i hi
  have dest := Option.some.inj (step.last.symm.trans hi)
  subst y
  have used := uses_symm (CubicTrap.SwitchGeometry.pivot_used step)
  rcases (B.adj i _).mp (uses_legal g.symm legal used) with h|h|h
  · exact B.external 2 _ h
  · exact B.external 2 _ h
  · have same := inject_mate g h
    exact missing (same.symm ▸ used)

private theorem swing_four (g : Frame α ι e) (B : Rim e g.mate) {P : List α} (nd : P.Nodup)
    (last : P.getLast?=some (B.f 4)) (pat : Pattern g B P 23 false false)
    (guard : Guard g B P) :
    ∃Q, Safe g B P 1 Q ∧ Q.getLast?=some (B.f 2) ∧ ¬Uses Q (B.f 2) (g.mate (B.f 2)) := by
  have diff {i j : Fin 5} (ne : i≠j) := fun eqv : B.f i=B.f j => ne (B.f.injective eqv)
  have flip {u v} (used : Uses P u v) : Uses P.reverse u v := by simpa only [Uses,reverse_edges] using used
  have fresh : [B.f 4,B.f 0,B.f 1,B.f 2,B.f 3].Nodup := by
    exact List.Nodup.map B.f.injective (by decide : ([4,0,1,2,3] : List (Fin 5)).Nodup)
  obtain ⟨R,arc⟩ := CubicTrap.HaarPentagon.follow_arc (List.nodup_reverse.mpr nd)
    (by simpa only [List.head?_reverse] using last) fresh
    (flip ((pat.1 4).mpr (by decide))) (flip ((pat.1 0).mpr (by decide)))
    (flip ((pat.1 1).mpr (by decide))) (flip ((pat.1 2).mpr (by decide)))
  let L := R.reverse
  let t := [B.f 1,B.f 0,B.f 4]
  have shape : P=L++B.f 3::B.f 2::t := by
    simpa only [List.reverse_reverse,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,L,t] using
      congrArg List.reverse arc
  let Q := L++B.f 3::(B.f 2::t).reverse
  have step : Pivot e P (B.f 4) (B.f 3) (B.f 2) Q :=
    ⟨last,(B.adj 4 _).mpr (.inl rfl),L,t,shape,rfl⟩
  have d43 : s(B.f 4,g.mate (B.f 4))≠s(B.f 3,B.f 4) :=
    avoid_pivot (diff (by decide)) (B.external 4 3)
  have d32 : s(B.f 3,g.mate (B.f 3))≠s(B.f 3,B.f 2) := by
    intro eqv
    rcases Sym2.eq_iff.mp eqv with h|h
    · exact B.external 3 2 h.2
    · exact diff (by decide : (3:Fin 5)≠2) h.1
  have absent : ¬Uses P (B.f 2) (g.mate (B.f 2)) := fun w => (by decide : external false false 2≠true) ((pat.2 2).mp w)
  exact ⟨Q,(Safe.start guard).step step.move ⟨keep_unused step d43 guard.1,keep_used step d32 guard.2⟩ (pivot_control step (.inr (.inl rfl))),
    step.last,keep_unused step (avoid_pivot (diff (by decide)) (B.external 2 3)) absent⟩

/-- With the directed occurrence of 0–1 towards the moving end, the three-port
turn exposes the hole's matching partner in one guarded rotation. -/
theorem oriented_three_completion (g : Frame α ι e) (B : Rim e g.mate) {P : List α}
    (last : P.getLast?=some (B.f 4)) (guard : Guard g B P)
    (toward : ∃ l t,P=l++B.f 0::B.f 1::t) :
    ∃Q, Safe g B P 1 Q ∧ Q.getLast?=some (B.f 1) := by
  obtain ⟨l,t,shape⟩ := toward
  let Q := l++B.f 0::(B.f 1::t).reverse
  have step : Pivot e P (B.f 4) (B.f 0) (B.f 1) Q :=
    ⟨last,(B.adj 4 _).mpr (.inr (.inl rfl)),l,t,shape,rfl⟩
  have diff {i j : Fin 5} (ne : i≠j) := fun eqv : B.f i=B.f j => ne (B.f.injective eqv)
  exact ⟨Q,(Safe.start guard).step step.move
    ⟨keep_unused step (avoid_pivot (diff (by decide)) (B.external 4 0)) guard.1,
     keep_used step (avoid_pivot (diff (by decide)) (B.external 3 0)) guard.2⟩ (pivot_control step (.inl rfl)),
    step.last⟩

/-- A mate block that contains the moving end but not the root can be
normalized in at most two rooted rotations. Every intermediate path keeps
both tracked external-edge statuses, and the final path either exposes the
hole neighbour or crosses the block as the unique ordinary through arc. -/
theorem normalize (g : Frame α ι e) (B : Rim e g.mate) {P : List α} {h : α}
    (nd : P.Nodup) (lg : P.Chain' (fun x y => e x y=true)) (sup : ∀v,v∈P ↔ v≠h)
    (hole : g.mate (B.f 1)=h) (guard : Guard g B P)
    (root : ∀t,P.head?≠some (B.f t)) (tip : ∃t,P.getLast?=some (B.f t)) :
    ∃ n≤2, ∃Q, Safe g B P n Q ∧ (Q.getLast?=some (B.f 1) ∨
      ((∀t, ¬IsEnd Q (B.f t)) ∧ Pattern g B Q 27 false true)) := by
  have all (t) : B.f t∈P := (sup _).mpr (fun hh => B.external 1 t (hole.trans hh.symm))
  have off : ¬Uses P (B.f 1) (g.mate (B.f 1)) :=
    fun u => (sup _).mp (uses_mem_right u) hole
  have available : g.mate (B.f 2)∈P := (sup _).mpr fun eqv =>
    (by decide : (2:Fin 5)≠1) (B.f.injective (inject_mate g (eqv.trans hole.symm)))
  obtain ⟨z,last⟩ := tip
  have unique (t) : IsEnd P (B.f t) ↔ t=z := by
    constructor
    · rintro (hd|lt)
      · exact False.elim (root t hd)
      · exact B.f.injective (Option.some.inj (lt.symm.trans last))
    · rintro rfl
      exact .inr last
  have finish {n Q} (s : Safe g B P n Q) (out : ∀t,Q.getLast?≠some (B.f t)) :
      (∀t, ¬IsEnd Q (B.f t)) ∧ Pattern g B Q 27 false true := by
    have noEnd (t) : ¬IsEnd Q (B.f t) := by
      rintro (hd|lt)
      · exact root t (s.run.head.symm.trans hd)
      · exact out t lt
    have run := s.run.rotations.reach
    have pm := reach_perm run
    have su (v) := pm.mem_iff.trans (sup v)
    exact ⟨noEnd,no_end_shape g B (pm.nodup_iff.mpr nd) (reach_path g.symm lg run) su
      (fun t => pm.mem_iff.mpr (all t)) (fun u => (su _).mp (uses_mem_right u) hole)
      s.guard.1 s.guard.2 noEnd⟩
  rcases one_end_shapes g B nd lg sup all off guard.1 guard.2 z unique with
    ⟨rfl,pat⟩|⟨rfl,_⟩|⟨rfl,pat⟩|⟨rfl,pat⟩
  · obtain ⟨Q,s,expose|outside⟩ := three_port_turn g B nd all last pat guard
    · exact ⟨1,by decide,Q,s,.inl expose⟩
    · exact ⟨1,by decide,Q,s,.inr (finish s fun t eqv =>
         B.external 0 t (Option.some.inj (outside.symm.trans eqv)))⟩
  · exact ⟨0,by decide,P,.start guard,.inl last⟩
  · obtain ⟨Q,s,tail,missing⟩ := swing_four g B nd last pat guard
    obtain ⟨T,m,out⟩ := leave_two g B s (reach_path g.symm lg s.run.rotations.reach) tail missing
      ((reach_perm s.run.rotations.reach).mem_iff.mpr available)
    exact ⟨2,by decide,T,m,.inr (finish m out)⟩
  · have missing : ¬Uses P (B.f 2) (g.mate (B.f 2)) :=
      fun u => (by decide : external false false 2≠true) ((pat.2 2).mp u)
    obtain ⟨T,m,out⟩ := leave_two g B (.start guard) lg last missing available
    exact ⟨1,by decide,T,m,.inr (finish m out)⟩

end CubicTrap.PentagonFactor.MateForms
#print axioms CubicTrap.PentagonFactor.MateForms.three_port_turn
#print axioms CubicTrap.PentagonFactor.MateForms.oriented_three_completion
#print axioms CubicTrap.PentagonFactor.MateForms.normalize
