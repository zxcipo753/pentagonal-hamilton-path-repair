import StrandRoutes
namespace CubicTrap.PentagonFactor.StrandRoutes
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open private all_pivot tail_pivot local_adj from StrandRoutes
open private CubicTrap.PentagonFactor.last_exc from PentFourExit
variable {α ι : Type} {e : α → α → Bool}

private theorem index_cases : ∀ k a b c z i : Fin 5, let s : Order := ⟨k,a,b,c,z⟩
    s.valid=true → near z i=true → i=k ∨ i=a ∨ i=b ∨ i=c := by
  set_option maxRecDepth 20000 in
  set_option maxHeartbeats 2000000 in
  decide

private theorem path_last {m : α → α} (B : Rim e m) (s : Order) (A X Y : List α) :
    (s.path B A X Y).getLast?=some (B.f s.z) := by
  unfold Order.path
  rw [List.getLast?_append_of_ne_nil _ (by simp [excursion])]
  apply CubicTrap.PentagonFactor.last_exc

private theorem turn_cases (g : Frame α ι e) (B : Rim e g.mate) (s : Order)
    (A X Y : List α) (ha : A.getLast?=some (B.f s.k)) (ok : s.valid=true)
    (nd : (s.path B A X Y).Nodup) {t : List α} (step : t∈rightMoves e (s.path B A X Y)) :
    t=s.path B A X Y ∨ (near s.z s.k=true ∧ t=s.allTurn.path B A Y.reverse X.reverse) ∨
      (near s.z s.b=true ∧ t=s.tailTurn.path B A X Y.reverse) ∨
      (near s.z s.a=true ∧ t.getLast?=some (g.mate (B.f s.a))) ∨
      (near s.z s.c=true ∧ t.getLast?=some (g.mate (B.f s.c))) := by
  have last := path_last B s A X Y
  obtain ⟨x,y,turn⟩ := move_data last (g.loopless _) step
  have inside {i : Fin 5} (touch : near s.z i=true) (piv : x=B.f i) :
      t=s.path B A X Y ∨ (near s.z s.k=true ∧ t=s.allTurn.path B A Y.reverse X.reverse) ∨
      (near s.z s.b=true ∧ t=s.tailTurn.path B A X Y.reverse) ∨
      (near s.z s.a=true ∧ t.getLast?=some (g.mate (B.f s.a))) ∨
      (near s.z s.c=true ∧ t.getLast?=some (g.mate (B.f s.c))) := by
    subst x
    rcases index_cases _ _ _ _ _ i ok touch with rfl|rfl|rfl|rfl
    · exact .inr (.inl ⟨touch,(pivot_unique nd turn (all_pivot B A X Y ha touch)).2⟩)
    · right;right;right;left
      refine ⟨touch,?_⟩
      let r := X ++ [g.mate (B.f s.b),B.f s.b] ++ excursion g.mate (B.f s.c) Y (B.f s.z)
      have pv : Pivot e (s.path B A X Y) (B.f s.z) (B.f s.a) (g.mate (B.f s.a))
          (A++B.f s.a::(g.mate (B.f s.a)::r).reverse) :=
        ⟨last,local_adj B touch,A,r,by simp [r,Order.path,excursion,List.append_assoc],rfl⟩
      exact turn.last.trans (congrArg some (pivot_unique nd turn pv).1)
    · exact .inr (.inr (.inl ⟨touch,(pivot_unique nd turn (tail_pivot B A X Y touch)).2⟩))
    · right;right;right;right
      refine ⟨touch,?_⟩
      let l := A++excursion g.mate (B.f s.a) X (B.f s.b)
      let r := Y ++ [g.mate (B.f s.z),B.f s.z]
      have pv : Pivot e (s.path B A X Y) (B.f s.z) (B.f s.c) (g.mate (B.f s.c))
          (l++B.f s.c::(g.mate (B.f s.c)::r).reverse) :=
        ⟨last,local_adj B touch,l,r,by simp [l,r,Order.path,excursion,List.append_assoc],rfl⟩
      exact turn.last.trans (congrArg some (pivot_unique nd turn pv).1)
  rcases (B.adj s.z x).mp turn.2.1 with eqv|eqv|eqv
  · exact inside (i:=s.z-1) (decide_eq_true (Or.inr rfl)) eqv
  · exact inside (i:=s.z+1) (decide_eq_true (Or.inl rfl)) eqv
  · subst x
    let l := A++excursion g.mate (B.f s.a) X (B.f s.b) ++ [B.f s.c,g.mate (B.f s.c)] ++ Y
    have ident : s.path B A X Y=l++[g.mate (B.f s.z),B.f s.z] := by simp [l,Order.path,excursion,List.append_assoc]
    have pv : Pivot e (s.path B A X Y) (B.f s.z) (g.mate (B.f s.z)) (B.f s.z) (s.path B A X Y) :=
      ⟨last,turn.2.1,l,[],ident,by simpa using ident⟩
    exact .inl (pivot_unique nd turn pv).2

private theorem direct_necessary (g : Frame α ι e) (B : Rim e g.mate) (s : Order)
    (A X Y : List α) (ha : A.getLast?=some (B.f s.k)) (ok : s.valid=true)
    (nd : (s.path B A X Y).Nodup) {u : Fin 5} (ex : PortExit g (s.path B A X Y) (B.f u)) :
    direct s u=true := by
  obtain ⟨t,move,tip,_⟩ := ex
  rcases turn_cases g B s A X Y ha ok nd move with h|⟨_,h⟩|⟨_,h⟩|⟨touch,h⟩|⟨touch,h⟩
  · subst t; exact (B.external _ _ (Option.some.inj (tip.symm.trans (path_last ..)))).elim
  · subst t; exact (B.external _ _ (Option.some.inj (tip.symm.trans (path_last ..)))).elim
  · subst t; exact (B.external _ _ (Option.some.inj (tip.symm.trans (path_last ..)))).elim
  · have same := B.f.injective (g.invol.injective (Option.some.inj (tip.symm.trans h)))
    simp [direct,same,touch]
  · have same := B.f.injective (g.invol.injective (Option.some.inj (tip.symm.trans h)))
    simp [direct,same,touch]
/-- A port has a finite local cost precisely when it is one of the two entries. -/
def Order.listed (s : Order) (u : Fin 5) : Bool :=
  u==s.schedule.1.1 || u==s.schedule.2.1

def Order.cost (s : Order) (u : Fin 5) : ℕ :=
  if u=s.schedule.1.1 then s.schedule.1.2 else s.schedule.2.2

private theorem metric_laws : ∀ k a b c z : Fin 5, let s : Order := ⟨k,a,b,c,z⟩
    s.valid=true → ∀ u : Fin 5,
    (direct s u=true → s.listed u=true ∧ s.cost u=0) ∧
    (near z k=true → s.allTurn.valid=true ∧ s.listed u=s.allTurn.listed u ∧ (s.listed u=true → s.cost u≤s.allTurn.cost u+1)) ∧
    (near z b=true → s.tailTurn.valid=true ∧ s.listed u=s.tailTurn.listed u ∧ (s.listed u=true → s.cost u≤s.tailTurn.cost u+1)) := by
  set_option maxRecDepth 20000 in
  set_option maxHeartbeats 7000000 in
  decide

open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal

/-- Converse for physical paths: arbitrary neutral right rotations followed
by a one-turn external exit can never add a third port, nor beat the schedule. -/
theorem exit_lower_bound (g : Frame α ι e) (B : Rim e g.mate) {n p q}
    (quiet : QuietSteps g n p q) {u : Fin 5} (out : PortExit g q (B.f u)) :
    ∀ (s : Order) (A X Y : List α), A.getLast?=some (B.f s.k) → s.valid=true →
      p=s.path B A X Y → p.Nodup → p.Chain' (fun x y => e x y=true) →
      s.listed u=true ∧ s.cost u≤n := by
  induction quiet with
  | nil p =>
    intro s A X Y ha ok frm nd _
    subst p
    obtain ⟨ready,_⟩ := metric_laws _ _ _ _ _ ok u
    obtain ⟨allowed,base⟩ := ready (direct_necessary g B s A X Y ha ok nd out)
    exact ⟨allowed,base.le⟩
  | @cons p t q n move sig _ ih =>
    intro s A X Y ha ok frm nd legal
    subst p
    have perm := reach_perm (Reach.right Reach.start move)
    have ndt := perm.nodup_iff.mpr nd
    have legal' := reach_path g.symm legal (Reach.right Reach.start move)
    have same := (Quiet.block g legal (Relation.ReflTransGen.single ⟨move,sig⟩))
    have no {i : Fin 5} (tip : t.getLast?=some (g.mate (B.f i))) : False := by
      rw [path_last,tip] at same
      have rows := CubicTrap.PentagonFactor.rim_blocks g B
      exact g.outside _ ((Option.some.inj same).symm.trans ((rows s.z).trans (rows i).symm))
    obtain ⟨_,whole,tail⟩ := metric_laws _ _ _ _ _ ok u
    rcases turn_cases g B s A X Y ha ok nd move with h|⟨touch,h⟩|⟨touch,h⟩|⟨_,h⟩|⟨_,h⟩
    · obtain ⟨yes,bound⟩ := ih out s A X Y ha ok h ndt legal'
      exact ⟨yes,by omega⟩
    · obtain ⟨val,same,cost⟩ := whole touch
      obtain ⟨yes,bound⟩ := ih out s.allTurn A Y.reverse X.reverse ha val h ndt legal'
      have high := cost (same.trans yes)
      exact ⟨same.trans yes,le_trans high (Nat.add_le_add_right bound 1)⟩
    · obtain ⟨val,same,cost⟩ := tail touch
      obtain ⟨yes,bound⟩ := ih out s.tailTurn A X Y.reverse ha val h ndt legal'
      have high := cost (same.trans yes)
      exact ⟨same.trans yes,le_trans high (Nat.add_le_add_right bound 1)⟩
    · exact (no h).elim
    · exact (no h).elim

end CubicTrap.PentagonFactor.StrandRoutes
#print axioms CubicTrap.PentagonFactor.StrandRoutes.exit_lower_bound
