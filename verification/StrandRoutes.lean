import PentFourLocal
import PentShort
namespace CubicTrap.PentagonFactor.StrandRoutes
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open private CubicTrap.PentagonFactor.last_exc CubicTrap.PentagonFactor.rev_exc
  CubicTrap.PentagonFactor.exit_of_next from PentFourExit
variable {α ι : Type} {e : α → α → Bool}

/-- In traversal order, the root-linked port and the two ordered exterior excursions. -/
structure Order where
  k : Fin 5
  a : Fin 5
  b : Fin 5
  c : Fin 5
  z : Fin 5
  deriving DecidableEq

def near (i j : Fin 5) : Bool := decide (j=i+1 ∨ j=i-1)
def Order.allTurn (s : Order) : Order := ⟨s.k,s.z,s.c,s.b,s.a⟩
def Order.tailTurn (s : Order) : Order := ⟨s.k,s.a,s.b,s.z,s.c⟩

def direct (s : Order) (u : Fin 5) : Bool := (near s.z s.a && u==s.a) || (near s.z s.c && u==s.c)

/-- At most n neutral right turns followed by the one turn crossing port u. -/
def route : ℕ → Order → Fin 5 → Bool
  | 0,s,u => direct s u
  | n+1,s,u => direct s u ||
      (near s.z s.k && route n s.allTurn u) ||
      (near s.z s.b && route n s.tailTurn u)

def Order.path (s : Order) (B : Rim e m) (A X Y : List α) :=
  A ++ excursion m (B.f s.a) X (B.f s.b) ++ excursion m (B.f s.c) Y (B.f s.z)

private theorem local_adj {m : α → α} (B : Rim e m) {i j} (h : near i j=true) : e (B.f i) (B.f j)=true := by
  rcases of_decide_eq_true h with h|h
  · exact (B.adj i _).mpr (.inr (.inl (congrArg B.f h)))
  · exact (B.adj i _).mpr (.inl (congrArg B.f h))

private theorem all_pivot {m : α → α} {s : Order} (B : Rim e m) (A X Y : List α)
    (ha : A.getLast?=some (B.f s.k)) (adj : near s.z s.k=true) :
    Pivot e (s.path B A X Y) (B.f s.z) (B.f s.k) (B.f s.a)
      (s.allTurn.path B A Y.reverse X.reverse) := by
  obtain ⟨l,rfl⟩ := List.getLast?_eq_some_iff.mp ha
  have last : (s.path B (l++[B.f s.k]) X Y).getLast?=some (B.f s.z) := by
    unfold Order.path
    rw [List.getLast?_append_of_ne_nil _ (by simp [excursion])]
    apply CubicTrap.PentagonFactor.last_exc
  let t := [m (B.f s.a)] ++ X ++ [m (B.f s.b),B.f s.b] ++ excursion m (B.f s.c) Y (B.f s.z)
  have ident : B.f s.a::t=excursion m (B.f s.a) X (B.f s.b) ++ excursion m (B.f s.c) Y (B.f s.z) := by
    simp [t,excursion,List.append_assoc]
  refine ⟨last,local_adj B adj,l,t,?_,?_⟩
  · simp [Order.path,t,excursion,List.append_assoc]
  · rw [ident,List.reverse_append,CubicTrap.PentagonFactor.rev_exc,CubicTrap.PentagonFactor.rev_exc]
    simp [Order.path,Order.allTurn,List.append_assoc]

private theorem tail_pivot {m : α → α} {s : Order} (B : Rim e m) (A X Y : List α)
    (adj : near s.z s.b=true) :
    Pivot e (s.path B A X Y) (B.f s.z) (B.f s.b) (B.f s.c)
      (s.tailTurn.path B A X Y.reverse) := by
  have last : (s.path B A X Y).getLast?=some (B.f s.z) := by
    unfold Order.path
    rw [List.getLast?_append_of_ne_nil _ (by simp [excursion])]
    apply CubicTrap.PentagonFactor.last_exc
  let l := A ++ [B.f s.a,m (B.f s.a)] ++ X ++ [m (B.f s.b)]
  let t := [m (B.f s.c)] ++ Y ++ [m (B.f s.z),B.f s.z]
  have ident : B.f s.c::t=excursion m (B.f s.c) Y (B.f s.z) := by simp [t,excursion,List.append_assoc]
  refine ⟨last,local_adj B adj,l,t,?_,?_⟩
  · simp [Order.path,l,t,excursion,List.append_assoc]
  · rw [ident,CubicTrap.PentagonFactor.rev_exc]
    simp [Order.path,Order.tailTurn,l,excursion,List.append_assoc]

/-- Every right turn preserves every matching edge. The bounded length counts
only this neutral prefix; the final crossing rotation is separately recorded. -/
inductive QuietSteps (g : Frame α ι e) : ℕ → List α → List α → Prop
  | nil (p) : QuietSteps g 0 p p
  | cons {p q t n} : q∈rightMoves e p → matchingEdges g.mate p=matchingEdges g.mate q →
      QuietSteps g n q t → QuietSteps g (n+1) p t

theorem QuietSteps.quiet {g : Frame α ι e} {n p q} (h : QuietSteps g n p q) : Quiet g p q := by
  induction h with
  | nil => exact .refl
  | cons m s _ ih => exact (Relation.ReflTransGen.single ⟨m,s⟩).trans ih

private theorem immediate {g : Frame α ι e} (B : Rim e g.mate) (s : Order)
    (A X Y : List α) (u : Fin 5) (h : route 0 s u=true) : PortExit g (s.path B A X Y) (B.f u) := by
  have last : (s.path B A X Y).getLast?=some (B.f s.z) := by
    unfold Order.path
    rw [List.getLast?_append_of_ne_nil _ (by simp [excursion])]
    apply CubicTrap.PentagonFactor.last_exc
  simp only [route,direct,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with ⟨ha,rfl⟩|⟨hc,rfl⟩
  · apply CubicTrap.PentagonFactor.exit_of_next B last (local_adj B ha)
    exact ⟨A,X ++ [g.mate (B.f s.b),B.f s.b] ++ excursion g.mate (B.f s.c) Y (B.f s.z),
      by simp [Order.path,excursion,List.append_assoc]⟩
  · apply CubicTrap.PentagonFactor.exit_of_next B last (local_adj B hc)
    exact ⟨A++excursion g.mate (B.f s.a) X (B.f s.b),Y ++ [g.mate (B.f s.z),B.f s.z],
      by simp [Order.path,excursion,List.append_assoc]⟩

theorem route_sound (g : Frame α ι e) (B : Rim e g.mate) (u : Fin 5) (n : ℕ)
    (s : Order) (A X Y : List α) (ha : A.getLast?=some (B.f s.k))
    (legal : (s.path B A X Y).Chain' (fun x y => e x y=true)) (h : route n s u=true) :
    ∃ j≤n, ∃ q, QuietSteps g j (s.path B A X Y) q ∧ PortExit g q (B.f u) := by
  induction n generalizing s A X Y with
  | zero => exact ⟨0,le_rfl,_,.nil _,immediate B s A X Y u h⟩
  | succ n ih =>
    rw [route] at h
    simp only [Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with (now|⟨can,cont⟩)|⟨can,cont⟩
    · exact ⟨0,Nat.zero_le _,_,.nil _,immediate B s A X Y u now⟩
    · have pv := all_pivot B A X Y ha can
      have eqv := matchCount_neutral g.mate g.invol pv.balance (B.external s.k s.z) (B.external s.k s.a)
      have keep := (neutral_right g legal pv.move eqv.symm).1
      obtain ⟨j,bound,q,seq,out⟩ := ih s.allTurn A Y.reverse X.reverse ha
        (reach_path g.symm legal (.right .start pv.move)) cont
      exact ⟨j+1,by omega,q,.cons pv.move keep seq,out⟩
    · have pv := tail_pivot B A X Y can
      have eqv := matchCount_neutral g.mate g.invol pv.balance (B.external s.b s.z) (B.external s.b s.c)
      have keep := (neutral_right g legal pv.move eqv.symm).1
      obtain ⟨j,bound,q,seq,out⟩ := ih s.tailTurn A X Y.reverse ha
        (reach_path g.symm legal (.right .start pv.move)) cont
      exact ⟨j+1,by omega,q,.cons pv.move keep seq,out⟩
def Order.valid (s : Order) : Bool :=
  decide [s.k,s.a,s.b,s.c,s.z].Nodup && near s.k s.a && near s.b s.c

/-- The two exit ports and their respective numbers of preceding neutral turns. -/
def Order.schedule (s : Order) : (Fin 5 × ℕ) × (Fin 5 × ℕ) :=
  if near s.a s.b then ((s.c,0),(s.b,1))
  else if near s.k s.z then ((s.a,1),(s.z,2))
  else if near s.k s.b then ((s.a,0),(s.c,0))
  else ((s.a,0),(s.c,3))

private theorem schedules :
    ∀ k a b c z : Fin 5, let s : Order := ⟨k,a,b,c,z⟩
    s.valid=true → s.schedule.1.1≠s.schedule.2.1 ∧
    s.schedule.1.2+s.schedule.2.2≤3 ∧
    route s.schedule.1.2 s s.schedule.1.1=true ∧ route s.schedule.2.2 s s.schedule.2.1=true := by
  set_option maxRecDepth 20000 in
  set_option maxHeartbeats 1000000 in
  decide

/-- A rotation-only route to each named neighbouring port. In the three
pairing types the combined neutral length is 1, 3 or 0. Each route ends
with exactly one rotation losing a matching edge. -/
theorem two_scheduled_exits (g : Frame α ι e) (B : Rim e g.mate) (s : Order)
    (A X Y : List α) (ha : A.getLast?=some (B.f s.k))
    (legal : (s.path B A X Y).Chain' (fun x y => e x y=true)) (ok : s.valid=true) :
    let p := s.path B A X Y
    let u := s.schedule.1
    let v := s.schedule.2
    u.1≠v.1 ∧ u.2+v.2≤3 ∧
      (∃ j≤u.2, ∃ q, QuietSteps g j p q ∧ PortExit g q (B.f u.1)) ∧
      (∃ j≤v.2, ∃ q, QuietSteps g j p q ∧ PortExit g q (B.f v.1)) := by
  obtain ⟨diff,bound,one,two⟩ := schedules s.k s.a s.b s.c s.z ok
  exact ⟨diff,bound,route_sound g B _ _ s A X Y ha legal one,
    route_sound g B _ _ s A X Y ha legal two⟩

end CubicTrap.PentagonFactor.StrandRoutes
#print axioms CubicTrap.PentagonFactor.StrandRoutes.two_scheduled_exits
