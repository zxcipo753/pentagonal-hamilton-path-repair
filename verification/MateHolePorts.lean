import PuncturedFull
import SwitchSimulation

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open private forced_two impossible_end prior_edge from PentSaturation
open private CubicTrap.SwitchGeometry.pivot_used from SwitchSimulation
open private CubicTrap.PentEscape.Next from PentEscape
variable {α ι : Type} {e : α → α → Bool}

private theorem pivot_adds (g : Frame α ι e) {p q z y} (nd : p.Nodup)
    (legal : p.Chain' (fun a b => e a b=true))
    (piv : Pivot e p z (g.mate z) y q) (ne : z≠y) : AddsPort g p q z := by
  have sc := matchCount_gain g.mate g.invol piv.balance (g.invol z) (by rwa [g.invol])
  rcases pivot_trichotomy g legal piv with ⟨_,eqv⟩|⟨_,bl,add⟩|⟨_,_,del⟩
  · have eq := congrArg Multiset.card eqv; simp only [matching_card] at eq; omega
  · exact ⟨y,piv,bl,add,gain_fresh ((reach_perm (.right .start piv.move)).nodup_iff.mpr nd) add⟩
  · have eq := congrArg Multiset.card del
    simp only [Multiset.card_add,Multiset.card_singleton,matching_card] at eq
    omega

private def ExitsAt (g : Frame α ι e) (p : List α) (u : α) : Prop :=
  ∃ q t n, n≤1 ∧ RightRun e g.mate 0 n p q ∧ Cross g q t u

private theorem at_light_port (g : Frame α ι e) {p q : List α} {x v}
    (nd : p.Nodup) (lg : p.Chain' (fun a b => e a b=true)) (bad : ¬CanGrowRight e p)
    {n} (short : n≤1) (trace : RightRun e g.mate 0 n p q) (endpt : q.getLast?=some x) (used : Uses q x v) (nv : g.mate x≠v) :
    ExitsAt g p x := by
  have run := rooted_run trace
  have sym := g.symm
  have ndq := (reach_perm run.reach).nodup_iff.mpr nd
  have adj := (g.adj x (g.mate x)).mpr (.inl rfl)
  have mem : g.mate x∈q := by
    by_contra out
    exact bad ⟨q,x,_,run,endpt,fun h => out ((reach_perm run.reach).mem_iff.mpr h),adj⟩
  obtain ⟨y,t,move⟩ := pivot_at endpt mem (fun eqv => g.outside x (congrArg g.block eqv)) adj
  have sep : x≠y := by
    rintro rfl
    exact impossible_end ndq nv (uses_symm (CubicTrap.SwitchGeometry.pivot_used move)) used (.inr endpt)
  exact ⟨q,t,n,short,trace,move.move,.inl (pivot_adds g ndq (reach_path sym lg run.reach) move sep)⟩

/-- The rim vertex opposite the missing external mate always uses both
rim edges while the free end fails to expose any omitted vertex. -/
private theorem hole_sides (g : Frame α ι e) (B : Rim e g.mate) {p q}
    (nd : p.Nodup) (lg : p.Chain' (fun a b => e a b=true)) (bad : ¬CanGrowRight e p)
    (m0 : B.f 0∈p) (out : g.mate (B.f 0)∉p) (root : p.head?≠some (B.f 0))
    (run : Rooted e p q) : Uses q (B.f 0) (B.f 4) ∧ Uses q (B.f 0) (B.f 1) := by
  have perm := reach_perm run.reach
  apply forced_two (perm.nodup_iff.mpr nd) (perm.mem_iff.mpr m0)
  · rintro (h|h)
    · exact root (run.head.symm.trans h)
    · exact bad ⟨q,B.f 0,_,run,h,out,(B.adj ..).mpr (.inr (.inr rfl))⟩
  · intro w edge
    rcases (B.adj 0 w).mp (uses_legal g.symm (reach_path g.symm lg run.reach) edge) with h|h|h
    · exact .inl h
    · exact .inr h
    · exact (out (h ▸ perm.mem_iff.mp (uses_mem_right edge))).elim

private theorem central_exit (g : Frame α ι e) (B : Rim e g.mate) {p}
    (nd : p.Nodup) (lg : p.Chain' (fun a b => e a b=true)) (bad : ¬CanGrowRight e p)
    (all : ∀ i,B.f i∈p) (out : g.mate (B.f 0)∉p) (root₀ : p.head?≠some (B.f 0)) (root₃ : p.head?≠some (B.f 3))
    (tip : p.getLast?=some (B.f 2)) : ExitsAt g p (B.f 1) ∨ ExitsAt g p (B.f 4) := by
  have d {i j : Fin 5} (ne : i≠j) : B.f i≠B.f j := fun eqv => ne (B.f.injective eqv)
  have sides := hole_sides g B nd lg bad (all 0) out root₀ (.refl : Rooted e p p)
  have e21 : e (B.f 2) (B.f 1)=true := (B.adj ..).mpr (.inl rfl)
  have e23 : e (B.f 2) (B.f 3)=true := (B.adj ..).mpr (.inr (.inl rfl))
  obtain ⟨y,q,m⟩ := pivot_at tip (all 1) (d (by decide : (1:Fin 5)≠2)) e21
  have edge := CubicTrap.SwitchGeometry.pivot_used m
  rcases (B.adj 1 y).mp (uses_legal g.symm lg edge) with hy|hy|hy
  · exact (bad ⟨q,B.f 0,_,.tail .refl m.move,hy ▸ m.last,out,(B.adj ..).mpr (.inr (.inr rfl))⟩).elim
  · have order : CubicTrap.PentEscape.Next p (B.f 1) (B.f 2) := by
      obtain ⟨_,_,l,t,sp,_⟩ := m
      exact ⟨l,t,hy ▸ sp⟩
    have back₁ := prior_edge nd (d (by decide : (0:Fin 5)≠2)) (uses_symm sides.2) order
    have back₀ := prior_edge nd (d (by decide : (4:Fin 5)≠1)) sides.1 back₁
    have no23 : ¬Uses p (B.f 3) (B.f 2) := fun used =>
      impossible_end nd (d (by decide : (1:Fin 5)≠3)) (uses_symm (hy ▸ edge)) (uses_symm used) (.inr tip)
    have forced := (forced_two (a:=B.f 4) (b:=g.mate (B.f 3)) nd (all 3)
      (fun h => h.elim root₃ (fun ht => d (by decide : (3:Fin 5)≠2) (Option.some.inj (ht.symm.trans tip)))) (by
        intro x used
        rcases (B.adj 3 x).mp (uses_legal g.symm lg used) with hx|hx|hx
        · exact (no23 (hx ▸ used)).elim
        · exact .inl hx
        · exact .inr hx)).1
    have order₄ := prior_edge nd (d (by decide : (3:Fin 5)≠0)) (uses_symm forced) back₀
    obtain ⟨l,t,sp⟩ := order₄
    let w := l++B.f 3::(B.f 4::t).reverse
    have piv : Pivot e p (B.f 2) (B.f 3) (B.f 4) w := ⟨tip,e23,l,t,sp,rfl⟩
    have run : Rooted e p w := .tail .refl piv.move
    exact .inr (at_light_port g nd lg bad (by decide : 1≤1) (.step (.start (Nat.zero_le _)) piv.move (Nat.zero_le _)) piv.last
      (uses_symm (hole_sides g B nd lg bad (all 0) out root₀ run).1) (B.external 4 0))
  · subst y
    have inv := m.inverse g.symm lg
    have gain : AddsPort g q p (g.mate (B.f 1)) := by
      apply pivot_adds g (y:=B.f 2) ((reach_perm (.right .start m.move)).nodup_iff.mpr nd)
        (reach_path g.symm lg (.right .start m.move)) (by rw [g.invol]; exact inv)
      exact B.external 1 2
    exact .inl ⟨p,q,0,by decide,.start (Nat.zero_le _),m.move,.inr gain⟩

private def mirrorZero {m : α → α} (B : Rim e m) : Rim e m where
  f := ⟨fun i => B.f (-i),fun x y eqv => neg_injective (B.f.injective eqv)⟩
  adj := by
    intro i x
    change e (B.f (-i)) x=true ↔ _
    rw [B.adj]
    change _ ↔ x=B.f (-(i-1)) ∨ x=B.f (-(i+1)) ∨ x=m (B.f (-i))
    have a : ∀ i:Fin 5,-i-1=-(i+1) := by decide
    have b : ∀ i:Fin 5,-i+1=-(i-1) := by decide
    rw [a,b,or_left_comm]
  external := fun i j => B.external _ _

private theorem exits_away (g : Frame α ι e) (B : Rim e g.mate) {p}
    (nd : p.Nodup) (legal : p.Chain' (fun a b => e a b=true))
    (all : ∀ i,B.f i∈p) (out : g.mate (B.f 0)∉p) (root₀ : p.head?≠some (B.f 0))
    (away₂ : p.getLast?=some (B.f 2) → p.head?≠some (B.f 3))
    (away₃ : p.getLast?=some (B.f 3) → p.head?≠some (B.f 2))
    (tip : ∃ i,p.getLast?=some (B.f i)) :
    CanGrowRight e p ∨ ∃ q t u n, n≤1 ∧ RightRun e g.mate 0 n p q ∧ Cross g q t u ∧ (u=B.f 1 ∨ u=B.f 4) := by
  classical
  by_cases bad : CanGrowRight e p
  · exact .inl bad
  right
  obtain ⟨i,last⟩ := tip
  have sides := hole_sides g B nd legal bad (all 0) out root₀ (.refl : Rooted e p p)
  have choose (h : ExitsAt g p (B.f 1) ∨ ExitsAt g p (B.f 4)) :
      ∃ q t u n, n≤1 ∧ RightRun e g.mate 0 n p q ∧ Cross g q t u ∧ (u=B.f 1 ∨ u=B.f 4) := by
    rcases h with ⟨q,t,n,bound,trace,cr⟩|⟨q,t,n,bound,trace,cr⟩
    · exact ⟨q,t,_,n,bound,trace,cr,.inl rfl⟩
    · exact ⟨q,t,_,n,bound,trace,cr,.inr rfl⟩
  fin_cases i
  · exact (bad ⟨p,B.f 0,_,.refl,last,out,(B.adj ..).mpr (.inr (.inr rfl))⟩).elim
  · apply choose (.inl ?_)
    exact at_light_port g nd legal bad (by decide : 0≤1) (.start (Nat.zero_le _)) last (uses_symm sides.2) (B.external 1 0)
  · exact choose (central_exit g B nd legal bad all out root₀ (away₂ last) last)
  · have h := central_exit g (mirrorZero B) nd legal bad (fun j => all (-j)) out root₀ (away₃ last) last
    exact choose h.symm
  · apply choose (.inr ?_)
    exact at_light_port g nd legal bad (by decide : 0≤1) (.start (Nat.zero_le _)) last (uses_symm sides.1) (B.external 4 0)

/-- The opposite end may also belong to this pentagon, provided the
ends are separated and the root does not see the missing mate directly. -/
theorem mate_hole_exits_short_of_separated (g : Frame α ι e) (B : Rim e g.mate) {p}
    (nd : p.Nodup) (legal : p.Chain' (fun a b => e a b=true))
    (all : ∀ i,B.f i∈p) (out : g.mate (B.f 0)∉p) (root₀ : p.head?≠some (B.f 0))
    (apart : ∀ x z,p.head?=some x → p.getLast?=some z → e z x=false)
    (tip : ∃ i,p.getLast?=some (B.f i)) :
    CanGrowRight e p ∨ ∃ q t u n, n≤1 ∧ RightRun e g.mate 0 n p q ∧ Cross g q t u ∧ (u=B.f 1 ∨ u=B.f 4) := by
  apply exits_away g B nd legal all out root₀ _ _ tip
  · intro hz hr
    have no := apart _ _ hr hz
    have yes := (B.adj 2 (B.f 3)).mpr (.inr (.inl rfl))
    simp [no] at yes
  · intro hz hr
    have no := apart _ _ hr hz
    have yes := (B.adj 3 (B.f 2)).mpr (.inl rfl)
    simp [no] at yes

/-- If the active end enters the pentagon whose 0-port is matched to
the hole, a fixed-root orbit with root outside this block either exposes a
missing vertex or crosses one of the two ports flanking 0. -/
theorem mate_hole_exits_short (g : Frame α ι e) (B : Rim e g.mate) {p}
    (nd : p.Nodup) (legal : p.Chain' (fun a b => e a b=true))
    (all : ∀ i,B.f i∈p) (out : g.mate (B.f 0)∉p) (root : ∀ i,p.head?≠some (B.f i))
    (tip : ∃ i,p.getLast?=some (B.f i)) :
    CanGrowRight e p ∨ ∃ q t u n, n≤1 ∧ RightRun e g.mate 0 n p q ∧ Cross g q t u ∧ (u=B.f 1 ∨ u=B.f 4) := by
  exact exits_away g B nd legal all out (root 0) (fun _ => root 3) (fun _ => root 2) tip

theorem mate_hole_exits_of_separated (g : Frame α ι e) (B : Rim e g.mate) {p}
    (nd : p.Nodup) (legal : p.Chain' (fun a b => e a b=true))
    (all : ∀ i,B.f i∈p) (out : g.mate (B.f 0)∉p) (root₀ : p.head?≠some (B.f 0))
    (apart : ∀ x z,p.head?=some x → p.getLast?=some z → e z x=false)
    (tip : ∃ i,p.getLast?=some (B.f i)) :
    CanGrowRight e p ∨ ∃ q t u, Rooted e p q ∧ Cross g q t u ∧ (u=B.f 1 ∨ u=B.f 4) := by
  rcases mate_hole_exits_short_of_separated g B nd legal all out root₀ apart tip with grow|⟨q,t,u,_,_,run,cr,port⟩
  · exact .inl grow
  · exact .inr ⟨q,t,u,rooted_run run,cr,port⟩

theorem mate_hole_exits (g : Frame α ι e) (B : Rim e g.mate) {p}
    (nd : p.Nodup) (legal : p.Chain' (fun a b => e a b=true))
    (all : ∀ i,B.f i∈p) (out : g.mate (B.f 0)∉p) (root : ∀ i,p.head?≠some (B.f i))
    (tip : ∃ i,p.getLast?=some (B.f i)) :
    CanGrowRight e p ∨ ∃ q t u, Rooted e p q ∧ Cross g q t u ∧ (u=B.f 1 ∨ u=B.f 4) := by
  rcases mate_hole_exits_short g B nd legal all out root tip with grow|⟨q,t,u,_,_,run,cr,port⟩
  · exact .inl grow
  · exact .inr ⟨q,t,u,rooted_run run,cr,port⟩

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.mate_hole_exits_short
#print axioms CubicTrap.PentagonFactor.mate_hole_exits_short_of_separated
#print axioms CubicTrap.PentagonFactor.mate_hole_exits
