import HaarPalette
import ColourBound
import PartialTransit
import FrontCloseBound
import PentSaturation
import HoleFullProtocol

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open private ends_separate from PentSaturation
variable {α ι : Type} {e : α → α → Bool}

/-- Some rotation ordering of the given path has an endpoint adjacent to the hole. -/
def RotationExposure (e : α → α → Bool) (p : List α) (h : α) : Prop :=
  ∃ q z, Reach e p q ∧ IsEnd q z ∧ e z h=true

theorem RotationExposure.prepend {p q : List α} {h : α} (pre : Reach e p q)
    (goal : RotationExposure e q h) : RotationExposure e p h := by
  obtain ⟨t,z,run,hz,ed⟩ := goal
  exact ⟨t,z,tailReach pre run,hz,ed⟩

theorem no_root_growth {p : List α} {h : α} (support : ∀ v,v∈p ↔ v≠h)
    (fail : ¬RotationExposure e p h) : ¬CanGrowRight e p := by
  rintro ⟨q,z,x,rt,lz,absent,ed⟩
  have eqv : x=h := by by_contra ne; exact absent ((support _).mpr ne)
  exact fail ⟨q,z,rt.reach,.inr lz,eqv ▸ ed⟩

theorem RootPalette.inherit {g : Frame α ι e} {p q : List α} {i j : Fin 5}
    (pal : RootPalette g p i j) (h : Rooted e p q) : RootPalette g q i j :=
  fun _ _ _ _ r => pal _ _ _ _ (h.trans r)

def rimMirror {m : α → α} (B : Rim e m) : Rim e m where
  f := ⟨fun i => B.f (-i), fun _ _ h => neg_injective (B.f.injective h)⟩
  adj := by
    intro i x
    change e (B.f (-i)) x=true ↔ _
    rw [B.adj]
    change _ ↔ x=B.f (-(i-1)) ∨ x=B.f (-(i+1)) ∨ x=m (B.f (-i))
    rw [show -i-1=-(i+1) by abel,show -i+1=-(i-1) by abel,or_left_comm]
  external := fun i j => B.external _ _

/-- When both endpoints lie on the punctured pentagon, either one sees
the hole or the two endpoints close the entire path into a cycle. -/
theorem ends_in_puncture (g : Frame α ι e) (B : Rim e g.mate) {p : List α} {a b : Fin 5}
    (nd : p.Nodup) (lg : p.Chain' (fun x y => e x y=true)) (length : 2≤p.length)
    (sup : ∀ v,v∈p ↔ v≠B.f 0) (first : p.head?=some (B.f a)) (last : p.getLast?=some (B.f b)) :
    RotationExposure e p (B.f 0) := by
  have ne := ends_separate nd length first last
  have hm : B.f a∈p := by
    obtain ⟨t,ht⟩ := List.head?_eq_some_iff.mp first
    simp [ht]
  have aa : a≠0 := fun eqv => (sup _).mp hm (congrArg B.f eqv)
  have bb : b≠0 := fun eqv => (sup _).mp (List.mem_of_getLast? last) (congrArg B.f eqv)
  have see (i : Fin 5) (h : i=1 ∨ i=4) : e (B.f i) (B.f 0)=true := by
    rcases h with rfl|rfl
    · exact (B.adj ..).mpr (.inl rfl)
    · exact (B.adj ..).mpr (.inr (.inl rfl))
  by_cases front : a=1 ∨ a=4
  · exact ⟨p,B.f a,.start,.inl first,see _ front⟩
  by_cases back : b=1 ∨ b=4
  · exact ⟨p,B.f b,.start,.inr last,see _ back⟩
  have close : e (B.f b) (B.f a)=true := by
    apply (B.adj ..).mpr
    have neq : a≠b := fun eqv => ne (congrArg B.f eqv)
    have near : a=b-1 ∨ a=b+1 := (show ∀ a b : Fin 5, a≠0 → b≠0 → a≠1 → a≠4 → b≠1 → b≠4 →
      a≠b → a=b-1 ∨ a=b+1 by decide) a b aa bb (fun h => front (.inl h)) (fun h => front (.inr h))
        (fun h => back (.inl h)) (fun h => back (.inr h)) neq
    exact near.elim (fun eqv => .inl (congrArg _ eqv)) (fun eqv => .inr (.inl (congrArg _ eqv)))
  obtain ⟨q,_,_,steps,endpt⟩ := closed_expose_bounded lg first last close
    ((sup (B.f 1)).mpr (fun eqv => (by decide : (1:Fin 5)≠0) (B.f.injective eqv)))
  exact ⟨q,B.f 1,steps.reach,endpt,see _ (.inl rfl)⟩

/-- A permitted transition between two given blocks identifies its colour
because the quotient is simple. -/
theorem palette_port {g : Frame α ι e} (simple : g.simplePorts) {p q t : List α}
    {i j : Fin 5} {n L : ℕ} (pal : RootPaletteWithin g p i j L) (before : n<L)
    (reach : RightRun e g.mate 0 n p q) (move : t∈rightMoves e q)
    {z w u : α} (lz : q.getLast?=some z) (lw : t.getLast?=some w) (old : g.block z=g.block u)
    (newb : g.block w=g.block (g.mate u)) : (g.coord u).2=i ∨ (g.coord u).2=j := by
  have neq : g.block z≠g.block w := fun eqv => g.outside u (newb.symm.trans (eqv.symm.trans old))
  have ident (k : Fin 5) (eqv : g.block w=g.colourStep (g.block z) k) : (g.coord u).2=k := by
    let v := g.coord.symm (g.block z,k)
    have same : u=v := simple u v (by simpa [v,Frame.block] using old.symm) (newb.symm.trans eqv)
    exact (congrArg (fun a => (g.coord a).2) same).trans (by simp [v])
  exact (pal n q t z w before reach move lz lw neq).elim (fun h => .inl (ident i h)) (fun h => .inr (ident j h))

theorem palette_cross {g : Frame α ι e} (simple : g.simplePorts) {p q t : List α}
    {i j : Fin 5} {n L : ℕ} (pal : RootPaletteWithin g p i j L) (before : n<L)
    (reach : RightRun e g.mate 0 n p q) {u : α} (cross : Cross g q t u) :
    (g.coord u).2=i ∨ (g.coord u).2=j := by
  obtain ⟨a,b⟩ := cross_blocks cross
  cases hz : q.getLast? with
  | none => simp [hz] at a
  | some z =>
    cases hw : t.getLast? with
    | none => simp [hw] at b
    | some w => exact palette_port simple pal before reach cross.move hz hw (by simpa [hz] using a) (by simpa [hw] using b)

theorem puncture_pair (g : Frame α ι e) (simple : g.simplePorts) (B : Rim e g.mate)
    {p : List α} {i j : Fin 5} (nd : p.Nodup) (lg : p.Chain' (fun x y => e x y=true))
    (last : p.getLast?=some (B.f 2)) (root : p.head?≠some (B.f 1)) (missing : B.f 0∉p)
    (stuck : ¬CanGrowRight e p) (pal : RootPaletteWithin g p i j 2) :
    ((g.coord (B.f 2)).2=i ∨ (g.coord (B.f 2)).2=j) ∧
    ((g.coord (B.f 3)).2=i ∨ (g.coord (B.f 3)).2=j) := by
  obtain ⟨_,_,⟨_,gain,blk⟩,loss,_,_,_⟩ := partial_block_transit g B nd lg last root missing stuck
  have rim := ((g.adj (B.f 2) (B.f 3)).mp ((B.adj 2 _).mpr (.inr (.inl rfl)))).resolve_left
    (fun h => B.external 2 3 h.symm)
  exact ⟨palette_port simple pal (by decide : 0<2) (.start (Nat.zero_le _)) gain.move last gain.last rfl blk,
    palette_port simple pal (by decide : 0<2) (.start (Nat.zero_le _)) loss.move last loss.last rim.1 rfl⟩

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.puncture_pair
