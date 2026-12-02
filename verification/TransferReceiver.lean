import TransferPivotBound
import RimCenter
import ClosedStrandTarget
namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open private CubicTrap.PentagonFactor.front_turn_exposes from GenericFarTurn
open private CubicTrap.PentagonFactor.forced_two from PentSaturation
open private CubicTrap.PentagonFactor.clear_rim from ClosedStrandTarget
variable {α ι : Type} {e : α → α → Bool}

private theorem tip_turn {k : α → α → Bool} {P : List α} {y a b c m : α}
    (nd : P.Nodup) (tip : P.getLast?=some y) (distinct : [y,a,b,c,m].Nodup)
    (ya : Uses P y a) (ab : Uses P a b) (bc : Uses P b c) (cm : Uses P c m)
    (chord : k y m=true) : ∃Q, Q∈rightMoves k P ∧ Q.getLast?=some c := by
  have flip {u v} (h : Uses P u v) : Uses P.reverse u v := by simpa only [Uses,reverse_edges] using h
  obtain ⟨Q,move,hit⟩ := CubicTrap.PentagonFactor.front_turn_exposes (List.nodup_reverse.mpr nd)
    (by simpa using tip) distinct (flip ya) (flip ab) (flip bc) (flip cm) chord
  exact ⟨Q.reverse,by simpa using move,by simpa using hit⟩

/-- A full receiving pentagon with three silent matching ports puts its
marked port at the moving end in at most one protected, root-fixed turn. -/
theorem receiver_one_turn [DecidableEq α] (g : Frame α ι e) (B : Rim e g.mate)
    (f : α) {P : List α} {r : α} (nd : P.Nodup) (lg : EdgeChain e P)
    (head : P.head?=some r) (apart : ∀t,r≠B.f t) (all : ∀t,B.f t∈P)
    (off : ∀t : Fin 5,(t=1 ∨ t=3 ∨ t=4) → ¬Uses P (B.f t) (g.mate (B.f t))) :
    P.getLast?=some (B.f 1) ∨ ∃Q, Q∈rightMoves (withoutEdge e f (g.mate f)) P ∧
      Q.getLast?=some (B.f 1) := by
  by_cases finish : P.getLast?=some (B.f 1)
  · exact .inl finish
  right
  have moving {t : Fin 5} (h : IsEnd P (B.f t)) : P.getLast?=some (B.f t) :=
    h.elim (fun a => (apart t (Option.some.inj (head.symm.trans a))).elim) id
  have mid : ¬IsEnd P (B.f 1) := fun h => finish (moving h)
  have far := far_tip_dichotomy g B nd lg all
    ⟨r,List.mem_of_mem_head? (by simp [head]),apart⟩ mid off
  let v := B.f
  have inj : Function.Injective v := B.f.injective
  have sides {t : Fin 5} (sel : t=1 ∨ t=3 ∨ t=4) (nt : ¬IsEnd P (v t)) :
      Uses P (v t) (v (t+1)) ∧ Uses P (v t) (v (t-1)) := by
    apply CubicTrap.PentagonFactor.forced_two nd (all t) nt
    intro x used
    rcases (B.adj t x).mp (uses_legal g.symm lg used) with h|h|h
    · exact .inr h
    · exact .inl h
    · exact (off t sel (h ▸ used)).elim
  have one := sides (t:=1) (by decide) mid
  rcases far with ⟨ty,nt⟩|⟨ty,nt⟩
  · have four := sides (t:=4) (by decide) nt
    have ds : [v 3,v 4,v 0,v 1,v 2].Nodup :=
      List.Nodup.map inj (by decide : ([3,4,0,1,2] : List (Fin 5)).Nodup)
    exact tip_turn nd (moving ty) ds (uses_symm four.2) four.1 (uses_symm one.2) one.1
      (CubicTrap.PentagonFactor.clear_rim g f _ _ ((B.adj 3 _).mpr (.inl rfl)) (B.external 3 2).symm)
  · have three := sides (t:=3) (by decide) nt
    have ds : [v 4,v 3,v 2,v 1,v 0].Nodup :=
      List.Nodup.map inj (by decide : ([4,3,2,1,0] : List (Fin 5)).Nodup)
    exact tip_turn nd (moving ty) ds (uses_symm three.1) three.2 (uses_symm one.1) one.2
      (CubicTrap.PentagonFactor.clear_rim g f _ _ ((B.adj 4 _).mpr (.inr (.inl rfl))) (B.external 4 0).symm)

/-- If the target has lost its matching neighbour and either rim neighbour,
every legal order of the receiving support with a different root ends there. -/
theorem receiver_forced_tip (g : Frame α ι e) (C : Rim e g.mate) {P : List α}
    (nd : P.Nodup) (lg : EdgeChain e P) (present : C.f 1∈P)
    (other : P.head?≠some (C.f 1)) (external : g.mate (C.f 1)∉P)
    (gap : C.f 0∉P ∨ C.f 2∉P) : P.getLast?=some (C.f 1) := by
  by_contra no
  obtain ⟨c,d,cd,ec,ed⟩ := interior_two nd present other no
  have choices {v} (uv : Uses P (C.f 1) v) : v=C.f 0 ∨ v=C.f 2 := by
    rcases (C.adj 1 v).mp (uses_legal g.symm lg uv) with h|h|h
    · exact .inl h
    · exact .inr h
    · exact (external (h ▸ uses_mem_right uv)).elim
  rcases choices ec with hc|hc <;> rcases choices ed with hd|hd
  · exact cd (hc.trans hd.symm)
  · exact gap.elim (fun h => h (hc ▸ uses_mem_right ec)) (fun h => h (hd ▸ uses_mem_right ed))
  · exact gap.elim (fun h => h (hd ▸ uses_mem_right ed)) (fun h => h (hc ▸ uses_mem_right ec))
  · exact cd (hc.trans hd.symm)

/-- The three matching partners need only lie outside the receiving arm.
No recipient trajectory is an input; its root stays fixed before the transfer. -/
theorem support_forces_transfer [DecidableEq α] (G : SimpleGraph α) (g : Frame α ι e)
    (C : Rim e g.mate) (L R A B : List α) {P : List α} {x u q y f h r : α}
    (rep : ∀i j, e i j=true ↔ G.Adj i j) (nd : P.Nodup) (lg : EdgeChain e P)
    (span : ∀a, a∈P ↔ a≠h) (sees : e x h=true)
    (reach : Reach e P (L.reverse++(x::R)))
    (safe : ¬Uses (L.reverse++(x::R)) f (g.mate f))
    (head : A.head?=some u) (tip : A.getLast?=some y) (loc : g.block y=g.block (g.mate u))
    (own : g.mate u∈q::B) (donor : Rooted (withoutEdge e f (g.mate f)) L (A++q::B))
    (rh : R.head?=some r) (apart : ∀t,r≠C.f t) (present : C.f 1∈R)
    (support : (C.f 0∉R ∨ C.f 2∉R) ∨
      ((∀t,C.f t∈R) ∧ ∀t : Fin 5,(t=3 ∨ t=4) → g.mate (C.f t)∉R))
    (pivot : q=g.mate (C.f 1)) (clear : s(q,C.f 1)≠s(f,g.mate f))
    (distinct : s(f,g.mate f)≠s(u,g.mate u)) :
    HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P := by
  have clean := List.nodup_append.mp ((reach_perm reach).nodup_iff.mpr nd)
  have legR := (List.chain'_append.mp (reach_path g.symm lg reach)).2.1.tail
  have dis {a : α} (al : a∈A++q::B) : a∉R :=
    fun ar => clean.2.2 (List.mem_reverse.mpr ((reach_perm donor.reach).mem_iff.mp al)) (.tail x ar)
  have other : R.head?≠some (g.mate u) :=
    fun hr => dis (List.mem_append_right A own) (List.mem_of_mem_head? (by simp [hr]))
  have qOut : q∉R := dis (List.mem_append_right A (.head _))
  have contact : withoutEdge e f (g.mate f) (C.f 1) q=true := by
    simp [withoutEdge,(C.adj 1 _).mpr (.inr (.inr pivot)),clear]
  have ready : R.getLast?=some (C.f 1) ∨ ∃V, V∈rightMoves (withoutEdge e f (g.mate f)) R ∧
      V.getLast?=some (C.f 1) := by
    rcases support with gap|⟨all,farOut⟩
    · exact .inl (receiver_forced_tip g C (List.nodup_cons.mp clean.2.1).2 legR present
        (fun same => apart 1 (Option.some.inj (rh.symm.trans same))) (pivot ▸ qOut) gap)
    · apply receiver_one_turn g C f (List.nodup_cons.mp clean.2.1).2 legR rh apart all
      intro t z used
      rcases z with rfl|z
      · exact qOut (pivot ▸ uses_mem_right used)
      · exact farOut t z (uses_mem_right used)
  rcases ready with last|⟨V,mv,last⟩
  · exact transfer_completes G g L R A B R rep nd lg span sees reach safe head tip loc own donor
      .refl last other contact distinct
  · exact transfer_completes G g L R A B V rep nd lg span sees reach safe head tip loc own donor
      (.tail .refl mv) last other contact distinct
end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.receiver_one_turn
#print axioms CubicTrap.PentagonFactor.support_forces_transfer
#print axioms CubicTrap.PentagonFactor.receiver_forced_tip
