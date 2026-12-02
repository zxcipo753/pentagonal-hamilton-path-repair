import SwitchRecut
import SwitchSimulation
import PentEscapeFrame
import PentagonRigidity

namespace CubicTrap.SwitchGeometry
open private CubicTrap.PentagonFactor.list_of_edges from PentagonRigidity
open Posa PosaExchange Alternating SharpRepair RootMoves PentagonFactor
variable {α : Type} {e : α → α → Bool}

private theorem step_reverse (sym : ∀ u v, e u v=true → e v u=true) (ir : ∀ z, e z z=false)
    {p q : List α} (legal : p.Chain' (fun u v => e u v=true)) (move : q ∈ rightMoves e p) :
    p ∈ rightMoves e q := by
  cases hz : p.getLast? with
  | none => simp [rightMoves,hz] at move
  | some z => exact right_move_inverse sym legal hz (ir _) move

private theorem undo (sym : ∀ u v, e u v=true → e v u=true) (ir : ∀ z, e z z=false)
    {p q : List α} {n : ℕ} (legal : p.Chain' (fun u v => e u v=true)) (run : Rotations e n p q) :
    Rotations e n q p := by
  induction run with
  | start => exact .start
  | @right n p r q prev move ih =>
    have step : Rotations e 1 q r := .right .start (step_reverse sym ir (reach_path sym legal prev.reach) move)
    simpa only [Nat.add_comm 1] using step.trans (ih legal)
  | @left n p r q prev move ih =>
    have lp := reach_path sym legal prev.reach
    have inv := step_reverse sym ir (List.chain'_reverse.mpr (lp.imp (fun u v => sym u v))) move
    have step : Rotations e 1 q.reverse r := by
      have s := Rotations.left (.start : Rotations e 0 q.reverse q.reverse) (by simpa only [List.reverse_reverse] using inv)
      simpa only [List.reverse_reverse] using s
    simpa only [Nat.add_comm 1] using step.trans (ih legal)

theorem UpTo.symm (sym : ∀ u v, e u v=true → e v u=true) (ir : ∀ z, e z z=false)
    {p q : List α} {n : ℕ} (legal : p.Chain' (fun u v => e u v=true)) (h : UpTo e n p q) :
    UpTo e n q p := by
  rcases h with h|h
  · exact .inl (undo sym ir legal h)
  · exact .inr (by simpa only [List.reverse_reverse] using reverse_run (undo sym ir legal h))

/-- Every two-edge exchange changing both ends of a simple path in a subcubic
graph can be simulated by two-ended rotations up to reversal. The bound is
three unless one path contains an edge joining the other path's two ends. -/
theorem disjoint_switch (sym : ∀ u v, e u v=true → e v u=true) (sub : Subcubic e)
    (ir : ∀ z, e z z=false) {p q : List α} {a b c d : α} (nd : p.Nodup)
    (pp : p.Chain' (fun u v => e u v=true)) (qq : q.Chain' (fun u v => e u v=true))
    (perm : p.Perm q) (budget : AtMost 2 p q)
    (pa : p.head?=some a) (pb : p.getLast?=some b) (qc : q.head?=some c) (qd : q.getLast?=some d)
    (ab : a≠b) (cd : c≠d) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) :
    ∃ n ≤ p.length, UpTo e n p q := by
  classical
  by_cases closing : Uses q a b
  · exact opposite_closes sym nd pp qq perm budget pa pb qc qd ac.symm bc.symm closing
  by_cases closing' : Uses p c d
  · obtain ⟨s,r,t,pr,qt,br,bt⟩ := budget
    obtain ⟨n,l,h⟩ := opposite_closes sym (perm.nodup_iff.mp nd) qq pp perm.symm
      ⟨s,t,r,qt,pr,bt,br⟩ qc qd pa pb ac ad closing'
    exact ⟨n,by simpa only [perm.length_eq] using l,h.symm sym ir qq⟩
  obtain ⟨n,l,h⟩ := simulate_disjoint_open sym sub ir nd pp qq perm budget pa pb qc qd
    ab cd ac ad bc bd closing closing'
  have small : 3 ≤ p.length := by
    have cc : c∈p := perm.mem_iff.mpr (by obtain ⟨t,ht⟩ := List.head?_eq_some_iff.mp qc; simp [ht])
    obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp pa
    cases t with
    | nil => simp [ac.symm] at cc
    | cons y ys =>
      cases ys with
      | nil => have yb : y=b := Option.some.inj pb; simp [yb,ac.symm,bc.symm] at cc
      | cons z zs => simp
  exact ⟨n,l.trans small,h⟩

/-- On a square-free subcubic graph only an exchange retaining precisely one
endpoint can change the two-ended rotation component (orientation ignored). -/
theorem component_change_keeps_one (sym : ∀ u v, e u v=true → e v u=true) (sub : Subcubic e)
    (ir : ∀ z, e z z=false) (square : ExchangeGeometry.SquareFree (fun u v => e u v=true))
    {p q : List α} {a b c d : α} (nd : p.Nodup) (pp : p.Chain' (fun u v => e u v=true))
    (qq : q.Chain' (fun u v => e u v=true)) (perm : p.Perm q) (budget : AtMost 2 p q)
    (pa : p.head?=some a) (pb : p.getLast?=some b) (qc : q.head?=some c) (qd : q.getLast?=some d)
    (ab : a≠b) (cd : c≠d) (outside : ¬ ∃ n, UpTo e n p q) :
    ∃! w, IsEnd p w ∧ IsEnd q w := by
  classical
  have impossible : ¬ (ExchangeGeometry.endBag p = ExchangeGeometry.endBag q) := by
    intro same
    have ee := ExchangeGeometry.same_ends_same_edges sym square pp qq perm budget same
    have hm : a∈ExchangeGeometry.endBag q := same ▸ (show a∈ExchangeGeometry.endBag p by simp [ExchangeGeometry.endBag,pa,pb])
    have pair : a=c ∨ a=d := by simpa [ExchangeGeometry.endBag,qc,qd] using hm
    apply outside
    refine ⟨0,?_⟩
    rcases pair with rfl|rfl
    · have eqv := CubicTrap.PentagonFactor.list_of_edges nd (perm.nodup_iff.mp nd) perm (pa.trans qc.symm) ee
      exact .inl (eqv ▸ Rotations.start)
    · have eqv := CubicTrap.PentagonFactor.list_of_edges nd (List.nodup_reverse.mpr (perm.nodup_iff.mp nd))
        (perm.trans (List.reverse_perm _).symm) (by simpa only [List.head?_reverse] using pa.trans qd.symm)
        (ee.trans (reverse_edges _).symm)
      exact .inr (eqv ▸ Rotations.start)
  have intersects : a=c ∨ a=d ∨ b=c ∨ b=d := by
    by_contra! neg
    obtain ⟨n,_,h⟩ := disjoint_switch sym sub ir nd pp qq perm budget pa pb qc qd ab cd neg.1 neg.2.1 neg.2.2.1 neg.2.2.2
    exact outside ⟨n,h⟩
  have no1 : ¬(a=c ∧ b=d) := by rintro ⟨rfl,rfl⟩; exact impossible (by simp [ExchangeGeometry.endBag,pa,pb,qc,qd])
  have no2 : ¬(a=d ∧ b=c) := by
    rintro ⟨rfl,rfl⟩
    exact impossible (by simp [ExchangeGeometry.endBag,pa,pb,qc,qd,add_comm])
  simp only [IsEnd,pa,pb,qc,qd,Option.some.injEq]
  rcases intersects with rfl|rfl|rfl|rfl
  · refine ⟨a,⟨.inl rfl,.inl rfl⟩,?_⟩
    rintro y ⟨h1|h1,h2|h2⟩ <;> first | exact h1.symm | exact h2.symm | (subst y; simp_all)
  · refine ⟨a,⟨.inl rfl,.inr rfl⟩,?_⟩
    rintro y ⟨h1|h1,h2|h2⟩ <;> first | exact h1.symm | exact h2.symm | (subst y; simp_all)
  · refine ⟨b,⟨.inr rfl,.inl rfl⟩,?_⟩
    rintro y ⟨h1|h1,h2|h2⟩ <;> first | exact h1.symm | exact h2.symm | (subst y; simp_all)
  · refine ⟨b,⟨.inr rfl,.inr rfl⟩,?_⟩
    rintro y ⟨h1|h1,h2|h2⟩ <;> first | exact h1.symm | exact h2.symm | (subst y; simp_all)

/-- The abstract degree condition of the simulation holds in a pentagon
factor with each matching edge leaving its block. -/
theorem frame_subcubic {ι : Type} (g : Frame α ι e) : Subcubic e := by
  intro v a b c d ha hb hc hd
  let left := g.coord.symm (g.block v,(g.coord v).2-1)
  let right := g.coord.symm (g.block v,(g.coord v).2+1)
  have three {u} (edge : e v u=true) : u=g.mate v ∨ u=left ∨ u=right := by
    rcases (g.adj v u).mp edge with h|⟨same,h|h⟩
    · exact .inl h
    · right;right;apply g.coord.injective
      rw [show g.coord right = (g.block v,(g.coord v).2+1) by simp [right]]
      exact Prod.ext same.symm h
    · right;left;apply g.coord.injective
      have pos : (g.coord u).2=(g.coord v).2-1 := by rw [h]; simp
      rw [show g.coord left = (g.block v,(g.coord v).2-1) by simp [left]]
      exact Prod.ext same.symm pos
  rcases three ha with rfl|rfl|rfl <;> rcases three hb with rfl|rfl|rfl <;>
    rcases three hc with rfl|rfl|rfl <;> rcases three hd with rfl|rfl|rfl <;> simp

end CubicTrap.SwitchGeometry
#print axioms CubicTrap.SwitchGeometry.disjoint_switch
#print axioms CubicTrap.SwitchGeometry.frame_subcubic
#print axioms CubicTrap.SwitchGeometry.component_change_keeps_one
