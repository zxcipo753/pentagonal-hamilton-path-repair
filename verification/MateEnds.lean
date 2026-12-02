import PuncturedRim
import FrontCloseBound

namespace CubicTrap.PentagonFactor
open Posa PosaExchange SharpRepair Alternating PentEscape
open private CubicTrap.Alternating.first_uses CubicTrap.Alternating.peel_uses from LadderDegree
open private forced_two ends_separate flip_reach from PentSaturation
variable {α ι : Type} {e : α → α → Bool}

private theorem wedge_pivots {x d b a z : α} (l r : List α)
    (hz : (x::d::b::(l++a::r)).getLast?=some z)
    (xa : e x a=true) (zb : e z b=true) :
    ∃ q, Reach e (x::d::b::(l++a::r)) q ∧ IsEnd q d := by
  let p := x::d::b::(l++a::r)
  let t := l.reverse++b::d::x::a::r
  let u := l.reverse++b::(d::x::a::r).reverse
  have inv : t.reverse∈rightMoves e p.reverse := by
    rw [rightMoves, List.getLast?_reverse]
    change _ ∈ turnsFrom e x _
    apply turnsFrom_iff.mpr
    refine ⟨r.reverse,a,(x::d::b::l).reverse,?_,xa,?_⟩ <;>
      simp [p,t,List.reverse_append,List.append_assoc]
  have old : (a::r).getLast?=some z := by
    have eqv : p=(x::d::b::l)++(a::r) := rfl
    change p.getLast?=some z at hz
    simpa only [eqv,List.getLast?_append_of_ne_nil _ (by simp : a::r≠[])] using hz
  have tip : t.getLast?=some z := by
    have eqv : t=(l.reverse++[b,d,x])++(a::r) := by simp [t,List.append_assoc]
    simpa only [eqv,List.getLast?_append_of_ne_nil _ (by simp : a::r≠[])] using old
  have move : u∈rightMoves e t := by
    rw [rightMoves,tip]; apply turnsFrom_iff.mpr
    exact ⟨l.reverse,b,d::x::a::r,rfl,zb,rfl⟩
  have before : Reach e p t := by simpa only [List.reverse_reverse] using (Reach.left (.start : Reach e p p) inv)
  refine ⟨u,before.right move,.inr ?_⟩
  have ends : u=(l.reverse++[b]++(x::a::r).reverse)++[d] := by simp [u,List.append_assoc]
  rw [ends,List.getLast?_append_of_ne_nil _ (by simp)]
  rfl

private theorem wedge_shape {p : List α} {x d b : α}
    (nd : p.Nodup) (head : p.head?=some x) (dx : Uses p d x) (db : Uses p d b)
    (xd : x≠d) (xb : x≠b) : ∃ s, p=x::d::b::s := by
  obtain ⟨s,rfl⟩ := List.head?_eq_some_iff.mp head
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp
    ((CubicTrap.Alternating.first_uses (List.nodup_cons.mp nd).1).mp (uses_symm dx))
  have su : Uses (d::t) d b := by
    rcases (CubicTrap.Alternating.peel_uses ..).mp db with (⟨eqv,_⟩|⟨_,eqv⟩)|tail
    · exact (xd eqv.symm).elim
    · exact (xb eqv.symm).elim
    · exact tail
  obtain ⟨s,rfl⟩ := List.head?_eq_some_iff.mp
    ((CubicTrap.Alternating.first_uses (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1).mp su)
  exact ⟨_,rfl⟩

private theorem wedge_expose {p : List α} {x d b a z : α} (nd : p.Nodup)
    (head : p.head?=some x) (last : p.getLast?=some z) (dx : Uses p d x) (db : Uses p d b)
    (xd : x≠d) (xb : x≠b) (ax : a≠x) (ad : a≠d) (ab : a≠b)
    (am : a∈p) (xa : e x a=true) (exit : z=b ∨ e z b=true) :
    ∃ q, Reach e p q ∧ IsEnd q d := by
  obtain ⟨s,rfl⟩ := wedge_shape nd head dx db xd xb
  have has : a∈s := by simpa [ax,ad,ab] using am
  obtain ⟨l,r,rfl⟩ := List.append_of_mem has
  rcases exit with h|edge
  · subst z
    have outside : b∉l++a::r := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2).1
    have eqv : x::d::b::(l++a::r)=(x::d::b::l)++(a::r) := rfl
    rw [eqv,List.getLast?_append_of_ne_nil _ (by simp)] at last
    exact (outside (List.mem_append_right _ (List.mem_of_getLast? last))).elim
  · exact wedge_pivots l r last xa edge

/-- If both ends are in the pentagon of the missing vertex's matching mate,
ordinary two-ended rotations expose that mate. -/
theorem mate_ends_expose (g : Frame α ι e) (B : Rim e g.mate) {p : List α}
    (nd : p.Nodup) (legal : p.Chain' (fun x y => e x y=true))
    (support : ∀ v,v∈p ↔ v≠g.mate (B.f 0)) {i j : Fin 5}
    (head : p.head?=some (B.f i)) (last : p.getLast?=some (B.f j)) :
    ∃ q z, Reach e p q ∧ IsEnd q z ∧ e z (g.mate (B.f 0))=true := by
  have all (k : Fin 5) : B.f k∈p := (support _).mpr (B.external 0 k).symm
  have touch := (B.adj 0 _).mpr (Or.inr (Or.inr rfl))
  suffices showTip : ∃ q, Reach e p q ∧ IsEnd q (B.f 0) by
    obtain ⟨q,run,tip⟩ := showTip
    exact ⟨q,_,run,tip,touch⟩
  by_cases initial : IsEnd p (B.f 0)
  · exact ⟨p,.start,initial⟩
  have forced := forced_two (a:=B.f 4) (b:=B.f 1) nd (all 0) initial (by
    intro y uy
    rcases (B.adj 0 _).mp (uses_legal g.symm legal uy) with a|b|h
    · exact .inl a
    · exact .inr b
    · exact ((support _).mp (uses_mem_right uy) h).elim)
  have sep {k l : Fin 5} (h : k≠l) : B.f k≠B.f l := fun eqv => h (B.f.injective eqv)
  have oriented {t : List α} {k l : Fin 5} (nt : t.Nodup)
      (hd : t.head?=some (B.f k)) (tl : t.getLast?=some (B.f l))
      (f4 : Uses t (B.f 0) (B.f 4)) (f1 : Uses t (B.f 0) (B.f 1))
      (contains : ∀ m,B.f m∈t)
      (cases : (k=1 ∧ (l=3 ∨ l=4)) ∨ (k=4 ∧ l=2)) :
      ∃ q, Reach e t q ∧ IsEnd q (B.f 0) := by
    rcases cases with ⟨rfl,altern⟩|⟨rfl,rfl⟩
    · apply wedge_expose nt hd tl f1 f4 (sep (by decide)) (sep (by decide))
        (sep (by decide : (2:Fin 5)≠1)) (sep (by decide)) (sep (by decide)) (contains 2)
        ((B.adj 1 _).mpr (.inr (.inl rfl)))
      rcases altern with rfl|rfl
      · exact .inr ((B.adj 3 _).mpr (.inr (.inl rfl)))
      · exact .inl rfl
    · exact wedge_expose nt hd tl f4 f1 (sep (by decide)) (sep (by decide))
        (sep (by decide : (3:Fin 5)≠4)) (sep (by decide)) (sep (by decide)) (contains 3)
        ((B.adj 4 _).mpr (.inl rfl)) (.inr ((B.adj 2 _).mpr (.inl rfl)))
  have split : ∀ k l : Fin 5, k=0 ∨ l=0 ∨ k=l ∨ (k=l-1 ∨ k=l+1) ∨
      ((k=1 ∧ (l=3 ∨ l=4)) ∨ (k=4 ∧ l=2)) ∨
      ((l=1 ∧ (k=3 ∨ k=4)) ∨ (l=4 ∧ k=2)) := by decide
  rcases split i j with rfl|rfl|rfl|edge|fr|rr
  · exact (initial (.inl head)).elim
  · exact (initial (.inr last)).elim
  · have two : 2≤p.length := by
      obtain ⟨s,eqv⟩ := List.head?_eq_some_iff.mp head
      rw [eqv]
      cases s with
      | nil =>
        exfalso
        have m0 := all 0
        have m1 := all 1
        rw [eqv] at m0 m1
        simp at m0 m1
        exact (by decide : (0:Fin 5)≠1) (m0.trans m1.symm)
      | cons a t => simp
    exact (ends_separate nd two head last rfl).elim
  · have c : e (B.f j) (B.f i)=true := (B.adj j _).mpr (edge.elim
      (fun h => .inl (congrArg B.f h)) (fun h => .inr (.inl (congrArg B.f h))))
    obtain ⟨q,n,_,rot,ex⟩ := closed_expose_bounded legal head last c (all 0)
    exact ⟨q,rot.reach,ex⟩
  · exact oriented nd head last forced.1 forced.2 all fr
  · obtain ⟨q,reach,tip⟩ := oriented (List.nodup_reverse.mpr nd) (by simpa using last)
      (by simpa using head) (by simpa [Uses,reverse_edges] using forced.1)
      (by simpa [Uses,reverse_edges] using forced.2) (fun k => List.mem_reverse.mpr (all k)) rr
    refine ⟨q.reverse,by simpa using flip_reach reach,?_⟩
    rcases tip with a|b
    · exact .inr (by simpa using a)
    · exact .inl (by simpa using b)

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.mate_ends_expose
