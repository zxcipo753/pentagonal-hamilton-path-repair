import HoleCoreOrbit
import Mathlib.Combinatorics.SimpleGraph.Girth

namespace CubicTrap.HoleSubdivision.HoleGraph
open HoleSubdivision
variable {V : Type} (G : SimpleGraph V) (h : V)

/-- Surviving vertices other than the neighbours of the hole. -/
abbrev Old := {v : V // v ≠ h ∧ ¬G.Adj h v}
/-- The bivalent vertices of the punctured cubic graph. -/
abbrev New := G.neighborSet h

def vertex : Tag (Old G h) (New G h) → V
  | .inl a => a.val
  | .inr i => i.val

noncomputable def raw (a b : Tag (Old G h) (New G h)) : Bool := by
  classical exact decide (G.Adj (vertex G h a) (vertex G h b))

def between (f : Sym2 (Old G h)) (i : New G h) : Prop :=
  ∃ a b : Old G h, a ≠ b ∧ f=s(a,b) ∧ G.Adj a.val i.val ∧ G.Adj b.val i.val

private theorem between_pair (a b : Old G h) (i : New G h) :
    between G h s(a,b) i ↔ a≠b ∧ G.Adj a.val i.val ∧ G.Adj b.val i.val := by
  constructor
  · rintro ⟨x,y,ne,eqv,ax,ay⟩
    rcases Sym2.eq_iff.mp eqv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨ne,ax,ay⟩
    · exact ⟨ne.symm,ay,ax⟩
  · rintro ⟨ne,ax,ay⟩
    exact ⟨a,b,ne,rfl,ax,ay⟩

noncomputable def mark (f : Sym2 (Old G h)) : Option (New G h) := by
  classical
  exact if existsMark : ∃ m, between G h f m then some existsMark.choose else none

/-- The suppressed simple graph on the old vertices. -/
noncomputable def core (x y : Old G h) : Bool := by
  classical exact decide (G.Adj x.val y.val ∨ ∃ m, between G h s(x,y) m)

private theorem triangle {a b c : V} (large : 5 ≤ G.egirth)
    (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a) : False := by
  let w : G.Walk a a := .cons ab (.cons bc (.cons ca .nil))
  have circle : w.IsCycle := by
    simp [w,SimpleGraph.Walk.cons_isCycle_iff,SimpleGraph.Walk.cons_isPath_iff,
      Sym2.eq_iff,ab.ne,ab.ne.symm,bc.ne,bc.ne.symm,ca.ne,ca.ne.symm]
  have lower := SimpleGraph.le_egirth.mp large a w circle
  change (5 : ℕ∞) ≤ 3 at lower
  exact (by decide : ¬ (5 : ℕ∞) ≤ 3) lower

private theorem square {a b c d : V} (large : 5 ≤ G.egirth)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a)
    (ac : a≠c) (bd : b≠d) : False := by
  let w : G.Walk a a := .cons ab (.cons bc (.cons cd (.cons da .nil)))
  have circle : w.IsCycle := by
    simp [w,SimpleGraph.Walk.cons_isCycle_iff,SimpleGraph.Walk.cons_isPath_iff,Sym2.eq_iff,
      ab.ne,ab.ne.symm,bc.ne,bc.ne.symm,cd.ne,cd.ne.symm,da.ne,da.ne.symm,
      ac,ac.symm,bd,bd.symm]
  have lower := SimpleGraph.le_egirth.mp large a w circle
  change (5 : ℕ∞) ≤ 4 at lower
  exact (by decide : ¬ (5 : ℕ∞) ≤ 4) lower

theorem model (large : 5 ≤ G.egirth) : Subdivided (mark G h) (raw G h) := by
  classical
  constructor
  · intro a b edge
    have ab : G.Adj a.val b.val := of_decide_eq_true edge
    have no : ¬ ∃ m, between G h s(a,b) m := by
      rintro ⟨m,hm⟩
      obtain ⟨_,am,bm⟩ := (between_pair G h a b m).mp hm
      exact triangle G large ab bm am.symm
    simp [mark,no]
  · intro i j
    have no : ¬ G.Adj i.val j.val := fun ij => triangle G large i.property ij j.property.symm
    simp [raw,vertex,no]
  · intro a i b ne ai ib
    have am : G.Adj a.val i.val := of_decide_eq_true ai
    have mb : G.Adj i.val b.val := of_decide_eq_true ib
    have yes : ∃ m, between G h s(a,b) m :=
      ⟨i,(between_pair G h a b i).mpr ⟨ne,am,mb.symm⟩⟩
    have only : yes.choose=i := by
      apply Subtype.ext
      by_contra bad
      obtain ⟨_,aj,bj⟩ := (between_pair G h a b yes.choose).mp yes.choose_spec
      exact square G large aj bj.symm mb.symm am.symm (fun eqv => ne (Subtype.ext eqv)) bad
    simp [mark,yes,only]

theorem loopless (x : Old G h) : core G h x x=false := by
  classical simp [core,between_pair]

theorem chord_lift (z x : Old G h) (ed : core G h z x=true) (blank : mark G h s(x,z)=none) :
    raw G h (.inl z) (.inl x)=true := by
  classical
  rcases (of_decide_eq_true ed : G.Adj z.val x.val ∨ ∃ m, between G h s(z,x) m) with adj|other
  · exact decide_eq_true adj
  · rw [show s(x,z)=s(z,x) from Sym2.eq_swap] at blank
    simp [mark,other] at blank

/-- Canonical first-exit certificate in any graph of girth at least five:
a core rotation deleting a marked edge eventually exposes a neighbour of h
in the ordinary path-rotation dynamics of its subdivision. -/
theorem omission_repairs {p q : List (Old G h)} (nd : p.Nodup) (all : Covers (mark G h) p)
    (r : Posa.Reach (core G h) p q) (miss : ¬Covers (mark G h) q) :
    exposed (raw G h) (expand (mark G h) p) :=
  first_missing_mark nd all (loopless G h) (chord_lift G h) r miss

end CubicTrap.HoleSubdivision.HoleGraph
#print axioms CubicTrap.HoleSubdivision.HoleGraph.model
#print axioms CubicTrap.HoleSubdivision.HoleGraph.omission_repairs
