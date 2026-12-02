import HoleDegree
import HoleCaps

namespace CubicTrap.HoleSubdivision.HoleGraph
open Posa PosaExchange SharpRepair
open private oldEnds markAt from HoleNeighborhood
open private from_mark from HoleCoverage
open private between_pair from HoleGraph
open private core_iff from HoleDegree
open private projection_caps from HoleCaps
variable {V : Type} (G : SimpleGraph V) (h : V)
open scoped Classical

/-- Adjacency of an expanded edge, calculated from the core and its labels. -/
def MarkedAdjacent (K : α → α → Bool) (μ : Sym2 α → Option β) : Tag α β → Tag α β → Prop
  | .inl x, .inl y => K x y=true ∧ μ s(x,y)=none
  | .inl x, .inr i | .inr i, .inl x => ∃ y, μ s(x,y)=some i
  | .inr _, .inr _ => False

private theorem raw_rule (x y) : raw G h x y=true ↔ G.Adj (vertex G h x) (vertex G h y) := by
  classical exact decide_eq_true_iff

theorem marked_adjacent_iff [Fintype V] [DecidableRel G.Adj] (cub : ∀ v,G.degree v=3)
    (large : 5≤G.egirth) (x y) : MarkedAdjacent (core G h) (mark G h) x y ↔ raw G h x y=true := by
  have cross (x : Old G h) (i : New G h) : (∃ y, mark G h s(x,y)=some i) ↔ G.Adj x.val i.val := by
    constructor
    · rintro ⟨y,m⟩
      exact ((between_pair G h x y i).mp (from_mark G h m)).2.1
    · intro xi
      obtain ⟨a,b,ab,near⟩ := oldEnds G h cub large i
      rcases (near x.val).mp xi.symm with atH|xa|xb
      · exact (x.property.1 atH).elim
      · exact ⟨b,markAt G h large (Subtype.ext xa ▸ ab) xi ((near _).mpr (.inr (.inr rfl)))⟩
      · exact ⟨a,markAt G h large (Subtype.ext xb ▸ ab.symm) xi ((near _).mpr (.inr (.inl rfl)))⟩
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      constructor
      · rintro ⟨arc,m⟩
        exact chord_lift G h _ _ arc (by rwa [Sym2.eq_swap])
      · intro xy
        exact ⟨(core_iff G h x y).mpr (.inl ((raw_rule G h _ _).mp xy)),
          (model G h large).ordinary _ _ xy⟩
    | inr i => exact (cross x i).trans (raw_rule G h (.inl x) (.inr i)).symm
  | inr i =>
    cases y with
    | inl x => exact (cross x i).trans ((G.adj_comm _ _).trans (raw_rule G h (.inr i) (.inl x)).symm)
    | inr j => simp [MarkedAdjacent,(model G h large).independent]

/-- Omitting a mark after any sequence of two-ended core rotations. -/
def Drops (K : α → α → Bool) (μ : Sym2 α → Option β) (p : List α) : Prop :=
  ∃ q, Reach K p q ∧ ¬Covers μ q

/-- A core ordering, with the optional unused marked subdivisions at its ends. -/
def decorate (μ : Sym2 α → Option β) (b : List α) (l r : Option β) : List (Tag α β) :=
  cap l ++ expand μ b ++ cap r

theorem project_decoration (μ : Sym2 α → Option β) (b : List α) (l r : Option β) :
    project (decorate μ b l r)=b := (projection_caps l r _).trans (project_expand μ b)

/-- A test expressed only in the smaller graph, the three edge labels and
the core starting order. Its only unbounded searches are core rotations. -/
def CoreTest (K : α → α → Bool) (μ : Sym2 α → Option β) (k : ℕ) (s : List α) : Prop :=
  Drops K μ s ∨ ∃ (a b : List α) (l r : Option β), Reach K s a ∧ Covers μ a ∧
    a.Perm b ∧ b.Chain' (fun x y => K x y=true) ∧ AtMost k a b ∧
    let d := decorate μ b l r
    d.Nodup ∧ d.Chain' (MarkedAdjacent K μ) ∧ (∀ t,t∈d) ∧ (markedEnd d ∨ Drops K μ b)

end CubicTrap.HoleSubdivision.HoleGraph
#print axioms CubicTrap.HoleSubdivision.HoleGraph.marked_adjacent_iff
