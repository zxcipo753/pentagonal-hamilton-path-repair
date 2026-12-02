import SquarePatch
import Mathlib.Data.ZMod.Basic

/-! Cyclic chains of squares with two matching edges at each interface. -/
namespace CubicTrap.Alternating.SplitWreath

abbrev Vertex (m : ℕ) := ZMod m × Bool × Bool

private def next {m : ℕ} (h : ZMod m) (s : Bool) : ZMod m :=
  if s then h+1 else h-1

private theorem back {m : ℕ} (h : ZMod m) (s : Bool) :
    next (next h s) (!s) = h := by cases s <;> simp [next]

private def across {m : ℕ} (x : Vertex m) (i : Bool) : Vertex m := (x.1,!x.2.1,i)
private def mate {m : ℕ} (x : Vertex m) : Vertex m := (next x.1 x.2.1,!x.2.1,x.2.2)

def adj {m : ℕ} (x y : Vertex m) : Bool :=
  decide (y = across x false ∨ y = across x true ∨ y = mate x)

private theorem adj_iff {m : ℕ} (x y : Vertex m) : adj x y = true ↔
    y = across x false ∨ y = across x true ∨ y = mate x := by simp [adj]

theorem symm {m : ℕ} (x y : Vertex m) (h : adj x y = true) : adj y x = true := by
  rcases x with ⟨c,s,b⟩
  rcases (adj_iff ..).mp h with rfl|rfl|rfl
  · cases b <;> simp [adj,across]
  · cases b <;> simp [adj,across]
  · exact (adj_iff ..).mpr (.inr (.inr (by simp [mate,back])))

private theorem next_ne {m : ℕ} (hm : 3 ≤ m) (h : ZMod m) (s : Bool) : next h s ≠ h := by
  have one : (1 : ZMod m) ≠ 0 := by
    intro zero
    have dv := (ZMod.natCast_zmod_eq_zero_iff_dvd 1 m).mp (by simpa using zero)
    have := Nat.le_of_dvd (by decide : 0 < 1) dv
    omega
  cases s <;> simp [next,one]

private def vertices {m : ℕ} (x : Vertex m) : Fin 8 → Vertex m :=
  let y : Vertex m := (x.1,x.2.1,!x.2.2)
  ![x,y,across x false,across x true,mate x,mate y,across (mate x) false,across (mate x) true]

set_option maxHeartbeats 1000000 in
private theorem distinct {m : ℕ} (hm : 3 ≤ m) (x : Vertex m) : Function.Injective (vertices x) := by
  rcases x with ⟨c,s,b⟩
  have hc := next_ne hm c s
  have hs : s ≠ !s := by cases s <;> decide
  have hb : b ≠ !b := by cases b <;> decide
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [vertices,mate,across,hc,Ne.symm hc,hs,Ne.symm hs,hb,Ne.symm hb]

private def embedding {m : ℕ} (hm : 3 ≤ m) (x : Vertex m) : Fin 8 ↪ Vertex m :=
  ⟨vertices x,distinct hm x⟩

theorem patch {m : ℕ} (hm : 3 ≤ m) (x : Vertex m) : SquarePatch adj (embedding hm x) := by
  rcases x with ⟨c,s,b⟩
  let p := embedding hm (c,s,b)
  change SquarePatch adj p
  refine ⟨symm,?_,?_,?_,?_,?_⟩
  · intro i hi
    have eq : i=2 ∨ i=3 ∨ i=4 := by simpa using hi
    rcases eq with rfl|rfl|rfl
    · exact (adj_iff ..).mpr (.inl rfl)
    · exact (adj_iff ..).mpr (.inr (.inl rfl))
    · exact (adj_iff ..).mpr (.inr (.inr rfl))
  · exact symm _ _ ((adj_iff ..).mpr (.inr (.inr rfl)))
  · intro i hi
    have eq : i=2 ∨ i=3 := by simpa using hi
    refine ⟨mate (p i),?_⟩
    intro z hz
    rcases eq with rfl|rfl <;> rcases (adj_iff ..).mp hz with rfl|rfl|h
    all_goals first | exact .inr (.inr h) | cases b <;> simp [p,embedding,vertices,across]
  · intro z hz
    rcases (adj_iff ..).mp hz with rfl|rfl|h
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
    · exact .inl (h.trans (by simp [p,embedding,vertices,mate,back]))
  · intro z hz
    rcases (adj_iff ..).mp hz with rfl|rfl|h
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
    · exact .inl (h.trans (by simp [p,embedding,vertices,mate,back]))

/-- In every split wreath graph, each near-spanning path extends after at most one rotation. -/
theorem complete {m : ℕ} (hm : 3 ≤ m) (x : Vertex m) (p : List (Vertex m))
    (nd : p.Nodup) (hp : p.Chain' (fun u v => adj u v = true))
    (supp : ∀ y, y ∈ p ↔ y ≠ x) :
    ∃ q n, n ≤ 1 ∧ Rotations adj n p q ∧
      (HamiltonOrdering adj (x :: q) ∨ HamiltonOrdering adj (q ++ [x])) :=
  square_patch_completion (patch hm x) p nd hp supp

def graph (m : ℕ) : SimpleGraph (Vertex m) where
  Adj x y := adj x y = true
  symm := symm
  loopless := by
    rintro ⟨c,s,b⟩
    cases s <;> simp [adj,across,mate]

instance (m : ℕ) : DecidableRel (graph m).Adj := fun _ _ => inferInstanceAs (Decidable (_ = true))

theorem degree_three {m : ℕ} [NeZero m] (hm : 3 ≤ m) (x : Vertex m) :
    (graph m).degree x = 3 := by
  have hn : (graph m).neighborFinset x = {across x false,across x true,mate x} := by
    ext y; simp [graph,adj]
  have h1 : across x false ≠ across x true := by simp [across]
  have h2 (b : Bool) : across x b ≠ mate x := by
    intro he
    exact next_ne hm _ _ (congrArg Prod.fst he).symm
  rw [←SimpleGraph.card_neighborFinset_eq_degree,hn]
  simp [h1,h2]

private theorem cross_reach {m} (x : Vertex m) (b : Bool) :
    (graph m).Reachable x (across x b) := by
  apply SimpleGraph.Adj.reachable
  cases b <;> simp [graph,adj]

private theorem mate_reach {m} (x : Vertex m) : (graph m).Reachable x (mate x) :=
  SimpleGraph.Adj.reachable ((adj_iff ..).mpr (.inr (.inr rfl)))

theorem connected {m : ℕ} [NeZero m] : (graph m).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨(0,false,false),?_⟩
  have step (i : ℕ) : (graph m).Reachable (0,false,false) ((i : ZMod m),false,false) := by
    induction i with
    | zero => rw [Nat.cast_zero]
    | succ i ih =>
      have h := (ih.trans (cross_reach _ false)).trans (mate_reach _)
      simpa [across,mate,next] using h
  rintro ⟨c,s,b⟩
  have hc : (graph m).Reachable (0,false,false) (c,false,false) := by simpa using step c.val
  cases s
  · exact (hc.trans (cross_reach _ false)).trans (cross_reach _ b)
  · exact hc.trans (cross_reach _ b)

private def chart {m : ℕ} (x u : Vertex m) : Vertex m :=
  (x.1 + (if x.2.1 then -u.1 else u.1), u.2.1 ^^ x.2.1, u.2.2 ^^ x.2.2)

private def chartEquiv {m : ℕ} (x : Vertex m) : Vertex m ≃ Vertex m where
  toFun := chart x
  invFun u := (if x.2.1 then x.1-u.1 else u.1-x.1,u.2.1 ^^ x.2.1,u.2.2 ^^ x.2.2)
  left_inv := by
    rintro ⟨c,s,b⟩
    rcases x with ⟨d,a,j⟩
    cases a <;> simp [chart]
  right_inv := by
    rintro ⟨c,s,b⟩
    rcases x with ⟨d,a,j⟩
    cases a <;> simp [chart]

private theorem chart_across {m} (x u : Vertex m) (v : Bool) :
    chart x (across u v) = across (chart x u) (v ^^ x.2.2) := by
  rcases x with ⟨c,s,b⟩; cases s <;> simp [chart,across]

private theorem chart_mate {m} (x u : Vertex m) :
    chart x (mate u) = mate (chart x u) := by
  rcases x with ⟨c,s,b⟩
  rcases u with ⟨d,a,j⟩
  cases s <;> cases a <;> simp [chart,mate,next] <;> ring

private def chartIso {m} (x : Vertex m) : graph m ≃g graph m where
  toEquiv := chartEquiv x
  map_rel_iff' := by
    intro u v
    change adj (chart x u) (chart x v) = true ↔ adj u v = true
    rw [adj_iff,adj_iff]
    have h (b : Bool) : across (chart x u) b = chart x (across u (b ^^ x.2.2)) := by
      simp [chart_across]
    rw [h,h,←chart_mate]
    have inj := (chartEquiv x).injective
    change Function.Injective (chart x) at inj
    simp only [inj.eq_iff]
    cases hb : x.2.2 <;> simp [or_comm,or_left_comm]

theorem transitive (m : ℕ) (x y : Vertex m) :
    ∃ f : graph m ≃g graph m, f x = y := by
  have hb (z : Vertex m) : chartIso z (0,false,false) = z := by
    rcases z with ⟨c,s,b⟩; cases s <;> simp [chartIso,chartEquiv,chart]
  refine ⟨(chartIso x).symm.trans (chartIso y),?_⟩
  change chartIso y ((chartIso x).symm x) = y
  have hx : (chartIso x).symm x = (0,false,false) := by
    calc
      _ = (chartIso x).symm (chartIso x (0,false,false)) := congrArg _ (hb x).symm
      _ = _ := RelIso.symm_apply_apply _ _
  rw [hx,hb]

end CubicTrap.Alternating.SplitWreath
#print axioms CubicTrap.Alternating.SplitWreath.complete
