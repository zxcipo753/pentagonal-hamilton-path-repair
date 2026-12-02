import HoleHamilton

namespace CubicTrap.HoleSubdivision.HoleGraph
open private triangle square between_pair from HoleGraph
open private from_mark from HoleCoverage
variable {V : Type} (G : SimpleGraph V) (h : V)
open scoped Classical

private theorem oldEnds [Fintype V] [DecidableRel G.Adj]
    (cub : ∀ v, G.degree v=3) (large : 5 ≤ G.egirth) (i : New G h) :
    ∃ a b : Old G h, a≠b ∧ ∀ v, G.Adj i.val v ↔ v=h ∨ v=a.val ∨ v=b.val := by
  classical
  let N := (G.neighborFinset i.val).erase h
  have size : N.card=2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset ..).mpr i.property.symm),
        G.card_neighborFinset_eq_degree,cub]
  obtain ⟨a,b,ab,parts⟩ := Finset.card_eq_two.mp size
  have mem (v) : v∈N ↔ v≠h ∧ G.Adj i.val v := by simp [N]
  have old {v} (hv : v∈N) : v≠h ∧ ¬G.Adj h v := by
    obtain ⟨away,iv⟩ := (mem v).mp hv
    exact ⟨away,fun forbidden => triangle G large i.property iv forbidden.symm⟩
  have aN : a∈N := by simp [parts]
  have bN : b∈N := by simp [parts]
  refine ⟨⟨a,old aN⟩,⟨b,old bN⟩,fun eqv => ab (congrArg Subtype.val eqv),?_⟩
  intro v
  constructor
  · intro iv
    by_cases same : v=h
    · exact Or.inl same
    · have on := (mem v).mpr ⟨same,iv⟩
      exact Or.inr (by simpa [parts] using on)
  · rintro (rfl|rfl|rfl)
    exact i.property.symm
    exact ((mem _).mp aN).2
    exact ((mem _).mp bN).2

private theorem markAt (large : 5 ≤ G.egirth) {a b : Old G h} {i : New G h}
    (ne : a≠b) (ai : G.Adj a.val i.val) (ib : G.Adj i.val b.val) :
    mark G h s(a,b)=some i :=
  (model G h large).through a i b ne (decide_eq_true ai) (decide_eq_true ib)

theorem marks_disjoint (large : 5 ≤ G.egirth) {a b c : Old G h} {i j : New G h}
    (mi : mark G h s(a,b)=some i) (mj : mark G h s(a,c)=some j) : i=j := by
  obtain ⟨_,ai,_⟩ := (between_pair G h a b i).mp (from_mark G h mi)
  obtain ⟨_,aj,_⟩ := (between_pair G h a c j).mp (from_mark G h mj)
  apply Subtype.ext
  by_contra ne
  exact square G large i.property ai.symm aj j.property.symm a.property.1.symm ne

theorem marked_card [Fintype V] [DecidableRel G.Adj] (cub : ∀ v,G.degree v=3)
    (large : 5 ≤ G.egirth) : Nat.card {f // (mark G h f).isSome=true}=3 := by
  classical
  let label (f : {f // (mark G h f).isSome=true}) := (mark G h f.val).get f.property
  have spec (f : {f // (mark G h f).isSome=true}) : mark G h f.val=some (label f) :=
    (Option.some_get _).symm
  have onto : Function.Surjective label := by
    intro i
    obtain ⟨a,b,ab,n⟩ := oldEnds G h cub large i
    have mf := markAt G h large ab ((n a.val).mpr (.inr (.inl rfl))).symm
      ((n b.val).mpr (.inr (.inr rfl)))
    let f : {f // (mark G h f).isSome=true} := ⟨s(a,b),by simp [mf]⟩
    exact ⟨f,Option.some.inj ((spec f).symm.trans mf)⟩
  have inj : Function.Injective label := fun a b eqv =>
    Subtype.ext (unique_mark G h cub _ _ _ (spec a) (eqv ▸ spec b))
  rw [Nat.card_congr (Equiv.ofBijective label ⟨inj,onto⟩),Nat.card_eq_fintype_card,
    G.card_neighborSet_eq_degree,cub]

theorem core_order [Fintype V] [DecidableRel G.Adj] (cub : G.degree h=3) :
    Nat.card (Old G h)+4=Nat.card V := by
  classical
  let pack : Option (Tag (Old G h) (New G h)) → V := fun o => o.elim h (vertex G h)
  have inj : Function.Injective pack := by
    rintro (_|x) (_|y) same
    · rfl
    · exact ((vertex_ne G h y) same.symm).elim
    · exact ((vertex_ne G h x) same).elim
    · exact congrArg some (vertex_inj G h same)
  have onto : Function.Surjective pack := by
    intro v
    by_cases eqv : v=h
    · exact ⟨none,eqv.symm⟩
    by_cases adj : G.Adj h v
    · exact ⟨some (.inr ⟨v,adj⟩),rfl⟩
    · exact ⟨some (.inl ⟨v,eqv,adj⟩),rfl⟩
  have size := Nat.card_congr (Equiv.ofBijective pack ⟨inj,onto⟩)
  change Nat.card (Option (Old G h ⊕ New G h))=Nat.card V at size
  have tag : Nat.card (New G h)=3 := by
    rw [Nat.card_eq_fintype_card,G.card_neighborSet_eq_degree,cub]
  rw [Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_sum,←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card,tag] at size
  omega

end CubicTrap.HoleSubdivision.HoleGraph
#print axioms CubicTrap.HoleSubdivision.HoleGraph.marks_disjoint
#print axioms CubicTrap.HoleSubdivision.HoleGraph.marked_card
#print axioms CubicTrap.HoleSubdivision.HoleGraph.core_order
