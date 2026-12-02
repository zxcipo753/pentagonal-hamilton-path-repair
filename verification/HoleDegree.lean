import HoleNeighborhood

namespace CubicTrap.HoleSubdivision.HoleGraph
open private between_pair from HoleGraph
open private from_mark from HoleCoverage
open private oldEnds markAt from HoleNeighborhood
variable {V : Type} (G : SimpleGraph V) (h : V)
open scoped Classical

private theorem core_iff (x y : Old G h) : core G h x y=true ↔
    G.Adj x.val y.val ∨ ∃ m, between G h s(x,y) m := by classical exact decide_eq_true_iff

private theorem ordinary_iff (x y : Old G h) : raw G h (.inl x) (.inl y)=true ↔
    G.Adj x.val y.val := by classical exact decide_eq_true_iff

/-- Suppression preserves the degree at each surviving vertex. The first
neighbour on the expansion of each core edge gives the local bijection. -/
theorem core_cubic [Fintype V] [DecidableRel G.Adj] (cub : ∀ v, G.degree v=3)
    (large : 5 ≤ G.egirth) (x : Old G h) : Nat.card {y // core G h x y=true}=3 := by
  classical
  let route (y : Old G h) : V := (mark G h s(x,y)).elim y.val Subtype.val
  have valid {y} (leg : core G h x y=true) : G.Adj x.val (route y) := by
    cases lab : mark G h s(x,y) with
    | none =>
      have blank : mark G h s(y,x)=none := by rwa [Sym2.eq_swap]
      have ed := chord_lift G h x y leg blank
      have xy : G.Adj x.val y.val := (ordinary_iff G h x y).mp ed
      simpa [route,lab] using xy
    | some i =>
      have ed := ((between_pair G h x y i).mp (from_mark G h lab)).2.1
      simpa [route,lab] using ed
  let first (y : {y // core G h x y=true}) : G.neighborSet x.val := ⟨route y.val,valid y.property⟩
  have inj : Function.Injective first := by
    rintro ⟨y,yok⟩ ⟨z,zok⟩ eqv
    have same : route y=route z := congrArg Subtype.val eqv
    apply Subtype.ext
    cases my : mark G h s(x,y) with
    | none =>
      cases mz : mark G h s(x,z) with
      | none => exact Subtype.ext (by simpa [route,my,mz] using same)
      | some i =>
        have yi : y.val=i.val := by simpa [route,my,mz] using same
        exact (y.property.2 (yi ▸ i.property)).elim
    | some i =>
      cases mz : mark G h s(x,z) with
      | none =>
        have iz : i.val=z.val := by simpa [route,my,mz] using same
        exact (z.property.2 (iz ▸ i.property)).elim
      | some j =>
        have sameij : i=j := Subtype.ext (by simpa [route,my,mz] using same)
        obtain rfl := sameij
        have edges := unique_mark G h cub _ _ i my mz
        rcases Sym2.eq_iff.mp edges with p|p
        · exact p.2
        · exact p.2.trans p.1
  have onto : Function.Surjective first := by
    rintro ⟨v,vx⟩
    have xv : G.Adj x.val v := vx
    by_cases near : G.Adj h v
    · let i : New G h := ⟨v,near⟩
      obtain ⟨a,b,ab,atI⟩ := oldEnds G h cub large i
      have make {y : Old G h} (xy : x≠y) (iy : G.Adj i.val y.val) :
          ∃ u, first u = (⟨v,vx⟩ : G.neighborSet x.val) := by
        have lab := markAt G h large xy xv iy
        have legal : core G h x y=true :=
          (core_iff G h x y).mpr (.inr ⟨i,from_mark G h lab⟩)
        exact ⟨⟨y,legal⟩,Subtype.ext (by simp [first,route,lab,i])⟩
      rcases (atI x.val).mp xv.symm with falseH|xa|xb
      · exact (x.property.1 falseH).elim
      · exact make (Subtype.ext xa ▸ ab) ((atI b.val).mpr (.inr (.inr rfl)))
      · exact make (Subtype.ext xb ▸ ab.symm) ((atI a.val).mpr (.inr (.inl rfl)))
    · have other : v≠h := fun eqv => x.property.2 (eqv ▸ xv.symm)
      let y : Old G h := ⟨v,other,near⟩
      have legal : core G h x y=true := (core_iff G h x y).mpr (.inl xv)
      have lab := (model G h large).ordinary x y ((ordinary_iff G h x y).mpr xv)
      exact ⟨⟨y,legal⟩,Subtype.ext (by simp [first,route,lab,y])⟩
  rw [Nat.card_congr (Equiv.ofBijective first ⟨inj,onto⟩),Nat.card_eq_fintype_card,
    G.card_neighborSet_eq_degree,cub]

end CubicTrap.HoleSubdivision.HoleGraph
#print axioms CubicTrap.HoleSubdivision.HoleGraph.core_cubic
