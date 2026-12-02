import UniqueCoreSquare

namespace CubicTrap.HoleSubdivision.HoleGraph
open private external_label square_from_external disjoint_or_equal from UniqueCoreSquare
open private expand_square successor from SquareExpansion
variable {V : Type} (G : SimpleGraph V) (h : V)
open scoped Classical

/-- An unoriented edge occurring on a simple four-cycle of the core. -/
def OnCoreSquare (f : Sym2 (Old G h)) : Prop :=
  ∃ a b c d, f=s(a,b) ∧ CoreRim G h a b c d

private theorem square_has_marked_member (large : 5≤G.egirth) {U} (square : CoreSquare G h U) :
    ∃ f i, mark G h f=some i ∧ OnCoreSquare G h f := by
  obtain ⟨a,b,c,d,sq,_⟩ := square
  rcases core_square_has_mark G h large a b c d sq.ab sq.bc sq.cd sq.da sq.ac sq.bd with m|m|m|m
  all_goals obtain ⟨i,lab⟩ := Option.isSome_iff_exists.mp m
  · exact ⟨_,i,lab,_,_,_,_,rfl,sq⟩
  · exact ⟨_,i,lab,_,_,_,_,rfl,successor G h sq⟩
  · exact ⟨_,i,lab,_,_,_,_,rfl,successor G h (successor G h sq)⟩
  · exact ⟨_,i,lab,_,_,_,_,rfl,successor G h (successor G h (successor G h sq))⟩

/-- Of the three marked edges, the only one belonging to a core square is
the edge obtained by suppressing the neighbour outside the hole's pentagon. -/
theorem marked_square_iff_external [Fintype V] [DecidableRel G.Adj] (cub : ∀v,G.degree v=3)
    (large : 5≤G.egirth) (uniq : OnePentagon G) {S} (parent : FiveAt G h S)
    {f : Sym2 (Old G h)} {i : New G h} (markF : mark G h f=some i) :
    OnCoreSquare G h f ↔ i.val∉S := by
  have direct {e : Sym2 (Old G h)} {j : New G h} (label : mark G h e=some j) :
      OnCoreSquare G h e → j.val∉S := by
    rintro ⟨a,b,c,d,rfl,sq⟩ inside
    have pent := expand_square G h cub large (uniq h) sq label
    have same := disjoint_or_equal G uniq parent pent inside (five_support G pent)
    have hh := same ▸ five_support G parent
    rcases hh with eqv|⟨v,_,eqv⟩
    · exact j.property.ne eqv
    · exact v.property.1 eqv
  refine ⟨direct markF,?_⟩
  intro external
  obtain ⟨k,ext⟩ := external_label G h cub large parent
  obtain rfl : i=k := by by_contra bad; exact external ((ext i).mpr bad)
  obtain ⟨T,other,_⟩ := uniq i.val
  obtain ⟨U,square,_⟩ := square_from_external G h cub large uniq parent ext other
  obtain ⟨e,j,label,onSq⟩ := square_has_marked_member G h large square
  have ji : j=i := by by_contra bad; exact direct label onSq ((ext j).mpr bad)
  exact unique_mark G h cub f e i markF (ji ▸ label) ▸ onSq

end CubicTrap.HoleSubdivision.HoleGraph
#print axioms CubicTrap.HoleSubdivision.HoleGraph.marked_square_iff_external
