import UniformHexagonMasks
import HexagonDegreeEquality

namespace CubicTrap.PentagonFactor.CycleFlow
open Posa PosaExchange SharpRepair Alternating PentEscape ShieldPort
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
variable {α ι : Type} {e : α → α → Bool}

/-- If three distinct matching partners at the shield are resident and the
occupied degree there is at most three, the entire hole block is outside
the occupied strict tail. The seam cannot be a fourth matching destination. -/
private theorem shield_degree_three_excludes_hole [DecidableEq ι] [Finite ι]
    (g : Frame α ι e) (simple : g.simplePorts) (H D : Rim e g.mate)
    {h : α} {i : Fin 5} (center : g.mate (H.f 0)=h) (outer : g.mate (H.f i)=D.f 2)
    (R : List α) (x : tailOccupancy g R) (whereF : x.val=g.block (H.f 0))
    (cap : ((g.quotientGraph.induce (tailOccupancy g R)).neighborSet x).ncard≤3)
    (missing : h∉D.f 4::R)
    (triple : ∃C : Finset (Fin 5),3≤C.card ∧ ∀j∈C,g.mate (H.f j)∈D.f 4::R) :
    g.block h∉tailOccupancy g R := by
  classical
  intro assumeIn
  let O := tailOccupancy g R
  let J := g.quotientGraph.induce O
  obtain ⟨C,count,residents⟩ := triple
  have row (j : Fin 5) : g.block (H.f j)=x.val := (CubicTrap.PentagonFactor.rim_blocks g H j).trans whereF.symm
  have no0 : 0∉C := fun h0=>missing (center ▸ residents 0 h0)
  let U := insert 0 C
  have inside (j : U) : g.block (g.mate (H.f j))∈O := by
    rcases Finset.mem_insert.mp j.property with z|jc
    · simpa [z,center] using assumeIn
    · rcases List.mem_cons.mp (residents j jc) with seam|yes
      · have collision := simple (H.f j) (H.f i) ((row j).trans (row i).symm) (by
          rw [seam,outer]
          exact (CubicTrap.PentagonFactor.rim_blocks g D 4).trans (CubicTrap.PentagonFactor.rim_blocks g D 2).symm)
        have bad := (congrArg g.mate collision).symm
        rw [seam,outer] at bad
        exact False.elim ((by decide : (2 : Fin 5)≠4) (D.f.injective bad))
      · exact ⟨_,yes,rfl⟩
  let project (j : U) : J.neighborSet x := ⟨⟨_,inside j⟩,H.f j,row j,rfl⟩
  have mono : Function.Injective project := by
    intro j k eqv
    apply Subtype.ext
    apply H.f.injective
    have farEq := congrArg (fun u : J.neighborSet x=>u.val.val) eqv
    exact simple _ _ ((row j).trans (row k).symm) farEq
  have lower : Nat.card U≤(J.neighborSet x).ncard := Nat.card_le_card_of_injective project mono
  have cc : Nat.card U=C.card+1 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_insert_of_not_mem no0]
  change (J.neighborSet x).ncard≤3 at cap
  omega

/-- Throughout the rank-six all-nonsparse hexagon branch, all four
surviving vertices of the hole's pentagon belong to the prefix K. -/
theorem equality_hole_block_prefix [DecidableEq α] [DecidableEq ι] [Finite ι] (G : SimpleGraph α)
    (g : Frame α ι e) (simple : g.simplePorts) (rep : ∀x y,e x y=true ↔ G.Adj x y)
    (H D : Rim e g.mate) {h : α} {i : Fin 5} (center : g.mate (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : g.mate (H.f i)=D.f 2) (K R : List α)
    (head : K.head?=some (D.f 0)) (lastK : K.getLast?=some (D.f 1)) (nz : R≠[]) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    let T := D.f 4::R
    let S := shieldBlocks g (H.f i) T
    let O := tailOccupancy g R
    P.Nodup → EdgeChain e P → (∀v,v∈P ↔ v≠h) → ¬Uses P (H.f i) (g.mate (H.f i)) →
    ¬HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P →
    Nat.card (g.quotientGraph.induce O).edgeSet+1-Nat.card O≤6 →
    ∀b : Fin 6 → ι,Function.Injective b → b 0=g.block (H.f i) →
    (∀j,g.quotientGraph.Adj (b j) (b (j+1))) →
    (∀j,j≠0 → ∀v∈S,g.quotientGraph.Adj (b j) v → v=b (j-1) ∨ v=b (j+1)) →
    (∀j,b j∈S) → (∀j,j≠0 → ¬SparseTerminal g (H.f i) T (D.f 4) (b j)) →
    g.block h∉O ∧ ∀x,g.block x=g.block h → (x∈K ↔ x≠h) := by
  classical
  intro P T S O nd law span safe bad rank b inj shield along pair inc ordinary
  obtain ⟨_,triple⟩ := cycle_sparse_balance G g simple rep H D center far outer K R head lastK nz
    nd law span safe bad b inj shield along pair (inc 0) (inc 1)
  obtain ⟨_,whole,_⟩ := adverse_tail_core G g simple rep H D center far outer K R head lastK nz nd law span safe bad
  obtain ⟨degrees,_⟩ := rank_six_hexagon_degrees G g simple rep H D center far outer K R head lastK nz
    nd law span safe bad rank b inj shield along pair inc ordinary
  have whereF := shield.trans (CubicTrap.PentagonFactor.rim_blocks g H i)
  have row (j : Fin 5) := CubicTrap.PentagonFactor.rim_blocks g H j
  have F : b 0∈O := by
    refine ⟨H.f 0,(whole _ (inc 0)).2 _ whereF.symm ?_,whereF.symm⟩
    intro e0
    exact g.outside (H.f 0) ((congrArg g.block center).trans (congrArg g.block e0.symm))
  let x : O := ⟨b 0,F⟩
  have three := degrees 0 x rfl
  have bd : ((g.quotientGraph.induce O).neighborSet x).ncard≤3 := by
    simpa only [if_pos rfl] using ((Nat.le_add_right _ _).trans_eq three)
  have missing : h∉T := by
    intro live
    exact (span h).mp (List.mem_append_right K (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ live))) rfl
  have no := shield_degree_three_excludes_hole g simple H D center outer R x whereF bd missing triple
  refine ⟨no,?_⟩
  have separate : g.block h≠g.block (D.f 0) := by
    intro eqv
    have collision := simple (H.f 0) (H.f i) (row i).symm (by rw [center,outer]; exact eqv.trans (CubicTrap.PentagonFactor.rim_blocks g D 2).symm)
    exact (show (0 : Fin 5)≠i by rcases far with rfl|rfl <;> decide) (H.f.injective collision)
  intro v loc
  constructor
  · exact fun vk=>(span v).mp (List.mem_append_left _ vk)
  · intro alive
    rcases List.mem_append.mp ((span v).mpr alive) with vk|rest
    · exact vk
    rcases List.mem_cons.mp rest with rfl|rest
    · exact (separate (loc.symm.trans (CubicTrap.PentagonFactor.rim_blocks g D 2))).elim
    rcases List.mem_cons.mp rest with rfl|rest
    · exact (separate (loc.symm.trans (CubicTrap.PentagonFactor.rim_blocks g D 3))).elim
    rcases List.mem_cons.mp rest with rfl|vr
    · exact (separate (loc.symm.trans (CubicTrap.PentagonFactor.rim_blocks g D 4))).elim
    · exact (no ⟨v,vr,loc⟩).elim
end CubicTrap.PentagonFactor.CycleFlow
#print axioms CubicTrap.PentagonFactor.CycleFlow.equality_hole_block_prefix
