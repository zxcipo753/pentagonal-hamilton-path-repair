import PentTraceParity
import PentSharpHost
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.FinRange

namespace CubicTrap.PentagonFactor
open PosaExchange Alternating
open private CubicTrap.PentagonFactor.cycle_from_neighbors from PentCore

/-- A closed cyclic itinerary with no immediate reversal uses at least twice
the girth in steps if each traversed undirected edge appears again. The
permutation sends a position to the next position on the itinerary. -/
theorem twice_girth_of_repeated_crossings {β ι : Type} [Finite β] [Finite ι]
    [Nonempty β] (H : SimpleGraph ι) (v : β → ι) (next : Equiv.Perm β)
    (adj : ∀ i, H.Adj (v i) (v (next i)))
    (forward : ∀ i, v i ≠ v (next (next i)))
    (twice : ∀ i, ∃ j, j ≠ i ∧ s(v i,v (next i)) = s(v j,v (next j))) :
    2 * H.girth ≤ Nat.card β := by
  classical
  let V := Set.range v
  letI := Fintype.ofFinite β
  letI := Fintype.ofFinite V
  let code (i : β) : V := ⟨v i, i, rfl⟩
  let neighbors (a : V) : ∃ b c : V, b ≠ c ∧ (H.induce V).Adj a b ∧ (H.induce V).Adj a c := by
    obtain ⟨i,hi⟩ := a.property
    let j := next.symm i
    have ji : next j = i := next.apply_symm_apply i
    refine ⟨code j,code (next i),?_,?_,?_⟩
    · intro eqv
      have eq := congrArg Subtype.val eqv
      exact forward j (by simpa [ji,code] using eq)
    · change H.Adj a.val (v j)
      simpa [ji,hi] using (adj j).symm
    · change H.Adj a.val (v (next i))
      simpa only [←hi] using (adj i)
  obtain ⟨a,w,cycle⟩ := CubicTrap.PentagonFactor.cycle_from_neighbors (H.induce V) (code (Classical.choice ‹Nonempty β›)) neighbors
  let emb : H.induce V ↪g H := SimpleGraph.Embedding.induce V
  have lower := (SimpleGraph.le_egirth.mp (le_refl H.egirth)) _ (w.map emb.toHom) (cycle.map emb.injective)
  rw [SimpleGraph.Walk.length_map] at lower
  have bound := ENat.toNat_le_toNat lower (ENat.coe_ne_top _)
  have card := cycle.support_nodup.length_le_card
  simp only [List.length_tail,SimpleGraph.Walk.length_support,Nat.add_sub_cancel] at card
  have girth : H.girth ≤ Fintype.card V := (show H.girth ≤ w.length from bound).trans card
  have fiber (a : V) : 2 ≤ Fintype.card {i : β // code i = a} := by
    obtain ⟨i,hi⟩ := a.property
    have fi : code i = a := Subtype.ext hi
    obtain ⟨j,ne,hj⟩ := twice i
    obtain ⟨k,hk,fk⟩ : ∃ k, k ≠ i ∧ code k = a := by
      rcases Sym2.eq_iff.mp hj with same|flip
      · exact ⟨j,ne,Subtype.ext (same.1.symm.trans hi)⟩
      · refine ⟨next j,?_,Subtype.ext (flip.1.symm.trans hi)⟩
        intro back
        exact forward j (by simpa only [back] using flip.2.symm)
    exact Fintype.one_lt_card_iff.mpr ⟨⟨i,fi⟩,⟨k,fk⟩,fun eq => hk (congrArg Subtype.val eq).symm⟩
  have total := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun a _ => fiber a)
  have bij := Fintype.card_congr (Equiv.sigmaFiberEquiv code)
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at total
  rw [Fintype.card_sigma] at bij
  rw [Nat.card_eq_fintype_card]
  omega

/-- In a finite list with even multiplicities, each entry occurs at a second
position. -/
theorem repeated_of_even {β : Type} [DecidableEq β] {n : ℕ} (f : Fin n → β)
    (even : ∀ b, (List.ofFn f).count b % 2 = 0) (i : Fin n) :
    ∃ j, j ≠ i ∧ f i = f j := by
  classical
  by_contra! unique
  have test : (fun j => f j == f i) = (fun j => j == i) := by
    funext j
    by_cases h : j=i
    · simp [h]
    · simp [h,Ne.symm (unique j h)]
  have once : (List.ofFn f).count (f i) = 1 := by
    rw [List.ofFn_eq_map,List.count_eq_countP,List.countP_map]
    change (List.finRange n).countP (fun j => f j == f i) = 1
    rw [test,←List.count_eq_countP]
    exact List.count_eq_one_of_mem (List.nodup_finRange _) (List.mem_finRange i)
  have parity := even (f i)
  omega

/-- A cyclic nonbacktracking quotient itinerary that restores the matching
signature has at least twice the quotient girth in crossings. The cyclic
indices specify the displayed ordering of the quotient edges. -/
theorem Travel.cyclic_girth_bound {α ι : Type} [Finite ι] {e : α → α → Bool}
    {g : Frame α ι e} {p q : List α} {avoid blocks z}
    (h : Travel g avoid p blocks q) (legal : p.Chain' (fun a b => e a b=true))
    (last : p.getLast?=some z)
    (sig : matchingEdges g.mate p = matchingEdges g.mate q)
    {n : ℕ} [NeZero n] (v : Fin n → ι) (next : Equiv.Perm (Fin n))
    (word : blockEdges (g.block z) blocks = List.ofFn (fun i => s(v i,v (next i))))
    (adj : ∀ i, g.quotientGraph.Adj (v i) (v (next i)))
    (forward : ∀ i, v i ≠ v (next (next i))) :
    2*g.quotientGraph.girth ≤ blocks.length := by
  classical
  have parity (f : Sym2 ι) : (List.ofFn (fun i => s(v i,v (next i)))).count f % 2 = 0 := by
    rw [←word]; exact h.even_blockEdges legal last sig f
  have bound := twice_girth_of_repeated_crossings g.quotientGraph v next adj forward
    (repeated_of_even _ parity)
  have len := congrArg List.length word
  simp only [blockEdges_length,List.length_ofFn] at len
  rw [len]
  simpa using bound

/-- The same crossing bound on an uncompressed sequence of right rotations.
The final ordering need only restore the original matching signature. -/
theorem raw_cyclic_girth_bound {α ι : Type} [Finite ι] {e : α → α → Bool}
    {g : Frame α ι e} {p q : List α} {later : List (List α)} (nd : p.Nodup)
    (legal : p.Chain' (fun a b => e a b=true))
    (moves : (p::later).Chain' (fun a b => b ∈ Posa.rightMoves e a))
    (last : (p::later).getLast?=some q) (sig : matchingEdges g.mate p = matchingEdges g.mate q)
    {n : ℕ} [NeZero n] (v : Fin n → ι) (next : Equiv.Perm (Fin n))
    (word : rawBlockEdges g p later = List.ofFn (fun i => s(v i,v (next i))))
    (adj : ∀ i, g.quotientGraph.Adj (v i) (v (next i)))
    (forward : ∀ i, v i ≠ v (next (next i))) :
    2*g.quotientGraph.girth ≤ (rawBlockEdges g p later).length := by
  classical
  have same := congrArg (Multiset.map (Sym2.map g.block)) sig
  change projectedMatching g p = projectedMatching g q at same
  have parity (f : Sym2 ι) : (List.ofFn (fun i => s(v i,v (next i)))).count f % 2 = 0 := by
    have eqv := raw_trace_parity (g:=g) nd legal moves last f
    rw [same,word] at eqv
    omega
  have lower := twice_girth_of_repeated_crossings g.quotientGraph v next adj forward (repeated_of_even _ parity)
  simpa [word] using lower

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.twice_girth_of_repeated_crossings

namespace CubicTrap.Pentagon.RootedWitness

/-- Project the certified sixteen-cycle, retaining only steps that change
the active pentagon. -/
def crossingWord : List (ℕ × ℕ) := (List.ofFn fun i : Fin 16 =>
  let tip (j : Fin 16) := ((cycleState j).getLast?.map blockId).getD 10
  (tip i,tip (i+1))).filter (fun edge => edge.1 != edge.2)

theorem exact_crossing_word :
    crossingWord = [(6,3),(3,8),(8,1),(1,6),(6,3),(3,8),(8,1),(1,6)] := by decide

theorem sharp_crossing_length : crossingWord.length = 2 * frame.quotientGraph.girth := by
  rw [exact_crossing_word,quotient_girth]
  decide

end CubicTrap.Pentagon.RootedWitness
#print axioms CubicTrap.PentagonFactor.Travel.cyclic_girth_bound
#print axioms CubicTrap.Pentagon.RootedWitness.sharp_crossing_length
#print axioms CubicTrap.PentagonFactor.raw_cyclic_girth_bound
