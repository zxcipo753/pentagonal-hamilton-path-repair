import ExchangeCutGirth
import MatchingExchangeBudget

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PaletteDistance
open scoped Classical
open private CubicTrap.PaletteDistance.accounting CubicTrap.PaletteDistance.boundaryCount from PaletteDistance
variable {α ι : Type} {e : α → α → Bool} (g : Frame α ι e)

/-- The two endpoint blocks counted with multiplicity, up to reversing the order. -/
def SameEndpointBlocks (P T : List α) : Prop :=
  (P.head?.map g.block = T.head?.map g.block ∧ P.getLast?.map g.block = T.getLast?.map g.block) ∨
  (P.head?.map g.block = T.getLast?.map g.block ∧ P.getLast?.map g.block = T.head?.map g.block)

private theorem tips_eq {P T : List α} (h : SameEndpointBlocks g P T) (s : ι → Bool) :
    tips (s ∘ g.block) P = tips (s ∘ g.block) T := by
  let val (o : Option ι) := (o.map (fun i=>(s i).toNat)).getD 0
  have one (o : Option α) : (o.map (fun x=>((s ∘ g.block) x).toNat)).getD 0 =
      val (o.map g.block) := by cases o <;> rfl
  unfold tips
  simp only [one]
  change val (P.head?.map g.block) + val (P.getLast?.map g.block) =
    val (T.head?.map g.block) + val (T.getLast?.map g.block)
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]
  · rw [a,b,Nat.add_comm]

private theorem count_boundary {P : List α} (law : P.Chain' (fun x y=>e x y=true))
    (s : ι → Bool) :
    (matchingEdges g.mate P).countP (fun a=>cutEdge s (a.map g.block)) =
    CubicTrap.PaletteDistance.boundaryCount (s ∘ g.block) P := by
  rw [matchingEdges,Multiset.countP_filter]
  apply Multiset.countP_congr rfl
  intro a ha
  induction a using Sym2.inductionOn with
  | hf x y =>
    have adj := (g.adj x y).mp (uses_legal g.symm law ha)
    change ((xor (s (g.block x)) (s (g.block y))=true) ∧ marked g.mate s(x,y)) =
      (xor (s (g.block x)) (s (g.block y))=true)
    rcases adj with rfl|⟨same,_⟩
    · simp [marked_pair _ g.invol]
    · change g.block x=g.block y at same
      simp [same]

private noncomputable def delta (P T : List α) : Multiset (Sym2 α) :=
  matchingEdges g.mate P - matchingEdges g.mate T +
  (matchingEdges g.mate T - matchingEdges g.mate P)

/-- Changed matching edges, projected to the underlying simple quotient. -/
noncomputable def quotientChanges (P T : List α) : Multiset (Sym2 ι) :=
  (delta g P T).map (Sym2.map g.block)

theorem quotientChanges_card (P T : List α) :
    (quotientChanges g P T).card = matchingDifference g.mate P T := by
  simp [quotientChanges,delta,matchingDifference]

/-- The projection of every changed matching edge lies in the quotient graph. -/
theorem quotientChanges_supported (P T : List α) :
    ∀a∈quotientChanges g P T, a∈g.quotientGraph.edgeSet := by
  intro a ha
  obtain ⟨d,hd,rfl⟩ := Multiset.mem_map.mp ha
  have m : marked g.mate d := by
    rcases Multiset.mem_add.mp hd with h|h
    · exact (Multiset.mem_filter.mp (Multiset.mem_of_le (Multiset.sub_le_self ..) h)).2
    · exact (Multiset.mem_filter.mp (Multiset.mem_of_le (Multiset.sub_le_self ..) h)).2
  induction d using Sym2.inductionOn with
  | hf x y =>
    have h := (marked_pair _ g.invol _ _).mp m
    exact ⟨x,rfl,congrArg g.block h⟩

/-- Simplicity of the block quotient prevents changed physical matching edges
from cancelling or colliding after projection. -/
theorem quotientChanges_nodup {P T : List α} (simple : g.simplePorts) (pnd : P.Nodup)
    (tnd : T.Nodup) : (quotientChanges g P T).Nodup := by
  let A := matchingEdges g.mate P
  let B := matchingEdges g.mate T
  have an : A.Nodup := (edges_nodup pnd).filter _
  have bn : B.Nodup := (edges_nodup tnd).filter _
  have dn : (delta g P T).Nodup := by
    apply Multiset.nodup_iff_count_le_one.mpr
    intro x
    have ax := Multiset.nodup_iff_count_le_one.mp an x
    have bx := Multiset.nodup_iff_count_le_one.mp bn x
    change (A-B+(B-A)).count x ≤ 1
    rw [Multiset.count_add,Multiset.count_sub,Multiset.count_sub]
    omega
  have marked' {d : Sym2 α} (hd : d∈delta g P T) : marked g.mate d := by
    rcases Multiset.mem_add.mp hd with h|h
    · exact (Multiset.mem_filter.mp (Multiset.mem_of_le (Multiset.sub_le_self ..) h)).2
    · exact (Multiset.mem_filter.mp (Multiset.mem_of_le (Multiset.sub_le_self ..) h)).2
  apply Multiset.Nodup.map_on _ dn
  intro a ha b hb hab
  have ma := marked' ha
  have mb := marked' hb
  induction a using Sym2.inductionOn with
  | hf x y =>
    induction b using Sym2.inductionOn with
    | hf z t =>
      obtain rfl := (marked_pair _ g.invol _ _).mp ma
      obtain rfl := (marked_pair _ g.invol _ _).mp mb
      rcases Sym2.eq_iff.mp hab with ⟨h,j⟩|⟨h,j⟩
      · rw [simple x z h j]
      · have eqv := simple x (g.mate z) h (by rw [g.invol]; exact j)
        rw [eqv,g.invol,Sym2.eq_swap]

/-- Equality of the endpoint-block multiset makes every quotient cut even. -/
theorem quotientChanges_even {P T : List α} (lp : P.Chain' (fun x y=>e x y=true))
    (lt : T.Chain' (fun x y=>e x y=true)) (same : SameEndpointBlocks g P T) (s : ι → Bool) :
    Even ((quotientChanges g P T).countP (cutEdge s)) := by
  let f (a : Sym2 α) := cutEdge s (a.map g.block)
  let A := matchingEdges g.mate P
  let B := matchingEdges g.mate T
  have ap := CubicTrap.PaletteDistance.accounting (s ∘ g.block) P
  have bt := CubicTrap.PaletteDistance.accounting (s ∘ g.block) T
  rw [←count_boundary g lp, tips_eq g same s] at ap
  rw [←count_boundary g lt] at bt
  have I := Multiset.sub_add_inter A B
  have J := Multiset.sub_add_inter B A
  rw [Multiset.inter_comm B A] at J
  have ia := congrArg (Multiset.countP f) I
  have jb := congrArg (Multiset.countP f) J
  simp only [Multiset.countP_add] at ia jb
  rw [quotientChanges,Multiset.countP_map,←Multiset.countP_eq_card_filter]
  change Even (((A-B)+(B-A)).countP f)
  rw [Multiset.countP_add,Nat.even_iff]
  change _ + A.countP f + _ = _ at ap
  change _ + B.countP f + _ = _ at bt
  omega

/-- With unchanged endpoint blocks, altering even one matching edge costs
at least the girth in changed matching edges. -/
theorem matchingDifference_girth {P T : List α} (simple : g.simplePorts)
    (pnd : P.Nodup) (tnd : T.Nodup) (lp : P.Chain' (fun x y=>e x y=true))
    (lt : T.Chain' (fun x y=>e x y=true)) (same : SameEndpointBlocks g P T)
    (positive : 0 < matchingDifference g.mate P T) :
    g.quotientGraph.girth ≤ matchingDifference g.mate P T := by
  rw [←quotientChanges_card g] at positive ⊢
  exact girth_of_even_cuts _ _ (quotientChanges_nodup g simple pnd tnd)
    (fun h=>by simp [h] at positive) (quotientChanges_supported g P T)
    (quotientChanges_even g lp lt same)

/-- A same-support exchange preserving the endpoint blocks also preserves the
matching signature whenever its number of changes plus one is below girth. -/
theorem below_girth_preserves_matching {P T : List α} {k : Nat} (simple : g.simplePorts)
    (pnd : P.Nodup) (support : P.Perm T) (lp : P.Chain' (fun x y=>e x y=true))
    (lt : T.Chain' (fun x y=>e x y=true)) (same : SameEndpointBlocks g P T)
    (budget : AtMost k P T) (short : k+1 < g.quotientGraph.girth) :
    matchingEdges g.mate P = matchingEdges g.mate T := by
  have upper := matchingDifference_le g.mate g.invol support budget
  have no : matchingDifference g.mate P T = 0 := by
    by_contra neq
    have lower := matchingDifference_girth g simple pnd (support.nodup_iff.mp pnd) lp lt same
      (Nat.pos_of_ne_zero neq)
    omega
  rw [matchingDifference,Nat.add_eq_zero_iff] at no
  exact le_antisymm (tsub_eq_zero_iff_le.mp (Multiset.card_eq_zero.mp no.1))
    (tsub_eq_zero_iff_le.mp (Multiset.card_eq_zero.mp no.2))

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.below_girth_preserves_matching
