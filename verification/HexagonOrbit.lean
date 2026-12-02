import ExteriorEdges
import MatchingCutParity

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape
open scoped Classical
variable {α ι : Type} {e : α → α → Bool}

/-- If the number of internal gates does not exceed the quotient girth,
the physical moving tip and the status of one gate uniquely determine
every order in the protected rooted component. -/
theorem one_gate_identifies_order (g : Frame α ι e) (simple : g.simplePorts) {f : α} {P Q V : List α}
    (nd : P.Nodup) (law : EdgeChain e P) (rq : ShieldRoot g f P Q) (rv : ShieldRoot g f P V)
    (tip : Q.getLast?=V.getLast?) (C : Finset (Sym2 α)) (k : Sym2 α) (hk : k∈C)
    (short : C.card≤g.quotientGraph.girth)
    (cover : ∀u,g.block u∈shieldBlocks g f P → g.block (g.mate u)∈shieldBlocks g f P → s(u,g.mate u)∈C)
    (agree : k∈matchingEdges g.mate Q ↔ k∈matchingEdges g.mate V) : Q=V := by
  classical
  let A := matchingEdges g.mate Q
  let B := matchingEdges g.mate V
  let D := A-B + (B-A)
  have pq := reach_perm rq.ordinary.reach
  have pv := reach_perm rv.ordinary.reach
  have nq := pq.nodup_iff.mpr nd
  have nv := pv.nodup_iff.mpr nd
  have ql := reach_path g.symm law rq.ordinary.reach
  have vl := reach_path g.symm law rv.ordinary.reach
  have an : A.Nodup := (edges_nodup nq).filter _
  have bn : B.Nodup := (edges_nodup nv).filter _
  have dis : D.Nodup := by
    apply Multiset.nodup_iff_count_le_one.mpr
    intro x
    have ac := Multiset.nodup_iff_count_le_one.mp an x
    have bc := Multiset.nodup_iff_count_le_one.mp bn x
    simp only [D,Multiset.count_add,Multiset.count_sub]; omega
  have membership {x} (live : x∈D) : ¬(x∈A ↔ x∈B) ∧ marked g.mate x := by
    rcases Multiset.mem_add.mp live with live|live
    · obtain ⟨mem,off⟩ := (Multiset.mem_sub_of_nodup an).mp live
      exact ⟨fun h=>off (h.mp mem),(Multiset.mem_filter.mp mem).2⟩
    · obtain ⟨mem,off⟩ := (Multiset.mem_sub_of_nodup bn).mp live
      exact ⟨fun h=>off (h.mpr mem),(Multiset.mem_filter.mp mem).2⟩
  have limited : D.toFinset ⊆ C.erase k := by
    intro x hx
    obtain ⟨changed,marked'⟩ := membership (Multiset.mem_toFinset.mp hx)
    apply Finset.mem_erase.mpr
    refine ⟨fun eqv=>changed (eqv ▸ agree),?_⟩
    induction x using Sym2.inductionOn with
    | hf a b =>
      obtain rfl := (marked_pair g.mate g.invol a b).mp marked'
      apply Classical.byContradiction
      intro no
      have off : g.block a∉shieldBlocks g f P ∨ g.block (g.mate a)∉shieldBlocks g f P := by
        by_cases live : g.block a∈shieldBlocks g f P
        · exact .inr (fun other=>no (cover _ live other))
        · exact .inl live
      have fix := (shield_exterior_rigidity g law rq off).symm.trans (shield_exterior_rigidity g law rv off)
      exact changed (by simpa only [A,B,matchingEdges,Multiset.mem_filter,marked',and_true,Uses] using fix)
  have budget := Finset.card_le_card limited
  rw [Multiset.toFinset_card_of_nodup dis,Finset.card_erase_of_mem hk] at budget
  have heads : Q.head?=V.head? := rq.ordinary.head.trans rv.ordinary.head.symm
  have diff : matchingDifference g.mate Q V=0 := by
    by_contra pos
    have lb := matchingDifference_girth g simple nq nv ql vl (.inl ⟨congrArg _ heads,congrArg _ tip⟩) (Nat.pos_of_ne_zero pos)
    change g.quotientGraph.girth≤(A-B).card+(B-A).card at lb
    change (A-B+(B-A)).card≤C.card-1 at budget
    rw [Multiset.card_add] at budget
    have positive := Finset.card_pos.mpr ⟨k,hk⟩
    omega
  rw [matchingDifference,Nat.add_eq_zero_iff] at diff
  exact path_rigidity g nq nv ql vl (pq.trans pv.symm) heads tip (le_antisymm
    (tsub_eq_zero_iff_le.mp (Multiset.card_eq_zero.mp diff.1))
    (tsub_eq_zero_iff_le.mp (Multiset.card_eq_zero.mp diff.2)))

/-- On an attained induced hexagon, at quotient girth at least six, there
are at most sixty distinct physical orders in the protected rooted orbit.
The coordinates are a block, a port within it, and one matching bit. -/
theorem hexagon_orbit_at_most_sixty (g : Frame α ι e) (simple : g.simplePorts) {f : α} {P : List α}
    (nz : P≠[]) (nd : P.Nodup) (law : EdgeChain e P) (large : 6≤g.quotientGraph.girth)
    (b : Fin 6 → ι) (onto : ∀v∈shieldBlocks g f P,∃j,b j=v)
    (pair : ∀j,∀v∈shieldBlocks g f P,g.quotientGraph.Adj (b j) v → v=b (j-1) ∨ v=b (j+1))
    (port : Fin 6 → α) (src : ∀j,g.block (port j)=b j) (dst : ∀j,g.block (g.mate (port j))=b (j+1)) :
    Nat.card {Q : List α // ShieldRoot g f P Q}≤60 := by
  classical
  let Orbit := {Q : List α // ShieldRoot g f P Q}
  let z (Q : Orbit) := Q.val.getLast (by
    intro n
    have perm := reach_perm (ShieldRoot.ordinary Q.property).reach
    rw [n] at perm
    exact nz (List.Perm.nil_eq perm).symm)
  have tip (Q : Orbit) : Q.val.getLast?=some (z Q) := List.getLast?_eq_getLast _
  have hit (Q : Orbit) : g.block (z Q)∈shieldBlocks g f P := ⟨Q.val,z Q,Q.property,tip Q,rfl⟩
  let idx (Q : Orbit) := Classical.choose (onto _ (hit Q))
  have loc (Q : Orbit) : b (idx Q)=g.block (z Q) := Classical.choose_spec (onto _ (hit Q))
  let edge (j : Fin 6) := s(port j,g.mate (port j))
  let C := Finset.univ.image edge
  let key (Q : Orbit) : Fin 6 × Fin 5 × Bool := (idx Q,(g.coord (z Q)).2,decide (edge 0∈matchingEdges g.mate Q.val))
  have inc (u : α) (top : g.block u∈shieldBlocks g f P) (out : g.block (g.mate u)∈shieldBlocks g f P) : s(u,g.mate u)∈C := by
    obtain ⟨j,hj⟩ := onto _ top
    have aj : g.quotientGraph.Adj (b j) (g.block (g.mate u)) := ⟨u,hj.symm,rfl⟩
    rcases pair j _ out aj with prev|next
    · have l := dst (j-1)
      simp only [sub_add_cancel] at l
      have same := simple u (g.mate (port (j-1))) (hj.symm.trans l.symm) (by rw [g.invol]; exact prev.trans (src _).symm)
      refine Finset.mem_image.mpr ⟨j-1,Finset.mem_univ _,?_⟩
      rw [same,g.invol]
      exact Sym2.eq_swap
    · have same := simple u (port j) (hj.symm.trans (src _).symm) (next.trans (dst _).symm)
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,by rw [same]⟩
  have small : C.card≤g.quotientGraph.girth := by
    have six : C.card≤(Finset.univ : Finset (Fin 6)).card := Finset.card_image_le
    simpa using six.trans (by simpa using large)
  have inj : Function.Injective key := by
    intro Q V eqv
    have one := congrArg Prod.fst eqv
    have two := congrArg (fun k : Fin 6 × Fin 5 × Bool=>k.2.1) eqv
    have three := congrArg (fun k : Fin 6 × Fin 5 × Bool=>k.2.2) eqv
    have zz : z Q=z V := g.coord.injective (Prod.ext ((loc Q).symm.trans ((congrArg b one).trans (loc V))) two)
    apply Subtype.ext
    apply one_gate_identifies_order g simple nd law Q.property V.property ((tip Q).trans (zz ▸ tip V).symm)
      C (edge 0) (Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩) small inc
    simpa only [key,decide_eq_decide] using three
  have card := Nat.card_le_card_of_injective key inj
  simpa [Nat.card_eq_fintype_card] using card

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.one_gate_identifies_order

#print axioms CubicTrap.PentagonFactor.hexagon_orbit_at_most_sixty
