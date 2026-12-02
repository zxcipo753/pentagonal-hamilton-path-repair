import CycleRankObstruction
import MatchingCutParity
import PuncturedDensity

namespace CubicTrap.PentagonFactor.CycleFlow
open Posa PosaExchange SharpRepair Alternating PentEscape
open scoped Classical
open private CubicTrap.PaletteDistance.boundaryCount CubicTrap.PaletteDistance.crossing
  CubicTrap.PaletteDistance.single from PaletteDistance
open private CubicTrap.PentagonFactor.rim_surject from PuncturedDensity

private def changes (a z : Bool) : List Bool → Nat
  | [] => (xor a z).toNat
  | b::tail => (xor a b).toNat + changes b z tail

private theorem prepend_changes (a b z : Bool) (xs : List Bool) :
    changes a z xs ≤ (xor a b).toNat+changes b z xs := by
  cases xs with
  | nil => cases a <;> cases b <;> cases z <;> decide
  | cons x xs => cases a <;> cases b <;> cases x <;> simp [changes] <;> omega

private theorem sub_changes {xs ys : List Bool} (sub : xs.Sublist ys) :
    ∀a z,changes a z xs ≤ changes a z ys := by
  induction sub with
  | slnil => simp
  | @cons xs ys x _ ih =>
    intro a z
    exact (ih a z).trans (prepend_changes a x z ys)
  | @cons₂ xs ys x _ ih =>
    intro a z
    exact Nat.add_le_add_left (ih x z) _

private theorem changes_actual {α : Type} (q : α → Bool) (a z : Bool) (P : List α) :
    changes a z (P.map q) = ((P.head?.map (fun x => (xor a (q x)).toNat)).getD 0) +
      CubicTrap.PaletteDistance.boundaryCount q P +
      ((P.getLast?.map (fun x => (xor (q x) z).toNat)).getD ((xor a z).toNat)) := by
  induction P generalizing a with
  | nil => simp [changes,CubicTrap.PaletteDistance.boundaryCount,edges]
  | cons x xs ih =>
    cases xs with
    | nil => simp [changes,CubicTrap.PaletteDistance.boundaryCount,edges]
    | cons y ys =>
      have step := ih (q x)
      simp only [List.map_cons,changes,List.head?_cons,List.getLast?_cons_cons,Option.map_some,
        Option.getD_some] at step ⊢
      simp only [CubicTrap.PaletteDistance.boundaryCount,edges,Multiset.countP_add,
        CubicTrap.PaletteDistance.single] at step ⊢
      change _+(_+_) = _+((xor (q x) (q y)).toNat+_)+_
      cases hl : (y::ys).getLast? with
      | none => simp at hl
      | some w =>
        simp [hl] at step ⊢
        omega

variable {α ι : Type} {e : α → α → Bool}

/-- Vertices in a block occur in a single interval of the physical order. -/
def SingleBlockInterval [DecidableEq ι] (g : Frame α ι e) (b : ι) (Q : List α) : Prop :=
  ¬ [true,false,true].Sublist (Q.map fun z => decide (g.block z=b))

/-- An internal block using at most two matching ports is traversed as a
single interval in the path order. -/
theorem two_used_ports_single_interval [DecidableEq α] [DecidableEq ι] (g : Frame α ι e)
    (B : Rim e g.mate) (Q : List α) (ports : Finset (Fin 5))
    (nd : Q.Nodup) (law : EdgeChain e Q) {a z : α} (first : Q.head?=some a)
    (last : Q.getLast?=some z) (offA : g.block a≠g.block (B.f 0)) (offZ : g.block z≠g.block (B.f 0))
    (bound : ports.card ≤ 2) (cover : ∀j,Uses Q (B.f j) (g.mate (B.f j)) → j∈ports) :
    SingleBlockInterval g (g.block (B.f 0)) Q := by
  classical
  let b := g.block (B.f 0)
  let q (x : α) := decide (g.block x=b)
  let M := (edges Q).filter (fun s=>CubicTrap.PaletteDistance.crossing q s=true)
  have mn : M.Nodup := (edges_nodup nd).filter _
  let mark (j : Fin 5) := s(B.f j,g.mate (B.f j))
  have inMark (x y : α) (inner : g.block x=b) (outer : g.block y≠b) (use : Uses Q x y) :
      s(x,y)∈ports.image mark := by
    have adj := (g.adj x y).mp (uses_legal g.symm law use)
    rcases adj with rfl|⟨same,_⟩
    · obtain ⟨j,rfl⟩ := CubicTrap.PentagonFactor.rim_surject g B inner
      exact Finset.mem_image.mpr ⟨j,cover j use,rfl⟩
    · exact (outer (same.symm.trans inner)).elim
  have inclusion : M.toFinset ⊆ ports.image mark := by
    intro s hs
    obtain ⟨use,cross⟩ := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hs)
    induction s using Sym2.inductionOn with
    | _ x y =>
      change xor (q x) (q y)=true at cross
      by_cases xb : g.block x=b <;> by_cases yb : g.block y=b
      · simp [q,xb,yb] at cross
      · exact inMark x y xb yb use
      · simpa only [Sym2.eq_swap] using inMark y x yb xb (uses_symm use)
      · simp [q,xb,yb] at cross
  have small := (Finset.card_le_card inclusion).trans ((Finset.card_image_le).trans bound)
  have c : CubicTrap.PaletteDistance.boundaryCount q Q ≤ 2 := by
    rw [CubicTrap.PaletteDistance.boundaryCount,Multiset.countP_eq_card_filter]
    simpa only [Multiset.toFinset_card_of_nodup mn] using small
  have eqv := changes_actual q false false Q
  simp [first,last,q,b,offA,offZ] at eqv
  intro sub
  have inc := sub_changes sub false false
  change 4≤changes false false (Q.map q) at inc
  change changes false false (Q.map q)=CubicTrap.PaletteDistance.boundaryCount q Q at eqv
  omega
end CubicTrap.PentagonFactor.CycleFlow
#print axioms CubicTrap.PentagonFactor.CycleFlow.two_used_ports_single_interval
