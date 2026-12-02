import ElevenAdverseRepair
import RotationProduct
namespace CubicTrap.PentagonFactor.ShieldPort
open Posa PosaExchange Alternating SharpRepair RootMoves PentEscape
open private CubicTrap.PentagonFactor.prefix_uses from ArmFive
open private CubicTrap.PentagonFactor.split_right from RotationProduct
open private CubicTrap.PentagonFactor.protected_right from GuardedProduct
variable {α ι : Type} {e : α → α → Bool}

/-- In the absence of usable exterior contacts, every protected right-rotation
sequence on the complete order projects to the suffix with exactly the
same fixed prefix. The root of the suffix is a permissible pivot. -/
theorem guarded_suffix_projection [DecidableEq α] (g : Frame α ι e) (f : α)
    (L T : List α) (nonempty : T≠[]) (simple : (L++T).Nodup) (no : ¬UsableGrowth g f T)
    {Q : List α} (whole : ShieldRoot g f (L++T) Q) :
    ∃U,ShieldRoot g f T U ∧ Q=L++U := by
  induction whole with
  | refl => exact ⟨T,.refl,rfl⟩
  | @tail X Y pre step ih =>
    obtain ⟨U,run,rfl⟩ := ih
    rcases CubicTrap.PentagonFactor.protected_right step.1 step.2 with same|mv
    · exact ⟨U,run,same.symm⟩
    let k := withoutEdge e f (g.mate f)
    have un : U≠[] := by
      have eqv := (reach_perm run.ordinary.reach).length_eq
      intro emp; rw [emp] at eqv
      exact nonempty (List.length_eq_zero_iff.mp eqv.symm)
    have nogate (z : α) (hz : U.getLast?=some z) (x : α) (xm : x∈L) : k z x=false := by
      cases h : k z x with
      | false => rfl
      | true =>
        have edge := withoutEdge_le e f (g.mate f) h
        have opposite : s(x,z)≠s(f,g.mate f) := (Bool.and_eq_true_iff.mp h).2 |> of_decide_eq_true
        exact (no ⟨U,z,x,run,hz,(List.nodup_append.mp simple).2.2 xm,edge,
          fun ex=>opposite (Sym2.eq_swap.trans ex)⟩).elim
    obtain ⟨W,mw,form⟩ := CubicTrap.PentagonFactor.split_right un mv nogate
    have physical := right_change_relation mw (fun _ _ _ _ h=>withoutEdge_le e f (g.mate f) h)
    have guard : ¬Uses W f (g.mate f) := by
      intro used
      exact step.2 (form ▸ CubicTrap.PentagonFactor.prefix_uses L used)
    exact ⟨W,run.tail ⟨physical,guard⟩,form⟩

end CubicTrap.PentagonFactor.ShieldPort

namespace CubicTrap.HaarPentagon
open PentagonFactor PentagonFactor.ShieldPort Posa PosaExchange Alternating SharpRepair RootMoves PentEscape

/-- A protected fixed-end sequence reaching any colour-omitting order repairs
the original adverse path, even when that final order is not given in normal form. -/
theorem eleven_fixed_end_palette_descent (r : ZMod 11) (ord : orderOf r=5)
    (H D : Rim (adj r) (mate r)) {h : Vertex 11} {i : Fin 5}
    (center : mate r (H.f 0)=h) (far : i=2 ∨ i=3) (outer : mate r (H.f i)=D.f 2)
    (K R : List (Vertex 11)) (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1))
    (nz : R≠[]) {Q : List (Vertex 11)} (c : Fin 5) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    P.Nodup → EdgeChain (adj r) P → (∀x,x∈P ↔ x≠h) → ¬Uses P (H.f i) (mate r (H.f i)) →
    ShieldRoot (frame r) (H.f i) P Q →
    (∀x : Vertex 11,x.2=c → ¬Uses Q x (mate r x)) →
    HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 P := by
  intro P nd legal span safe whole missing
  let T := D.f 4::R
  let L := K++[D.f 2,D.f 3]
  have eqv : L++T=P := by simp [L,T,P,List.append_assoc]
  by_cases growth : UsableGrowth (frame r) (H.f i) T
  · exact adverse_tail_contact (graph r) (frame r) (fun _ _=>Iff.rfl) H D center far outer K R head last nd legal span safe growth
  obtain ⟨U,run,form⟩ := guarded_suffix_projection (frame r) (H.f i) L T (List.cons_ne_nil _ _)
    (eqv.symm ▸ nd) growth (eqv.symm ▸ whole)
  have hU : U.head?=some (D.f 4) := run.ordinary.head
  obtain ⟨R',uform⟩ := List.head?_eq_some_iff.mp hU
  have lU := (reach_perm run.ordinary.reach).length_eq
  have rn : R'≠[] := by
    intro re
    rw [uform,re] at lU
    simp [T] at lU
    exact nz lU
  have qform : Q=K++D.f 2::D.f 3::D.f 4::R' := by rw [form,uform]; simp [L,List.append_assoc]
  have pre := whole.ordinary.reach
  have perm := reach_perm pre
  have qn := perm.nodup_iff.mpr nd
  have ql := reach_path (frame r).symm legal pre
  have sp (x : Vertex 11) : x∈Q ↔ x≠h := perm.mem_iff.trans (span x)
  obtain ⟨_,_,W,z,rot,tip,contact⟩ := eleven_four_colour_adverse_exposes r ord H D center far outer K R' head last rn c
    (qform ▸ qn) (qform ▸ ql) (qform ▸ sp) (qform ▸ missing)
  have all := tailReach pre (qform.symm ▸ rot.reach)
  exact LongTail.terminal_full (graph r) h (fun _ _=>Iff.rfl) nd span
    ⟨W,W,all,.refl _,⟨edges W,0,0,by simp,by simp,by simp,by simp⟩,
      reach_path (frame r).symm legal all,z,tip,contact⟩

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.eleven_fixed_end_palette_descent
