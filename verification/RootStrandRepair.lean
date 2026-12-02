import SaturatedStrands
import ProtectedArm
import PuncturedFull

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.Alternating.split_uses from LadderDegree
open private CubicTrap.PentagonFactor.head_exc CubicTrap.PentagonFactor.last_exc from PentFourExit
variable {α ι : Type} {e : α → α → Bool}

/-- The root-linked strand reaches its attachment port through its matching
edge. This identifies the far endpoint of the prefix left by that cut. -/
theorem root_strand_attachment (g : Frame α ι e) (B : Rim e g.mate)
    (A X Y : List α) (k a b c d : Fin 5) (ha : A.getLast?=some (B.f k)) :
    let E := excursion g.mate (B.f a) X (B.f b) ++ excursion g.mate (B.f c) Y (B.f d)
    let P := A++E
    P.Nodup → Uses P (B.f k) (g.mate (B.f k)) →
    ∃ W, A=W++[B.f k] ∧ W.getLast?=some (g.mate (B.f k)) := by
  intro E P nd used
  rcases List.eq_nil_or_concat A with rfl|⟨W,v,rfl⟩
  · contradiction
  have eqv : v=B.f k := by simpa [List.concat_eq_append] using ha
  subst v
  have shape : P=W++B.f k::E := by simp [P,List.concat_eq_append]
  have hh : E.head?=some (B.f a) := by
    simp [E,List.head?_append,excursion]
  have opts := (CubicTrap.Alternating.split_uses W E (B.f k) (g.mate (B.f k)) (shape ▸ nd)).mp (shape ▸ used)
  exact ⟨W,by simp [List.concat_eq_append],opts.resolve_right (fun err =>
    B.external k a (Option.some.inj (err.symm.trans hh)))⟩

/-- On the root-linked target, closing the whole terminal strand leaves
the hole neighbour w at the free end after reattaching the cycle. The
relation f may already exclude a protected chord. No preliminary exchange
is consumed in forming this order. -/
theorem root_strand_growth_repair {f : α → α → Bool} (sym : ∀x y,f x y=true → f y x=true)
    (W D : List α) (k w z h : α) (wx : W.getLast?=some w) (dz : D.getLast?=some z)
    (closes : f z k=true) (touch : f w h=true)
    (nd : (W++k::D).Nodup) (lg : (W++k::D).Chain' (fun x y => f x y=true))
    (sup : ∀x,x≠h → x∈W++k::D) (grow : CanGrowRight f W.reverse) :
    TerminalRepair f (W++k::D) h := by
  let C := k::D
  have cz : C.getLast?=some z := by simp [C,List.getLast?_cons,dz]
  apply TerminalRepair.flip sym
  change TerminalRepair f (W++C).reverse h
  rw [List.reverse_append]
  exact terminal_cycle_repair sym C W.reverse rfl cz (by simpa using wx) closes touch
    (by simpa [C,List.reverse_append] using List.nodup_reverse.mpr nd)
    (by simpa [C,List.reverse_append] using List.chain'_reverse.mpr (lg.imp (fun x y hxy => sym x y hxy)))
    (fun x ne => by simpa only [List.mem_append, List.mem_reverse, or_comm] using (show x∈W++C from sup x ne)) grow

/-- A shielded growth trace suffices even if the final exchange is also
required to avoid the shield. In particular the pre-exchange rotations
in the original graph preserve the specified matching edge. -/
theorem protected_root_strand_repair [DecidableEq α] (a b : α) (W D : List α) (k w z h : α)
    (sym : ∀x y,e x y=true → e y x=true) (wx : W.getLast?=some w) (dz : D.getLast?=some z)
    (unused : ¬Uses (W++k::D) a b)
    (closes : withoutEdge e a b z k=true) (touch : withoutEdge e a b w h=true)
    (nd : (W++k::D).Nodup) (lg : (W++k::D).Chain' (fun x y => withoutEdge e a b x y=true))
    (sup : ∀x,x≠h → x∈W++k::D) (grow : CanGrowRight (withoutEdge e a b) W.reverse) :
    ∃ U V, HaarPentagon.GuardedTurns e (fun T => ¬Uses T a b) (W++k::D) U ∧
      U.Perm V ∧ AtMost 2 U V ∧ V.Chain' (fun x y => withoutEdge e a b x y=true) ∧
      ∃v, IsEnd V v ∧ e v h=true := by
  let f := withoutEdge e a b
  have sf (x y) (ed : f x y=true) : f y x=true := by
    simp only [f,withoutEdge,Bool.and_eq_true] at ed ⊢
    exact ⟨sym _ _ ed.1,by simpa only [Sym2.eq_swap] using ed.2⟩
  obtain ⟨U,V,rt,perm,cost,legal,v,endpoint,hx⟩ :=
    root_strand_growth_repair sf W D k w z h wx dz closes touch nd lg sup grow
  exact ⟨U,V,shielded_trace unused rt,perm,cost,legal,v,endpoint,withoutEdge_le _ _ _ hx⟩

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.root_strand_attachment
#print axioms CubicTrap.PentagonFactor.protected_root_strand_repair
