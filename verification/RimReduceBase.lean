import MaskSpec
import RimArcTurn
import HaarReference
import PentMatchingMove

namespace CubicTrap.HaarPentagon.Isolated
open Posa PosaExchange Alternating SharpRepair PentagonFactor
variable {p : ℕ} {r : ZMod p} {P Q : List (Vertex p)} {B : Block p} {i : Fin 5}

private theorem arc_rotate (nd : P.Nodup)
    (arc : (IsEnd P (atPort B i 4) ∧ ∀t : Fin 5,t≠4 → Uses P (atPort B i t) (atPort B i (t+1))) ∨
      (IsEnd P (atPort B i 2) ∧ ∀t : Fin 5,t≠1 → Uses P (atPort B i t) (atPort B i (t+1)))) :
    ∃ y m : Fin 5, y≠i ∧ y≠i+1 ∧ ∃ Q, Rotations (adj r) 1 P Q ∧
      edges Q+{s((B,i),(B,i+1))}=edges P+{s((B,y),(B,m))} := by
  rcases arc with ⟨tip,steps⟩|⟨tip,steps⟩
  · let f := atPort B i
    have nd₀ : [f 4,f 3,f 2,f 1,f 0].Nodup := by
      simp only [f,atPort,List.nodup_cons,List.mem_cons,List.mem_nil_iff,List.nodup_nil,Prod.mk.injEq,true_and,add_right_inj]
      decide
    have turn := turn_five_arc nd tip nd₀ (uses_symm (steps 3 (by decide)))
      (uses_symm (steps 2 (by decide))) (uses_symm (steps 1 (by decide))) (uses_symm (steps 0 (by decide)))
      (e:=adj r) (by apply (graph_adj ..).mpr; exact .inr ⟨rfl,(show ∀ i : Fin 5,i+0=(i+4)+1 ∨ i+4=(i+0)+1 by decide) i⟩)
    obtain ⟨Q,rot,changeE⟩ := turn
    refine ⟨i+4,i,(show ∀ i : Fin 5,i+4≠i by decide) i,
      (show ∀ i : Fin 5,i+4≠i+1 by decide) i,Q,rot,?_⟩
    simpa only [f,atPort,add_zero,Sym2.eq_swap (a:=(B,i+1)) (b:=(B,i))] using changeE
  · let f := atPort B i
    have nd₀ : [f 2,f 3,f 4,f 0,f 1].Nodup := by
      simp only [f,atPort,List.nodup_cons,List.mem_cons,List.mem_nil_iff,List.nodup_nil,Prod.mk.injEq,true_and,add_right_inj]
      decide
    have turn := turn_five_arc nd tip nd₀ (steps 2 (by decide)) (steps 3 (by decide))
      (steps 4 (by decide)) (steps 0 (by decide))
      (e:=adj r) (by apply (graph_adj ..).mpr; exact .inr ⟨rfl,(show ∀ i : Fin 5,i+1=(i+2)+1 ∨ i+2=(i+1)+1 by decide) i⟩)
    obtain ⟨Q,rot,changeE⟩ := turn
    refine ⟨i+2,i+1,(show ∀ i : Fin 5,i+2≠i by decide) i,
      (show ∀ i : Fin 5,i+2≠i+1 by decide) i,Q,rot,?_⟩
    simpa only [f,atPort,add_zero] using changeE

theorem fix_arc (nd : P.Nodup)
    (arc : (IsEnd P (atPort B i 4) ∧ ∀t : Fin 5,t≠4 → Uses P (atPort B i t) (atPort B i (t+1))) ∨
      (IsEnd P (atPort B i 2) ∧ ∀t : Fin 5,t≠1 → Uses P (atPort B i t) (atPort B i (t+1)))) :
    ∃ Q, Rotations (adj r) 1 P Q ∧ ¬Uses Q (B,i) (B,i+1) ∧
      (∀ X, Uses Q (X,i) (X,i+1) → Uses P (X,i) (X,i+1)) ∧
      (∀ v, Uses Q v (mate r v) → Uses P v (mate r v)) := by
  classical
  obtain ⟨y,m,ni,nj,Q,rot,changeE⟩ := arc_rotate (r:=r) nd arc
  have added {x z : Vertex p} (w : Uses Q x z) :
      Uses P x z ∨ s(x,z)=s((B,y),(B,m)) := by
    have carry : s(x,z) ∈ edges Q+{s((B,i),(B,i+1))} := Multiset.mem_add.mpr (.inl w)
    simpa only [changeE,Uses,Multiset.mem_add,Multiset.mem_singleton] using carry
  have neq (X : Block p) : s((X,i),(X,i+1))≠s((B,y),(B,m)) := by
    rintro heq
    rcases Sym2.eq_iff.mp heq with ⟨eqv,_⟩|⟨_,eqv⟩
    · exact ni (congrArg Prod.snd eqv).symm
    · exact nj (congrArg Prod.snd eqv).symm
  refine ⟨Q,rot,?_,fun X w => (added w).resolve_right (neq X),?_⟩
  · intro fault
    have left := Multiset.count_pos.mpr fault
    have right := Multiset.nodup_iff_count_le_one.mp (edges_nodup nd) s((B,i),(B,i+1))
    have counts := congrArg (Multiset.count s((B,i),(B,i+1))) changeE
    simp [Multiset.count_add,Multiset.count_singleton,neq B,Ne.symm (neq B)] at counts
    omega
  · intro v w
    apply (added w).resolve_right
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨a,b⟩|⟨b,a⟩
    · exact cross_ne r v.1 v.2 ((congrArg Prod.fst b).trans (congrArg Prod.fst a).symm)
    · exact cross_ne r v.1 v.2 ((congrArg Prod.fst a).trans (congrArg Prod.fst b).symm)

end CubicTrap.HaarPentagon.Isolated
#print axioms CubicTrap.HaarPentagon.Isolated.fix_arc
