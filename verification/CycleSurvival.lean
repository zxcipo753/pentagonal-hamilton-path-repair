import FeedbackMeeting
import AvoidingHexagon
import HexUtil
namespace CubicTrap.PentagonFactor
variable {ι : Type}

/-- A cycle-containing allowed region and all its endpoint pairs persist at
every depth of the alternating quotient test. No simultaneity of actual
endpoint positions is assumed. -/
theorem region_survives (H : SimpleGraph ι) (K S : Set ι) (T : ι → ι → Prop)
    (dense : S⊆K) (allowed : ∀i∈S, ∀j∈S, ¬T i j)
    (cyclic : ∀ j∈S, inCyclicComponent H S j) (n : ℕ) :
    ∀i∈S, ∀j∈S, survivesPhases H K T n i j := by
  induction n with
  | zero => exact allowed
  | succ n ih =>
    intro i hi j hj
    let W := {z | (z=i ∨ z∈K) ∧ survivesPhases H K T n z i}
    have sub : S⊆W := fun z mem => ⟨.inr (dense mem),ih z mem i hi⟩
    obtain ⟨_,v,reach,w,cycle⟩ := cyclic j hj
    let emb:=H.induceHomOfLE sub
    exact ⟨allowed i hi j hj,sub hj,emb v,reach.map emb.toHom,w.map emb.toHom,cycle.map emb.injective⟩

end CubicTrap.PentagonFactor

namespace CubicTrap.HaarPentagon
open PentagonFactor

/-- The hexagon avoiding D is itself an obstruction to elimination at every
finite depth for targets reached by either endpoint entering D. -/
theorem hexagon_survives_switches {p : ℕ} [NeZero p] (r : ZMod p) (ord : orderOf r=5)
    (D : Finset (Block p)) (small : 3*D.card<p) {i j k : Fin 5} (ij : i≠j) (jk : j≠k) (ik : i≠k) :
    ∃ A B C E F G : Block p, [A,B,C,E,F,G].Nodup ∧
      (∀ z∈[A,B,C,E,F,G], z∉D) ∧
      (cross r A i=B ∧ cross r B j=C ∧ cross r C k=E ∧ cross r E i=F ∧ cross r F j=G ∧ cross r G k=A) ∧
      ∀ n x, x∈[A,B,C,E,F,G] → ∀y, y∈[A,B,C,E,F,G] →
        survivesPhases (frame r).quotientGraph Set.univ (fun a b => a∈D ∨ b∈D) n x y := by
  classical
  obtain ⟨A,B,C,E,F,G,nd,avoid,ab,bc,ce,ef,fg,ga⟩ := avoiding_hexagon r ord D small ij jk ik
  let S : Set (Block p) := {z | z∈[A,B,C,E,F,G]}
  let H := (frame r).quotientGraph
  let a : S := ⟨A,by simp [S]⟩
  let b : S := ⟨B,by simp [S]⟩
  let c : S := ⟨C,by simp [S]⟩
  let d : S := ⟨E,by simp [S]⟩
  let f : S := ⟨F,by simp [S]⟩
  let g : S := ⟨G,by simp [S]⟩
  have edge (v w : S) (l : Fin 5) (eqv : cross r v.val l=w.val) : (H.induce S).Adj v w :=
    ⟨(v.val,l),rfl,eqv⟩
  let tail : (H.induce S).Walk b a := .cons (edge b c j bc) (.cons (edge c d k ce)
    (.cons (edge d f i ef) (.cons (edge f g j fg) (.cons (edge g a k ga) .nil))))
  let w := tail.cons (edge a b i ab)
  have nod : [a,b,c,d,f,g].Nodup := by
    simpa only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,
      and_true,Subtype.mk.injEq,a,b,c,d,f,g] using nd
  have cyc : w.IsCycle := six_cycle_of_nodup _ _ _ _ _ _ _ nod
  have conn : ∀ z∈S, inCyclicComponent H S z := by
    intro z hz
    refine ⟨hz,a,?_,w,cyc⟩
    have member : (⟨z,hz⟩ : S)∈w.support := by
      change z∈[A,B,C,E,F,G] at hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [w,tail,a,b,c,d,f,g]
    exact ⟨(w.takeUntil ⟨z,hz⟩ member).reverse⟩
  refine ⟨A,B,C,E,F,G,nd,avoid,⟨ab,bc,ce,ef,fg,ga⟩,?_⟩
  intro n
  exact region_survives H Set.univ S _ (Set.subset_univ _) (fun x hx y hy hit =>
    hit.elim (avoid x hx) (avoid y hy)) conn n

end CubicTrap.HaarPentagon
#print axioms CubicTrap.PentagonFactor.region_survives
#print axioms CubicTrap.HaarPentagon.hexagon_survives_switches
