import WindowCount
import Mathlib.Combinatorics.SimpleGraph.Basic

namespace CubicTrap.PentagonFactor.CycleFlow
open scoped Classical
variable {ι : Type}

/-- Convert an injectively labelled circuit and a bound on its seven-block
windows into a circumference bound by counting cyclic translates. -/
theorem exterior_window_count (G : SimpleGraph ι) (b : Fin 6 → ι) (binj : Function.Injective b)
    {N : ℕ} [NeZero N] (size : 7≤N) (v : Fin N → ι) (vinj : Function.Injective v)
    (along : ∀t,G.Adj (v t) (v (t+1)))
    (off : ∀t i j,v t=b i → v (t+1)=b j → False) (visits : ∀i,∃t,v t=b i)
    (small : ∀w : Fin 7 → ι, Function.Injective w →
      (∀j : Fin 6,G.Adj (w j.castSucc) (w j.succ)) →
      (∀j : Fin 6,∀i k,w j.castSucc=b i → w j.succ=b k → False) →
      (Finset.univ.filter (fun j=>w j∈Set.range b)).card≤2) :
    21≤N := by
  classical
  choose loc atLoc using visits
  let C := Finset.univ.image loc
  have li : Function.Injective loc := fun i j eqv=>binj ((atLoc i).symm.trans ((congrArg v eqv).trans (atLoc j)))
  have card : C.card=6 := by simp [C,Finset.card_image_of_injective _ li]
  have iff (t : Fin N) : t∈C ↔ v t∈Set.range b := by
    constructor
    · rintro mem
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp mem
      exact ⟨i,(atLoc i).symm⟩
    · rintro ⟨i,eqv⟩
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,vinj ((atLoc i).trans eqv)⟩
  apply ShieldPort.seven_window_count C card
  intro t
  let w := fun j : Fin 7=>v (t+(j.val:Fin N))
  have wi : Function.Injective w := by
    intro i j eqv
    have h := congrArg Fin.val (add_left_cancel (vinj eqv) : (i.val:Fin N)=(j.val:Fin N))
    apply Fin.ext
    simpa only [Fin.val_natCast,Nat.mod_eq_of_lt (i.isLt.trans_le size),Nat.mod_eq_of_lt (j.isLt.trans_le size)] using h
  have step (j : Fin 6) : t+(j.succ.val:Fin N)=(t+(j.castSucc.val:Fin N))+1 := by
    change t+((j.val+1:ℕ):Fin N)=_
    rw [Nat.cast_add,Nat.cast_one,add_assoc]
    rfl
  have bound := small w wi
    (fun j=>by simpa only [w,step] using along (t+(j.castSucc.val:Fin N)))
    (fun j i k x y=>off _ i k x (by simpa only [w,step] using y))
  simpa only [iff,w] using bound

end CubicTrap.PentagonFactor.CycleFlow
#print axioms CubicTrap.PentagonFactor.CycleFlow.exterior_window_count
