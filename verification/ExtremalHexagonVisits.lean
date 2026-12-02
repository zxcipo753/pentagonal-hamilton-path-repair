import ExtremalMarkPattern

namespace CubicTrap.PentagonFactor.CycleFlow
open scoped Classical

/-- Every exterior 26-cycle of the prime four-window branch has actual
ring sites in two equally oriented three-site chains four steps apart. -/
theorem extremal_hexagon_visits {ι : Type} (G : SimpleGraph ι) (b : Fin 6 → ι) (binj : Function.Injective b) (ring : ∀j,G.Adj (b j) (b (j+1)))
    (v : Fin 26 → ι) (vinj : Function.Injective v)
    (along : ∀t,G.Adj (v t) (v (t+1)))
    (off : ∀t i j,v t=b i → v (t+1)=b j → False) (visits : ∀i,∃t,v t=b i)
    (shore : ι → Bool) (flip : ∀{x y},G.Adj x y → shore y= !(shore x))
    (small : ∀w : Fin 4 → ι, Function.Injective w →
      (∀j : Fin 3,G.Adj (w j.castSucc) (w j.succ)) →
      (∀j : Fin 3,∀i k,w j.castSucc=b i → w j.succ=b k → False) →
      (Finset.univ.filter (fun j=>w j∈Set.range b)).card≤1) :
    ∃t : Fin 26, ∀j : Fin 26,v (t+j)∈Set.range b ↔ j∈extremalSites := by
  classical
  choose loc atLoc using visits
  let C := Finset.univ.image loc
  have li : Function.Injective loc := fun i j eqv=>binj ((atLoc i).symm.trans ((congrArg v eqv).trans (atLoc j)))
  have card : C.card=6 := by simp [C,Finset.card_image_of_injective _ li]
  have iff (t : Fin 26) : t∈C ↔ v t∈Set.range b := by
    constructor
    · rintro mem
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp mem
      exact ⟨i,(atLoc i).symm⟩
    · rintro ⟨i,eqv⟩
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,vinj ((atLoc i).trans eqv)⟩
  have window (t : Fin 26) : (Finset.univ.filter (fun j : Fin 4=>t+(j.val:Fin 26)∈C)).card≤1 := by

    let w := fun j : Fin 4=>v (t+(j.val:Fin 26))
    have wi : Function.Injective w := by
      intro i j eqv
      have h := congrArg Fin.val (add_left_cancel (vinj eqv) : (i.val:Fin 26)=(j.val:Fin 26))
      apply Fin.ext
      simpa only [Fin.val_natCast,Nat.mod_eq_of_lt (i.isLt.trans_le (by decide : 4≤26)),Nat.mod_eq_of_lt (j.isLt.trans_le (by decide : 4≤26))] using h
    have step (j : Fin 3) : t+(j.succ.val:Fin 26)=(t+(j.castSucc.val:Fin 26))+1 := by
      change t+((j.val+1:ℕ):Fin 26)=_
      rw [Nat.cast_add,Nat.cast_one,add_assoc]
      rfl
    have bound := small w wi
      (fun j=>by simpa only [w,step] using along (t+(j.castSucc.val:Fin 26)))
      (fun j i k x y=>off _ i k x (by simpa only [w,step] using y))
    simpa only [iff,w] using bound
  have colours (t : Fin 26) : shore (v (t+1))= !(shore (v t)) := flip (along t)
  have half (a : Bool) : (C.filter (fun t=>shore (v t)=a)).card=3 := by
    let M := Finset.univ.filter (fun j=>shore (b j)=a)
    have image : M.image loc=C.filter (fun t=>shore (v t)=a) := by
      ext t
      constructor
      · intro mem
        obtain ⟨j,h,rfl⟩ := Finset.mem_image.mp mem
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,
          by simpa only [atLoc] using (Finset.mem_filter.mp h).2⟩
      · intro mem
        obtain ⟨mc,cl⟩ := Finset.mem_filter.mp mem
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp mc
        exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa only [atLoc] using cl⟩,rfl⟩
    have mixed : ∀s : Fin 6 → Bool,(∀j,s (j+1)= !(s j)) →
        ∀a : Bool,(Finset.univ.filter (fun j=>s j=a)).card=3 := by decide
    rw [←image,Finset.card_image_of_injective _ li]
    exact mixed _ (fun j=>flip (ring j)) a
  obtain ⟨t,pattern⟩ := packed_twenty_six_pattern C card window _ colours half
  exact ⟨t,fun j=>(iff _).symm.trans (pattern j)⟩

end CubicTrap.PentagonFactor.CycleFlow
#print axioms CubicTrap.PentagonFactor.CycleFlow.extremal_hexagon_visits
