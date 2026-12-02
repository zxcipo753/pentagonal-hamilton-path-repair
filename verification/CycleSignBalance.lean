import CycleFlow
import Mathlib.Algebra.Group.Fin.Basic
namespace CubicTrap.PentagonFactor.CycleFlow

variable {n : ℕ}
private abbrev I (n : ℕ) := Fin (n+3)

private def swept (x : Mask n) (j k : I n) : Bool :=
  if k≠0 ∧ k<j then !x k else x k

private def sign (x : Mask n) (j : I n) : Bool := if j=0 then x 0 else !x j

private theorem pred_lt {j : I n} (nonzero : j≠0) : j-1<j := by
  change (j-1).val<j.val
  rw [Fin.val_sub_one_of_ne_zero nonzero]
  have positive : 0<j.val := Nat.pos_of_ne_zero (fun eq=>nonzero (Fin.ext eq))
  omega

/-- A clockwise traversal from one reaches the explicit mask obtained by
toggling every ordinary slot before the current position. -/
private theorem swept_reached (At : I n → Mask n → Prop)
    (step : ∀j x, At j x → j≠0 → At (j+1) (flip x j))
    (x : Mask n) (start : At 1 x) (j : I n) (away : j≠0) :
    At j (swept x j) := by
  by_cases atOne : j=1
  · subst j
    have init : swept x 1=x := by
      funext k
      have none : ¬(k≠0 ∧ k<1) := by
        rintro ⟨nonzero,small⟩
        have pos : 0<k.val := Nat.pos_of_ne_zero (fun eq=>nonzero (Fin.ext eq))
        have upper : k.val<(1 : I n).val := small
        have v1 : (1 : I n).val=1 := rfl
        rw [v1] at upper
        omega
      simp [swept,none]
    rwa [init]
  · let i:=j-1
    have io : i≠0 := sub_ne_zero.mpr atOne
    have lt : i<j := pred_lt away
    have next : i+1=j := sub_add_cancel ..
    have prev := swept_reached At step x start i io
    have run := step i (swept x i) prev io
    have physical : flip (swept x i) i=swept x j := by
      funext k
      by_cases eq : k=i
      · subst k
        simp [flip,swept,io,lt]
      · have compatible : (k < j) = (k < i) := by
          apply propext
          have rel : i.val=j.val-1 := Fin.val_sub_one_of_ne_zero away
          have diff : k.val≠i.val := fun e=>eq (Fin.ext e)
          change k.val < j.val ↔ k.val < i.val
          omega
        simp [flip,swept,eq,compatible]
    rwa [next,physical] at run
termination_by j.val
decreasing_by exact lt

private theorem unwrapped (x : Mask n) {j : I n} (off : j≠0) :
    sign x j= !(swept x j j) ∧ sign x (j-1)=swept x j (j-1) := by
  have lt:=pred_lt off
  constructor
  · simp [swept,sign,off]
  · by_cases k : j-1=0 <;> simp [swept,sign,k,lt]

private theorem wraps (At : I n → Mask n → Prop)
    (step : ∀j x, At j x → j≠0 → At (j+1) (flip x j) ∧ At (j-1) (flip x (j-1)))
    (x : Mask n) (hx : At 1 x)
    (no : ¬∃u v,At 0 u ∧ At 0 v ∧ u 0=true ∧ u (last n)=false ∧ v 0=false ∧ v (last n)=true) :
    sign x ((0 : I n)-1)=sign x 0 := by
  obtain ⟨_,u,v,_,hu,hv,_,ua,ub,va,vb⟩:=two_arc_masks At step x hx
  have pred : (0 : I n)-1=last n := calc
    (0 : I n)-1=(last n+1)-1 := by rw [Fin.last_add_one]
    _ = last n := add_sub_cancel_right ..
  have nz : last n≠0 := by intro h; have e:=congrArg Fin.val h; simp [last] at e
  simp only [pred,sign,if_neg nz,if_pos rfl]
  cases a : x 0 <;> cases b : x (last n) <;> simp [a,b] at ua ub va vb ⊢
  · exact no ⟨u,v,hu,hv,ua,ub,va,vb⟩
  · exact no ⟨v,u,hv,hu,va,vb,ua,ub⟩

private theorem same_changes (q : I n → Bool) :
    (Finset.univ.filter (fun j=>q (j-1)=false ∧ q j=true)).card =
      (Finset.univ.filter (fun j=>q (j-1)=true ∧ q j=false)).card := by
  classical
  let A:=Finset.univ.filter (fun j=>q j=true)
  let B:=Finset.univ.filter (fun j=>q (j-1)=true)
  have bij : ↥B ≃ ↥A :=
    {toFun := fun ⟨j,h⟩=>⟨j-1,by simpa [A,B] using h⟩
     invFun:=fun ⟨j,h⟩=>⟨j+1,by simpa [A,B,add_sub_cancel_right] using h⟩
     left_inv:=by rintro ⟨j,h⟩; apply Subtype.ext; exact sub_add_cancel ..
     right_inv:=by rintro ⟨j,h⟩; apply Subtype.ext; exact add_sub_cancel_right ..}
  have equ : A.card=B.card := by simpa using (Fintype.card_congr bij).symm
  have rise : Finset.univ.filter (fun j=>q (j-1)=false ∧ q j=true)=A\B := by
    ext j
    cases a : q j <;> cases b : q (j-1) <;> simp [A,B,a,b]
  have fall : Finset.univ.filter (fun j=>q (j-1)=true ∧ q j=false)=B\A := by
    ext j
    cases a : q j <;> cases b : q (j-1) <;> simp [A,B,a,b]
  rw [rise,fall]
  exact Finset.card_sdiff_comm equ

/-- Every sparse ordinary block supplies a clockwise rise in the crossing
sign. Every drop has both departures occupied, forcing a charged ordinary
block. Comparable root arrivals make the sign periodic at the root. -/
theorem sparse_le_charged (At : Fin (n+3) → Mask n → Prop)
    (thin charged : Fin (n+3) → Prop) [DecidablePred thin] [DecidablePred charged]
    (step : ∀j x, At j x → j≠0 → At (j+1) (flip x j) ∧ At (j-1) (flip x (j-1)))
    (start : ∃x,At 1 x)
    (incomparable : ¬∃u v,At 0 u ∧ At 0 v ∧ u 0=true ∧ u (last n)=false ∧ v 0=false ∧ v (last n)=true)
    (thin_off : ∀j,thin j→j≠0)
    (zeros : ∀j x,At j x→j≠0→thin j→x j=false ∧ x (j-1)=false)
    (cost : ∀j x,At j x→j≠0→x j=true→x (j-1)=true→charged j) :
    (Finset.univ.filter thin).card ≤ (Finset.univ.filter (fun j=>j≠0 ∧ charged j)).card := by
  obtain ⟨x,hx⟩:=start
  have reached:=swept_reached At (fun j y h o=>(step j y h o).1) x hx
  have continuous:=wraps At step x hx incomparable
  let q:=sign x
  have lo : Finset.univ.filter thin ⊆ Finset.univ.filter (fun j=>q (j-1)=false ∧ q j=true) := by
    intro j h
    have sparse:= (Finset.mem_filter.mp h).2
    have off:=thin_off j sparse
    obtain ⟨r,l⟩:=zeros j _ (reached j off) off sparse
    have ⟨a,b⟩:=unwrapped x off
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,b.trans l,by simpa [q,r] using a⟩
  have hi : Finset.univ.filter (fun j=>q (j-1)=true ∧ q j=false) ⊆
      Finset.univ.filter (fun j=>j≠0 ∧ charged j) := by
    intro j h
    obtain ⟨left,right⟩:=(Finset.mem_filter.mp h).2
    have off : j≠0 := by
      rintro rfl
      exact Bool.false_ne_true (right.symm.trans (continuous.symm.trans left))
    obtain ⟨a,b⟩:=unwrapped x off
    have used : swept x j j=true := by
      change sign x j=false at right
      rw [a] at right
      simpa using right
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,off,cost j _ (reached j off) off used (b.symm.trans left)⟩
  exact (Finset.card_le_card lo).trans ((same_changes q).symm ▸ Finset.card_le_card hi)

end CubicTrap.PentagonFactor.CycleFlow
#print axioms CubicTrap.PentagonFactor.CycleFlow.sparse_le_charged
