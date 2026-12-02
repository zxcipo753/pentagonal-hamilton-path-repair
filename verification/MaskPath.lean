import MaskSpec
import HaarLocal
import NoFullRim
open scoped Classical
namespace CubicTrap.HaarPentagon.Isolated
open Posa PosaExchange Alternating SharpRepair PentagonFactor
open private CubicTrap.Alternating.first_uses from LadderDegree
open private impossible_end from PentSaturation
variable {p : ℕ}

private theorem first_edge {α : Type} {P : List α} {v : α} (nd : P.Nodup) (len : 2≤P.length)
    (hd : P.head?=some v) : ∃u, Uses P v u := by
  obtain ⟨s,rfl⟩ := List.head?_eq_some_iff.mp hd
  cases s with
  | nil => simp at len
  | cons y ys => exact ⟨y,(CubicTrap.Alternating.first_uses (List.nodup_cons.mp nd).1).mpr rfl⟩

private theorem at_least_one {α : Type} {P : List α} {v : α} (nd : P.Nodup) (len : 2≤P.length)
    (tip : IsEnd P v) : ∃u, Uses P v u := by
  rcases tip with hd|last
  · exact first_edge nd len hd
  · obtain ⟨u,h⟩ := first_edge (List.nodup_reverse.mpr nd) (by simpa) (by simpa using last)
    exact ⟨u,by simpa [Uses,reverse_edges] using h⟩

private theorem triple_degree {α : Type} [DecidableEq α] {P : List α} {v h a b c : α}
    (nd : P.Nodup) (sup : ∀x,x∈P ↔ x≠h) (len : 2≤P.length)
    (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (only : ∀x,Uses P v x → x=a ∨ x=b ∨ x=c) :
    (decide (Uses P v a)).toNat + (decide (Uses P v b)).toNat + (decide (Uses P v c)).toNat =
      if v=h then 0 else if IsEnd P v then 1 else 2 := by
  classical
  by_cases hole : v=h
  · have nil (x) : ¬Uses P v x := fun used => (sup _).mp (uses_mem used) hole
    rw [if_pos hole]
    simp [nil a,nil b,nil c]
  have atMostTwo : ¬(Uses P v a ∧ Uses P v b ∧ Uses P v c) := by
    rintro ⟨u,w,z⟩
    exact (neighbors_of_two nd ab u w z).elim ac.symm bc.symm
  by_cases ep : IsEnd P v
  · obtain ⟨x,hx⟩ := at_least_one nd len ep
    have any : Uses P v a ∨ Uses P v b ∨ Uses P v c :=
      (only x hx).elim (fun eqv => .inl (eqv ▸ hx))
        (fun q => q.elim (fun eqv => .inr (.inl (eqv ▸ hx))) (fun eqv => .inr (.inr (eqv ▸ hx))))
    have noab := fun u w => impossible_end nd ab u w ep
    have noac := fun u w => impossible_end nd ac u w ep
    have nobc := fun u w => impossible_end nd bc u w ep
    by_cases u : Uses P v a <;> by_cases w : Uses P v b <;> by_cases z : Uses P v c <;>
      simp_all
  · obtain ⟨x,y,ne,hx,hy⟩ := interior_two nd ((sup _).mpr hole) (fun hd => ep (.inl hd)) (fun tl => ep (.inr tl))
    have two : (Uses P v a ∧ Uses P v b) ∨ (Uses P v a ∧ Uses P v c) ∨ (Uses P v b ∧ Uses P v c) := by
      rcases only x hx with rfl|rfl|rfl <;> rcases only y hy with rfl|rfl|rfl <;> tauto
    by_cases u : Uses P v a <;> by_cases w : Uses P v b <;> by_cases z : Uses P v c <;>
      simp_all

private theorem encode (f : Fin 5 → Bool) : ∃R, ∀t, rim R t=f t := by
  have table : ∀ a b c d e : Bool, ∃R, rim R 0=a ∧ rim R 1=b ∧ rim R 2=c ∧ rim R 3=d ∧ rim R 4=e := by decide
  obtain ⟨R,h0,h1,h2,h3,h4⟩ := table (f 0) (f 1) (f 2) (f 3) (f 4)
  exact ⟨R,fun t => by fin_cases t <;> assumption⟩

/-- Read off the five rim edges and the three permitted matching colours
from the given ordering. All local degree data then follow from simplicity. -/
theorem maskAt_exists [Fact p.Prime] (r : ZMod p) {P : List (Vertex p)} {h : Vertex p} {i : Fin 5}
    (nd : P.Nodup) (lg : P.Chain' (graph r).Adj) (sup : ∀v,v∈P ↔ v≠h)
    (pal : ThreeUsed r P i) (B : Block p) : Nonempty (MaskAt r P h B i) := by
  classical
  let v := atPort B i
  let ringBit (t : Fin 5) := decide (Uses P (v t) (v (t+1)))
  let mb (t : Fin 5) := decide (Uses P (v t) (mate r (v t)))
  obtain ⟨R,rr⟩ := encode ringBit
  have er (t : Fin 5) : ext (mb 0) (mb 1) (mb 3) t=mb t := by
    have no (ht : t≠0) (hz : t≠1) (hw : t≠3) : ¬Uses P (v t) (mate r (v t)) := by
      intro used
      have val := pal (v t) used
      change i+t=i ∨ i+t=i+1 ∨ i+t=i+3 at val
      rcases val with eqv|eqv|eqv
      · exact ht (add_left_cancel (eqv.trans (add_zero i).symm))
      · exact hz (add_left_cancel eqv)
      · exact hw (add_left_cancel eqv)
    by_cases a : t=0
    · simp [ext,a]
    by_cases b : t=1
    · simp [ext,b]
    by_cases k : t=3
    · simp [ext,k]
    simp [ext,a,b,k,mb,no a b k]
  obtain ⟨t,gap⟩ := no_full_rim r nd sup B i
  refine ⟨⟨R,mb 0,mb 1,mb 3,fun t => by simp [rr,ringBit,v], fun t => by simp [er,mb,v],?_,t,?_⟩⟩
  · intro t
    let x := v t
    have dn : v (t-1)=down x := Prod.ext rfl (show i+(t-1)=(i+t)-1 by abel)
    have upEq : v (t+1)=up x := Prod.ext rfl (show i+(t+1)=i+t+1 by abel)
    have old : ringBit (t-1)=decide (Uses P x (down x)) := by
      unfold ringBit
      rw [sub_add_cancel,dn,show v t=x by rfl]
      by_cases used : Uses P x (down x)
      · simp [used,uses_symm used]
      · simp [used, show ¬Uses P (down x) x from fun h => used (uses_symm h)]
    have fresh : ringBit t=decide (Uses P x (up x)) := by simp [ringBit,upEq,x]
    change (rim R (t-1)).toNat+(rim R t).toNat+(ext (mb 0) (mb 1) (mb 3) t).toNat=_
    rw [rr,rr,er,old,fresh]
    have sep : down x≠up x := fun eqv =>
      (show ∀t:Fin 5,t-1≠t+1 by decide) x.2 (congrArg Prod.snd eqv)
    have down_ne : down x≠mate r x := fun eqv => (cross_ne r x.1 x.2) (congrArg Prod.fst eqv).symm
    have up_ne : up x≠mate r x := fun eqv => (cross_ne r x.1 x.2) (congrArg Prod.fst eqv).symm
    apply triple_degree (v:=x) nd sup (path_long r h sup) sep down_ne up_ne
    intro w used
    rcases (moves r x w).mp (uses_legal (frame r).symm lg used) with eqv|eqv|eqv
    · exact .inr (.inr eqv)
    · exact .inr (.inl eqv)
    · exact .inl eqv
  · simpa [rr,ringBit,v,atPort] using gap

end CubicTrap.HaarPentagon.Isolated
#print axioms CubicTrap.HaarPentagon.Isolated.maskAt_exists
