import FirstContactTransfer
import ProtectedDrop

namespace CubicTrap.PentagonFactor.ReciprocalTail
open Posa PosaExchange Alternating SharpRepair RootMoves HaarPentagon

variable {α : Type} {k : α → α → Bool}

/-- A displayed contact has two or more vertices before its pivot. In a
simple order its first incidence with the pivot is therefore unused. -/
def LiveTail (k : α → α → Bool) (q : α) (P : List α) (n : Nat) : Prop :=
  ∃ C T a, P = C ++ q :: T ∧ 2 ≤ C.length ∧ C.head? = some a ∧ k a q = true ∧ T.length = n

/-- Each turn preserves some contacting tip at the same pivot. -/
def Move (k : α → α → Bool) (q : α) (P Q : List α) : Prop :=
  EndTurn k P Q ∧ ∃ n, LiveTail k q Q n

def AtMostTwo (k : α → α → Bool) (q : α) (P Q : List α) : Prop :=
  P = Q ∨ Move k q P Q ∨ ∃ U, Move k q P U ∧ Move k q U Q

private def path (A B T : List α) (y q : α) := A ++ y :: (B ++ q :: T)
private def after (A B T : List α) (y q : α) := (A ++ y :: T.reverse) ++ q :: B.reverse

private theorem head_prefix (A B T : List α) (y : α) :
    (A ++ y::T).head? = (A ++ y::B).head? := by cases A <;> rfl

private theorem after_turn (A B T : List α) (y q : α) {d : α}
    (last : T.getLast? = some d) (dy : k d y = true) :
    EndTurn k (path A B T y q) (after A B T y q) := by
  have nt : T ≠ [] := by rintro rfl; simp at last
  have tip : (path A B T y q).getLast? = some d := by
    have form : path A B T y q = (A ++ y::(B ++ [q])) ++ T := by simp [path,List.append_assoc]
    rw [form,List.getLast?_append_of_ne_nil _ nt,last]
  left
  rw [rightMoves,tip]
  apply turnsFrom_iff.mpr
  refine ⟨A,y,B ++ q::T,rfl,dy,?_⟩
  simp [after,List.reverse_append,List.append_assoc]

private theorem about_contact (A B T : List α) (y q : α) {a : α}
    (head : (A ++ y::B).head? = some a) (aq : k a q = true) :
    EndTurn k (path A B T y q) (path B.reverse A.reverse T y q) := by
  right
  have tip : (path A B T y q).reverse.getLast? = some a := by
    rw [List.getLast?_reverse]
    exact (head_prefix A B _ y).trans head
  rw [rightMoves,tip]
  apply turnsFrom_iff.mpr
  refine ⟨T.reverse,q,(A ++ y::B).reverse,?_,aq,?_⟩ <;>
    simp [path,List.reverse_append,List.append_assoc]

private theorem has_tail (A B T : List α) (y q : α) {a : α}
    (head : (A ++ y::B).head? = some a) (aq : k a q = true)
    (len : 2 ≤ (A ++ y::B).length) : LiveTail k q (path A B T y q) T.length := by
  exact ⟨A ++ y::B,T,a,by simp [path,List.append_assoc],len,head,aq,rfl⟩

private theorem after_tail (A B T : List α) (y q : α) {a d : α}
    (head : (A ++ y::B).head? = some a) (aq : k a q = true)
    (last : T.getLast? = some d) : LiveTail k q (after A B T y q) B.length := by
  have nt : 0 < T.length := List.length_pos_iff.mpr (by rintro rfl; simp at last)
  refine ⟨A ++ y::T.reverse,B.reverse,a,rfl,?_,(head_prefix A B _ y).trans head,aq,by simp⟩
  simp only [List.length_append,List.length_cons,List.length_reverse]
  omega

/-- In the order A y B q T, one turn achieves tail length |B|. Refreshing the
contact first gives length |A| in two turns. All intermediate and terminal
orders retain a contact at q. The second input edge bq is the path edge at
the end of the prefix, so it is available whenever the path avoids the shield. -/
theorem complementary_tails (A B T : List α) (y q : α) {a b d : α}
    (ha : (A ++ y::B).head? = some a) (hb : (B.reverse ++ y::A.reverse).head? = some b)
    (hd : T.getLast? = some d) (aq : k a q = true) (bq : k b q = true)
    (dy : k d y = true) (size : 2 ≤ (A ++ y::B).length) :
    let P := A ++ y :: (B ++ q :: T)
    LiveTail k q P T.length ∧
    (∃ Q, Move k q P Q ∧ LiveTail k q Q B.length) ∧
    (∃ U Q, Move k q P U ∧ Move k q U Q ∧ LiveTail k q Q A.length) := by
  have initial := has_tail A B T y q ha aq size
  have direct := after_tail A B T y q ha aq hd
  have flipped : 2 ≤ (B.reverse ++ y::A.reverse).length := by
    simp only [List.length_append,List.length_cons,List.length_reverse] at size ⊢
    omega
  have fresh := has_tail B.reverse A.reverse T y q hb bq flipped
  have other := after_tail B.reverse A.reverse T y q hb bq hd
  rw [List.length_reverse] at other
  exact ⟨initial,⟨_,⟨after_turn A B T y q hd dy,_,direct⟩,direct⟩,
    ⟨_,_,⟨about_contact A B T y q ha aq,_,fresh⟩,⟨after_turn B.reverse A.reverse T y q hd dy,_,other⟩,other⟩⟩

/-- For n edges, some live tail of at most floor((n−1)/3) is attained in at
most two physical rotations. A zero tail places the pivot at the opposite tip. -/
theorem one_third (A B T : List α) (y q : α) {a b d : α}
    (ha : (A ++ y::B).head? = some a) (hb : (B.reverse ++ y::A.reverse).head? = some b)
    (hd : T.getLast? = some d) (aq : k a q = true) (bq : k b q = true)
    (dy : k d y = true) (size : 2 ≤ (A ++ y::B).length) :
    let P := A ++ y :: (B ++ q :: T)
    ∃ Q n, AtMostTwo k q P Q ∧ LiveTail k q Q n ∧
      n ≤ (A.length + B.length + T.length) / 3 ∧ n ≤ T.length ∧
      n ≤ (A.length + B.length) / 2 := by
  obtain ⟨original,⟨R,r,dr⟩,⟨H,S,h,s,ds⟩⟩ := complementary_tails A B T y q ha hb hd aq bq dy size
  by_cases small : T.length ≤ min A.length B.length
  · exact ⟨_,_,Or.inl rfl,original,by omega,by omega,by omega⟩
  by_cases short : A.length ≤ B.length
  · exact ⟨_,_,Or.inr (Or.inr ⟨H,h,s⟩),ds,by omega,by omega,by omega⟩
  · exact ⟨_,_,Or.inr (Or.inl r),dr,by omega,by omega,by omega⟩


/-- A zero tail places the pivot at the opposite end, with the contact edge
available to close the order. -/
theorem zero_closes {q : α} {P : List α} (h : LiveTail k q P 0) :
    P.getLast? = some q ∧ ∃ a, P.head? = some a ∧ k a q = true := by
  obtain ⟨C,T,a,rfl,size,head,arc,zero⟩ := h
  obtain rfl := List.length_eq_zero_iff.mp zero
  refine ⟨by simp, a, ?_,arc⟩
  cases C with
  | nil => simp at size
  | cons c cs => exact head

/-- Two returns at distance s before q remove their entire separation from
the numerator n−1 in the bound. Here s=|W|+1. -/
theorem two_returns (A W B T : List α) (y z q : α) {a b d : α}
    (ha : (A ++ y::(W ++ z::B)).head? = some a)
    (hb : (B.reverse ++ z::(W.reverse ++ y::A.reverse)).head? = some b)
    (hd : T.getLast? = some d) (aq : k a q = true) (bq : k b q = true)
    (dy : k d y = true) (dz : k d z = true) :
    let P := A ++ y :: (W ++ z :: (B ++ q :: T))
    ∃ Q n, AtMostTwo k q P Q ∧ LiveTail k q Q n ∧ n ≤ T.length ∧
      3*n ≤ A.length + B.length + T.length := by
  have hb' : ((W ++ z::B).reverse ++ y::A.reverse).head? = some b := by
    simpa [List.reverse_append,List.append_assoc] using hb
  have ha' : ((A ++ y::W) ++ z::B).head? = some a := by simpa [List.append_assoc] using ha
  have hb'' : (B.reverse ++ z::(A ++ y::W).reverse).head? = some b := by
    simpa [List.reverse_append,List.append_assoc] using hb
  have sz : 2 ≤ (A ++ y::(W ++ z::B)).length := by
    simp only [List.length_append,List.length_cons]; omega
  have sz' : 2 ≤ ((A ++ y::W) ++ z::B).length := by simpa [List.append_assoc] using sz
  obtain ⟨orig,_,⟨H,L,h,l,dl⟩⟩ :=
    complementary_tails A (W ++ z::B) T y q ha hb' hd aq bq dy sz
  obtain ⟨_,⟨R,r,dr⟩,_⟩ :=
    complementary_tails (A ++ y::W) B T z q ha' hb'' hd aq bq dz sz'
  simp only [List.append_assoc,List.cons_append] at orig h r
  by_cases small : T.length ≤ min A.length B.length
  · exact ⟨_,_,Or.inl rfl,orig,by omega,by omega⟩
  by_cases short : A.length ≤ B.length
  · exact ⟨_,_,Or.inr (Or.inr ⟨H,h,l⟩),dl,by omega,by omega⟩
  · exact ⟨_,_,Or.inr (Or.inl r),dr,by omega,by omega⟩

end CubicTrap.PentagonFactor.ReciprocalTail

#print axioms CubicTrap.PentagonFactor.ReciprocalTail.complementary_tails
#print axioms CubicTrap.PentagonFactor.ReciprocalTail.one_third

#print axioms CubicTrap.PentagonFactor.ReciprocalTail.zero_closes
#print axioms CubicTrap.PentagonFactor.ReciprocalTail.two_returns
