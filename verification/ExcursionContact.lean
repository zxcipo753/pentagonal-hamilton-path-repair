import OrderCycle
import GuardedProduct

namespace CubicTrap.PentagonFactor.SaturatedRouting
open Posa PosaExchange RootMoves SharpRepair Alternating HaarPentagon PentEscape
variable {α ι : Type} {e : α → α → Bool}

/-- A chord from the opposite endpoint into the indicated exterior excursion.
The cut is after two or four ports. Its deleted edge is not one of the five
matching edges at C, and its added chord avoids the protected edge. -/
def InteriorContact (g : Frame α ι e) (C : Rim e g.mate) (P : List α)
    (far mateFar : α) (second : Bool) : Prop :=
  ∃ (U V : List α) (v u x : α), P=(U++[u])++x::V ∧ P.head?=some v ∧
    e v x=true ∧ s(far,mateFar)≠s(x,v) ∧
    (∀j, s(C.f j,g.mate (C.f j))≠s(x,u)) ∧
    (portOrder C (U++[u])).length=(if second then 4 else 2)

def flipIndex (i : Fin 8) (second : Bool) : Fin 8 :=
  if (i.val%2==0) == second then i-1 else i+1

private theorem flip_word : ∀i : Fin 8, ∀s : Bool, let n := if s then 4 else 2
    portWord (flipIndex i s) = ((portWord i).take n).reverse++(portWord i).drop n := by decide

theorem enter_excursion (g : Frame α ι e) (C : Rim e g.mate) {P : List α}
    {i : Fin 8} {far m : α} (word : portOrder C P=portWord i)
    (safe : ¬Uses P far m) (sat : ∀j, Uses P (C.f j) (g.mate (C.f j)))
    {s : Bool} (hit : InteriorContact g C P far m s) :
    ∃Q, Q.reverse∈rightMoves e P.reverse ∧ ¬Uses Q far m ∧
      (∀j, Uses Q (C.f j) (g.mate (C.f j))) ∧ portOrder C Q=portWord (flipIndex i s) := by
  obtain ⟨U,V,v,u,x,form,old,edge,allowed,retain,rank⟩ := hit
  let A:=U++[u]
  let Q:=A.reverse++x::V
  have pv : Pivot e P.reverse v x u Q.reverse := by
    refine ⟨by simpa using old,edge,V.reverse,U.reverse,?_,?_⟩
    · simp [form,List.append_assoc]
    · simp [Q,A,List.append_assoc]
  have keep : ¬Uses Q far m := by
    simpa only [Uses,reverse_edges] using pv.keeps_absent (by simpa only [Uses,reverse_edges] using safe) allowed
  refine ⟨Q,pv.move,keep,?_,?_⟩
  · intro j
    have h := sat j
    have mem : s(C.f j,g.mate (C.f j)) ∈ edges P.reverse+{s(x,v)} :=
      Multiset.mem_add.mpr (.inl (by simpa only [Uses,reverse_edges] using h))
    rw [pv.balance] at mem
    have := (Multiset.mem_add.mp mem).resolve_right (fun h => retain j (Multiset.mem_singleton.mp h))
    simpa only [Uses,reverse_edges] using this
  · rw [flip_word,←word,←rank,form]
    simp only [Q,A,portOrder,List.filterMap_append,List.filterMap_reverse,List.take_left,List.drop_left]

def exitSet (i : Fin 8) : Finset Port := Finset.univ.filter (fun t => mayExit i t)

-- The exceptional pairing joins the two neighbours of the root-linked port.
def enclosedRoot (i : Fin 8) : Bool :=
  match portWord i with
  | [k,a,b,c,z] => pairedNeighbours k (a,b) (c,z)
  | _ => false

def linkedPort (i : Fin 8) : Port := (portWord i).head!

theorem two_orders_cover_four : ∀i : Fin 8, ∀s : Bool,
    ((exitSet i) ∪ (exitSet (flipIndex i s))).card=4 := by decide

theorem two_contacts_cover : ∀i : Fin 8, ∀t : Port,
    (mayExit i t || mayExit (flipIndex i false) t || mayExit (flipIndex i true) t)=
      (!(enclosedRoot i) || decide (t≠linkedPort i)) := by decide

private theorem access_of_word (g : Frame α ι e) (C : Rim e g.mate) {P : List α}
    {i : Fin 8} (nd : P.Nodup) (lg : EdgeChain e P)
    (tip : P.getLast?=some (C.f 0)) (sat : ∀j,Uses P (C.f j) (g.mate (C.f j)))
    (word : portOrder C P=portWord i) (t : Port) (out : mayExit i t=true) :
    MateAccess g P (C.f t) := by
  obtain ⟨j,w,ex⟩ := saturated_index g C nd lg tip sat
  have inj : Function.Injective portWord := by decide
  exact ex t (by rwa [inj (w.symm.trans word)])

def OneTurnAccess (g : Frame α ι e) (C : Rim e g.mate) (P : List α)
    (far m : α) (t : Port) : Prop :=
  ∃Q, (Q=P ∨ Q.reverse∈rightMoves e P.reverse) ∧ ¬Uses Q far m ∧
    (∀j,Uses Q (C.f j) (g.mate (C.f j))) ∧ MateAccess g Q (C.f t)

theorem access_from_contact (g : Frame α ι e) (C : Rim e g.mate) {P : List α}
    {i : Fin 8} {far m : α} (nd : P.Nodup) (lg : EdgeChain e P)
    (tip : P.getLast?=some (C.f 0)) (sat : ∀j,Uses P (C.f j) (g.mate (C.f j)))
    (word : portOrder C P=portWord i) (safe : ¬Uses P far m)
    {s : Bool} (contact : InteriorContact g C P far m s) :
    ∀t∈exitSet i ∪ exitSet (flipIndex i s), OneTurnAccess g C P far m t := by
  obtain ⟨Q,step,shield,full,w⟩ := enter_excursion g C word safe sat contact
  intro t inside
  rcases Finset.mem_union.mp inside with before|after
  · exact ⟨P,.inl rfl,safe,sat,access_of_word g C nd lg tip sat word t
      (Finset.mem_filter.mp before).2⟩
  · have run : Reach e P Q := by simpa using Reach.left Reach.start step
    have last : Q.getLast?=P.getLast? := by simpa using (right_change step).1.symm
    exact ⟨Q,.inr step,shield,full,access_of_word g C ((reach_perm run).nodup_iff.mpr nd)
      (reach_path g.symm lg run) (last.trans tip) full w t (Finset.mem_filter.mp after).2⟩

theorem access_from_both_excursions (g : Frame α ι e) (C : Rim e g.mate) {P : List α}
    {i : Fin 8} {far m : α} (nd : P.Nodup) (lg : EdgeChain e P)
    (tip : P.getLast?=some (C.f 0)) (sat : ∀j,Uses P (C.f j) (g.mate (C.f j)))
    (word : portOrder C P=portWord i) (safe : ¬Uses P far m)
    (contact : ∀s, InteriorContact g C P far m s) (t : Port)
    (elig : enclosedRoot i=false ∨ t≠linkedPort i) : OneTurnAccess g C P far m t := by
  have yes := two_contacts_cover i t
  have ok : (!(enclosedRoot i) || decide (t≠linkedPort i))=true := by
    rcases elig with eqv|other <;> simp [*]
  rw [ok] at yes
  simp only [Bool.or_eq_true] at yes
  have W (s : Bool) := access_from_contact g C nd lg tip sat word safe (contact s) t
  rcases yes with (h|h)|h
  · exact W false (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  · exact W false (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  · exact W true (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))

end CubicTrap.PentagonFactor.SaturatedRouting
#print axioms CubicTrap.PentagonFactor.SaturatedRouting.access_from_both_excursions
