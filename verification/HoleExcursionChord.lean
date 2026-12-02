import ExcursionContact
import FirstLossRepair
namespace CubicTrap.PentagonFactor.SaturatedRouting
open Posa PosaExchange RootMoves SharpRepair Alternating PentEscape HaarPentagon
open private CubicTrap.PentagonFactor.SaturatedRouting.access_of_word CubicTrap.PentagonFactor.SaturatedRouting.flip_word from ExcursionContact
variable {α ι : Type} {e : α → α → Bool}

abbrev ShieldedExit (g : Frame α ι e) (P : List α) (target f : α) : Prop :=
  ∃U V T, GuardedTurns e (fun X => ¬Uses X f (g.mate f)) P U ∧ U.Perm V ∧
    AtMost 2 U V ∧ EdgeChain e V ∧ ¬Uses V f (g.mate f) ∧
    GuardedTurns e (fun X => ¬Uses X f (g.mate f)) V T ∧ IsEnd T target

private theorem access_shielded (g : Frame α ι e) {P : List α} {v f : α}
    (safe : ¬Uses P f (g.mate f)) (access : MateAccess g P v) :
    ShieldedExit g P (g.mate v) f := by
  classical
  obtain ⟨V,T,pm,_,cost,leg,sig,mv,last,loss⟩ := access
  have marker := (marked_pair g.mate g.invol f (g.mate f)).mpr rfl
  have absent : s(f,g.mate f)∉matchingEdges g.mate V := by
    rw [←sig]
    exact fun mem => safe (Multiset.mem_filter.mp mem).1
  have sv : ¬Uses V f (g.mate f) := fun use => absent (Multiset.mem_filter.mpr ⟨use,marker⟩)
  have st : ¬Uses T f (g.mate f) := fun use => absent
    (loss ▸ Multiset.mem_add.mpr (.inl (Multiset.mem_filter.mpr ⟨use,marker⟩)))
  exact ⟨P,V,T,.refl,pm,cost,leg,sv,.single ⟨.inl mv,st⟩,.inr last⟩

/-- At a hole target, a chord into the appropriate excursion suffices even if
the old crossing it cuts is one of the five crossings of C. -/
theorem hole_chord_repair (g : Frame α ι e) (C : Rim e g.mate)
    {P : List α} {i : Fin 8} {s : Bool} {t : Port} {f h : α}
    (nd : P.Nodup) (lg : EdgeChain e P) (tip : P.getLast?=some (C.f 0))
    (full : ∀j,Uses P (C.f j) (g.mate (C.f j))) (word : portOrder C P=portWord i)
    (near : e (g.mate (C.f t)) h=true) (off : h∉P) (safe : ¬Uses P f (g.mate f))
    (U V : List α) {x u v : α} (form : P=(U++[u])++x::V) (head : P.head?=some v)
    (chord : e v x=true) (allow : s(f,g.mate f) ≠ s(x,v))
    (rank : (portOrder C (U++[u])).length=(if s then 4 else 2))
    (entry : t∈exitSet i ∪ exitSet (flipIndex i s)) : ShieldedExit g P (g.mate (C.f t)) f := by
  classical
  rcases Finset.mem_union.mp entry with old|fresh
  · exact access_shielded g safe (CubicTrap.PentagonFactor.SaturatedRouting.access_of_word g C nd lg tip full word t (Finset.mem_filter.mp old).2)
  let Q:=(U++[u]).reverse++x::V
  have pv : Pivot e P.reverse v x u Q.reverse :=
    ⟨by simpa using head,chord,V.reverse,U.reverse,by simp [form,List.append_assoc],
      by simp [Q,List.append_assoc]⟩
  have qs : ¬Uses Q f (g.mate f) := by
    simpa only [Uses,reverse_edges] using pv.keeps_absent (by simpa only [Uses,reverse_edges] using safe) allow
  have traverse : GuardedTurns e (fun X => ¬Uses X f (g.mate f)) P Q := .single ⟨.inr pv.move,qs⟩
  by_cases fs : ∀j,Uses Q (C.f j) (g.mate (C.f j))
  · have w : portOrder C Q=portWord (flipIndex i s) := by
      rw [CubicTrap.PentagonFactor.SaturatedRouting.flip_word,←word,←rank,form]
      simp only [Q,portOrder,List.filterMap_append,List.filterMap_reverse,List.take_left,List.drop_left]
    have r := traverse.reach
    have last : Q.getLast?=P.getLast? := by simpa using (right_change pv.move).1.symm
    obtain ⟨A,B,T,pre,rest⟩ := access_shielded g qs (CubicTrap.PentagonFactor.SaturatedRouting.access_of_word g C
      ((reach_perm r).nodup_iff.mpr nd) (reach_path g.symm lg r) (last.trans tip) fs w t (Finset.mem_filter.mp fresh).2)
    exact ⟨A,B,T,traverse.trans pre,rest⟩
  · push_neg at fs
    obtain ⟨j,lost⟩ := fs
    obtain ⟨A,B,T,pre,pm,cost,leg,post,ep,guards⟩ := first_loss_guarded g C nd lg tip full pv.move lost off near qs
    have Aok := guards A (by simp)
    have Bok := guards B (by simp)
    have Tok := guards T (by simp)
    refine ⟨A,B,T,?_,pm,cost,leg,Bok,?_,ep⟩
    · rcases pre with eqv|mv
      · exact eqv ▸ traverse
      · exact traverse.tail ⟨.inl mv,Aok⟩
    · rcases post with eqv|mv
      · exact eqv ▸ Relation.ReflTransGen.refl
      · exact .single ⟨.inl mv,Tok⟩

theorem linked_in_either_column : ∀i s, enclosedRoot i=false →
    linkedPort i∈exitSet i ∪ exitSet (flipIndex i s) := by decide

end CubicTrap.PentagonFactor.SaturatedRouting
#print axioms CubicTrap.PentagonFactor.SaturatedRouting.hole_chord_repair
