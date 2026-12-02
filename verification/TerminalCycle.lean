import PentCore
import SwitchUnit
import DoubleShortcut

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair
open private PosaExchange.join_edges PosaExchange.joins from DoubleShortcut
variable {α : Type} {e : α → α → Bool}

/-- One final simultaneous exchange, possibly of cost zero, directly exposes h. -/
def TerminalRepair (e : α → α → Bool) (p : List α) (h : α) : Prop :=
  ∃ u v, Reach e p u ∧ u.Perm v ∧ AtMost 2 u v ∧ v.Chain' (fun x y => e x y=true) ∧
    ∃ z, IsEnd v z ∧ e z h=true

theorem TerminalRepair.flip (sym : ∀ a b,e a b=true → e b a=true)
    {p : List α} {h : α} (ok : TerminalRepair e p.reverse h) : TerminalRepair e p h := by
  obtain ⟨u,v,run,pm,cost,legal,z,tip,adj⟩ := ok
  have rev {i j : List α} (r : Reach e i j) : Reach e i.reverse j.reverse := by
    induction r with
    | start => exact .start
    | right _ m ih => exact .left ih (by simpa using m)
    | left _ m ih => simpa using ih.right m
  refine ⟨u.reverse,v.reverse,by simpa using rev run,(List.reverse_perm _).trans (pm.trans (List.reverse_perm _).symm),
    by simpa only [AtMost,reverse_edges] using cost,
    List.chain'_reverse.mpr (legal.imp fun _ _ t => sym _ _ t),z,?_,adj⟩
  rcases tip with head|last
  · exact .inr (by simpa using head)
  · exact .inl (by simpa using last)

theorem TerminalRepair.exposed {p : List α} {h z} (lg : p.Chain' (fun x y => e x y=true))
    (endpt : IsEnd p z) (touch : e z h=true) : TerminalRepair e p h :=
  ⟨p,p,.start,.refl _,⟨edges p,0,0,by simp,by simp,by simp,by simp⟩,lg,z,endpt,touch⟩

theorem rooted_prefix (preludePath : List α) {s t : List α} (run : Rooted e s t) :
    Rooted e (preludePath++s) (preludePath++t) := by
  induction run with
  | refl => exact .refl
  | @tail s t _ m ih =>
    apply ih.tail
    cases h : s.getLast? with
    | none => simp [rightMoves,h] at m
    | some z =>
      rw [rightMoves,h] at m
      obtain ⟨l,x,r,sp,arc,tp⟩ := turnsFrom_iff.mp m
      have ne : s≠[] := by rintro rfl; simp at h
      rw [rightMoves,List.getLast?_append_of_ne_nil _ ne,h]
      apply turnsFrom_iff.mpr
      exact ⟨preludePath++l,x,r,by simp [sp,List.append_assoc],arc,by simp [tp,List.append_assoc]⟩

/-- A terminal cycle can be opened at any vertex contacted by the opposite
rooted prefix. The two changes pay once for opening the cycle and once for
moving the attachment. In the displayed orientation the cycle comes first,
then the tail starting at w. -/
theorem terminal_cycle_repair
    (sym : ∀ a b,e a b=true → e b a=true) (C A : List α) {w c z h : α}
    (hc : C.head?=some c) (cz : C.getLast?=some z) (aw : A.head?=some w)
    (closes : e z c=true) (touch : e w h=true)
    (nd : (C.reverse++A).Nodup) (legal : (C.reverse++A).Chain' (fun x y => e x y=true))
    (spans : ∀ x, x≠h → x∈C.reverse++A) (grow : CanGrowRight e A) :
    TerminalRepair e (C.reverse++A) h := by
  obtain ⟨B,b,d,rb,bb,away,ad⟩ := grow
  have pre := (rooted_prefix C.reverse rb).reach
  have hb := rb.head.trans aw
  have lb := reach_path sym legal pre
  have nb := (reach_perm pre).nodup_iff.mpr nd
  by_cases hole : d=h
  · subst d
    exact ⟨_,_,pre,.refl _,⟨edges (C.reverse++B),0,0,by simp,by simp,by simp,by simp⟩,lb,b,
      .inr ((List.getLast?_append_of_ne_nil _ (by rintro rfl; simp at bb)).trans bb),ad⟩
  have dc : d∈C := by simpa [away] using spans d hole
  have bn : b∉C := by
    intro bad
    exact (List.nodup_append.mp nb).2.2 (List.mem_reverse.mpr bad) (List.mem_of_getLast? bb)
  have cl := List.chain'_reverse.mp (List.chain'_append.mp legal).1
  have lc : C.Chain' (fun x y => e x y=true) := cl.imp (fun _ _ ed => sym _ _ ed)
  obtain ⟨T,perm,cost,_,joined⟩ := closed_one_exchange lc bn (List.nodup_reverse.mp (List.nodup_append.mp nd).1)
    (fun x hx y hy => by have xx := Option.some.inj (hc.symm.trans hx); have yy := Option.some.inj (cz.symm.trans hy); simpa [←xx,←yy] using closes) ⟨d,dc,ad⟩
  have ne : T≠[] := by rintro rfl; have nil := perm.eq_nil; simp [nil] at hc
  obtain ⟨v,tv⟩ := Option.isSome_iff_exists.mp (List.isSome_head?.mpr ne)
  have adj := (List.chain'_cons'.mp joined).1 _ tv
  have vt := PosaExchange.joins (List.chain'_append.mp lb).2.1 (List.chain'_cons'.mp joined).2 bb tv adj
  have newhead : (B++T).head?=some w := by simp [List.head?_append,hb]
  refine ⟨C.reverse++B,B++T,pre, List.perm_append_comm.trans
    ((List.Perm.refl B).append ((List.reverse_perm _).trans perm)),?_,vt,w,.inl newhead,touch⟩
  obtain ⟨shared,r,t,old,new,hr,ht⟩ := cost
  refine ⟨shared+edges B,r+{s(c,w)},t+{s(b,v)},?_,?_,?_,?_⟩
  · rw [PosaExchange.join_edges (show C.reverse.getLast?=some c by simpa using hc) hb,reverse_edges,old]; abel
  · rw [PosaExchange.join_edges bb tv,new]; abel
  · simp only [Multiset.card_add,Multiset.card_singleton]; omega
  · simp only [Multiset.card_add,Multiset.card_singleton]; omega

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.terminal_cycle_repair
