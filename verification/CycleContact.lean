import TerminalCycle
import OriginalDrops
namespace CubicTrap.PentagonFactor
open Posa PosaExchange SharpRepair Alternating
open private PosaExchange.join_edges PosaExchange.joins from DoubleShortcut
variable {α : Type} {e : α → α → Bool}

abbrev EdgeChain (e : α → α → Bool) (P : List α) := P.Chain' (fun x y => e x y=true)

/-- A closable piece C meets A at its root. Contact from the other end of A
can replace this join and keep A intact as the initial segment. -/
theorem rehang_cycle (sym : ∀a b,e a b=true → e b a=true) {C A : List α} {d z b t : α}
    (ch : C.head?=some d) (cl : C.getLast?=some z) (closed : e z d=true)
    (ah : A.head?=some b) (al : A.getLast?=some t)
    (nd : (C.reverse++A).Nodup) (lg : EdgeChain e (C.reverse++A))
    (contact : ∃v∈C,e t v=true) :
    ∃T, C.Perm T ∧ (C.reverse++A).Perm (A++T) ∧ AtMost 2 (C.reverse++A) (A++T) ∧
      EdgeChain e (A++T) := by
  obtain ⟨Cnd,_,dis⟩ := List.nodup_append.mp nd
  have cn := List.nodup_reverse.mp Cnd
  have notin : t∉C := fun u => dis (List.mem_reverse.mpr u) (List.mem_of_getLast? al)
  have Cleg := (List.chain'_reverse.mp (List.chain'_append.mp lg).1).imp (fun _ _ a => sym _ _ a)
  obtain ⟨T,pt,cost,_,joint⟩ := closed_one_exchange Cleg notin cn (fun a aa v vv => by
    have x := Option.some.inj (ch.symm.trans aa)
    have y := Option.some.inj (cl.symm.trans vv)
    simpa [← x, ← y] using closed) contact
  have ne : T≠[] := by rintro rfl; have nil := pt.eq_nil; simp [nil] at ch
  obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp (List.isSome_head?.mpr ne)
  have joined := PosaExchange.joins (List.chain'_append.mp lg).2.1 (List.chain'_cons'.mp joint).2 al hu
    ((List.chain'_cons'.mp joint).1 u hu)
  refine ⟨T,pt,List.perm_append_comm.trans ((List.Perm.refl A).append ((List.reverse_perm _).trans pt)),?_,joined⟩
  obtain ⟨shared,ra,rb,one,two,ca,cb⟩ := cost
  refine ⟨shared+edges A,ra+{s(d,b)},rb+{s(t,u)},?_,?_,?_,?_⟩
  · rw [PosaExchange.join_edges (show C.reverse.getLast?=some d by simpa using ch) ah,reverse_edges,one]; abel
  · rw [PosaExchange.join_edges al hu,two]; abel
  · simp only [Multiset.card_add,Multiset.card_singleton]; omega
  · simp only [Multiset.card_add,Multiset.card_singleton]; omega

/-- Move the middle segment to the end, preserving its two incident
components internally and changing just the two joins. -/
theorem shift_middle {U M F : List α} {u m n f z : α}
    (ul : U.getLast?=some u) (mh : M.head?=some m) (ml : M.getLast?=some n)
    (fh : F.head?=some f) (fl : F.getLast?=some z) (lg : EdgeChain e ((U++M)++F))
    (join₁ : e u f=true) (join₂ : e z m=true) :
    ((U++M)++F).Perm ((U++F)++M) ∧ AtMost 2 ((U++M)++F) ((U++F)++M) ∧
      EdgeChain e ((U++F)++M) ∧ ((U++F)++M).getLast?=some n := by
  have nm : M≠[] := by rintro rfl; simp at mh
  have nf : F≠[] := by rintro rfl; simp at fh
  have l := List.chain'_append.mp lg
  have k := List.chain'_append.mp l.1
  have mid := (List.getLast?_append_of_ne_nil U nm).trans ml
  have alt := (List.getLast?_append_of_ne_nil U nf).trans fl
  refine ⟨by simpa only [List.append_assoc] using (List.perm_append_comm (l₁:=M) (l₂:=F)).append_left U,?_,
    PosaExchange.joins (PosaExchange.joins k.1 l.2.1 ul fh join₁) k.2.1 alt mh join₂,
    (List.getLast?_append_of_ne_nil _ nm).trans ml⟩
  refine ⟨edges U+edges M+edges F,{s(u,m)}+{s(n,f)},{s(u,f)}+{s(z,m)},?_,?_,by simp,by simp⟩
  · rw [PosaExchange.join_edges mid fh,PosaExchange.join_edges ul mh]; abel
  · rw [PosaExchange.join_edges alt mh,PosaExchange.join_edges ul fh]; abel

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.rehang_cycle
#print axioms CubicTrap.PentagonFactor.shift_middle
