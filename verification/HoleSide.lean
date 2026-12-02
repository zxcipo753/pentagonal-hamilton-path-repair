import CandidateSupport
import JointFour
namespace CubicTrap.PentagonFactor.SaturatedRouting
open Posa PosaExchange Alternating SharpRepair PentEscape
open private PosaExchange.join_edges from DoubleShortcut
variable {α ι : Type} {e : α → α → Bool}

private theorem sides {α : Type} {K M S : List α} {z k l v x y : α}
    (kn : K.getLast?=some z) (mn : M.head?=some k) (ml : M.getLast?=some l)
    (sn : S.head?=some v) (xoff : x∉M) (yoff : y∉M)
    (ed : Uses ((K++M)++S) x y) : (x∈K ∧ y∈K) ∨ (x∈S ∧ y∈S) := by
  have ne : M≠[] := by rintro rfl; simp at mn
  have tip := (List.getLast?_append_of_ne_nil K ne).trans ml
  have lmem := List.mem_of_getLast? ml
  have kmem := List.head?_eq_some_iff.mp mn
  obtain ⟨U,hU⟩ := kmem
  have kk : k∈M := by simp [hU]
  unfold Uses at ed
  rw [PosaExchange.join_edges tip sn,PosaExchange.join_edges kn mn] at ed
  simp only [Multiset.mem_add,Multiset.mem_singleton] at ed
  rcases ed with (((h|h)|h)|h)|h
  · exact .inl ⟨uses_mem h,uses_mem_right h⟩
  · rcases Sym2.eq_iff.mp h with ⟨_,rfl⟩|⟨rfl,_⟩
    · exact (yoff kk).elim
    · exact (xoff kk).elim
  · exact (xoff (uses_mem h)).elim
  · rcases Sym2.eq_iff.mp h with ⟨rfl,_⟩|⟨_,rfl⟩
    · exact (xoff lmem).elim
    · exact (yoff lmem).elim
  · exact .inr ⟨uses_mem h,uses_mem_right h⟩

/-- The intact four-port traversal through the punctured pentagon cannot
straddle the two arms of the partner traversal. The same alternative
holds after reordering either arm on its original support. -/
theorem hole_arc_side (g : Frame α ι e) (A B : Rim e g.mate) (K S : List α)
    (kn : K.getLast?=some (g.mate (B.f 3))) (sn : S.head?=some (B.f 2))
    (nd : ((K++farArc B)++S).Nodup) (hole : ThroughHole g A ((K++farArc B)++S))
    (apart : ∀i j,B.f i≠A.f j) :
    (∀i : Fin 5,i≠1 → A.f i∈K) ∨ (∀i : Fin 5,i≠1 → A.f i∈S) := by
  have dis (x : α) (h : x∈K) (h' : x∈S) : False := (List.nodup_append.mp nd).2.2 (List.mem_append_left _ h) h'
  have off (i : Fin 5) : A.f i∉farArc B := by
    simp only [farArc,List.mem_cons,List.mem_singleton,not_or,List.not_mem_nil,not_false_eq_true,and_true]
    exact ⟨(apart 3 i).symm,(apart 4 i).symm,(apart 0 i).symm,(apart 1 i).symm⟩
  have lift {i j : Fin 5} (edge : Uses ((K++farArc B)++S) (A.f i) (A.f j)) :
      (A.f i∈K ∧ A.f j∈K) ∨ (A.f i∈S ∧ A.f j∈S) :=
    sides kn (show (farArc B).head?=some (B.f 3) from rfl)
      (show (farArc B).getLast?=some (B.f 1) from rfl) sn (off i) (off j) edge
  have e23 := lift ((hole.2.1 2).mpr (.inl rfl))
  have e34 := lift ((hole.2.1 3).mpr (.inr (.inl rfl)))
  have e40 := lift ((hole.2.1 4).mpr (.inr (.inr rfl)))
  change (A.f 2∈K ∧ A.f 3∈K) ∨ (A.f 2∈S ∧ A.f 3∈S) at e23
  change (A.f 3∈K ∧ A.f 4∈K) ∨ (A.f 3∈S ∧ A.f 4∈S) at e34
  change (A.f 4∈K ∧ A.f 0∈K) ∨ (A.f 4∈S ∧ A.f 0∈S) at e40
  rcases e34 with ⟨a,b⟩|⟨a,b⟩
  · obtain ⟨c,_⟩ := e23.resolve_right (fun v => dis _ a v.2)
    obtain ⟨_,d⟩ := e40.resolve_right (fun v => dis _ b v.1)
    exact .inl (by intro i hi; fin_cases i <;> first | assumption | contradiction)
  · obtain ⟨c,_⟩ := e23.resolve_left (fun v => dis _ v.2 a)
    obtain ⟨_,d⟩ := e40.resolve_left (fun v => dis _ v.1 b)
    exact .inr (by intro i hi; fin_cases i <;> first | assumption | contradiction)

end CubicTrap.PentagonFactor.SaturatedRouting
#print axioms CubicTrap.PentagonFactor.SaturatedRouting.hole_arc_side

namespace CubicTrap.HaarPentagon
open Posa PosaExchange Alternating SharpRepair PentagonFactor PentEscape
open CubicTrap.PentagonFactor.SaturatedRouting
variable {p : ℕ}

/-- If one visited vertex of the punctured pentagon lies in the opposite
arm, three of the four named target blocks are unavailable throughout
all reorderings of the terminal arm on its fixed support. -/
theorem three_unavailable (r : ZMod p) (H : Block p) (j : Fin 5) (rev : Bool)
    (B : Rim (adj r) (mate r)) (K S : List (Vertex p))
    (kn : K.getLast?=some (mate r (B.f 3))) (sn : S.head?=some (B.f 2))
    (nd : ((K++farArc B)++S).Nodup) (leg : EdgeChain (adj r) K) (long : 2≤K.length)
    (hole : ThroughHole (frame r) (numberedRim r H j rev) ((K++farArc B)++S))
    (apart : ∀i t,B.f i≠(numberedRim r H j rev).f t)
    (one : ∃t : Fin 5, t≠1 ∧ (numberedRim r H j rev).f t∈K) :
    let d := mate r (B.f 3)
    ∃i : Fin 5, (i=d.2-1 ∨ i=d.2+1) ∧ ∀T : List (Vertex p), T.Perm S →
      ¬SaturatedIn r T (cross r H (portNumber j rev 0)) ∧
      ¬SaturatedIn r T (cross r H (portNumber j rev 2)) ∧
      ¬SaturatedIn r T (cross r d.1 i) := by
  intro d
  obtain ⟨t,ht,on⟩ := one
  have dis := (List.nodup_append.mp nd).2.2
  have side := (hole_arc_side (frame r) (numberedRim r H j rev) B K S kn sn nd hole apart).resolve_right
    (fun all => dis (List.mem_append_left _ on) (all t ht))
  obtain ⟨i,near,bad⟩ := one_pivot_block_unavailable r B K S nd leg long kn
  refine ⟨i,near,fun T pm => ⟨?_,?_,bad T pm⟩⟩
  · apply outside_blocks_saturation r (w:=(H,portNumber j rev 0)) pm
    exact dis (List.mem_append_left _ (numbered_val r H j rev 0 ▸ side 0 (by decide)))
  · apply outside_blocks_saturation r (w:=(H,portNumber j rev 2)) pm
    exact dis (List.mem_append_left _ (numbered_val r H j rev 2 ▸ side 2 (by decide)))

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.three_unavailable
