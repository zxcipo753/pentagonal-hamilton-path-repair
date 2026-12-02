import Charge
import MateNormalize
import GapTurn

namespace CubicTrap.HaarPentagon
open Posa PosaExchange Alternating SharpRepair PentEscape PentagonFactor MateForms
open private CubicTrap.HaarPentagon.Isolated.at_least_one from MaskPath
open private CubicTrap.PentagonFactor.impossible_end from PentSaturation
variable {p : ℕ}

/-- Number ports so 1 is the hole colour and 4 the missing far colour. The
Boolean chooses either cyclic direction; this is a relabelling of a rim. -/
def portNumber (i : Fin 5) (rev : Bool) (t : Fin 5) : Fin 5 :=
  if rev then i-t else i+t

def numberedRim (r : ZMod p) (b : Block p) (i : Fin 5) (rev : Bool) :
    Rim (adj r) (mate r) :=
  if rev then rimMirror (ringAt r (b,i)) else ringAt r (b,i)

theorem numbered_val (r : ZMod p) (b : Block p) (i : Fin 5) (rev : Bool) (t : Fin 5) :
    (numberedRim r b i rev).f t=(b,portNumber i rev t) := by
  cases rev <;> simp [numberedRim,portNumber,rimMirror,ringAt_val,sub_eq_add_neg]

theorem number_either_far : ∀ a f : Fin 5, (f=a+2 ∨ f=a-2) →
    ∃ i : Fin 5, ∃ rev : Bool, a=portNumber i rev 1 ∧ f=portNumber i rev 4 := by decide

/-- In the mate block, if the hole's mate is not already an endpoint, a
retained far matching edge permits an endpoint only at the missing port.
In that event there is exactly one local pattern. -/
theorem clean_mate_shape (r : ZMod p) (h : Vertex p) (i : Fin 5) (rev : Bool)
    (hole : h.2=portNumber i rev 1) {P : List (Vertex p)} (nd : P.Nodup)
    (lg : P.Chain' (graph r).Adj) (sup : ∀v,v∈P ↔ v≠h)
    (clean : ∀v : Vertex p,v.2=portNumber i rev 4 → ¬Uses P v (mate r v))
    :
    let B := numberedRim r (mate r h).1 i rev
    Uses P (B.f 3) (mate r (B.f 3)) → ¬IsEnd P (B.f 1) →
    ((∀t, ¬IsEnd P (B.f t)) ∧ Pattern (frame r) B P 27 false true) ∨
    ((∀t, IsEnd P (B.f t) ↔ t=4) ∧ Pattern (frame r) B P 11 true true) := by
  intro B on away
  let f := portNumber i rev 4
  have atB (t) : B.f t=((mate r h).1,portNumber i rev t) := numbered_val ..
  have b1 : B.f 1=mate r h := (atB 1).trans (Prod.ext rfl hole.symm)
  have m1 : mate r (B.f 1)=h := (congrArg (mate r) b1).trans ((frame r).invol h)
  have pres (t) : B.f t∈P := (sup _).mpr (fun eqv => B.external 1 t (m1.trans eqv.symm))
  have ban : ¬Uses P (B.f 4) (mate r (B.f 4)) := clean _ (congrArg Prod.snd (atB 4))
  have ban1 : ¬Uses P (B.f 1) (mate r (B.f 1)) := fun u => (sup _).mp (uses_mem_right u) m1
  have neq : ∀ (i : Fin 5) (rev : Bool) (t : Fin 5), t≠4 → portNumber i rev t≠portNumber i rev 4 := by decide
  have live (t) (ht : t≠4) : (B.f t).2≠f := by rw [atB]; exact neq i rev t ht
  have hf : h.2≠f := hole ▸ neq i rev 1 (by decide)
  have table : ∀ (s rev : Bool) (i t : Fin 5), (t=0 ∨ t=2) →
      Bool.xor (!s) (((portNumber i rev t-(portNumber i rev 4+1)).val%2)==1) =
      Bool.xor s (((portNumber i rev 1-(portNumber i rev 4+1)).val%2)==1) := by decide
  have same (t : Fin 5) (ht : t=0 ∨ t=2) : sideBit f (B.f t)=sideBit f h := by
    rw [atB]
    change Bool.xor (!h.1.1) _=Bool.xor h.1.1 (((h.2-(f+1)).val%2)==1)
    rw [hole]
    exact table _ rev i t ht
  have noProj (t : Fin 5) (ht : t=0 ∨ t=2) : ¬IsEnd (dropF f P) (B.f t) :=
    fun tip => projected_end_class r f h nd lg sup clean hf tip (same t ht)
  have no0 : ¬IsEnd P (B.f 0) := fun tip => noProj 0 (.inl rfl) (retained_tip tip (live 0 (by decide)))
  have no2 : ¬IsEnd P (B.f 2) := fun tip => noProj 2 (.inr rfl) (retained_tip tip (live 2 (by decide)))
  have not40 (tip : IsEnd P (B.f 4)) (edge : Uses P (B.f 4) (B.f 0)) : False :=
    noProj 0 (.inl rfl) (dropped_tip nd tip edge (congrArg Prod.snd (atB 4)) (live 0 (by decide)))
  have has43 : Uses P (B.f 4) (B.f 3) := by
    by_contra off
    have restrict (v) (u : Uses P (B.f 4) v) : v=B.f 0 := by
      rcases (B.adj 4 _).mp (uses_legal (frame r).symm lg u) with eqv|eqv|eqv
      · exact (off (eqv ▸ u)).elim
      · exact eqv
      · exact (ban (eqv ▸ u)).elim
    by_cases tip : IsEnd P (B.f 4)
    · obtain ⟨w,u⟩ := CubicTrap.HaarPentagon.Isolated.at_least_one nd (path_long r h sup) tip
      exact not40 tip (restrict w u ▸ u)
    · obtain ⟨a,b,ne,ua,ub⟩ := interior_two nd (pres 4) (fun hd => tip (.inl hd)) (fun tl => tip (.inr tl))
      exact ne ((restrict a ua).trans (restrict b ub).symm)
  have no3 := CubicTrap.PentagonFactor.impossible_end nd (B.external 3 4) on (uses_symm has43)
  by_cases tip : IsEnd P (B.f 4)
  · have unique (t : Fin 5) : IsEnd P (B.f t) ↔ t=4 := by
      constructor
      · intro ht
        fin_cases t
        · exact (no0 ht).elim
        · exact (away ht).elim
        · exact (no2 ht).elim
        · exact (no3 ht).elim
        · rfl
      · rintro rfl
        exact tip
    rcases one_end_shapes (frame r) B nd lg sup pres ban1 ban on 4 unique with m|m|m|m
    · exact .inr ⟨unique,m.2⟩
    · exact ((by decide : (4:Fin 5)≠1) m.1).elim
    · exact (not40 tip ((m.2.1 4).mpr (by decide))).elim
    · exact ((by decide : (4:Fin 5)≠2) m.1).elim
  · have none (t : Fin 5) : ¬IsEnd P (B.f t) := by fin_cases t <;> assumption
    exact .inl ⟨none,no_end_shape (frame r) B nd lg sup pres ban1 ban on none⟩

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.clean_mate_shape
