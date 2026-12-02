import ArcTurn
namespace CubicTrap.HaarPentagon
open Posa PosaExchange Alternating SharpRepair PentagonFactor
variable {p : ℕ}

private abbrev side (a b : Fin 5) := b=a+1 ∨ a=b+1
private abbrev avail (y m a b : Fin 5) := side a b ∧ s(a,b)≠s(y,m)

private theorem select_arc : ∀ i m y : Fin 5, side y m →
    (m=i ∧ y≠i+1 ∨ m=i+1 ∧ y≠i) →
    ∃ a b c : Fin 5, [y,a,b,c,m].Nodup ∧
    avail y m y a ∧ avail y m a b ∧ avail y m b c ∧ avail y m c m ∧
    (c=i ∧ m=i+1 ∨ c=i+1 ∧ m=i) := by
  intro i m y near port
  rcases near with gap|gap
  · refine ⟨y-1,y-2,y-3,?_⟩
    revert gap port
    revert i m y
    decide
  · refine ⟨y+1,y+2,y+3,?_⟩
    revert gap port
    revert i m y
    decide

/-- In a full pentagon with one missing rim edge, rotate its endpoint y at the
other end m of that edge. If m is a marked port i or i+1 and the i,i+1 edge is
on the long arc, this removes that edge and inserts the missing rim edge. -/
theorem turn_long_rim_arc {r : ZMod p} {P : List (Vertex p)} {B : Block p}
    {i m y : Fin 5} (nd : P.Nodup) (tip : IsEnd P (B,y))
    (gap : y=m+1 ∨ m=y+1) (port : m=i ∧ y≠i+1 ∨ m=i+1 ∧ y≠i)
    (intact : ∀ t : Fin 5, s(t,t+1)≠s(y,m) → Uses P (B,t) (B,t+1)) :
    ∃ Q, Rotations (adj r) 1 P Q ∧
    edges Q + {s((B,i),(B,i+1))} = edges P + {s((B,y),(B,m))} := by
  obtain ⟨a,b,c,distinct,one,two,three,four,branch⟩ := select_arc i m y gap.symm port
  have get {x z : Fin 5} (ok : avail y m x z) : Uses P (B,x) (B,z) := by
    rcases ok with ⟨eqv,keep⟩
    rcases eqv with rfl|rfl
    · exact intact x keep
    · apply uses_symm
      apply intact z
      intro bad
      exact keep ((Sym2.eq_swap ..).trans bad)
  have distinct' : [(B,y),(B,a),(B,b),(B,c),(B,m)].Nodup := by
    simpa only [List.nodup_cons,List.mem_cons,List.mem_nil_iff,List.not_mem_nil,List.nodup_nil,Prod.mk.injEq,true_and] using distinct
  have chord : adj r (B,y) (B,m)=true := (graph_adj r _ _).mpr (.inr ⟨rfl,gap.symm⟩)
  obtain ⟨Q,rotate,edge⟩ := turn_five_arc nd tip distinct' (get one) (get two) (get three) (get four) chord
  refine ⟨Q,rotate,?_⟩
  have eqv : s((B,c),(B,m)) = s((B,i),(B,i+1)) := by
    rcases branch with ⟨hc,hm⟩|⟨hc,hm⟩
    · rw [hc,hm]
    · rw [hc,hm,Sym2.eq_swap]
  rwa [eqv] at edge

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.turn_long_rim_arc
