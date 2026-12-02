import RimReduceBase
import HaarReferenceExchange

namespace CubicTrap.HaarPentagon.Isolated
open Posa PosaExchange Alternating SharpRepair PentagonFactor
variable {p : ℕ} {r : ZMod p} {P Q : List (Vertex p)} {i : Fin 5} {h : Vertex p}

private theorem match_exception (B : Block p) {x : Vertex p} (k : Fin 5)
    (c : x.2=k) (pos : x.1=B ∨ x.1=cross r B k) :
    s(x,mate r x)=s((B,k),mate r (B,k)) := by
  rcases x with ⟨b,t⟩
  change t=k at c
  subst t
  rcases pos with first|second
  · change b=B at first
    subst b
    rfl
  · change b=cross r B k at second
    subst b
    exact Sym2.eq_iff.mpr (.inr ⟨rfl,Prod.ext (cross_invol r B k) rfl⟩)

/-- The only non-retained edges are one distinguished rim edge and one
distinguished matching edge, once extra rim arcs have been repaired. -/
theorem remaining_edges (leg : Q.Chain' (graph r).Adj)
    (onlyRim : ∀ X, Uses Q (X,i) (X,i+1) → X=h.1)
    (onlyK : ∀ X, portUsed r P X (i+3) → X=h.1 ∨ X=cross r h.1 (i+3))
    (fromOriginal : ∀ v, Uses Q v (mate r v) → Uses P v (mate r v))
    (palette : ThreeUsed r P i) (x y : Vertex p)
    (w : Uses Q x y) (outside : ¬ReferenceEdge r i x y) :
    s(x,y)=s((h.1,i),(h.1,i+1)) ∨ s(x,y)=s((h.1,i+3),mate r (h.1,i+3)) := by
  have g := (graph_adj r x y).mp (uses_legal (frame r).symm leg w)
  rcases g with rfl|⟨b,neigh⟩
  · have prev := fromOriginal x w
    rcases palette x prev with first|second|third
    · exact (outside (.inl ⟨rfl,.inl first⟩)).elim
    · exact (outside (.inl ⟨rfl,.inr second⟩)).elim
    · have xp : (x.1,i+3)=x := Prod.ext rfl third.symm
      exact .inr (match_exception h.1 _ third (onlyK x.1 (by simpa only [portUsed,xp] using prev)))
  · have f : x.2=i ∧ y.2=i+1 ∨ x.2=i+1 ∧ y.2=i := by
      by_contra without
      exact outside (.inr ⟨b,neigh,without⟩)
    rcases x with ⟨X,xt⟩
    rcases y with ⟨Y,yt⟩
    change X=Y at b
    subst Y
    rcases f with ⟨f₁,f₂⟩|⟨f₁,f₂⟩
    · change xt=i at f₁
      change yt=i+1 at f₂
      subst xt; subst yt
      exact .inl (by rw [onlyRim X w])
    · change xt=i+1 at f₁
      change yt=i at f₂
      subst xt; subst yt
      exact .inl (by rw [onlyRim X (uses_symm w),Sym2.eq_swap])

end CubicTrap.HaarPentagon.Isolated
#print axioms CubicTrap.HaarPentagon.Isolated.remaining_edges
