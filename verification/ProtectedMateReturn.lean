import SweptMateReturn

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open private CubicTrap.Alternating.first_uses from LadderDegree
open private CubicTrap.PentagonFactor.forced_two from PentSaturation
variable {α ι : Type} {e : α → α → Bool}

/-- A protected path beginning 0,1 has opposite endpoint 4. The rim chord
4--0 gives a single protected rotation exposing the mate of the hole. -/
theorem protected_singleton_mate (g : Frame α ι e) (B : Rim e g.mate) (F : List α) {h : α}
    (hole : g.mate (B.f 1)=h) :
    let P := B.f 0::B.f 1::F
    P.Nodup → EdgeChain e P → (∀z, z≠h → z∈P) → (¬Uses P (B.f 4) (g.mate (B.f 4))) →
    P.getLast?=some (B.f 4) ∧ ∃Q, Q∈rightMoves e P ∧ ¬Uses Q (B.f 4) (g.mate (B.f 4)) ∧
      Q.getLast?=some (B.f 1) ∧ e (B.f 1) h=true := by
  intro P nd lg sup guard
  have diff {i j : Fin 5} (n : i≠j) : B.f i≠B.f j := fun eqv => n (B.f.injective eqv)
  have no40 : ¬Uses P (B.f 4) (B.f 0) := by
    intro use
    have bad := (CubicTrap.Alternating.first_uses (List.nodup_cons.mp nd).1).mp (uses_symm use)
    exact diff (i:=1) (j:=4) (by decide) (Option.some.inj bad)
  have m4 : B.f 4∈P := sup _ (hole ▸ (B.external 1 4).symm)
  have ends : IsEnd P (B.f 4) := by
    by_contra n
    apply no40
    apply (CubicTrap.PentagonFactor.forced_two (a:=B.f 3) (b:=B.f 0) nd m4 n ?_).2
    intro c use
    rcases (B.adj 4 _).mp (uses_legal g.symm lg use) with h₁|h₁|h₁
    · exact .inl h₁
    · exact .inr h₁
    · exact (guard (h₁ ▸ use)).elim
  have last := ends.resolve_left (fun hd => diff (i:=0) (j:=4) (by decide) (Option.some.inj hd))
  let Q := B.f 0::(B.f 1::F).reverse
  have turn : Pivot e P (B.f 4) (B.f 0) (B.f 1) Q :=
    ⟨last,(B.adj 4 _).mpr (.inr (.inl rfl)),[],F,rfl,rfl⟩
  have safe : s(B.f 4,g.mate (B.f 4))≠s(B.f 0,B.f 4) := by
    intro eqv
    rcases Sym2.eq_iff.mp eqv with k|k
    · exact diff (by decide : (4:Fin 5)≠0) k.1
    · exact B.external 4 0 k.2
  exact ⟨last,Q,turn.move,turn.keeps_absent guard safe,turn.last,hole ▸ (B.adj 1 _).mpr (.inr (.inr rfl))⟩

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.protected_singleton_mate
