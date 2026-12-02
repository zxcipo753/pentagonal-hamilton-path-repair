import NormalArm
import RootedSaturation
namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape
open CubicTrap.HaarPentagon
open private CubicTrap.Alternating.peel_uses from LadderDegree
open private flip_reach from PentSaturation
variable {α ι : Type} {e : α → α → Bool}

private theorem prefix_uses (L : List α) {S : List α} {x y : α} (ed : Uses S x y) :
    Uses (L++S) x y := by
  induction L with
  | nil => exact ed
  | cons a l ih =>
    cases hs : l++S with
    | nil => simp [hs,Uses,edges] at ih
    | cons v t => simpa only [List.cons_append,hs] using
        (CubicTrap.Alternating.peel_uses a v t x y).mpr (.inr (hs ▸ ih))

/-- In a failure the protected component contains a path using the five
matching edges of a single endpoint pentagon simultaneously. -/
theorem protected_saturated_alternative [Finite ι] (g : Frame α ι e) (simple : g.simplePorts)
    (B : Rim e g.mate) {P : List α} {h : α} (nd : P.Nodup) (lg : EdgeChain e P)
    (sup : ∀v,v∈P ↔ v≠h) (hole : g.mate (B.f 1)=h) (norm : ThroughMate g B P) :
    TerminalRepair e P h ∨ ∃T z, GuardedTurns e (fun U => ¬Uses U (B.f 4) (g.mate (B.f 4))) P T ∧
      IsEnd T z ∧ g.block z≠g.block (B.f 2) ∧
      ∀i, Uses T ((frameRim g z).f i) (g.mate ((frameRim g z).f i)) := by
  classical
  rcases normal_arm_alternative g simple B nd lg sup hole norm with ok|data
  · exact .inl ok
  right
  obtain ⟨_,_,_,K,S,Q,_,_,_,_,_,_,_,sh,_,eqQ,path,stuck,inside,away,_⟩ := data
  let pre := K++farArc B
  have real : UpToReverse e P (pre++S) := eqQ.elim (fun eqv => .inl (eqv ▸ path.reach))
    (fun eqv => .inr (eqv ▸ path.reach))
  have regular : (pre++S).Nodup ∧ EdgeChain e (pre++S) := by
    rcases real with r|r
    · exact ⟨(reach_perm r).nodup_iff.mpr nd,reach_path g.symm lg r⟩
    · exact ⟨List.nodup_reverse.mp ((reach_perm r).nodup_iff.mpr nd),
        (List.chain'_reverse.mp (reach_path g.symm lg r)).imp (fun _ _ h => g.symm _ _ h)⟩
  obtain ⟨U,z,run,last,_,all⟩ := rooted_saturated_block g sh (List.nodup_append.mp regular.1).2.1
    (List.chain'_append.mp regular.2).2.1 stuck (fun c h => (away c h).1)
  have zb := (away (g.block z) ⟨U,z,run,last,rfl⟩).1
  let k := withoutEdge e (B.f 4) (g.mate (B.f 4))
  have miss : B.f 4∉S := fun mem => (by decide : (4:Fin 5)≠2) ((inside 4).mp mem)
  have restricted : Rooted k S U := run.change_relation (fun z hz x hx ed =>
    withoutEdge_external e [B.f 4] (by simp) z (by simpa using (fun eqv => miss (eqv ▸ hz) : z≠B.f 4))
      x (by simpa using (fun eqv => miss (eqv ▸ hx) : x≠B.f 4)) ed)
  have next := (rooted_prefix pre restricted).reach
  have st : ¬Uses Q (B.f 4) (g.mate (B.f 4)) := by
    cases path with
    | refl => exact fun u => (by decide : MateForms.external false true 4≠true) ((norm.2.2 4).mp u)
    | tail _ step => exact step.2
  have uses (i) := prefix_uses pre (all i)
  have zz : IsEnd (pre++U) z := .inr ((List.getLast?_append_of_ne_nil pre (by rintro rfl; simp at last)).trans last)
  rcases eqQ with eqv|eqv
  · subst Q
    exact ⟨_,z,path.trans (shielded_trace st next),zz,zb,uses⟩
  · subst Q
    exact ⟨_,z,path.trans (shielded_trace st (flip_reach next)),by simpa only
      [IsEnd,List.head?_reverse,List.getLast?_reverse,or_comm] using zz,zb,
      fun i => by simpa only [Uses,reverse_edges] using uses i⟩

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.protected_saturated_alternative
