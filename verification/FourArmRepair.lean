import ArmFive
import FourNormal
namespace CubicTrap.HaarPentagon
open Posa PosaExchange Alternating SharpRepair PentagonFactor PentEscape
variable {p : ℕ}

/-- If every locally protected ordering of a normalized input omits at
least one matching colour (possibly a different one each time), then a
terminal exchange of cost at most two suffices for repair. -/
theorem four_everywhere_repair (r : ZMod p) [Fact p.Prime] (ord : orderOf r=5)
    (B : Rim (adj r) (mate r)) {P : List (Vertex p)} {h : Vertex p}
    (nd : P.Nodup) (lg : P.Chain' (graph r).Adj) (sup : ∀v,v∈P ↔ v≠h)
    (hole : mate r (B.f 1)=h) (normal : ThroughMate (frame r) B P)
    (few : ∀T, GuardedTurns (adj r) (fun U => ¬Uses U (B.f 4) (mate r (B.f 4))) P T →
      ∃c : Fin 5, ∀v : Vertex p, v.2=c → ¬Uses T v (mate r v)) :
    TerminalRepair (adj r) P h := by
  rcases protected_saturated_alternative (frame r) (simple_ports r ord) B nd lg sup hole normal with ok|five
  · exact ok
  obtain ⟨T,z,trace,_,_,sat⟩ := five
  obtain ⟨c,absent⟩ := few T trace
  let i := c-z.2
  exact (absent _ (show ((ringAt r z).f i).2=c by
    rw [ringAt_val]; change z.2+(c-z.2)=c; abel) (sat i)).elim

private theorem one_guard {α : Type} {e : α → α → Bool} {U V : List α} {W : List α → Prop}
    {n : ℕ} (small : n≤1) (step : Rotations e n U V) (guard : W V) : GuardedTurns e W U V := by
  cases n with
  | zero => cases step; exact .refl
  | succ n =>
    have h : n=0 := by omega
    subst n
    cases step with
    | right pre mv => cases pre; exact .single ⟨.inl mv,guard⟩
    | left pre mv => cases pre; exact .single ⟨.inr (by simpa using mv),guard⟩

/-- The invariant-colour corollary also applies before normalizing the input. -/
theorem far_colour_stays_four (r : ZMod p) [Fact p.Prime] (ord : orderOf r=5)
    (h : Vertex p) (i : Fin 5) (rev : Bool) (hi : h.2=portNumber i rev 1) {P : List (Vertex p)}
    (nd : P.Nodup) (lg : P.Chain' (graph r).Adj) (sup : ∀v,v∈P ↔ v≠h)
    (clean : ∀v : Vertex p,v.2=portNumber i rev 4 → ¬Uses P v (mate r v)) :
    let B := numberedRim r (mate r h).1 i rev
    Uses P (B.f 3) (mate r (B.f 3)) →
    (∀T, GuardedTurns (adj r) (fun U => ¬Uses U (B.f 4) (mate r (B.f 4))) P T →
      ∃c : Fin 5, ∀v : Vertex p,v.2=c → ¬Uses T v (mate r v)) →
    TerminalRepair (adj r) P h := by
  intro B on few
  obtain ⟨Q,stages,out⟩ := four_colour_normal_form r ord h i rev hi nd lg sup clean on
  obtain ⟨T,n,k,sn,sk,m1,m2,_,_,_,old,new⟩ := stages
  let guard (U : List (Vertex p)) := ¬Uses U (B.f 4) (mate r (B.f 4))
  have base : guard P := clean _ (congrArg Prod.snd (numbered_val r (mate r h).1 i rev 4))
  have gt : guard T := fun use => base (old _ use)
  have gq : guard Q := fun use => gt (new _ use)
  have path : GuardedTurns (adj r) guard P Q := (one_guard sn m1 gt).trans (one_guard sk m2 gq)
  have rQ := GuardedTurns.reach path
  have legal := reach_path (frame r).symm lg rQ
  have result : TerminalRepair (adj r) Q h := by
    rcases out with ⟨z,ex,see⟩|⟨_,norm⟩
    · exact TerminalRepair.exposed legal ex see
    · have ident : B.f 1=mate r h := (numbered_val ..).trans (Prod.ext rfl hi.symm)
      exact four_everywhere_repair r ord B ((reach_perm rQ).nodup_iff.mpr nd) legal
        (fun v => (reach_perm rQ).mem_iff.trans (sup v))
        ((congrArg (mate r) ident).trans ((frame r).invol h)) norm (fun U rt => few U (path.trans rt))
  obtain ⟨D,E,rt,more⟩ := result
  exact ⟨D,E,tailReach rQ rt,more⟩

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.four_everywhere_repair
#print axioms CubicTrap.HaarPentagon.far_colour_stays_four
