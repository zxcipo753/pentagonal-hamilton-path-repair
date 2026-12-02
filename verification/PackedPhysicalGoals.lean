import PackedPhysicalTurns

namespace CubicTrap.PackedTurns
open HaarPentagon HaarPentagon.ElevenAtlas HaarPentagon.ElevenAtlasCoverage HaarPentagon.OriginalContact110
open PentagonFactor Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.PackedTurns.before_byte CubicTrap.PackedTurns.last_byte
  CubicTrap.PackedTurns.linked_sound from PackedPhysicalTurns
open private CubicTrap.HaarPentagon.close_at CubicTrap.HaarPentagon.restore from TerminalPaletteDescent
open private CubicTrap.HaarPentagon.vertex_code from AdverseCoordinates11

/-- Either tip sees the omitted vertex, or the tips close a spanning cycle. -/
def goalUsing (edge : Nat→Nat→Bool) (h : Nat) (s : Nat×Nat) :=
  let a:=s.1%256
  let b:=s.2%256
  edge a h || edge b h || edge b a

def goal (r hh : Nat) := goalUsing (linked r) (hole r hh)

theorem goalUsing_sound {r : ZMod 11} {edge : Nat→Nat→Bool} {h : Nat} {P : List Nat}
    (sound : ∀x y,x<110 → edge x y=true → HaarPentagon.adj r (vtx x) (vtx y)=true)
    (ne : P≠[]) (small : ∀x∈P,x<110)
    (nd : (P.map vtx).Nodup) (law : EdgeChain (HaarPentagon.adj r) (P.map vtx))
    (span : ∀x,x∈P.map vtx ↔ x≠vtx h) (ok : goalUsing edge h (pair P)=true) :
    HoleSubdivision.HoleGraph.ExchangeRepair (HaarPentagon.graph r) (vtx h) 2 (P.map vtx) := by
  obtain ⟨a,ha⟩ : ∃a,P.head?=some a := Option.isSome_iff_exists.mp (by cases P <;> simp_all)
  obtain ⟨b,hb⟩ : ∃b,P.getLast?=some b := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr ne)
  have smallA:=small a (List.mem_of_mem_head? (by simp [ha]))
  have smallB:=small b (List.mem_of_getLast? hb)
  have hm : (P.map vtx).head?=some (vtx a) := by simp [ha]
  have lm : (P.map vtx).getLast?=some (vtx b) := by simp [hb]
  change (edge (pack P%256) h || edge (pack P.reverse%256) h || edge (pack P.reverse%256) (pack P%256))=true at ok
  simp only [CubicTrap.PackedTurns.before_byte small ha,CubicTrap.PackedTurns.last_byte small hb,Bool.or_eq_true] at ok
  rcases ok with (left|right)|close
  · exact eleven_endpoint_repair r _ nd law span .start (.inl hm) (sound _ _ smallA left)
  · exact eleven_endpoint_repair r _ nd law span .start (.inr lm) (sound _ _ smallB right)
  · exact CubicTrap.HaarPentagon.close_at nd law span hm lm (sound _ _ smallB close)

/-- Replay a list of endpoint choices and pivot positions using packed words. -/
def runUsing (edge : Nat→Nat→Bool) (n : Nat) : List (Bool×Nat) → Nat×Nat → Option (Nat×Nat)
  | [],s => some s
  | (left,j)::script,s => (turnUsing edge n left j s).bind (runUsing edge n script)

theorem runUsing_sound {r : ZMod 11} {edge : Nat→Nat→Bool}
    (sound : ∀x y,x<110 → edge x y=true → HaarPentagon.adj r (vtx x) (vtx y)=true)
    (script : List (Bool×Nat)) {P : List Nat} {T : Nat×Nat} (small : ∀x∈P,x<110)
    (ok : runUsing edge P.length script (pair P)=some T) :
    ∃Q : List Nat, pair Q=T ∧ Q.Perm P ∧ Rotations (HaarPentagon.adj r) script.length (P.map vtx) (Q.map vtx) := by
  induction script generalizing P T with
  | nil => exact ⟨P,Option.some.inj ok,.refl _,.start⟩
  | cons cmd script ih =>
    obtain ⟨left,j⟩:=cmd
    obtain ⟨S,step,tail⟩:=Option.bind_eq_some_iff.mp ok
    obtain ⟨V,eqv,pm,mv⟩:=turnUsing_sound sound small step
    rw [←eqv,←pm.length_eq] at tail
    obtain ⟨Q,qeq,qp,go⟩:=ih (fun x h=>small x (pm.mem_iff.mp h)) tail
    exact ⟨Q,qeq,qp.trans pm,by simpa [Nat.add_comm] using mv.trans go⟩

def replay (r hh n : Nat) (script : List (Bool×Nat)) (s : Nat×Nat) :=
  (runUsing (linked r) n script s).any (goal r hh)

/-- A successful packed replay gives a full physical repair, including
replays whose final witness is a cycle of the punctured graph. -/
theorem replay_sound {r hh : Nat} (hr : r∈[3,4,5,9]) (hk : hh<5)
    {P : List Nat} (ne : P≠[]) (small : ∀x∈P,x<110)
    (nd : (P.map vtx).Nodup) (law : EdgeChain (HaarPentagon.adj (r : ZMod 11)) (P.map vtx))
    (span : ∀x,x∈P.map vtx ↔ x≠atlasHole (r : ZMod 11) hh)
    {script : List (Bool×Nat)} (ok : replay r hh P.length script (pair P)=true) :
    HoleSubdivision.HoleGraph.ExchangeRepair (HaarPentagon.graph (r : ZMod 11)) (atlasHole (r : ZMod 11) hh) 2 (P.map vtx) := by
  have rb : r<11 := by simp at hr; omega
  have rv : (r : ZMod 11).val=r := by simp [ZMod.val_natCast,Nat.mod_eq_of_lt rb]
  have hel : vtx (hole r hh)=atlasHole (r : ZMod 11) hh := by
    have key:=chart_hole_code (r : ZMod 11) (⟨hh,hk⟩ : Fin 5)
    rw [rv] at key
    rw [←key,CubicTrap.HaarPentagon.vertex_code]
  rcases run : runUsing (linked r) P.length script (pair P) with _|S
  · simp [replay,run] at ok
  have finish : goal r hh S=true := by simpa [replay,run] using ok
  obtain ⟨Q,eqv,pm,go⟩:=runUsing_sound (fun _ _ a b=>CubicTrap.PackedTurns.linked_sound hr a b) script small run
  apply CubicTrap.HaarPentagon.restore go.reach
  rw [←hel]
  apply goalUsing_sound (fun _ _ a b=>CubicTrap.PackedTurns.linked_sound hr a b)
    (fun empt=>ne (by simpa [empt] using pm)) (fun x h=>small x (pm.mem_iff.mp h))
    ((pm.map vtx).nodup_iff.mpr nd) (reach_path (frame (r : ZMod 11)).symm law go.reach)
    (fun x=>by rw [hel, (pm.map vtx).mem_iff, span])
  simpa [eqv] using finish

end CubicTrap.PackedTurns
#print axioms CubicTrap.PackedTurns.replay_sound
