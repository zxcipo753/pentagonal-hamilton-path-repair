import PackedShiftTurns

namespace CubicTrap.PackedTurns
open HaarPentagon HaarPentagon.OriginalContact110
open Posa PosaExchange Alternating SharpRepair PentEscape PentagonFactor RootMoves

/-- A repeated byte in a 109-vertex order. The label finder is a search hint;
the physical pivot operation checks the actual edge before each turn. -/
private def ones109 : Nat := (256^109-1)/255
private def high109 : Nat := 128*ones109

def locateLabel (w label : Nat) : Nat :=
  let a := (high109 - (w ^^^ (label * ones109))) &&& high109
  let (b,j0) := if a >>> 512 == 0 then (a,0) else (a >>> 512,0+64)
  let (c,j1) := if b >>> 256 == 0 then (b,j0) else (b >>> 256,j0+32)
  let (d,j2) := if c >>> 128 == 0 then (c,j1) else (c >>> 128,j1+16)
  let (e,j3) := if d >>> 64 == 0 then (d,j2) else (d >>> 64,j2+8)
  let (f,j4) := if e >>> 32 == 0 then (e,j3) else (e >>> 32,j3+4)
  let (g,j5) := if f >>> 16 == 0 then (f,j4) else (f >>> 16,j4+2)
  if g >>> 8 == 0 then j5 else j5+1

private def choose (near : Nat→Fin 3→Nat) (tip pred prior : Nat) : Nat :=
  let x := near tip 0
  let y := near tip 1
  if x != pred && x != prior then x else if y != pred && y != prior then y else near tip 2

/-- Walk in one direction around a rooted rotation component. Every move is
checked against the input adjacency oracle. A repeated initial word stops the
walk. The observer can request either immediate exposure or a second phase. -/
def phaseLoop (edge : Nat→Nat→Bool) (near : Nat→Fin 3→Nat) (observe : Nat×Nat→Bool)
    (origin : Nat) : Nat → Nat → Nat×Nat → Bool
  | 0,_,s => observe s
  | fuel+1,prior,s =>
    if observe s then true else
      let t := choose near (s.2 % 256) ((s.2 >>> 8) % 256) prior
      match pivotHot edge 109 (locateLabel s.1 t) s with
      | none => false
      | some u => if u.1==origin then false else phaseLoop edge near observe origin fuel t u

def phase (edge : Nat→Nat→Bool) (near : Nat→Fin 3→Nat) (observe : Nat×Nat→Bool) (fuel : Nat) (s : Nat×Nat) :=
  phaseLoop edge near observe s.1 fuel 255 s

theorem phaseLoop_sound {r : ZMod 11} {edge : Nat→Nat→Bool}
    (sound : ∀x y,x<110 → edge x y=true → HaarPentagon.adj r (vtx x) (vtx y)=true)
    (near : Nat→Fin 3→Nat) (observe : Nat×Nat→Bool) (origin fuel prior : Nat) {P : List Nat}
    (len : P.length=109) (small : ∀x∈P,x<110) (ok : phaseLoop edge near observe origin fuel prior (pair P)=true) :
    ∃Q : List Nat, Q.Perm P ∧ Rooted (HaarPentagon.adj r) (P.map vtx) (Q.map vtx) ∧ observe (pair Q)=true := by
  induction fuel generalizing P prior with
  | zero => exact ⟨P,.refl _,.refl,ok⟩
  | succ n ih =>
    simp only [phaseLoop] at ok
    split at ok
    next win => exact ⟨P,.refl _,.refl,win⟩
    next =>
      split at ok
      next => contradiction
      next u turn =>
        split at ok
        next => contradiction
        next =>
          rw [pivotHot_eq,← len] at turn
          obtain ⟨T,actual,pm,step⟩ := pivotUsing_sound sound small turn
          obtain ⟨Q,qp,run,done⟩ := ih _ (pm.length_eq.trans len) (fun x hx=>small x (pm.mem_iff.mp hx)) (actual.symm ▸ ok)
          exact ⟨Q,qp.trans pm,(show Rooted (HaarPentagon.adj r) (P.map vtx) (T.map vtx) from .single step).trans run,done⟩

theorem phase_sound {r : ZMod 11} {edge : Nat→Nat→Bool}
    (sound : ∀x y,x<110 → edge x y=true → HaarPentagon.adj r (vtx x) (vtx y)=true)
    (near : Nat→Fin 3→Nat) (observe : Nat×Nat→Bool) (fuel : Nat) {P : List Nat}
    (len : P.length=109) (small : ∀x∈P,x<110) (ok : phase edge near observe fuel (pair P)=true) :
    ∃Q : List Nat, Q.Perm P ∧ Rooted (HaarPentagon.adj r) (P.map vtx) (Q.map vtx) ∧ observe (pair Q)=true :=
  phaseLoop_sound sound near observe _ fuel 255 len small ok

/-- Both original choices of fixed endpoint are tried first. The final
alternative takes a rooted preparation and changes the moving endpoint once. -/
def oneSwitchTest (edge : Nat→Nat→Bool) (near : Nat→Fin 3→Nat) (observe : Nat×Nat→Bool)
    (fuel : Nat) (s : Nat×Nat) : Bool :=
  phase edge near observe fuel s ||
    phase edge near observe fuel s.swap ||
    phase edge near (fun u=>phase edge near observe fuel u.swap) fuel s

private theorem reversePair (P : List Nat) : (pair P).swap=pair P.reverse := by simp [pair]

/-- A successful test gives two rooted phases with at most one change of end.
The observer is evaluated in one of the two final orientations. -/
theorem oneSwitchTest_sound {r : ZMod 11} {edge : Nat→Nat→Bool}
    (sound : ∀x y,x<110 → edge x y=true → HaarPentagon.adj r (vtx x) (vtx y)=true)
    (near : Nat→Fin 3→Nat) (observe : Nat×Nat→Bool) (fuel : Nat) {P : List Nat}
    (len : P.length=109) (small : ∀x∈P,x<110) (ok : oneSwitchTest edge near observe fuel (pair P)=true) :
    ∃A B : List Nat, A.Perm P ∧ B.Perm A.reverse ∧
      Rooted (HaarPentagon.adj r) (P.map vtx) (A.map vtx) ∧
      Rooted (HaarPentagon.adj r) (A.reverse.map vtx) (B.map vtx) ∧
      (observe (pair B)=true ∨ observe (pair B.reverse)=true) := by
  rcases Bool.or_eq_true_iff.mp ok with first|both
  · rcases Bool.or_eq_true_iff.mp first with f|f
    · obtain ⟨A,pm,R,found⟩ := phase_sound sound near observe fuel len small f
      exact ⟨A,A.reverse,pm,.refl _,R,.refl,.inr (by simpa using found)⟩
    · rw [reversePair] at f
      obtain ⟨B,pm,R,found⟩ := phase_sound sound near observe fuel (by simpa using len)
        (fun x h=>small x (List.mem_reverse.mp h)) f
      exact ⟨P,B,.refl _,pm,.refl,R,.inl found⟩
  · obtain ⟨A,pm,R,other⟩ := phase_sound sound near _ fuel len small both
    rw [reversePair] at other
    obtain ⟨B,bp,T,found⟩ := phase_sound sound near observe fuel (by simpa using pm.length_eq.trans len)
      (fun x h=>small x (pm.mem_iff.mp (List.mem_reverse.mp h))) other
    exact ⟨A,B,pm,bp,R,T,.inl found⟩

end CubicTrap.PackedTurns
#print axioms CubicTrap.PackedTurns.oneSwitchTest_sound
