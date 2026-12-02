import PackedPathWords
import DenseChartGeometry
import TerminalPaletteDescent

namespace CubicTrap.PackedTurns
open HaarPentagon HaarPentagon.ElevenAtlas HaarPentagon.ElevenAtlasCoverage HaarPentagon.OriginalContact110
open Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.HaarPentagon.ElevenAtlas.pivotList_sound from ElevenAtlasReplay
open private CubicTrap.HaarPentagon.close_at CubicTrap.HaarPentagon.restore from TerminalPaletteDescent

/-- All hot moves use integer labels. -/
def linked (r x y : Nat) := (nbhd r x).contains y

private theorem linked_sound {r x y : Nat} (hr : r∈[3,4,5,9]) (hx : x<110) (ok : linked r x y=true) :
    HaarPentagon.adj (r : ZMod 11) (vtx x) (vtx y)=true := by
  have tab : ∀r∈[3,4,5,9],∀i : Fin 110,(nbhd r i.val).all (fun j=>HaarPentagon.adj (r : ZMod 11) (vtx i.val) (vtx j))=true := by decide +kernel
  have mem : y∈nbhd r x := by simpa [linked] using ok
  exact List.all_eq_true.mp (tab r hr ⟨x,hx⟩) y mem

def pivotUsing (edge : Nat→Nat→Bool) (n j : Nat) (s : Nat×Nat) : Option (Nat×Nat) :=
  if j<n ∧ edge (s.2%256) (byte s.1 j)=true then some (suffixFlip n (j+1) s) else none

def pivot (r n j : Nat) := pivotUsing (linked r) n j

def turnUsing (edge : Nat→Nat→Bool) (n : Nat) (left : Bool) (j : Nat) (s : Nat×Nat) : Option (Nat×Nat) :=
  if left then (pivotUsing edge n j s.swap).map Prod.swap else pivotUsing edge n j s

def turn (r n : Nat) := turnUsing (linked r) n

private theorem before_byte {P : List Nat} {z : Nat} (small : ∀x∈P,x<110) (hd : P.head?=some z) :
    pack P%256=z := by
  obtain ⟨A,rfl⟩ := List.head?_eq_some_iff.mp hd
  exact head_byte (Nat.lt_trans (small z (.head _)) (by decide))

private theorem last_byte {P : List Nat} {z : Nat} (small : ∀x∈P,x<110) (last : P.getLast?=some z) :
    pack P.reverse%256=z :=
  before_byte (fun x h=>small x (List.mem_reverse.mp h)) (by simpa using last)

theorem pivotUsing_sound {r : ZMod 11} {edge : Nat→Nat→Bool}
    (sound : ∀x y,x<110 → edge x y=true → HaarPentagon.adj r (vtx x) (vtx y)=true)
    {P : List Nat} {T : Nat×Nat} {j : Nat} (small : ∀x∈P,x<110)
    (ok : pivotUsing edge P.length j (pair P)=some T) :
    ∃Q : List Nat, pair Q=T ∧ Q.Perm P ∧ Q.map vtx∈rightMoves (HaarPentagon.adj r) (P.map vtx) := by
  unfold pivotUsing at ok
  split at ok
  next condition =>
    obtain ⟨hj,ed⟩:=condition
    obtain ⟨z,last⟩ : ∃z,P.getLast?=some z := Option.isSome_iff_exists.mp
      (List.getLast?_isSome.mpr (by rintro rfl; simp at hj))
    let A:=P.take j
    let x:=P[j]
    let B:=P.drop (j+1)
    have al : A.length=j := by simp [A,Nat.min_eq_left (Nat.le_of_lt hj)]
    have split : P.drop j=x::B := List.drop_eq_getElem_cons hj
    have form : P=A++x::B := by rw [←split,List.take_append_drop]
    have sa : ∀u∈A,u<256 := fun u hu=>Nat.lt_trans (small u (List.mem_of_mem_take hu)) (by decide)
    have sx : x<256 := Nat.lt_trans (small x (List.getElem_mem hj)) (by decide)
    have br : byte (pack P) j=x := by
      have t:=byte_read A x B sa sx
      rw [←form,al] at t
      exact t
    change edge (pack P.reverse%256) (byte (pack P) j)=true at ed
    rw [last_byte small last,br] at ed
    have chord := sound z x (small z (List.mem_of_getLast? last)) ed
    let U:=A++[x]
    have join : P=U++B := by simpa [U] using form
    have ul : U.length=j+1 := by simp [U,al]
    have w:=suffixFlip_exact U B (fun u h=> Nat.lt_trans (small u (join ▸ List.mem_append_left _ h)) (by decide))
      (fun u h=> Nat.lt_trans (small u (join ▸ List.mem_append_right _ h)) (by decide))
    rw [←join,ul] at w
    have act : pivotList r P j=some (U++B.reverse) := by simp [pivotList,last,split,chord,U,A]
    exact ⟨U++B.reverse,w.symm.trans (Option.some.inj ok),join ▸ (List.reverse_perm _).append_left _,CubicTrap.HaarPentagon.ElevenAtlas.pivotList_sound act⟩
  next => contradiction

theorem turnUsing_sound {r : ZMod 11} {edge : Nat→Nat→Bool}
    (sound : ∀x y,x<110 → edge x y=true → HaarPentagon.adj r (vtx x) (vtx y)=true)
    {P : List Nat} {T : Nat×Nat} {left : Bool} {j : Nat} (small : ∀x∈P,x<110)
    (ok : turnUsing edge P.length left j (pair P)=some T) :
    ∃Q : List Nat, pair Q=T ∧ Q.Perm P ∧ Rotations (HaarPentagon.adj r) 1 (P.map vtx) (Q.map vtx) := by
  cases left with
  | false =>
    obtain ⟨Q,eqv,pm,mv⟩:=pivotUsing_sound sound small ok
    exact ⟨Q,eqv,pm,.right .start mv⟩
  | true =>
    have eqv : (pair P).swap=pair P.reverse := by simp [pair]
    change (pivotUsing edge P.length j (pair P).swap).map Prod.swap=some T at ok
    have length : P.length=P.reverse.length := by simp
    rw [eqv,length] at ok
    obtain ⟨U,run,back⟩:=Option.map_eq_some_iff.mp ok
    obtain ⟨V,ev,pm,mv⟩:=pivotUsing_sound sound (fun x h=>small x (List.mem_reverse.mp h)) run
    have step : (V.map vtx)∈rightMoves (HaarPentagon.adj r) (P.map vtx).reverse := by simpa using mv
    refine ⟨V.reverse,?_,?_,?_⟩
    · simpa [pair] using (congrArg Prod.swap ev).trans back
    · exact (List.reverse_perm V).trans (pm.trans (List.reverse_perm P))
    · simpa using (Rotations.left Rotations.start step)

theorem turn_sound {r : Nat} (hr : r∈[3,4,5,9]) {P : List Nat} {T : Nat×Nat} {left : Bool} {j : Nat}
    (small : ∀x∈P,x<110) (ok : turn r P.length left j (pair P)=some T) :
    ∃Q : List Nat, pair Q=T ∧ Q.Perm P ∧ Rotations (HaarPentagon.adj (r : ZMod 11)) 1 (P.map vtx) (Q.map vtx) :=
  turnUsing_sound (fun _ _ a b=>linked_sound hr a b) small ok

end CubicTrap.PackedTurns
#print axioms CubicTrap.PackedTurns.turn_sound
