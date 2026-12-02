import OriginalContactReplay

namespace CubicTrap.HaarPentagon.ElevenAtlas
open PentagonFactor Posa PosaExchange Alternating SharpRepair OriginalContact110
private abbrev V := Vertex 11

/-- Little-endian base-128 code with zero terminator for physical labels below 110. -/
def pack : List Nat → Nat
  | [] => 0
  | x::xs => x+1+128*pack xs

def unpack : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,k => if k=0 then [] else (k%128-1)::unpack n (k/128)

theorem unpack_pack {p : List Nat} (small : ∀x∈p,x<110) {n : Nat} (len : p.length≤n) :
    unpack n (pack p)=p := by
  induction p generalizing n with
  | nil => cases n <;> simp [unpack,pack]
  | cons x xs ih =>
    cases n with
    | zero => simp at len
    | succ n =>
      have bound : x+1<128 := by have := small _ (.head _); omega
      have hd : x+1+128*pack xs≠0 := by omega
      have d : (x+1+128*pack xs)%128=x+1 := by omega
      have q : (x+1+128*pack xs)/128=pack xs := by omega
      simp only [pack,unpack,if_neg hd,d,q,Nat.add_sub_cancel]
      exact congrArg (x::·) (ih (fun u h=>small u (.tail _ h)) (by simpa using len))

def atlasHole (r : ZMod 11) (k : Nat) : V :=
  mate r ((mate r (vtx 2)).1,(k : Fin 5))

/-- Each instruction chooses an end and a zero-based pivot index in that
orientation. It checks the added physical edge before reversing the suffix. -/
def pivotList (r : ZMod 11) (P : List Nat) (j : Nat) : Option (List Nat) :=
  match P.getLast?,P.drop j with
  | some z,x::rest => if adj r (vtx z) (vtx x) then some (P.take j++x::rest.reverse) else none
  | _,_ => none

private theorem pivotList_sound {r : ZMod 11} {P Q : List Nat} {j : Nat}
    (ok : pivotList r P j=some Q) : Q.map vtx∈rightMoves (adj r) (P.map vtx) := by
  unfold pivotList at ok
  split at ok
  next z x rest last split =>
    split at ok
    next ed =>
      cases Option.some.inj ok
      have form : P=P.take j++x::rest := by simp [←split]
      have fin : (P.map vtx).getLast?=some (vtx z) := by simp [last]
      rw [rightMoves,fin]
      refine turnsFrom_iff.mpr ⟨(P.take j).map vtx,vtx x,rest.map vtx,?_,ed,?_⟩
      · simpa using congrArg (List.map vtx) form
      · simp
    next => contradiction
  next => contradiction

def action (r : ZMod 11) (P : List Nat) (byte : Nat) : Option (List Nat) :=
  if byte<128 then pivotList r P byte
  else (pivotList r P.reverse (byte-128)).map List.reverse

private theorem action_sound {r : ZMod 11} {P Q : List Nat} {byte}
    (ok : action r P byte=some Q) : Rotations (adj r) 1 (P.map vtx) (Q.map vtx) := by
  unfold action at ok
  split at ok
  · exact .right .start (pivotList_sound ok)
  · cases step : pivotList r P.reverse (byte-128) with
    | none => simp [step] at ok
    | some A =>
      have same : A.reverse=Q := by simpa [step] using ok
      subst Q
      have mv := pivotList_sound step
      have cast : (A.map vtx)∈rightMoves (adj r) (P.map vtx).reverse := by simpa using mv
      have left : Rotations (adj r) 1 (P.map vtx) (A.map vtx).reverse := .left .start cast
      simpa using left

def sees (r : ZMod 11) (k : Nat) (P : List Nat) : Bool :=
  P.head?.any (fun x=>adj r (vtx x) (atlasHole r k)) ||
    P.getLast?.any (fun x=>adj r (vtx x) (atlasHole r k))

private theorem sees_sound {r : ZMod 11} {k P} (ok : sees r k P=true) :
    ∃z,IsEnd (P.map vtx) z ∧ adj r z (atlasHole r k)=true := by
  rcases Bool.or_eq_true_iff.mp ok with hd|tl
  · cases h : P.head? with
    | none => simp [h] at hd
    | some v => exact ⟨vtx v,.inl (by simp [h]),by simpa [h] using hd⟩
  · cases h : P.getLast? with
    | none => simp [h] at tl
    | some v => exact ⟨vtx v,.inr (by simp [h]),by simpa [h] using tl⟩

def verify (r : ZMod 11) (k : Nat) : Nat → List Nat → Nat → Bool
  | 0,P,code => code==0 && sees r k P
  | n+1,P,code => if code=0 then sees r k P else
      match action r P (code%256-1) with
      | none => false
      | some Q => verify r k n Q (code/256)

theorem verify_sound {r : ZMod 11} {k n P code} (ok : verify r k n P code=true) :
    ∃m≤n, ∃Q z,Rotations (adj r) m (P.map vtx) Q ∧ IsEnd Q z ∧ adj r z (atlasHole r k)=true := by
  induction n generalizing P code with
  | zero =>
    obtain ⟨z,endP,near⟩ := sees_sound (Bool.and_eq_true_iff.mp ok).2
    exact ⟨0,Nat.zero_le _,_,z,.start,endP,near⟩
  | succ n ih =>
    simp only [verify] at ok
    split at ok
    · obtain ⟨z,endP,near⟩ := sees_sound ok
      exact ⟨0,Nat.zero_le _,_,z,.start,endP,near⟩
    · split at ok
      next => contradiction
      next Q move =>
        obtain ⟨m,hm,T,z,post,last,adj⟩ := ih ok
        exact ⟨1+m,by omega,_,z,(action_sound move).trans post,last,adj⟩

def checks (r k : Nat) (row : Nat × Nat) : Bool :=
  verify (r : ZMod 11) k 8 (unpack 109 row.1) row.2

theorem checked_row {r k : Nat} {P : List V} (len : P.length≤109)
    (row : Nat × Nat) (key : row.1=pack (P.map lab)) (ok : checks r k row=true) :
    ∃m≤8, ∃Q z,Rotations (adj (r : ZMod 11)) m P Q ∧ IsEnd Q z ∧ adj (r : ZMod 11) z (atlasHole (r : ZMod 11) k)=true := by
  have small : ∀x : V, lab x<110 := by decide +kernel
  have inv : ∀x : V, vtx (lab x)=x := by decide +kernel
  have unpacked := unpack_pack (p:=P.map lab) (n:=109)
    (by intro n hn; obtain ⟨u,_,rfl⟩ := List.mem_map.mp hn; exact small u) (by simpa using len)
  change verify (r:ZMod 11) k 8 (unpack 109 row.1) row.2=true at ok
  rw [key,unpacked] at ok
  simpa [List.map_map,Function.comp_def,inv] using verify_sound ok

end CubicTrap.HaarPentagon.ElevenAtlas
#print axioms CubicTrap.HaarPentagon.ElevenAtlas.checked_row
