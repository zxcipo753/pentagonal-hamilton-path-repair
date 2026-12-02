import DenseRimModel

namespace CubicTrap.HaarPentagon.DenseEleven
open ElevenAtlasCoverage

abbrev PortAssignment := Fin 22 → Fin 32

def Admits (D : Array Nat) (A : PortAssignment) :=
  ∀ b : Fin 22, (D.getD b.val 0).testBit (A b).val=true

def Consistent (r : Nat) (A : PortAssignment) :=
  ∀ b : Fin 22, ∀ c : Fin 5, ∀ j : Fin 22, j.val=step r (5*b.val+c.val) 2 / 5 →
    (A b).val.testBit c.val=(A j).val.testBit c.val

private def onWord (c : Fin 5) : Nat :=
  #[2863311530,3435973836,4042322160,4278255360,4294901760].getD c.val 0

private def portWord (c : Fin 5) (v : Bool) : Nat :=
  if v then onWord c else 4294967295 ^^^ onWord c

private theorem word_test : ∀ c : Fin 5,∀v : Bool,∀i : Fin 32,
    (portWord c v).testBit i.val=decide (i.val.testBit c.val=v) := by decide +kernel

theorem admits_set {D : Array Nat} {A : PortAssignment} (size:D.size=22) (real:Admits D A)
    (b : Fin 22) {v : Nat} (ok:v.testBit (A b).val=true) :
    Admits (D.setIfInBounds b.val v) A := by
  intro j
  by_cases h : b=j
  · subst j
    have hb : b.val<D.size := by omega
    simpa [Array.getD,hb] using ok
  · have hn:=Fin.val_ne_of_ne h
    have hj : j.val<D.size := by omega
    simpa [Array.getD,hj,Array.getElem_setIfInBounds,hn,Ne.symm hn] using real j

private structure Work where
  dom : Array Nat
  todo : List (Fin 22)

private def revise (r : Nat) (b : Fin 22) (w : Work) (c : Fin 5) : Option Work :=
  let u:=w.dom.getD b.val 0
  let force := if (u &&& portWord c true)=0 then some false
    else if (u &&& portWord c false)=0 then some true else none
  match force with
  | none => some w
  | some bit =>
    let j : Fin 22 := ⟨(step r (5*b.val+c.val) 2/5)%22,Nat.mod_lt _ (by decide)⟩
    let old:=w.dom.getD j.val 0
    let fresh:=old &&& portWord c bit
    if fresh=0 then none else if fresh=old then some w
    else some ⟨w.dom.setIfInBounds j.val fresh,j::w.todo⟩

private theorem revise_valid {r : Nat} {A : PortAssignment}
    (hr:r∈[3,4,5,9]) (co:Consistent r A) (b : Fin 22) (w : Work) (c : Fin 5)
    (size:w.dom.size=22) (real:Admits w.dom A) :
    ∃v,revise r b w c=some v ∧ v.dom.size=22 ∧ Admits v.dom A := by
  let u:=w.dom.getD b.val 0
  have supported (bit:Bool) (val:(A b).val.testBit c.val=bit) : u &&& portWord c bit ≠ 0 := by
    intro z
    have got := congrArg (fun k:Nat=>k.testBit (A b).val) z
    simp only [Nat.testBit_and,u,real b,word_test c bit (A b),val,decide_true,Bool.and_self,Nat.zero_testBit] at got
    contradiction
  let j : Fin 22 := ⟨(step r (5*b.val+c.val) 2/5)%22,Nat.mod_lt _ (by decide)⟩
  have jb : j.val=step r (5*b.val+c.val) 2/5 := by
    apply Nat.mod_eq_of_lt
    exact (show ∀s∈[3,4,5,9],∀B:Fin 22,∀C:Fin 5,step s (5*B.val+C.val) 2/5<22 by decide +kernel) r hr b c
  have finish (v:Bool) (bit:(A b).val.testBit c.val=v) :
      ∃w', (let old:=w.dom.getD j.val 0
            let fresh:=old &&& portWord c v
            if fresh=0 then none else if fresh=old then some w
            else some ⟨w.dom.setIfInBounds j.val fresh,j::w.todo⟩)=some w' ∧
            w'.dom.size=22 ∧ Admits w'.dom A := by
    let m:=w.dom.getD j.val 0 &&& portWord c v
    have ok : m.testBit (A j).val=true := by
      simp only [m,Nat.testBit_and,real j,word_test c v (A j),←co b c j jb,bit,decide_true,Bool.and_self]
    have pos : m≠0 := by intro zz; simp [zz] at ok
    change ∃w', (if m=0 then none else if m=w.dom.getD j.val 0 then some w
        else some ⟨w.dom.setIfInBounds j.val m,j::w.todo⟩)=some w' ∧ _
    rw [if_neg pos]
    split
    · exact ⟨w,rfl,size,real⟩
    · exact ⟨_,rfl,by simpa using size,admits_set size real j ok⟩
  unfold revise
  by_cases a : u &&& portWord c true=0
  · have bit : (A b).val.testBit c.val=false := by
      cases h:(A b).val.testBit c.val
      · rfl
      · exact (supported true h a).elim
    dsimp only
    rw [if_pos a]
    exact finish false bit
  · by_cases z : u &&& portWord c false=0
    · have bit : (A b).val.testBit c.val=true := by
        cases h:(A b).val.testBit c.val
        · exact (supported false h z).elim
        · rfl
      dsimp only
      rw [if_neg a,if_pos z]
      exact finish true bit
    · exact ⟨w,by change (match (if u &&& portWord c true=0 then some false else if u &&& portWord c false=0 then some true else none) with | none=>some w | some bit=> _) = some w; rw [if_neg a,if_neg z],size,real⟩

private theorem sweep_valid {r : Nat} {A : PortAssignment} (hr:r∈[3,4,5,9]) (co:Consistent r A)
    (b : Fin 22) (C : List (Fin 5)) (w : Work) (sz:w.dom.size=22) (ok:Admits w.dom A) :
    ∃v,C.foldlM (revise r b) w=some v ∧ v.dom.size=22 ∧ Admits v.dom A := by
  induction C generalizing w with
  | nil => exact ⟨w,rfl,sz,ok⟩
  | cons c C ih =>
    obtain ⟨x,rev,s,g⟩:=revise_valid hr co b w c sz ok
    obtain ⟨v,out,sv,gv⟩:=ih x s g
    exact ⟨v,by simp [List.foldlM_cons,rev,out],sv,gv⟩

private def propagate (r : Nat) : Nat → Work → Option (Array Nat)
  | 0,w => some w.dom
  | n+1,w => match w.todo with
    | [] => some w.dom
    | b::rest => do
      let after ← (List.finRange 5).foldlM (revise r b) ⟨w.dom,rest⟩
      propagate r n after

/-- Forced matching-port bits are propagated across the quotient edge.
Stopping early merely leaves additional domain words for branching. -/
def propagateDomains (r : Nat) (dom : Array Nat) (todo : List (Fin 22)) :=
  propagate r 128 ⟨dom,todo⟩

theorem propagateDomains_valid {r : Nat} {A : PortAssignment} (hr:r∈[3,4,5,9])
    (co:Consistent r A) (D:Array Nat) (todo:List (Fin 22)) (sz:D.size=22) (ok:Admits D A) :
    ∃V,propagateDomains r D todo=some V ∧ V.size=22 ∧ Admits V A := by
  have go (n:Nat) (w:Work) (s:w.dom.size=22) (a:Admits w.dom A) :
      ∃V,propagate r n w=some V ∧ V.size=22 ∧ Admits V A := by
    induction n generalizing w with
    | zero => exact ⟨_,rfl,s,a⟩
    | succ n ih =>
      cases eqv:w.todo with
      | nil => exact ⟨w.dom,by simp [propagate,eqv],s,a⟩
      | cons b rest =>
        obtain ⟨x,loop,sx,ax⟩:=sweep_valid hr co b (List.finRange 5) ⟨w.dom,rest⟩ s a
        obtain ⟨v,ret,sv,av⟩:=ih x sx ax
        exact ⟨v,by simp [propagate,eqv,loop,ret],sv,av⟩
  exact go 128 ⟨D,todo⟩ sz ok

end CubicTrap.HaarPentagon.DenseEleven
