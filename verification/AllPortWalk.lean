import AllPortGeometry
import PackedPathWords

namespace CubicTrap.HaarPentagon.DenseEleven
open ElevenAtlasCoverage Alternating
open private CubicTrap.HaarPentagon.ElevenAtlasCoverage.fol_mem from ElevenAtlasCoverage

/-- Three direction bits for a local matching word at one port. -/
def directionWord (rim : Array Nat) (j : Nat) : Nat :=
  let c:=j%5
  let b:=j/160
  let m:=j/5%32
  let w:=rim.getD (32*b+m) 32
  (w.testBit ((c+4)%5)).toNat+2*(w.testBit c).toNat+4*(m.testBit c).toNat

def transitions (rim : Array Nat) : Array Nat := Array.ofFn (fun j : Fin (22*32*5)=>directionWord rim j.val)

private theorem ofFn_read {n : Nat} (f : Fin n→Nat) (i : Nat) (bound : i<n) (defaultV : Nat) :
    (Array.ofFn f).getD i defaultV=f ⟨i,bound⟩ := by simp [Array.getD,bound]

private theorem transition_read (rim : Array Nat) (j : Nat) (bound : j<22*32*5) :
    (transitions rim).getD j 0=directionWord rim j :=
  ofFn_read _ j bound _

attribute [local irreducible] transitions rimTable

/-- Each graph has its three neighbours at each physical label, in rim,
rim, matching order. -/
def neighbourArray (r : Nat) : Array Nat := Array.ofFn fun j : Fin 330 =>
  step r (j.val/3) (j.val%3)

private def movesAt (trn : Array Nat) (words : Array Nat) (x : Nat) : Nat :=
  let b:=x/5
  trn.getD (160*b+5*words.getD b 32+x%5) 0

private theorem neighbours_at (r x j : Nat) (small : x<110) (js : j<3) :
    (neighbourArray r).getD (3*x+j) 110 = step r x j := by
  have b : 3*x+j<330 := by omega
  have div : (3*x+j)/3=x := by omega
  have rem : (3*x+j)%3=j := by omega
  simp [neighbourArray,Array.getD,b,div,rem]

private theorem follows_move {r hh d : Nat} (hr : r∈[3,4,5,9]) {P A} (p : Physical r hh 5 P)
    (last : P.getLast?=some d) (aw : ShowsWords r P A) {x y : Nat} (f : Follows P x y) :
     ∃ j<3, y=(neighbourArray r).getD (3*x+j) 110 ∧
       (movesAt (transitions (rimTable (hole r hh) d))
         (Array.ofFn (fun b : Fin 22=>(A b).val)) x).testBit j=true := by
  classical
  have small:=((p.span _).mp (CubicTrap.HaarPentagon.ElevenAtlasCoverage.fol_mem f).1).1
  let b : Fin 22:=⟨x/5,by omega⟩
  let c : Fin 5:=⟨x%5,Nat.mod_lt _ (by decide)⟩
  have repr : 5*b.val+c.val=x := by dsimp [b,c]; omega
  obtain ⟨w,hw,actual⟩:=physical_table hr p last aw b
  let j:=160*b.val+5*(A b).val+c.val
  have jbound : j<22*32*5 := by dsimp [j]; omega
  have jb : j/160=b.val := by dsimp [j]; omega
  have jc : j%5=c.val := by dsimp [j]; omega
  have jm : j/5%32=(A b).val := by dsimp [j]; omega
  let d0 := w.val.testBit ((c.val+4)%5)
  let d1 := w.val.testBit c.val
  let d2 := (A b).val.testBit c.val
  have val : movesAt (transitions (rimTable (hole r hh) d)) (Array.ofFn (fun b : Fin 22=>(A b).val)) x =
      d0.toNat+2*d1.toNat+4*d2.toNat := by
    have word : (Array.ofFn (fun i : Fin 22=>(A i).val)).getD (x/5) 32=(A b).val := by
      simp [Array.getD,b.isLt,b,show x/5<22 by omega]
    simp only [movesAt,word]
    change (transitions (rimTable (hole r hh) d)).getD j 0=_
    rw [transition_read _ j jbound]
    simp only [directionWord,jb,jm,jc,hw]
    rfl
  have weights : ∀ a b c : Bool, let v:=a.toNat+2*b.toNat+4*c.toNat
      v.testBit 0=a ∧ v.testBit 1=b ∧ v.testBit 2=c := by decide
  obtain ⟨e0,e1,e2⟩:=weights d0 d1 d2
  have actualC:=actual c
  rw [repr] at actualC
  have used := label_uses.mpr (.inl f)
  rcases (show y=step r x 0 ∨ y=step r x 1 ∨ y=step r x 2 by simpa [nbhd] using p.legal _ _ f) with eqv|eqv|eqv
  · refine ⟨0,by decide,eqv.trans (neighbours_at _ _ _ small (by decide)).symm,?_⟩
    rw [val,e0]
    exact actualC.1.trans (decide_eq_true (eqv ▸ used))
  · refine ⟨1,by decide,eqv.trans (neighbours_at _ _ _ small (by decide)).symm,?_⟩
    rw [val,e1]
    exact actualC.2.trans (decide_eq_true (eqv ▸ used))
  · refine ⟨2,by decide,eqv.trans (neighbours_at _ _ _ small (by decide)).symm,?_⟩
    rw [val,e2]
    exact (aw.bit b c).mpr (repr.symm ▸ eqv ▸ used)

private def walkAll (ng trn words : Array Nat) (d : Nat) (test : Nat×Nat→Bool) :
    Nat → Nat → Nat → List Nat → Bool → Bool
  | 0,x,_,rev,strip => x != d || !strip || test (PackedTurns.pair (x::rev).reverse)
  | n+1,x,prev,rev,strip =>
    let mask:=movesAt trn words x
    let go (i : Nat) :=
      let y:=ng.getD (3*x+i) 110
      !mask.testBit i || y==prev || walkAll ng trn words d test n y x (x::rev) (strip || (x==1 && y==2))
    go 0 && go 1 && go 2

/-- A chamber can be rejected as disconnected when the path from its
prescribed initial tip stops before covering all 109 labels. -/
def allLeaf (ng trn words : Array Nat) (d : Nat) (test : Nat×Nat→Bool) : Bool :=
  walkAll ng trn words d test 108 0 110 [] false

private theorem walkAll_sound (ng trn words : Array Nat) {P : List Nat} {r hh d : Nat}
    (p : Physical r hh 5 P) (last : P.getLast?=some d)
    (cover : ∀{x y}, Follows P x y → ∃j<3,y=ng.getD (3*x+j) 110 ∧ (movesAt trn words x).testBit j=true)
    (test : Nat×Nat→Bool) (x prev : Nat) (rev tail : List Nat) (strip : Bool)
    (shape : P=rev.reverse++x::tail) (prior : prev∈rev ∨ prev=110)
    (flag : strip=true ∨ Follows (x::tail) 1 2)
    (ok : walkAll ng trn words d test tail.length x prev rev strip=true) :
    test (PackedTurns.pair P)=true := by
  induction tail generalizing x prev rev strip with
  | nil =>
    have xd : x=d := by simpa [shape] using last
    have flag' : strip=true := flag.resolve_right (by simp [Follows])
    have endP : (x::rev).reverse=P := by simp [shape]
    rw [←endP]
    simpa only [List.length_nil,walkAll,xd,beq_self_eq_true,Bool.not_true,flag',Bool.false_or, bne_self_eq_false] using ok
  | cons y tail ih =>
    have follows : Follows P x y := shape ▸ follows_strip
    obtain ⟨j,js,hj,hit⟩:=cover follows
    have legal : y≠prev := by
      rcases prior with inR|rfl
      · intro eqv
        exact (List.nodup_append.mp (shape ▸ p.nodup)).2.2 (List.mem_reverse.mpr inR) (by simp [←eqv])
      · have sm:=((p.span _).mp (CubicTrap.HaarPentagon.ElevenAtlasCoverage.fol_mem follows).2).1
        omega
    have next : walkAll ng trn words d test tail.length y x (x::rev) (strip || (x==1 && y==2))=true := by
      have opts : j=0 ∨ j=1 ∨ j=2 := by omega
      simp only [List.length_cons,walkAll,Bool.and_eq_true_iff] at ok
      have one (k : Nat) (eqv : j=k) (hk : (! (movesAt trn words x).testBit k || ng.getD (3*x+k) 110 == prev ||
          walkAll ng trn words d test tail.length (ng.getD (3*x+k) 110) x (x::rev)
             (strip || (x==1 && ng.getD (3*x+k) 110==2)))=true) :
          walkAll ng trn words d test tail.length y x (x::rev) (strip || (x==1 && y==2))=true := by
        subst k
        rw [←hj,hit] at hk
        simpa only [Bool.not_true,Bool.false_or,beq_eq_false_iff_ne.mpr legal] using hk
      rcases opts with eq0|eq1|eq2
      · exact one 0 eq0 ok.1.1
      · exact one 1 eq1 ok.1.2
      · exact one 2 eq2 ok.2
    apply ih y x (x::rev) _ (by simp [shape]) (.inl (by simp)) _ next
    rcases flag with yes|pair
    · simp [yes]
    · rcases (show x=1 ∧ y=2 ∨ Follows (y::tail) 1 2 by simpa [Follows,eq_comm,and_comm] using pair) with a|later
      · simp [a.1,a.2]
      · exact .inr later

theorem allLeaf_sound {r hh d : Nat} (hr : r∈[3,4,5,9]) {P A} (p : Physical r hh 5 P)
    (last : P.getLast?=some d) (aw : ShowsWords r P A) (test : Nat×Nat→Bool)
    (ok : allLeaf (neighbourArray r) (transitions (rimTable (hole r hh) d))
      (Array.ofFn (fun b : Fin 22=>(A b).val)) d test=true) : test (PackedTurns.pair P)=true := by
  obtain ⟨T,form⟩:=List.head?_eq_some_iff.mp p.head
  have len : T.length=108 := by simpa [form] using p.size
  apply walkAll_sound _ _ _ p last (follows_move hr p last aw) _ 0 110 [] T false (by simpa using form)
    (.inr rfl) (.inr (form ▸ p.strip12))
  simpa [allLeaf,len] using ok
end CubicTrap.HaarPentagon.DenseEleven
