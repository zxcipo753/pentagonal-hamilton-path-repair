import DenseLabelRims
import DenseMaskCoverage

namespace CubicTrap.HaarPentagon.DenseEleven
open ElevenAtlasCoverage Alternating
open private CubicTrap.HaarPentagon.Isolated.encode from MaskPath
open private CubicTrap.HaarPentagon.ElevenAtlasCoverage.fol_mem
  CubicTrap.HaarPentagon.ElevenAtlasCoverage.enters from ElevenAtlasCoverage
open scoped Classical

def localDegrees (h d b m w : Nat) : Bool :=
  (List.range 5).all fun c =>
    let x := 5*b+c
    (w.testBit ((c+4)%5)).toNat + (w.testBit c).toNat + (m.testBit c).toNat ==
      (if x=h then 0 else if x=0 ∨ x=d then 1 else 2)

/-- In each compatible local state, the two internal ports of the prescribed
segment must use both of their rim edges. -/
def goodLocal (h d b m w : Nat) : Bool :=
  m != 0 && localDegrees h d b m w &&
    (b != 0 || (w.testBit 1 && w.testBit 2 && w.testBit 3))

def blockTable (h d b m : Nat) : Nat :=
  ((List.range 32).find? (goodLocal h d b m)).getD 32

def rimTable (h d : Nat) : Array Nat := (List.range (22*32)).toArray.map fun i =>
  blockTable h d (i/32) (i%32)

def maskDomain (table : Array Nat) (b : Nat) : Nat :=
  maskWord ((List.range 32).filter (fun m => table.getD (b*32+m) 32 < 32))

def initialDomains (table : Array Nat) : Array Nat := Array.ofFn (fun b : Fin 22=>maskDomain table b.val)

structure ShowsWords (r : Nat) (P : List Nat) (A : Fin 22 → Fin 32) where
  bit : ∀ (b : Fin 22) (i : Fin 5), (A b).val.testBit i.val=true ↔
    Uses P (5*b.val+i.val) (step r (5*b.val+i.val) 2)

theorem actualWords (r : Nat) (P : List Nat) : ∃A,ShowsWords r P A := by
  classical
  have words (b : Fin 22) : ∃m : Fin 32,∀i : Fin 5,m.val.testBit i.val =
      decide (Uses P (5*b.val+i.val) (step r (5*b.val+i.val) 2)) :=
    CubicTrap.HaarPentagon.Isolated.encode _
  choose A h using words
  exact ⟨A,⟨fun b i=>by rw [h b i]; exact decide_eq_true_iff⟩⟩

theorem actual_consistency {r : Nat} (hr : r∈[3,4,5,9]) {P A} (aw : ShowsWords r P A)
    (b : Fin 22) (c : Fin 5) (j : Fin 22)
    (idx : j.val=step r (5*b.val+c.val) 2/5) :
    (A b).val.testBit c.val=(A j).val.testBit c.val := by
  have chart : ∀s∈[3,4,5,9],∀v : Fin 22,∀i : Fin 5,
      let x:=5*v.val+i.val
      let y:=step s x 2
      5*(y/5)+i.val=y ∧ step s y 2=x := by decide +kernel
  obtain ⟨hp,back⟩:=chart r hr b c
  have eqv : 5*j.val+c.val=step r (5*b.val+c.val) 2 := idx ▸ hp
  apply Bool.eq_iff_iff.mpr
  rw [aw.bit,aw.bit,eqv,back]
  exact ⟨uses_symm,uses_symm⟩

private theorem matched_in_block {r hh : Nat} (hr : r∈[3,4,5,9]) {P A} (p : Physical r hh 5 P)
    (aw : ShowsWords r P A) (b : Fin 22) : (A b).val≠0 := by
  have geo : ∀s∈[3,4,5,9],∀x : Fin 110, step s x.val 0/5=x.val/5 ∧
      step s x.val 1/5=x.val/5 ∧ step s (step s x.val 2) 2=x.val := by decide +kernel
  obtain ⟨T,form⟩:=List.head?_eq_some_iff.mp p.head
  let S:=(List.range 110).filter fun x => if b.val=0 then x/5≠0 else x/5=b.val
  have outside : 0∉S := by
    by_cases bz : b.val=0
    · simp [S,bz]
    · simp [S,bz,Ne.symm bz]
  have pick (x y : Nat) (diff : x≠y) (xs : x∈S) (ys : y∈S) :
      ∃v,v∈0::T ∧ v∈S := by
    by_cases eqv : x=hole r hh
    · exact ⟨y,form ▸ (p.span y).mpr ⟨List.mem_range.mp (List.mem_filter.mp ys).1,fun h=>diff (eqv.trans h.symm)⟩,ys⟩
    · exact ⟨x,form ▸ (p.span x).mpr ⟨List.mem_range.mp (List.mem_filter.mp xs).1,eqv⟩,xs⟩
  have vis : ∃v,v∈0::T ∧ v∈S := by
    by_cases bz : b.val=0
    · apply pick 5 6 (by decide) <;> simp [S,bz]
    · apply pick (5*b.val) (5*b.val+1) (by omega) <;> simp [S,bz] <;> omega
  obtain ⟨y,ym,x,xm,fol⟩:=CubicTrap.HaarPentagon.ElevenAtlasCoverage.enters outside vis
  have follows : Follows P x y := form ▸ fol
  have xs: x<110 := ((p.span x).mp (CubicTrap.HaarPentagon.ElevenAtlasCoverage.fol_mem follows).1).1
  have ys: y<110 := ((p.span y).mp (CubicTrap.HaarPentagon.ElevenAtlasCoverage.fol_mem follows).2).1
  have crossing : x/5≠y/5 := by
    intro same
    apply xm
    apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr xs,by simpa [same] using (List.mem_filter.mp ym).2⟩
  obtain ⟨d0,d1,inv⟩:=geo r hr ⟨x,xs⟩
  have ma : y=step r x 2 := by
    rcases (show y=step r x 0 ∨ y=step r x 1 ∨ y=step r x 2 by simpa [nbhd] using p.legal _ _ follows) with a|a|a
    · exact (crossing (a ▸ d0.symm)).elim
    · exact (crossing (a ▸ d1.symm)).elim
    · exact a
  have matchUsed : Uses P x y := label_uses.mpr (.inl follows)
  have nonzero (v : Nat) (small : v<110) (inb : v/5=b.val) (matchV : Uses P v (step r v 2)) :
      (A b).val≠0 := by
    let i : Fin 5:=⟨v%5,Nat.mod_lt _ (by decide)⟩
    have repr : 5*b.val+i.val=v := by dsimp [i]; omega
    have bit := (aw.bit b i).mpr (repr.symm ▸ matchV)
    intro zero
    simp [zero] at bit
  by_cases bz : b.val=0
  · have xb : x/5=0 := by by_contra no; exact xm (by simp [S,bz,xs,no]; omega)
    exact nonzero x xs (xb.trans bz.symm) (ma ▸ matchUsed)
  · have yb : y/5=b.val := by simpa [S,bz,ys] using ym
    exact nonzero y ys yb (by rw [ma,inv]; exact ma ▸ uses_symm matchUsed)

private theorem local_rim_unique (m : Fin 32) (u v : Fin 32)
    (same : ∀i : Fin 5, (u.val.testBit ((i.val+4)%5)).toNat+(u.val.testBit i.val).toNat+
      (m.val.testBit i.val).toNat=(v.val.testBit ((i.val+4)%5)).toNat+(v.val.testBit i.val).toNat+
      (m.val.testBit i.val).toNat) : u=v := by
  have inj : ∀a b : Fin 32, (∀i : Fin 5,(a.val.testBit ((i.val+4)%5)).toNat+(a.val.testBit i.val).toNat=
      (b.val.testBit ((i.val+4)%5)).toNat+(b.val.testBit i.val).toNat) → a=b := by decide +kernel
  exact inj _ _ (fun i=>Nat.add_right_cancel (same i))

theorem physical_table {r hh d : Nat} (hr : r∈[3,4,5,9]) {P A} (p : Physical r hh 5 P)
    (last : P.getLast?=some d) (aw : ShowsWords r P A) (b : Fin 22) :
    ∃w : Fin 32, (rimTable (hole r hh) d).getD (32*b.val+(A b).val) 32=w.val ∧
      ∀i : Fin 5, let x:=5*b.val+i.val
        w.val.testBit ((i.val+4)%5)=decide (Uses P x (step r x 0)) ∧
        w.val.testBit i.val=decide (Uses P x (step r x 1)) := by
  classical
  obtain ⟨w,actual⟩:=physical_rim_mask r b.val P
  let h:=hole r hh
  have localOK : localDegrees h d b.val (A b).val w.val = true := by
    apply List.all_eq_true.mpr
    intro i hi
    let c:Fin 5:=⟨i,List.mem_range.mp hi⟩
    have ma := Bool.eq_iff_iff.mpr ((aw.bit b c).trans decide_eq_true_iff.symm)
    exact beq_iff_eq.mpr (by rw [(actual c).1,(actual c).2,ma]; exact local_label_degree hr p last (5*b.val+i) (by have bi := List.mem_range.mp hi; omega))
  have strip : b.val=0 → w.val.testBit 1=true ∧ w.val.testBit 2=true ∧ w.val.testBit 3=true := by
    intro bz
    have needed (i : Fin 5) (f : Follows P i.val (step r i.val 1)) : w.val.testBit i.val=true := by
      have hc := (actual i).2
      simp [bz] at hc
      exact hc.trans (decide_eq_true (label_uses.mpr (.inl f)))
    exact ⟨needed 1 p.strip12,needed 2 p.strip23,needed 3 p.strip34⟩
  have good : goodLocal h d b.val (A b).val w.val=true := by
    have nz:=matched_in_block hr p aw b
    by_cases bz : b.val=0
    · obtain ⟨s1,s2,s3⟩:=strip bz
      simp only [goodLocal, bne_iff_ne.mpr nz, localOK, Bool.true_and, s1, s2, s3, Bool.or_true]
    · simp [goodLocal,nz,localOK,bz]
  have wm : w.val∈List.range 32:=List.mem_range.mpr w.isLt
  obtain ⟨found,hf⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨w.val,wm,good⟩)
  have fb : found<32:=List.mem_range.mp (List.mem_of_find?_eq_some hf)
  have fg:=List.find?_some hf
  have fd : localDegrees h d b.val (A b).val found=true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp fg).1).2
  have same:=local_rim_unique (A b) ⟨found,fb⟩ w (fun i=>
    (beq_iff_eq.mp (List.all_eq_true.mp fd i.val (List.mem_range.mpr i.isLt))).trans
      (beq_iff_eq.mp (List.all_eq_true.mp localOK i.val (List.mem_range.mpr i.isLt))).symm)
  have idx : 32*b.val+(A b).val<22*32 := by omega
  have val : ((32*b.val+(A b).val)/32)=b.val ∧ (32*b.val+(A b).val)%32=(A b).val := by omega
  refine ⟨w,?_,actual⟩
  simpa [rimTable,Array.getD,idx,val,blockTable,hf,h] using congrArg Fin.val same
open private bit_word from DenseMaskCoverage

theorem physical_domains {r hh d : Nat} (hr : r∈[3,4,5,9]) {P A} (p : Physical r hh 5 P)
    (last : P.getLast?=some d) (aw : ShowsWords r P A) (b : Fin 22) :
    ((initialDomains (rimTable (hole r hh) d)).getD b.val 0).testBit (A b).val=true := by
  obtain ⟨w,hw,_⟩:=physical_table hr p last aw b
  have good : (rimTable (hole r hh) d).getD (b.val*32+(A b).val) 32<32 := by
    rw [Nat.mul_comm b.val 32,hw]; exact w.isLt
  have out : (initialDomains (rimTable (hole r hh) d)).getD b.val 0=maskDomain (rimTable (hole r hh) d) b.val := by simp [initialDomains,Array.getD,b.isLt]
  rw [out,maskDomain,bit_word]
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (A b).isLt,decide_eq_true good⟩

end CubicTrap.HaarPentagon.DenseEleven
