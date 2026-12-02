import DenseMaskModel
import DenseBlockDegrees

namespace CubicTrap.HaarPentagon.DenseEleven
open ElevenAtlasCoverage
open private CubicTrap.HaarPentagon.ElevenAtlasCoverage.fol_mem from ElevenAtlasCoverage

private theorem bit_word (A : List Nat) (i : Nat) : (maskWord A).testBit i=true ↔ i∈A := by
  induction A with
  | nil => simp [maskWord]
  | cons x xs ih =>
    rw [maskWord,Nat.testBit_or,Bool.or_eq_true_iff,List.mem_cons,←ih]
    rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow]
    simp only [decide_eq_true_eq]
    rw [@eq_comm _ x i]

private theorem select_suffix {r e : Nat} {P : List Nat} (f : Nat→Fin 5)
    (missing : ∀b,0<b → b<11 → ¬Used r P (5*b+(f b).val))
    (guard : ∀{A : List Nat} {x : Nat}, A.Nodup → (∀y∈A,y<55) →
      (∀y∈A, ¬Used r P y) → x<55 → x∉A → ¬Used r P x → nextOK r e A x=true)
    (B A : List Nat) (ndB:B.Nodup) (ndA:A.Nodup)
    (bs : ∀b∈B,0<b ∧ b<11) (bd : ∀y∈A,y<55)
    (gone : ∀y∈A, ¬Used r P y) (sep : ∀b∈B,∀y∈A,y/5≠b) :
    maskWord ((B.map (fun b=>5*b+(f b).val)).reverse++A)∈branchMasks r e B A := by
  induction B generalizing A with
  | nil => simp [branchMasks]
  | cons b B ih =>
    let x := 5*b+(f b).val
    have rangeB:=bs b (List.mem_cons_self)
    have xd : x/5=b := by dsimp [x]; omega
    have nx : x∉A := fun con => sep b List.mem_cons_self x con xd
    have xm := missing b rangeB.1 rangeB.2
    have ndb:=List.nodup_cons.mp ndB
    have out := ih (x::A) ndb.2 (List.nodup_cons.mpr ⟨nx,ndA⟩)
      (fun z mem=>bs z (List.mem_cons_of_mem _ mem))
      (by
        intro y hy
        rcases List.mem_cons.mp hy with eqv|hy
        · subst y; dsimp [x]; omega
        · exact bd y hy)
      (by
        intro y hy
        rcases List.mem_cons.mp hy with eqv|hy
        · exact eqv ▸ xm
        · exact gone y hy)
      (by
        intro z hz y hy
        rcases List.mem_cons.mp hy with eqv|hy
        · subst y; rw [xd]; intro eqv; exact ndb.1 (eqv ▸ hz)
        · exact sep z (List.mem_cons_of_mem _ hz) y hy)
    apply List.mem_flatMap.mpr
    refine ⟨(f b).val,List.mem_range.mpr (f b).isLt,?_⟩
    have go:=guard ndA bd gone (show x<55 by dsimp [x]; omega) nx xm
    change _∈(if nextOK r e A x then branchMasks r e B (x::A) else [])
    rw [if_pos go]
    simpa [List.reverse_cons,x] using out

/-- The missing-port branch choices include the actual matching set. -/
theorem candidate_masks_complete {r hh e : Nat} {P : List Nat}
    (hr : r∈[3,4,5,9]) (hk : hh=0 ∨ hh=4) (p : Physical r hh 5 P)
    (sat : Saturated r P) (miss : ∀b,0<b → b<11 → ∃i,i<5 ∧ ¬Used r P (5*b+i))
    (guard : ∀{A : List Nat} {x : Nat}, A.Nodup → (∀y∈A,y<55) →
      (∀y∈A, ¬Used r P y) → x<55 → x∉A → ¬Used r P x → nextOK r e A x=true) :
    ∃a∈candidateMasks r hh e,∀x,x<110 → (hasMatch r a x=true ↔ Used r P x) := by
  classical
  have options : ∀b,∃i : Fin 5,0<b → b<11 → ¬Used r P (5*b+i.val) := by
    intro b
    by_cases good : 0<b ∧ b<11
    · obtain ⟨i,hi,no⟩:=miss b good.1 good.2
      exact ⟨⟨i,hi⟩,fun _ _=>no⟩
    · exact ⟨0,fun pos lim=>(good ⟨pos,lim⟩).elim⟩
  choose f missing using options
  let h:=hole r hh
  let B:=openBlocks r hh
  let A:List Nat:=[2,3,h]
  let M:=(B.map (fun b=>5*b+(f b).val)).reverse++A
  have hr0 : r<11 := by simp at hr; omega
  have hgeom : 5≤h ∧ h<55 ∧ 11≤step r 2 2/5 := by
    have tab : ∀s∈[3,4,5,9],∀k∈[0,4],5≤hole s k ∧ hole s k<55 ∧ 11≤step s 2 2/5 := by decide +kernel
    exact tab r hr hh (by rcases hk with rfl|rfl <;> simp)
  have holeGone : ¬Used r P h := by
    rintro (u|u)
    · exact ((p.span h).mp (CubicTrap.HaarPentagon.ElevenAtlasCoverage.fol_mem u).1).2 rfl
    · exact ((p.span h).mp (CubicTrap.HaarPentagon.ElevenAtlasCoverage.fol_mem u).2).2 rfl
  obtain ⟨⟨two,three⟩,_,_⟩:=special_caps hr hk p
  have inB (b) : b∈B ↔ 0<b ∧ b<11 ∧ b≠h/5 := by
    simp [B,openBlocks,h,and_comm,and_left_comm]
  have baseND : A.Nodup := by simp [A]; omega
  have baseBound : ∀y∈A,y<55 := by intro y hy; simp [A] at hy; rcases hy with rfl|rfl|rfl <;> omega
  have baseGone : ∀y∈A, ¬Used r P y := by
    intro y hy; simp [A] at hy; rcases hy with rfl|rfl|rfl; exact two; exact three; exact holeGone
  have Mmem := select_suffix f missing guard B A
    (List.Nodup.filter _ List.nodup_range) baseND
    (fun b hb=>⟨((inB b).mp hb).1,((inB b).mp hb).2.1⟩) baseBound baseGone
    (by
      intro b hb y hy; have facts:=(inB b).mp hb
      simp [A] at hy; rcases hy with rfl|rfl|rfl <;> omega)
  refine ⟨maskWord M,Mmem,?_⟩
  have leftGone (x : Nat) (small : x<55) : x∈M ↔ ¬Used r P x := by
    have repr : 5*(x/5)+x%5=x := by omega
    have clt : x%5<5 := by omega
    have raw : x∈M ↔ (∃ b∈B,5*b+(f b).val=x) ∨ x∈A := by simp [M]
    rw [raw]
    constructor
    · rintro (⟨b,mem,rfl⟩|mem)
      · have good:=(inB b).mp mem; exact missing b good.1 good.2.1
      · exact baseGone _ mem
    · intro no
      by_cases zero : x/5=0
      · right
        have xsmall : x<5 := by omega
        have others : x≠0 ∧ x≠1 ∧ x≠4 := by
          refine ⟨fun eqv=>no (eqv ▸ sat.1 0 (by simp)),fun eqv=>no (eqv ▸ sat.1 1 (by simp)),fun eqv=>no (eqv ▸ sat.1 4 (by simp))⟩
        simp [A]; omega
      have unique (c : Nat) (hc:c<5) (no2: ¬Used r P (5*(x/5)+c)) : x%5=c := by
        by_contra ne
        have hx:=sat.2 (x/5) (by omega) zero (by omega) (x%5) c clt hc ne
        exact hx.elim (fun use=>no (repr ▸ use)) no2
      by_cases oh : x/5=h/5
      · right
        have hre : 5*(x/5)+h%5=h := by omega
        have eqc := unique (h%5) (by omega) (by rw [hre]; exact holeGone)
        simp [A]; omega
      · left
        let b:=x/5
        have bp : 0<b := by dsimp [b]; omega
        have bb : b<11 := by dsimp [b]; omega
        have eqc:=unique (f b).val (f b).isLt (missing b bp bb)
        exact ⟨b,(inB b).mpr ⟨bp,bb,oh⟩,by dsimp [b] at *; omega⟩
  intro x bound
  have mate : ∀s∈[3,4,5,9],∀y:Fin 110,55≤y.val →
      step s y.val 2<55 ∧ step s (step s y.val 2) 2=y.val := by decide +kernel
  by_cases lx : x<55
  · simp [hasMatch,leftLabel,lx,←Bool.not_eq_true,bit_word,leftGone x lx]
  · obtain ⟨ms,inv⟩:=mate r hr ⟨x,bound⟩ (show 55≤x by omega)
    have changeSide : Used r P (step r x 2) ↔ Used r P x := by simp [Used,inv,or_comm]
    simp [hasMatch,leftLabel,lx,←Bool.not_eq_true,bit_word,leftGone _ ms,changeSide]

end CubicTrap.HaarPentagon.DenseEleven
