import DenseMaskCoverage
import DenseMaskGuard
import DenseBlockSaturation
import DenseTraceBridge
import DenseWalkCheck

namespace CubicTrap.HaarPentagon.DenseEleven
open ElevenAtlas ElevenAtlasCoverage

private def blockMatches (r absent b : Nat) : Nat :=
  let on := fun c => (hasMatch r absent (5*b+c)).toNat
  on 0 + on 1 + on 2 + on 3 + on 4

private def parityCheck (r absent d : Nat) : Bool :=
  (List.range 11).all fun i =>
    let b:=i+11
    (blockMatches r absent b + (if d/5=b then 1 else 0))%2 == 0

def reducedChart (r hh e : Nat) : Bool :=
  (candidateMasks r hh e).all fun a => (List.range 11).all fun i =>
    let d:=5*(i+11)+e
    !parityCheck r a d || denseWalkCheck r hh e a d

private theorem block_word_eq {r a : Nat} {P : List Nat}
    (bits : ∀x,x<110 → (hasMatch r a x=true ↔ Used r P x)) {b} (bb:b<22) :
    blockMatches r a b=blockDegree r P b := by
  classical
  have link (c : Nat) (hc:c<5) : (hasMatch r a (5*b+c)).toNat=(if Used r P (5*b+c) then 1 else 0) := by
    have q:=bits (5*b+c) (by omega)
    by_cases use : Used r P (5*b+c) <;> simp_all
  simp only [blockMatches,link _ (by decide : 0<5),link _ (by decide : 1<5),
    link _ (by decide : 2<5),link _ (by decide : 3<5),link _ (by decide : 4<5),
    blockDegree,Fin.sum_univ_succ]
  simp [add_assoc]
  rfl

theorem reducedChart_sound {r hh d : Nat} {P : List Nat}
    (hr:r∈[3,4,5,9]) (hk:hh=0 ∨ hh=4) (p:Physical r hh 5 P)
    (last:P.getLast?=some d) (hits:Hits r (d%5) P)
    (check:reducedChart r hh (d%5)=true) : ∃code,(pack P,code)∈rows r hh (d%5) := by
  obtain ⟨sat,right,missing⟩:=dense_saturation hr hk p last hits
  obtain ⟨a,mem,bits⟩:=candidate_masks_complete hr hk p sat missing
    (fun nd bd old hx nx no => nextOK_of_absent hr hits sat nd bd old hx nx no)
  have bnd:=((p.span d).mp (List.mem_of_getLast? last)).1
  let i:=d/5-11
  have ir : i<11 := by dsimp [i]; omega
  have idd : 5*(i+11)+d%5=d := by dsimp [i]; omega
  have q:=List.all_eq_true.mp (List.all_eq_true.mp check a mem) i (List.mem_range.mpr ir)
  dsimp only at q
  rw [idd] at q
  have par : parityCheck r a d=true := by
    apply List.all_eq_true.mpr
    intro j hj
    have small:=List.mem_range.mp hj
    have qq:=degree_parity hr p last ⟨j+11,by omega⟩
    change (blockDegree r P (j+11)+(if 0=j+11 then 1 else 0)+(if d/5=j+11 then 1 else 0))%2=0 at qq
    apply beq_iff_eq.mpr
    simpa [block_word_eq bits (by omega : j+11<22)] using qq
  have ok:denseWalkCheck r hh (d%5) a d=true := by simpa [par] using q
  exact denseWalkCheck_sound p last (compatible_rim_exists hr p last bits)
    (fun f=>follows_allowed hr p last bits f) ok

end CubicTrap.HaarPentagon.DenseEleven
#print axioms CubicTrap.HaarPentagon.DenseEleven.reducedChart_sound
