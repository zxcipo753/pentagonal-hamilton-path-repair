import OriginalContactRepair

namespace CubicTrap.HaarPentagon.OriginalContact110.OrbitRepair
open Posa PosaExchange Alternating SharpRepair PentagonFactor
open Transfer110 (firstArm secondArm)
open WrongWay110 (h f)
open private CubicTrap.HaarPentagon.OriginalContact110.extraRows
  CubicTrap.HaarPentagon.OriginalContact110.orientation
  CubicTrap.HaarPentagon.OriginalContact110.donor_invariant
  CubicTrap.HaarPentagon.OriginalContact110.recipient_invariant from ContactMeetingWitness
open private CubicTrap.HaarPentagon.OriginalContact110.verifies CubicTrap.HaarPentagon.OriginalContact110.replay
  CubicTrap.HaarPentagon.OriginalContact110.moveOK CubicTrap.HaarPentagon.OriginalContact110.one from OriginalContactReplay
private abbrev K:=withoutEdge G f (mate param f)
private abbrev O:=CubicTrap.HaarPentagon.OriginalContact110.orientation
private abbrev W:=Vertex 11
private def extra (k : Fin 3) := (CubicTrap.HaarPentagon.OriginalContact110.extraRows k).map vtx

private structure Case where
  row : Fin 3
  fl : Bool
  z : Nat
  q : Nat
  flip : Bool
  close : List (Bool × Nat)
  zero : List (Bool × Nat)
  two : List (Bool × Nat)

private def data : Fin 9 → Case := ![
  ⟨0,true,28,73,false,[(true,30)],[(true,30),(false,5),(true,83),(true,18),(false,11),(true,98),(true,36),(true,4),(true,88),(false,1),(false,79),(true,79)],[(true,30),(false,5),(true,83),(true,18),(false,11),(true,98),(true,36),(true,4),(true,88),(true,108)]⟩,
  ⟨0,false,61,62,false,[(false,53),(true,78),(true,101)],[(true,83),(false,31),(true,56),(false,63),(false,60),(false,17),(false,14),(false,92),(false,30),(true,108),(false,1),(true,108)],[(false,53),(true,78),(false,105),(false,68),(true,75),(true,38),(true,60),(true,44),(false,15),(true,97),(true,107)]⟩,
  ⟨0,false,61,60,true,[(true,80),(false,18)],[(true,35),(false,77),(false,12),(true,85),(true,101),(true,21),(false,28),(false,77),(true,107)],[(true,35),(true,49),(false,77),(false,38),(true,97),(true,31),(true,28),(false,94),(false,3)]⟩,
  ⟨1,true,100,40,true,[(false,44)],[(true,32),(false,41),(true,83),(true,86),(true,18),(true,21),(false,44),(true,100),(true,103),(true,67),(false,18),(true,48),(true,107)],[(true,32),(true,66),(true,15),(false,23),(true,47),(false,88),(false,11),(false,27),(true,63),(false,17)]⟩,
  ⟨1,false,61,62,false,[(true,15),(true,97),(true,4)],[(false,105),(false,25),(false,5),(true,98),(true,58),(false,24),(false,1),(true,108),(false,1)],[(false,105),(false,25),(false,5),(true,98),(true,58),(false,24),(true,74),(false,74),(false,1),(true,108)]⟩,
  ⟨1,false,61,60,true,[(true,65),(false,3)],[(true,65),(true,68),(true,49),(true,15),(false,77),(false,6),(true,99),(false,97),(false,2),(true,48),(false,105),(false,5),(true,65),(false,64)],[(true,15),(false,77),(true,91),(true,88),(true,4),(true,46),(false,13),(true,72),(false,94),(false,2)]⟩,
  ⟨2,true,23,68,true,[(true,15),(true,78),(false,10)],[(true,15),(true,78),(false,7),(true,37),(true,26),(true,90),(true,21),(true,108)],[(true,15),(true,78),(true,81),(false,72),(false,13),(false,27),(true,62),(false,44),(true,90),(true,15),(false,17)]⟩,
  ⟨2,false,61,62,false,[(true,78),(true,98),(false,90),(true,97)],[(true,78),(true,98),(true,101),(true,53),(false,42),(true,97),(true,12),(true,82),(false,27),(true,107)],[(true,78),(false,49),(false,105),(false,4),(true,53),(false,30),(false,57),(false,54),(false,13),(false,41)]⟩,
  ⟨2,false,61,60,true,[],[(true,40),(false,8),(true,73),(true,4),(false,2),(true,71),(true,86),(true,4),(false,17),(true,107)],[(true,81),(false,49),(false,35),(false,52),(true,73),(false,33),(false,2)]⟩
]
private def A (s : Case) := extra s.row
private def P (s : Case) := assemble (A s) recipient
private def S (s : Case) := commit (P s) s.fl (vtx s.q)
private def T (s : Case) := s.close.foldl step (S s)
private def extended (s : Case) := h::(if s.flip then (T s).reverse else T s)
private def target (s : Case) (two : Bool) := if two then s.two else s.zero

set_option maxRecDepth 80000
set_option maxHeartbeats 72000000

private theorem cert (k : Fin 9) : let s:=data k
    (tipArm (A s) recipient s.fl).getLast?=some (vtx s.z) ∧
    CubicTrap.HaarPentagon.OriginalContact110.moveOK (P s) (S s) s.fl=true ∧
    preserve (vtx s.z) (vtx s.q) (S s) ∧
    CubicTrap.HaarPentagon.OriginalContact110.verifies (vtx s.z) (vtx s.q) (S s) s.close=true ∧
    s.close.length≤4 ∧ (extended s).Nodup ∧ EdgeChain G (extended s) ∧ (∀v:W,v∈extended s) ∧
    ∀two, let ts:=target s two
      ts.length≤(if two then 11 else 14) ∧
      CubicTrap.HaarPentagon.OriginalContact110.verifies (vtx s.z) (vtx s.q) (S s) ts=true ∧
      bothIn (ts.foldl step (S s)) (facing two) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> revert k <;> decide +kernel

private theorem extra_solves (k : Fin 9) :
    let s:=data k; LockedRepair (A s) recipient s.fl (vtx s.q) ∧
      ∀two, LockedMeeting (A s) recipient s.fl (vtx s.q) two := by
  let s:=data k
  obtain ⟨tip,mv,kept,checkShort,short,nd,leg,span,meet⟩:=cert k
  have tr:=CubicTrap.HaarPentagon.OriginalContact110.replay _ _ (S s) s.close checkShort
  have form : extended s=h::T s ∨ extended s=h::(T s).reverse := by
    cases hz:s.flip <;> simp [extended,hz]
  constructor
  · exact ⟨_,tip,(CubicTrap.HaarPentagon.OriginalContact110.one mv).1,kept,_,
      Nat.le_trans short (by decide),_,tr,_,form,nd,leg,span⟩
  · intro two
    obtain ⟨bound,ok,hit⟩:=meet two
    exact ⟨_,tip,_,bound.trans (by cases two <;> decide),_,
      CubicTrap.HaarPentagon.OriginalContact110.replay _ _ (S s) _ ok,hit⟩

private def entries (i : Fin 3) (fl : Bool) :=
  ((List.finRange 9).filter (fun k=>(data k).row==i && (data k).fl==fl)).map (fun k=>vtx (data k).q)

private theorem extra_cases (i : Fin 3) {fl : Bool} {q : W} (hit : touch (extra i) recipient fl q) :
    LockedRepair (extra i) recipient fl q ∧ ∀two, LockedMeeting (extra i) recipient fl q two := by
  have tab : ∀i fl, ((tipArm recipient (extra i) fl).filter (fun q=>
    (tipArm (extra i) recipient fl).getLast?.any (fun z=>G z q))).Perm (entries i fl) := by decide +kernel
  obtain ⟨own,z,last,ed⟩:=hit
  have mem: q∈entries i fl := (tab i fl).mem_iff.mp
    (List.mem_filter.mpr ⟨own,by simp [show (tipArm (extra i) recipient fl).getLast?=some z from last,ed]⟩)
  obtain ⟨k,hk,eqv⟩:=List.mem_map.mp mem
  obtain ⟨ir,lf⟩ := (show (data k).row=i ∧ (data k).fl=fl by
    simpa only [Bool.and_eq_true,beq_iff_eq] using (List.mem_filter.mp hk).2)
  have chk:=extra_solves k
  simpa only [A,ir,lf,eqv] using chk

/-- The other three donor orientations are attained by one protected arm
turn from four-colour donors. The nine new directed contacts are distinct,
and each occurs on its indicated labelled ordering. -/
theorem extra_catalogue :
    (∀i : Fin 3, ∃j : Fin 15, extra i∈rightMoves K (donor j)) ∧
    (List.ofFn (fun k : Fin 9=>((data k).row,(data k).fl,(data k).q))).Nodup ∧
    (∀k : Fin 9, touch (A (data k)) recipient (data k).fl (vtx (data k).q)) ∧
    (List.ofFn O).Nodup := by
  refine ⟨by decide +kernel,by decide +kernel,?_,by decide +kernel⟩
  intro k
  refine ⟨?_,vtx (data k).z,?_,?_⟩ <;> revert k <;> decide +kernel

/-- A contact may be postponed for arbitrarily many independent rotations
from any of the original fifteen inputs. Every arm-external neighbour lies
on the other arm, and the chosen contact can be maintained throughout a
repair or a meeting at either specified hole-facing pentagon. -/
theorem after_independent_rotations {U V X Y : List W} (pu : U.Perm firstArm) (pr : V.Perm secondArm)
    (hu : U.head?=some (vtx 75)) (hr : V.head?=some (vtx 77))
    (lu : EdgeChain fourEdge U) (lr : EdgeChain G V)
    (runL : Rooted K U X) (runR : Rooted K V Y) {fl : Bool} {z q : W}
    (tip : (tipArm X Y fl).getLast?=some z) (out : q∉tipArm X Y fl) (edge : G z q=true) :
    q∈tipArm Y X fl ∧ LockedRepair X Y fl q ∧ ∀two, LockedMeeting X Y fl q two := by
  obtain ⟨⟨i,fromI⟩,rfl⟩:=original_orders pu pr hu hr lu lr
  obtain rfl:=CubicTrap.HaarPentagon.OriginalContact110.recipient_invariant runR
  let ix : Fin 18:=⟨i.val,by omega⟩
  have same : U=O ix := by simpa [O,CubicTrap.HaarPentagon.OriginalContact110.orientation,ix,i.isLt] using fromI
  obtain ⟨k,rfl⟩:=CubicTrap.HaarPentagon.OriginalContact110.donor_invariant ix (same ▸ runL)
  have tab : ∀k fl,(tipArm (O k) recipient fl).getLast?.all (fun z=>decide (∀q : W,
    q∉tipArm (O k) recipient fl → G z q=true → q∈tipArm recipient (O k) fl))=true := by decide +kernel
  have ent:=tab k fl
  simp only [show (tipArm (O k) recipient fl).getLast?=some z from tip,Option.all_some,decide_eq_true_eq] at ent
  have inOther:=ent q out edge
  have hit : touch (O k) recipient fl q := ⟨inOther,z,by simp [show
    (tipArm (O k) recipient fl).getLast?=some z from tip],edge⟩
  refine ⟨inOther,?_⟩
  change LockedRepair (O k) recipient fl q ∧ ∀two, LockedMeeting (O k) recipient fl q two
  by_cases old : k.val<15
  · let row : Fin 15:=⟨k.val,old⟩
    have hi : O k=donor row := by simp [O,CubicTrap.HaarPentagon.OriginalContact110.orientation,old,donor,row]
    rw [hi] at hit ⊢
    obtain ⟨w,rw,fo,qeq⟩:=lookup (i:=row) hit
    exact ⟨by simpa only [rw,fo,qeq] using replay_contact w,
      fun two=>by simpa only [rw,fo,qeq] using meeting_route w two⟩
  · let row : Fin 3:=⟨k.val-15,by omega⟩
    have hi : O k=extra row := by simp [O,CubicTrap.HaarPentagon.OriginalContact110.orientation,old,extra,row]
    rw [hi] at hit ⊢
    exact extra_cases row hit

end CubicTrap.HaarPentagon.OriginalContact110.OrbitRepair
#print axioms CubicTrap.HaarPentagon.OriginalContact110.OrbitRepair.extra_catalogue
#print axioms CubicTrap.HaarPentagon.OriginalContact110.OrbitRepair.after_independent_rotations
