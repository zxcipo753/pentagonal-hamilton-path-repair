import OriginalContactReplay
namespace CubicTrap.HaarPentagon.OriginalContact110
open Posa PosaExchange Alternating SharpRepair PentagonFactor
open WrongWay110 (h f)
open private ct endV verifies replay checks from OriginalContactReplay
set_option maxRecDepth 80000
set_option maxHeartbeats 160000000
private def atZero : Fin 32 → List (Bool × Nat) := ![
  [(false,47),(false,66),(false,63),(false,77),(false,33),(true,98),(false,8),(false,91),(false,88),(false,37),(true,66),(false,38),(false,74),(true,99),(false,29),(false,105),(false,79),(false,70)],
  [(true,46),(false,29),(true,91),(true,4),(true,46),(true,49),(false,77),(false,12),(true,85),(true,101),(true,21),(false,28),(false,77),(true,107)],
  [(true,15),(false,105),(false,25),(false,5),(true,98),(true,58),(false,24),(false,1),(true,108),(false,1)],
  [(true,94),(false,18),(true,32),(false,38),(false,9),(true,82),(false,22),(true,60),(true,102),(false,64),(true,67),(true,4),(true,108),(false,1),(true,108)],
  [(true,4),(false,105),(false,22),(true,33),(true,36),(true,15),(false,5),(true,98),(true,58),(false,24),(false,1),(true,108),(false,1)],
  [(true,4),(true,94),(true,62),(false,42),(false,2),(false,24),(true,96),(true,38),(false,105),(false,8),(true,78),(true,75),(true,21),(true,18)],
  [(false,105),(false,22),(true,33),(true,36),(true,15),(false,5),(true,98),(true,58),(false,24),(false,1),(true,108),(false,1)],
  [(true,94),(true,62),(false,42),(false,2),(false,24),(true,96),(true,38),(false,105),(false,8),(true,78),(true,75),(true,21),(true,18)],
  [(true,49),(true,72),(false,10),(true,32),(true,73),(true,15),(true,91),(false,15),(true,32),(true,18),(false,1),(true,108)],
  [(true,49),(true,69),(false,74),(true,99),(true,56),(true,15),(true,74),(true,77),(false,70),(true,84),(false,18),(true,39),(false,105),(false,79)],
  [(false,37),(true,46),(true,32),(true,73),(true,15),(true,91),(false,41),(true,58),(true,44),(true,27)],
  [(true,72),(false,10),(true,32),(true,73),(true,15),(true,91),(false,15),(true,32),(true,18),(false,1),(true,108)],
  [(true,69),(false,74),(true,99),(true,56),(true,15),(true,74),(true,77),(false,70),(true,84),(false,18),(true,39),(false,105),(false,79)],
  [(true,35),(true,83),(false,31),(true,56),(false,63),(false,60),(false,17),(false,14),(false,92),(false,30),(true,108),(false,1),(true,108)],
  [(false,77),(false,12),(true,85),(true,101),(true,21),(false,28),(false,77),(true,107)],
  [(true,49),(true,35),(true,83),(false,31),(true,56),(false,63),(false,60),(false,17),(false,14),(false,92),(false,30),(true,108),(false,1),(true,108)],
  [(true,49),(false,77),(false,12),(true,85),(true,101),(true,21),(false,28),(false,77),(true,107)],
  [(true,46),(true,49),(true,35),(true,83),(false,31),(true,56),(false,63),(false,60),(false,17),(false,14),(false,92),(false,30),(true,108),(false,1),(true,108)],
  [(true,46),(true,49),(false,77),(false,12),(true,85),(true,101),(true,21),(false,28),(false,77),(true,107)],
  [(true,4),(true,46),(true,49),(true,35),(true,83),(false,31),(true,56),(false,63),(false,60),(false,17),(false,14),(false,92),(false,30),(true,108),(false,1),(true,108)],
  [(true,4),(true,46),(true,49),(false,77),(false,12),(true,85),(true,101),(true,21),(false,28),(false,77),(true,107)],
  [(true,43),(false,32),(true,97),(true,15),(false,105),(false,25),(false,5),(true,98),(true,58),(false,24),(false,1),(true,108),(false,1)],
  [(true,49),(false,35),(true,62),(false,42),(false,2),(false,24),(true,96),(true,38),(false,105),(false,8),(true,78),(true,75),(true,21),(true,18)],
  [(true,79),(false,49),(true,98),(true,101),(true,53),(false,42),(true,97),(true,12),(true,82),(false,27),(true,107)],
  [(false,42),(false,2),(false,24),(true,96),(true,38),(false,105),(false,8),(true,78),(true,75),(true,21),(true,18)],
  [(false,5),(true,32),(true,4),(true,50),(true,53),(true,89),(true,92),(true,12),(true,15),(true,68),(false,35),(true,72)],
  [(true,84),(true,22),(true,25),(false,38),(false,2),(true,85),(true,4),(true,51),(true,106),(false,23),(true,39),(true,4),(true,107)],
  [(true,65),(true,22),(true,25),(true,95),(true,106),(true,86),(true,100),(true,83),(true,94),(false,74),(true,88),(true,108)],
  [(true,4),(true,44),(false,6),(true,70),(true,67),(true,107),(true,4),(true,72),(true,16),(true,105),(false,1),(true,108)],
  [(true,92),(false,31),(true,90),(true,15),(true,105),(false,46),(true,46)],
  [(true,47),(false,20),(true,81),(true,78),(false,17),(true,47),(true,90),(true,15),(true,105),(true,108),(false,63),(true,63)],
  [(true,44),(false,6),(true,70),(true,67),(true,107),(true,4),(true,72),(true,16),(true,105),(false,1),(true,108)]
]
private def atTwo : Fin 32 → List (Bool × Nat) := ![
  [(true,43),(false,29),(true,94),(true,4),(false,53),(false,105),(false,22),(true,84),(true,24),(true,27),(true,12),(true,15),(true,72),(false,10),(true,106)],
  [(true,46),(false,29),(true,91),(true,4),(true,46),(false,77),(false,38),(true,97),(true,31),(true,28),(false,94),(false,3)],
  [(true,15),(false,105),(false,25),(false,5),(true,98),(true,58),(false,24),(true,74),(false,74),(false,1),(true,108)],
  [(false,77),(true,91),(true,88),(true,4),(true,46),(false,13),(true,72),(false,94),(false,2)],
  [(true,4),(true,97),(true,65),(true,79),(false,105),(false,4),(true,53),(false,30),(false,57),(false,54),(false,13),(false,41)],
  [(true,46),(false,74),(false,13),(true,72),(false,94),(false,2)],
  [(true,97),(true,65),(true,79),(false,105),(false,4),(true,53),(false,30),(false,57),(false,54),(false,13),(false,41)],
  [(true,4),(true,46),(false,74),(false,13),(true,72),(false,94),(false,2)],
  [(false,105),(false,25),(false,22),(true,46),(false,85),(false,82),(false,97),(false,94),(false,37),(true,99),(false,3)],
  [(false,74),(false,13),(true,72),(false,94),(false,2)],
  [(false,40),(true,49),(false,10),(true,83),(false,10),(true,19),(true,22),(true,65),(true,12),(false,100),(false,47),(false,14)],
  [(true,49),(false,105),(false,25),(false,22),(true,46),(false,85),(false,82),(false,97),(false,94),(false,37),(true,99),(false,3)],
  [(true,49),(false,74),(false,13),(true,72),(false,94),(false,2)],
  [(true,35),(false,53),(true,78),(false,105),(false,68),(true,75),(true,38),(true,60),(true,44),(false,15),(true,97),(true,107)],
  [(true,49),(false,77),(false,38),(true,97),(true,31),(true,28),(false,94),(false,3)],
  [(true,46),(false,53),(false,105),(false,22),(true,84),(true,24),(true,27),(true,12),(true,15),(true,72),(false,10),(true,106)],
  [(false,77),(false,38),(true,97),(true,31),(true,28),(false,94),(false,3)],
  [(false,53),(false,105),(false,22),(true,84),(true,24),(true,27),(true,12),(true,15),(true,72),(false,10),(true,106)],
  [(true,46),(false,77),(false,38),(true,97),(true,31),(true,28),(false,94),(false,3)],
  [(true,4),(false,53),(false,105),(false,22),(true,84),(true,24),(true,27),(true,12),(true,15),(true,72),(false,10),(true,106)],
  [(true,4),(true,46),(false,77),(false,38),(true,97),(true,31),(true,28),(false,94),(false,3)],
  [(true,46),(false,35),(true,65),(true,79),(false,105),(false,4),(true,53),(false,30),(false,57),(false,54),(false,13),(false,41)],
  [(true,49),(false,35),(true,62),(true,76),(false,35),(false,52),(true,73),(false,33),(false,2)],
  [(true,79),(false,105),(false,4),(true,53),(false,30),(false,57),(false,54),(false,13),(false,41)],
  [(true,76),(false,35),(false,52),(true,73),(false,33),(false,2)],
  [(true,81),(true,22),(true,25),(false,38),(true,95),(true,106),(false,2),(true,4),(false,105),(false,37),(true,92),(false,94)],
  [(true,81),(false,35),(true,62),(true,76),(false,35),(false,52),(true,73),(false,33),(false,2)],
  [(true,65),(true,22),(true,25),(true,95),(true,106),(false,2),(true,4),(false,105),(false,37),(true,92),(false,94)],
  [(true,62),(false,24),(true,70),(true,67),(false,38),(true,79),(true,93),(true,73),(false,33),(false,2)],
  [(true,92),(false,31),(true,90),(true,15),(true,105),(true,108),(true,71),(false,71)],
  [(true,4),(true,65),(true,22),(true,25),(true,95),(true,106),(false,2),(true,4),(false,105),(false,37),(true,92),(false,94)],
  [(true,4),(true,62),(false,24),(true,70),(true,67),(false,38),(true,79),(true,93),(true,73),(false,33),(false,2)]
]

/-- Select one of the two blocks across the rim neighbours of the hole. -/
def facing (two : Bool) : Block 11 := if two then (true,5) else (true,1)
private def itinerary (j : Fin 32) (two : Bool) := if two then atTwo j else atZero j
def bothIn (Q : List V) (b : Block 11) :=
  Q.head?.map Prod.fst=some b ∧ Q.getLast?.map Prod.fst=some b
instance (Q : List V) (b : Block 11) : Decidable (bothIn Q b) := by unfold bothIn; infer_instance
private theorem checked (j : Fin 32) (two : Bool) : let r:=route j; let ts:=itinerary j two
    verifies (endV r) (vtx r.pivot) (ct r) ts=true ∧ ts.length≤(if two then 15 else 18) ∧
    bothIn (ts.foldl step (ct r)) (facing two) := by
  refine ⟨?_,?_,?_⟩ <;> revert j two <;> decide +kernel

def LockedMeeting (U W : List V) (left : Bool) (q : V) (two : Bool) : Prop :=
  let S:=commit (assemble U W) left q
  ∃z, (tipArm U W left).getLast?=some z ∧
    ∃n≤(if two then 15 else 18), ∃T, LockedSteps z q n S T ∧ bothIn T (facing two)

theorem meeting_route (j : Fin 32) (two : Bool) :
    let r:=route j; LockedMeeting (donor r.donor) recipient r.left (vtx r.pivot) two := by
  let r:=route j
  obtain ⟨ok,lk,hit⟩:=checked j two
  have nonempty:=(checks j).1
  exact ⟨_,nonempty,_,lk,_,replay _ _ _ _ ok,hit⟩
end CubicTrap.HaarPentagon.OriginalContact110
#print axioms CubicTrap.HaarPentagon.OriginalContact110.meeting_route
