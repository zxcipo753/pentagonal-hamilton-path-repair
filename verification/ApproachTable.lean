import MeetingCounts
namespace CubicTrap.PentagonFactor.PortApproach
open MeetingRoutes StrandRoutes
def ready (s : Layout Bool) (t : Port) : Bool := direct s t || (s.z==t && !s.x)
def reachPort : Nat → Layout Bool → Port → Bool
  | 0,s,t => ready s t
  | n+1,s,t => ready s t || neutral s (fun q=>reachPort n q t)
def depth (s : Layout Bool) : Nat := if s.v && s.x then 3 else 1

private def bits := [false,true]
private def signatures : List (Layout Bool) := do
  let a ← List.finRange 5
  let r := (List.finRange 5).erase a
  let b ← r
  let r := r.erase b
  let c ← r
  let r := r.erase c
  let d ← r
  let z ← r.erase d
  let v ← bits
  let w ← bits
  let x ← bits
  let s : Layout Bool := ⟨a,b,c,d,z,false,v,w,x⟩
  guard (Input s)
  return s

private theorem member (s : Layout Bool) (ad : Input s) (anchor : s.u=false) : s∈signatures := by
  rcases s with ⟨a,b,c,d,z,u,v,w,x⟩
  change u=false at anchor
  subst u
  have uniq := ad.1
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,and_true] at uniq
  apply List.mem_flatMap.mpr
  refine ⟨a,List.mem_finRange a,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨b,(List.mem_erase_of_ne (by tauto)).mpr (List.mem_finRange b),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨c,?_,?_⟩
  · repeat rw [List.mem_erase_of_ne (by tauto)]
    exact List.mem_finRange c
  apply List.mem_flatMap.mpr
  refine ⟨d,?_,?_⟩
  · repeat rw [List.mem_erase_of_ne (by tauto)]
    exact List.mem_finRange d
  apply List.mem_flatMap.mpr
  refine ⟨z,?_,?_⟩
  · repeat rw [List.mem_erase_of_ne (by tauto)]
    exact List.mem_finRange z
  have bit (b : Bool) : b∈bits := by cases b <;> simp [bits]
  apply List.mem_flatMap.mpr
  refine ⟨v,bit v,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨w,bit w,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨x,bit x,?_⟩
  simp [guard,ad]

def ports (s : Layout Bool) := (List.finRange 5).filter (reachPort (depth s) s)
private def closedTest (s : Layout Bool) : Bool :=
  (List.finRange 3).all fun i =>
    !(chord s i) || decide (Input (s.turn id i)) &&
    (List.finRange 5).all (fun t=>reachPort (depth s) s t == reachPort (depth (s.turn id i)) (s.turn id i) t)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem table : signatures.all (fun s=>(ports s).length == 2 && !(reachPort (depth s) s s.a) && closedTest s) = true := by decide +kernel

theorem two_ports (s : Layout Bool) (ad : Input s) (anchor : s.u=false) :
    (ports s).length=2 ∧ reachPort (depth s) s s.a=false ∧
    ∀i : Fin 3, chord s i=true → Input (s.turn id i) ∧ ∀t,
      reachPort (depth s) s t=reachPort (depth (s.turn id i)) (s.turn id i) t := by
  have ok := List.all_eq_true.mp table s (member s ad anchor)
  simp only [Bool.and_eq_true, beq_iff_eq,Bool.not_eq_true'] at ok
  refine ⟨ok.1.1,ok.1.2,?_⟩
  intro i hi
  have ch := List.all_eq_true.mp ok.2 i (List.mem_finRange i)
  simp only [hi,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at ch
  exact ⟨ch.1,fun t=>beq_iff_eq.mp (List.all_eq_true.mp ch.2 t (List.mem_finRange t))⟩

private theorem ready_reach (n : Nat) (s : Layout Bool) (t : Port) (r : ready s t=true) :
    reachPort n s t=true := by
  cases n with
  | zero => exact r
  | succ n => simp [reachPort,r]

/-- Arbitrarily many preparatory rotations in this scheme give exactly the
same ports as the bounded calculation. -/
theorem unlimited_preparations (s : Layout Bool) (ad : Input s) (anchor : s.u=false) (t : Port) :
    (∃n,reachPort n s t=true) ↔ reachPort (depth s) s t=true := by
  refine ⟨?_,fun h=>⟨_,h⟩⟩
  rintro ⟨n,access⟩
  induction n generalizing s with
  | zero => exact ready_reach _ _ _ access
  | succ n ih =>
    simp only [reachPort,Bool.or_eq_true] at access
    rcases access with r|r
    · exact ready_reach _ _ _ r
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp r
      simp only [Bool.and_eq_true] at hi
      obtain ⟨ok,invariant⟩ := (two_ports s ad anchor).2.2 i hi.1
      rw [invariant t]
      exact ih (s.turn id i) ok (by fin_cases i <;> exact anchor) hi.2

/-- Each entry is the shortest number of turns in the anchored scheme,
including the matching departure. Zero denotes an unavailable port. -/
private def costs (s : Layout Bool) : List Nat := (List.finRange 5).map fun t =>
  if ready s t then 1 else if reachPort 1 s t then 2 else if reachPort 2 s t then 3
  else if reachPort 3 s t then 4 else 0

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
theorem normalized_uncrowded_rows :
  (signatures.filter (fun s=>s.a==0 && s.b==1 && !(s.v && s.x))).length=6 ∧
  costs ⟨0,1,2,3,4,false,false,false,false⟩=[0,2,0,0,1] ∧
  costs ⟨0,1,2,3,4,false,false,false,true⟩=[0,2,0,1,0] ∧
  costs ⟨0,1,2,3,4,false,false,true,false⟩=[0,2,0,0,1] ∧
  costs ⟨0,1,2,3,4,false,true,false,false⟩=[0,0,2,0,1] ∧
  costs ⟨0,1,2,4,3,false,false,true,false⟩=[0,0,1,1,0] ∧
  costs ⟨0,1,4,3,2,false,true,false,false⟩=[0,1,1,0,0] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
theorem signature_counts :
  signatures.length=100 ∧
  (signatures.filter (fun s=>!(s.v || s.w || s.x))).length=10 ∧
  (signatures.filter (fun s=>s.v && s.x)).length=40 := by decide +kernel

end CubicTrap.PentagonFactor.PortApproach
#print axioms CubicTrap.PentagonFactor.PortApproach.two_ports
