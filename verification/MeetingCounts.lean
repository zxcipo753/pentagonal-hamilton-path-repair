import MeetingExcursion
namespace CubicTrap.PentagonFactor.MeetingRoutes

private def bits : List Bool := [false,true]
private def casesOf : List Port → List (Layout Bool × Port)
  | [a,b,c,d,z] => do
    let u ← bits
    let v ← bits
    let w ← bits
    let x ← bits
    let s : Layout Bool := ⟨a,b,c,d,z,u,v,w,x⟩
    guard (Input s)
    let t ← List.finRange 5
    guard (crossing s t)
    return (s,t)
  | _ => []
private def marked : List (Layout Bool × Port) := do
  let a ← List.finRange 5
  let r := (List.finRange 5).erase a
  let b ← r
  let r := r.erase b
  let c ← r
  let r := r.erase c
  let d ← r
  let z ← r.erase d
  casesOf [a,b,c,d,z]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem marked_signature_counts :
    marked.length=520 ∧ (marked.filter (fun (s,t) => !route 2 s t)).length=20 := by decide +kernel
end CubicTrap.PentagonFactor.MeetingRoutes
#print axioms CubicTrap.PentagonFactor.MeetingRoutes.marked_signature_counts
