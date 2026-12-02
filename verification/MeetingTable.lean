import MeetingCounts
namespace CubicTrap.PentagonFactor.MeetingRoutes
open Posa PosaExchange Alternating SharpRepair RootMoves
open StrandRoutes (near)
open private CubicTrap.PentagonFactor.MeetingRoutes.solves_rev from MeetingRoutes
open private CubicTrap.PentagonFactor.MeetingRoutes.bits
 CubicTrap.PentagonFactor.MeetingRoutes.casesOf
 CubicTrap.PentagonFactor.MeetingRoutes.marked from MeetingCounts

private theorem member (s : Layout Bool) (t : Port) (ad : Input s) (used : crossing s t=true) :
    (s,t)∈CubicTrap.PentagonFactor.MeetingRoutes.marked := by
  rcases s with ⟨a,b,c,d,z,u,v,w,x⟩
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
  have bit (b : Bool) : b∈CubicTrap.PentagonFactor.MeetingRoutes.bits := by cases b <;> simp [CubicTrap.PentagonFactor.MeetingRoutes.bits]
  unfold CubicTrap.PentagonFactor.MeetingRoutes.casesOf
  apply List.mem_flatMap.mpr
  refine ⟨u,bit u,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨v,bit v,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨w,bit w,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨x,bit x,?_⟩
  simp only [guard,ad,if_true,List.pure_def,List.bind_eq_flatMap,List.flatMap_cons,
    List.flatMap_nil,List.append_nil]
  apply List.mem_flatMap.mpr
  refine ⟨t,List.mem_finRange t,?_⟩
  simp [guard,used]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem table : CubicTrap.PentagonFactor.MeetingRoutes.marked.all (fun (s,t) => route 2 s t || departing s t || departing (s.flip id) t)=true := by
  decide +kernel

theorem two_end_meeting {α : Type} {e : α → α → Bool} {f : Port → α} {m : α → α}
    (live : ∀i j, near i j=true → e (f i) (f j)=true)
    (s : Layout (Gaps α)) (ad : Input (mask s)) (t : Port) (ex : crossing (mask s) t=true) :
    Solves e f (m (f t)) (expr f m s) 3 := by
  have tab := List.all_eq_true.mp table (_,t) (member _ t ad ex)
  simp only [Bool.or_eq_true] at tab
  rcases tab with (ord|cut)|rev
  · exact route_sound live 2 s t ord
  · exact three_swings f m live s t cut
  · apply CubicTrap.PentagonFactor.MeetingRoutes.solves_rev
    rw [← expr_flip]
    apply three_swings f m live
    simpa using rev
end CubicTrap.PentagonFactor.MeetingRoutes
#print axioms CubicTrap.PentagonFactor.MeetingRoutes.two_end_meeting
