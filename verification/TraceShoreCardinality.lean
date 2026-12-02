import TailBlockTrace

namespace CubicTrap.PentagonFactor.ShieldPort
open Posa PosaExchange Alternating SharpRepair
open scoped Classical
variable {α ι : Type} {e : α → α → Bool}

private theorem alternating_bool_counts (s : Bool) (q : List Bool) (head : q.head?=some s)
    (last : q.getLast?=some s) (alt : q.Chain' (·≠·)) : q.count s=q.count (!s)+1 := by
  cases q with
  | nil => cases head
  | cons x xs =>
    obtain rfl := Option.some.inj head
    cases xs with
    | nil => cases x <;> decide
    | cons y ys =>
      have ne := (List.chain'_cons.mp alt).1
      cases ys with
      | nil => exact (ne (Option.some.inj last).symm).elim
      | cons z zs =>
        have next := List.chain'_cons.mp (List.chain'_cons.mp alt).2
        have zx : z=x := by cases x <;> cases y <;> cases z <;> simp_all
        have tail : (z::zs).getLast?=some x := by simpa using last
        have shorter := alternating_bool_counts x (z::zs) (by simp [zx]) tail next.2
        cases x <;> cases y <;> simp_all [List.count_cons]
termination_by q.length

/-- In a simple alternating trace whose two ends are on the same shore,
there is exactly one more occupied block on that shore. -/
theorem trace_shore_cardinality [DecidableEq ι] (shore : ι → Bool) {q : List ι} (s : Bool)
    (nd : q.Nodup) (head : q.head?.map shore=some s) (last : q.getLast?.map shore=some s)
    (alt : q.Chain' (fun x y=>shore x≠shore y)) :
    (q.toFinset.filter (fun v=>shore v=s)).card=(q.toFinset.filter (fun v=>shore v= !s)).card+1 := by
  classical
  have counting (v : Bool) : (q.map shore).count v=(q.toFinset.filter (fun x=>shore x=v)).card := by
    simp only [List.count,List.countP_eq_length_filter,List.filter_map,List.length_map]
    let test (x : ι) := shore x==v
    have nt := nd.filter test
    change (q.filter test).length=_
    rw [←List.toFinset_card_of_nodup nt,List.toFinset_filter]
    simp [test,Function.comp_def]
  have counts := alternating_bool_counts s (q.map shore) (by simpa using head) (by simpa using last)
    ((List.chain'_map shore).mpr alt)
  rwa [counting,counting] at counts

/-- The same formula for an occupied quotient set given by a physical
block trace in which every occupied block occurs exactly once. -/
theorem occupied_shore_cardinality [DecidableEq ι] [Fintype ι] (g : Frame α ι e) (L : List α)
    (O : Set ι) (shore : ι → Bool) (s : Bool) (unique : (blockTrace g L).Nodup)
    (covers : (blockTrace g L).toFinset=O.toFinset)
    (head : (blockTrace g L).head?.map shore=some s) (last : (blockTrace g L).getLast?.map shore=some s)
    (alt : (blockTrace g L).Chain' (fun x y=>shore x≠shore y)) :
    (O.toFinset.filter (fun v=>shore v=s)).card=(O.toFinset.filter (fun v=>shore v= !s)).card+1 := by
  rw [←covers]
  exact trace_shore_cardinality shore s unique head last alt

end CubicTrap.PentagonFactor.ShieldPort
#print axioms CubicTrap.PentagonFactor.ShieldPort.occupied_shore_cardinality
