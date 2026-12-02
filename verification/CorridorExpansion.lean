import PhysicalPortEscape
import ExtremalVisitLabels

namespace CubicTrap.PentagonFactor.TileCertificate
open CycleFlow

/-- The actual exterior-cycle rows between two successive marked tiles
in the physical linear order cut just after the shield. -/
private def corridor (t : Fin 26) (h n : Mark) : List (Fin 26) :=
  (List.finRange 26).filter fun j=>
    j.val<(visitSite t (h+1+n)).val && (n==0 || (visitSite t (h+n)).val<j.val)

private theorem exact_cut : ∀t h, visitSite t h=25 →
    (List.finRange 6).flatMap (fun n=>corridor t h n ++ [visitSite t (h+1+n)])=List.finRange 26 := by
  decide +kernel

private theorem start_is_zero (l : Layout) (h : Mark) (inject : Function.Injective l.visit)
    (zero : l.visit h=0) : start l=h := by
  have present : ∃k∈List.finRange 6,l.visit k==0 := ⟨h,List.mem_finRange _,by simpa using zero⟩
  cases hit : (List.finRange 6).find? (fun k=>l.visit k==0) with
  | none =>
    have no := List.find?_eq_none.mp hit h (List.mem_finRange _)
    simp [zero] at no
  | some j =>
    have prop := List.find?_some hit
    have eqv : j=h := inject ((beq_iff_eq.mp prop).trans zero.symm)
    simp [start,hit,eqv]

private theorem rim_range (l : Layout) (k : Mark) : ∀i∈rimWord l k,i<30 := by
  intro i hi
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp hi
  change 5*(l.visit k).val+(_ : Fin 5).val<30
  have := (l.visit k).isLt
  omega

/-- The finite rotation computation lifts to a physical path whose
intervening rows are arbitrary lists. Only the six marked rows are prescribed. -/
theorem corridor_expansion (l : Layout) (t : Fin 26) (h : Mark)
    (inject : Function.Injective l.visit) (zero : l.visit h=0) (last : visitSite t h=25)
    (Y : Fin 26 → List α) (site : Nat → α)
    (tiles : ∀k,(rimWord l k).map site=Y (visitSite t k)) :
    ∃word : Nat → List α, (∀n,n<30 → word n=[site n]) ∧
      expand word (initial l)=(List.ofFn Y).flatten := by
  let word (n : Nat) : List α :=
    if n<30 then [site n] else (corridor t h ((n-30:ℕ):Mark)).flatMap Y
  have single (n) (hn : n<30) : word n=[site n] := by simp [word,hn]
  have body (k : Mark) : (rimWord l k).flatMap word=(rimWord l k).map site := by
    have each (n) (hn : n∈rimWord l k) : word n=[site n] := single n (rim_range l k n hn)
    simpa only [List.flatMap_singleton] using List.flatMap_congr (l:=rimWord l k) each
  refine ⟨word,single,?_⟩
  have origin := start_is_zero l h inject zero
  have enc (n : Mark) (k : Mark) :
      (((30+n.val)::rimWord l k).map (fun u=>(u,false))).flatMap (unfoldToken word)=
      (corridor t h n ++ [visitSite t k]).flatMap Y := by
    have beyond : ¬30+n.val<30 := by omega
    have ncast : ((n.val:ℕ):Mark)=n := Fin.ext (Nat.mod_eq_of_lt n.isLt)
    simp only [List.map_cons,List.flatMap_cons,unfoldToken,if_false,List.flatMap_map,
      List.flatMap_append,List.flatMap_singleton,List.append_nil]
    change word (30+n.val) ++ (rimWord l k).flatMap word=_
    rw [body,tiles]
    simp [word,beyond,ncast]
  have changeOrder := congrArg (List.flatMap Y) (exact_cut t h last)
  simp only [expand,initial,origin,List.flatMap_assoc] at changeOrder ⊢
  have packed := List.flatMap_congr (l:=List.finRange 6) (fun n _=>enc n (h+1+n))
  rw [packed]
  simpa only [List.ofFn_eq_map,←List.flatMap_def] using changeOrder

end CubicTrap.PentagonFactor.TileCertificate
#print axioms CubicTrap.PentagonFactor.TileCertificate.corridor_expansion
