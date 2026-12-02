import PentFourExit
import PentCore

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.PentagonFactor.last_exc CubicTrap.PentagonFactor.rev_exc from PentFourExit

variable {α ι : Type} {e : α → α → Bool}

/-- In either of the two local orderings, the complete neutral rooted component
is a singleton. The switch itself crosses between the two components while
preserving the full matching signature. -/
theorem four_port_neutral_components (g : Frame α ι e) (B : Rim e g.mate) (A X Y : List α)
    (ha : A.getLast?=some (B.f 0)) :
    let b := excursion g.mate (B.f 1) X (B.f 4)
    let c := excursion g.mate (B.f 3) Y (B.f 2)
    let p := A++b++c
    let q := A++b.reverse++c.reverse
    p.Nodup → p.Chain' (fun x y => e x y=true) →
      (∀ r, Quiet g p r → r=p) ∧ (∀ r, Quiet g q r → r=q) ∧ ¬ Quiet g p q := by
  intro b c p q nd legal
  obtain ⟨_,nq,lq,_,_,p1,p3,q4,q2⟩ := two_rim_four_exits g B A X Y ha nd legal
  have formP : p = A ++ excursion g.mate (B.f 1) X (B.f 4) ++ excursion g.mate (B.f 3) Y (B.f 2) := rfl
  have formQ : q = A ++ excursion g.mate (B.f 4) X.reverse (B.f 1) ++
      excursion g.mate (B.f 2) Y.reverse (B.f 3) := by simp only [q,b,c,CubicTrap.PentagonFactor.rev_exc]
  have lp : p.getLast?=some (B.f 2) := by
    rw [formP,List.getLast?_append_of_ne_nil _ (by simp [excursion]),CubicTrap.PentagonFactor.last_exc]
  have lq' : q.getLast?=some (B.f 3) := by
    rw [formQ,List.getLast?_append_of_ne_nil _ (by simp [excursion]),CubicTrap.PentagonFactor.last_exc]
  have hp (x) (ex : e (B.f 2) x=true) : x∈p := by
    rcases (B.adj 2 _).mp ex with rfl|rfl|rfl <;> simp [formP,excursion]
  have hq (x) (ex : e (B.f 3) x=true) : x∈q := by
    rcases (B.adj 3 _).mp ex with rfl|rfl|rfl <;> simp [formQ,excursion]
  have bp : 2≤p.length := by simp [formP,excursion]; omega
  have bq : 2≤q.length := by simp [formQ,excursion]; omega
  have neat : B.f 1 ≠ B.f 3 := fun eq => (by decide : (1:Fin 5)≠3) (B.f.injective eq)
  have other : B.f 4 ≠ B.f 2 := fun eq => (by decide : (4:Fin 5)≠2) (B.f.injective eq)
  have one {q : List α} : Quiet g p q → q=p := quiet_singleton_of_two_exits g nd legal lp bp hp neat p1 p3
  have two {r : List α} : Quiet g q r → r=q := quiet_singleton_of_two_exits g nq lq lq' bq hq other q4 q2
  refine ⟨fun r => one (q:=r),fun r => two (r:=r),?_⟩
  intro same
  have t := one same
  have eq := Option.some.inj (lp.symm.trans ((congrArg List.getLast? t).symm.trans lq'))
  exact (by decide : (2:Fin 5)≠3) (B.f.injective eq)

private theorem rim_blocks (g : Frame α ι e) (B : Rim e g.mate) :
    ∀ i, g.block (B.f i)=g.block (B.f 0) := by
  have step (i : Fin 5) : g.block (B.f i)=g.block (B.f (i+1)) := by
    have ed := (B.adj i _).mpr (Or.inr (Or.inl (rfl : B.f (i+1)=B.f (i+1))))
    exact ((g.adj _ _).mp ed).resolve_left (fun eqv => B.external i _ eqv.symm) |>.1
  intro i
  fin_cases i
  · rfl
  · exact (step 0).symm
  · exact ((step 0).trans (step 1)).symm
  · exact (step 3).trans (step 4)
  · exact step 4

/-- On a simple quotient, the four postrotation ends really lie in four
distinct neighbouring blocks, for one fixed initial path. -/
theorem four_distinct_destinations (g : Frame α ι e) (simple : g.simplePorts)
    (B : Rim e g.mate) (A X Y : List α) (ha : A.getLast?=some (B.f 0)) :
    let b := excursion g.mate (B.f 1) X (B.f 4)
    let c := excursion g.mate (B.f 3) Y (B.f 2)
    let p := A++b++c
    p.Nodup → p.Chain' (fun x y => e x y=true) →
    ∃ dest : Fin 4 ↪ ι, ∀ i, g.quotientGraph.Adj (g.block (B.f 0)) (dest i) ∧
      ∃ q t, p.Perm q ∧ AtMost 2 p q ∧ q.Chain' (fun x y => e x y=true) ∧
        t∈rightMoves e q ∧ t.getLast?.map g.block=some (dest i) ∧
        matchCount g.mate p=matchCount g.mate t+1 := by
  intro b c p nd legal
  have rows := rim_blocks g B
  let send (i : Fin 4) := g.block (g.mate (B.f i.succ))
  have inj : Function.Injective send := by
    intro i j eqv
    have equality := simple _ _ ((rows i.succ).trans (rows j.succ).symm) eqv
    exact Fin.succ_injective _ (B.f.injective equality)
  obtain ⟨perm,_,chain,cost,sig,p1,p3,q4,q2⟩ := two_rim_four_exits g B A X Y ha nd legal
  have same : matchCount g.mate p=matchCount g.mate (A++b.reverse++c.reverse) := by
    simpa only [matching_card] using congrArg Multiset.card sig
  refine ⟨⟨send,inj⟩,?_⟩
  intro i
  refine ⟨⟨B.f i.succ,rows i.succ,rfl⟩,?_⟩
  have attach {q} (sh : p.Perm q) (co : AtMost 2 p q) (lg : q.Chain' (fun x y => e x y=true))
      (eqv : matchCount g.mate p=matchCount g.mate q) (ex : PortExit g q (B.f i.succ)) :
      ∃ q t, p.Perm q ∧ AtMost 2 p q ∧ q.Chain' (fun x y => e x y=true) ∧
        t∈rightMoves e q ∧ t.getLast?.map g.block=some (send i) ∧
        matchCount g.mate p=matchCount g.mate t+1 := by
    obtain ⟨t,move,tip,score⟩ := ex
    exact ⟨q,t,sh,co,lg,move,by rw [tip]; rfl,eqv.trans score⟩
  have noop : AtMost 2 p p := ⟨edges p,0,0,by simp,by simp,by simp,by simp⟩
  fin_cases i
  · exact attach (.refl _) noop legal rfl p1
  · exact attach perm cost chain same q2
  · exact attach (.refl _) noop legal rfl p3
  · exact attach perm cost chain same q4

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.four_port_neutral_components
#print axioms CubicTrap.PentagonFactor.four_distinct_destinations
