import HexagonDegreeEquality
import LongTailEquality

namespace CubicTrap.PentagonFactor.CycleFlow
open Posa PosaExchange SharpRepair Alternating PentEscape ShieldPort
open private CubicTrap.PentagonFactor.CrossedContacts.girth_le_walk from LongTailEquality
open private CubicTrap.PentEscape.listing from PentEscapeFrame
open private CubicTrap.PentagonFactor.ShieldPort.live_in_block from AdverseTailRank
open private CubicTrap.PentagonFactor.rim_surject from PuncturedDensity
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
variable {α ι : Type} {e : α → α → Bool}

private theorem outside_three (G : SimpleGraph ι) (floor : 6≤G.girth) (b : Fin 6 → ι)
    (inj : Function.Injective b) (cycle : ∀j,G.Adj (b j) (b (j+1))) (x : ι)
    (off : ∀j,b j≠x) (left : G.Adj x (b 0)) :
    ¬G.Adj (b 1) x ∧ ¬G.Adj (b 2) x ∧ ¬G.Adj (b 3) x := by
  classical
  have rev (i) : x≠b i := (off i).symm
  refine ⟨?_,?_,?_⟩
  · intro right
    let p : G.Walk x x := .cons left (.cons (cycle 0) (.cons right .nil))
    have c : p.IsCycle := by
      apply (SimpleGraph.Walk.cons_isCycle_iff _ _).mpr
      exact ⟨.mk' (by simp [SimpleGraph.Walk.support,inj.eq_iff,off]),
        by simp [SimpleGraph.Walk.support,inj.eq_iff,off,rev]⟩
    have h := CubicTrap.PentagonFactor.CrossedContacts.girth_le_walk p c
    change G.girth≤3 at h
    omega
  · intro right
    let p : G.Walk x x := .cons left (.cons (cycle 0) (.cons (cycle 1) (.cons right .nil)))
    have c : p.IsCycle := by
      apply (SimpleGraph.Walk.cons_isCycle_iff _ _).mpr
      exact ⟨.mk' (by simp [SimpleGraph.Walk.support,inj.eq_iff,off]),
        by simp [SimpleGraph.Walk.support,inj.eq_iff,off,rev]⟩
    have h := CubicTrap.PentagonFactor.CrossedContacts.girth_le_walk p c
    change G.girth≤4 at h
    omega
  · intro right
    let p : G.Walk x x := .cons left (.cons (cycle 0) (.cons (cycle 1)
        (.cons (cycle 2) (.cons right .nil))))
    have c : p.IsCycle := by
      apply (SimpleGraph.Walk.cons_isCycle_iff _ _).mpr
      exact ⟨.mk' (by simp [SimpleGraph.Walk.support,inj.eq_iff,off]),
        by simp [SimpleGraph.Walk.support,inj.eq_iff,off,rev]⟩
    have h := CubicTrap.PentagonFactor.CrossedContacts.girth_le_walk p c
    change G.girth≤5 at h
    omega

/-- A vertex outside a hexagon in a graph of girth at least six is adjacent
to at most one of its six vertices. -/
theorem hexagon_outside_unique (G : SimpleGraph ι) (floor : 6≤G.girth) (b : Fin 6 → ι)
    (inj : Function.Injective b) (cycle : ∀j,G.Adj (b j) (b (j+1))) (x : ι)
    (off : ∀j,b j≠x) {j k : Fin 6} (hj : G.Adj (b j) x) (hk : G.Adj (b k) x) : j=k := by
  have exclude (i : Fin 6) (hi : G.Adj (b i) x) (t : Fin 6) (ht : t=1 ∨ t=2 ∨ t=3) :
      ¬ G.Adj (b (i+t)) x := by
    let c := fun s : Fin 6=>b (i+s)
    have ci : Function.Injective c := fun _ _ h=>add_left_cancel (inj h)
    have e (s : Fin 6) : G.Adj (c s) (c (s+1)) := by simpa [c,add_assoc] using cycle (i+s)
    obtain ⟨one,two,three⟩ := outside_three G floor c ci e x (fun s=>off (i+s)) (by simpa [c] using hi.symm)
    rcases ht with rfl|rfl|rfl <;> assumption
  by_contra ne
  have cases : ∀i s : Fin 6, i≠s → (s-i=1 ∨ s-i=2 ∨ s-i=3) ∨ (i-s=1 ∨ i-s=2 ∨ i-s=3) := by decide
  rcases cases j k ne with f|back
  · exact (exclude j hj (k-j) f) (by simpa using hk)
  · exact (exclude k hk (j-k) back) (by simpa using hj)

private theorem missing_external [Finite ι] (g : Frame α ι e) (simple : g.simplePorts)
    (O : Set ι) (v : O) (z : α) (whereZ : g.block z=v.val)
    (low : ((g.quotientGraph.induce O).neighborSet v).ncard≤4) :
    ∃u,g.block u=v.val ∧ g.block (g.mate u)∉O := by
  classical
  let B := frameRim g z
  have atB : g.block (B.f 0)=v.val := by simpa [B,frameRim,CubicTrap.PentEscape.listing] using whereZ
  have row (j) := (CubicTrap.PentagonFactor.rim_blocks g B j).trans atB
  by_contra! all
  let nb (i : Fin 5) : (g.quotientGraph.induce O).neighborSet v :=
    ⟨⟨g.block (g.mate (B.f i)),all _ (row i)⟩,B.f i,row i,rfl⟩
  have inc : Function.Injective nb := fun i j h=> B.f.injective (simple _ _ ((row i).trans (row j).symm)
    (congrArg (fun u : (g.quotientGraph.induce O).neighborSet v=>u.1.1) h))
  have ub := Nat.card_le_card_of_injective nb inc
  change Nat.card (Fin 5)≤Nat.card ((g.quotientGraph.induce O).neighborSet v) at ub
  rw [Nat.card_eq_fintype_card,Fintype.card_fin] at ub
  change Nat.card ((g.quotientGraph.induce O).neighborSet v)≤4 at low
  omega

private theorem exterior_port_unique [Finite ι] (g : Frame α ι e)
    (O : Set ι) (v : O) (z : α) (whereZ : g.block z=v.val) (absent : g.block (g.mate z)∉O)
    (degree : ((g.quotientGraph.induce O).neighborSet v).ncard=4) :
    ∀u,g.block u=v.val → g.block (g.mate u)∉O → u=z := by
  classical
  let B := frameRim g z
  have atB : g.block (B.f 0)=v.val := by simpa [B,frameRim,CubicTrap.PentEscape.listing] using whereZ
  have row (j) := (CubicTrap.PentagonFactor.rim_blocks g B j).trans atB
  let C := Finset.univ.filter fun j=>g.block (g.mate (B.f j))∈O
  let nb (t : C) : (g.quotientGraph.induce O).neighborSet v :=
    ⟨⟨g.block (g.mate (B.f t.val)),(Finset.mem_filter.mp t.property).2⟩,B.f t.val,row _,rfl⟩
  have sur : Function.Surjective nb := by
    rintro ⟨w,u,bu,mu⟩
    obtain ⟨t,ht⟩ := CubicTrap.PentagonFactor.rim_surject g B (bu.trans atB.symm)
    have mem : g.block (g.mate (B.f t))∈O := by rw [ht,mu]; exact w.property
    exact ⟨⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,mem⟩⟩,Subtype.ext (Subtype.ext (by change g.block (g.mate (B.f t))=w.val; rwa [ht]))⟩
  have ge := Nat.card_le_card_of_surjective nb sur
  change Nat.card ((g.quotientGraph.induce O).neighborSet v) ≤ Nat.card C at ge
  change Nat.card ((g.quotientGraph.induce O).neighborSet v)=4 at degree
  rw [degree,Nat.card_eq_fintype_card,Fintype.card_coe] at ge
  have zero : B.f 0=z := by simp [B,frameRim,CubicTrap.PentEscape.listing]
  have not0 : (0 : Fin 5)∉C := fun mem=>absent (zero ▸ (Finset.mem_filter.mp mem).2)
  have univ : insert 0 C=Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_not_mem not0,Fintype.card_fin]
    have upper := Finset.card_le_univ (insert 0 C)
    rw [Finset.card_insert_of_not_mem not0,Fintype.card_fin] at upper
    omega
  intro u bu out
  obtain ⟨t,rfl⟩ := CubicTrap.PentagonFactor.rim_surject g B (bu.trans atB.symm)
  have tmem : t∈insert 0 C := univ ▸ Finset.mem_univ t
  have eqt := (Finset.mem_insert.mp tmem).resolve_right (fun mem=>out (Finset.mem_filter.mp mem).2)
  exact eqt ▸ zero

/-- Each ordinary hexagon block has a matching edge to its own block lying
wholly in the opposite arm. The five exterior blocks are distinct and
contain neither the hole nor any vertex of the root pentagon. -/
theorem rank_six_five_prefix_blocks [DecidableEq α] [DecidableEq ι] [Finite ι]
    (G : SimpleGraph α) (g : Frame α ι e) (simple : g.simplePorts)
    (rep : ∀x y,e x y=true ↔ G.Adj x y) (floor : 6≤g.quotientGraph.girth)
    (H D : Rim e g.mate) {h : α} {i : Fin 5} (center : g.mate (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : g.mate (H.f i)=D.f 2) (K R : List α)
    (head : K.head?=some (D.f 0)) (lastK : K.getLast?=some (D.f 1)) (nz : R≠[]) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    let T := D.f 4::R
    let S := shieldBlocks g (H.f i) T
    let O := tailOccupancy g R
    P.Nodup → EdgeChain e P → (∀v,v∈P ↔ v≠h) → ¬Uses P (H.f i) (g.mate (H.f i)) →
    ¬HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P →
    Nat.card (g.quotientGraph.induce O).edgeSet+1-Nat.card O≤6 →
    ∀ b : Fin 6 → ι, Function.Injective b → b 0=g.block (H.f i) →
    (∀j,g.quotientGraph.Adj (b j) (b (j+1))) →
    (∀j,j≠0 → ∀v∈S,g.quotientGraph.Adj (b j) v → v=b (j-1) ∨ v=b (j+1)) →
    (∀j,b j∈S) → (∀j,j≠0 → ¬SparseTerminal g (H.f i) T (D.f 4) (b j)) →
    ∃port : Fin 5 → α, let outside (j : Fin 5) := g.block (g.mate (port j))
      Function.Injective outside ∧ ∀j,g.block (port j)=b j.succ ∧ outside j∉O ∧
        outside j≠g.block h ∧ outside j≠g.block (D.f 0) ∧
        (∀u,g.block u=outside j → u∈K) ∧
        ∀u,g.block u=b j.succ → g.block (g.mate u)∉O → u=port j := by
  classical
  intro P T S O nd law span safe bad rank b inj shield cycle pair inc dense
  obtain ⟨_,whole,_⟩ := adverse_tail_core G g simple rep H D center far outer K R head lastK nz nd law span safe bad
  have occupied (j : Fin 6) : b j∈O := by
    obtain ⟨v,atV,live⟩ := CubicTrap.PentagonFactor.ShieldPort.live_in_block g (b j) h
    exact ⟨v,(whole _ (inc j)).2 v atV live,atV⟩
  obtain ⟨degree,_⟩ := rank_six_hexagon_degrees G g simple rep H D center far outer K R head lastK nz
    nd law span safe bad rank b inj shield cycle pair inc dense
  have outsideAt (j : Fin 5) : ∃ u,g.block u=b j.succ ∧ g.block (g.mate u)∉O := by
    let v : O := ⟨b j.succ,occupied j.succ⟩
    obtain ⟨z,here,_⟩ := CubicTrap.PentagonFactor.ShieldPort.live_in_block g (b j.succ) h
    have cap := degree j.succ v rfl
    rw [if_neg j.succ_ne_zero] at cap
    change ((g.quotientGraph.induce O).neighborSet v).ncard+(if v.val=g.block (g.mate (D.f 4)) then 1 else 0)=4 at cap
    exact missing_external g simple O v z here ((Nat.le_add_right _ _).trans cap.le)
  choose port loc off using outsideAt
  let out (j) := g.block (g.mate (port j))
  have sep (j : Fin 5) (k : Fin 6) (link : g.quotientGraph.Adj (b k) (out j)) : k=j.succ :=
    hexagon_outside_unique _ floor b inj cycle (out j) (fun k eqv=>off j (by change out j∈O; rw [←eqv]; exact occupied k))
      link ⟨port j,loc j,rfl⟩
  have hole : g.quotientGraph.Adj (b 0) (g.block h) :=
    ⟨H.f 0,((CubicTrap.PentagonFactor.rim_blocks g H i).symm.trans shield.symm),congrArg g.block center⟩
  have d : g.quotientGraph.Adj (b 0) (g.block (D.f 0)) :=
    ⟨H.f i,shield.symm,(congrArg g.block outer).trans (CubicTrap.PentagonFactor.rim_blocks g D 2)⟩
  refine ⟨port,?_,?_⟩
  · intro j k same
    apply Fin.succ_injective
    apply sep k
    change g.quotientGraph.Adj (b j.succ) (out k)
    rw [←show out j=out k from same]
    exact ⟨port j,loc j,rfl⟩
  · intro j
    have nh : out j ≠ g.block h := fun eqv=> j.succ_ne_zero (sep j 0 (eqv ▸ hole)).symm
    have nD : out j ≠ g.block (D.f 0) := fun eqv=> j.succ_ne_zero (sep j 0 (eqv ▸ d)).symm
    have dOff (k : Fin 6) : b k≠g.block (D.f 0) := (whole _ (inc k)).1
    have noSeam : b j.succ≠g.block (g.mate (D.f 4)) := by
      intro seam
      have atOrd : g.quotientGraph.Adj (b j.succ) (g.block (D.f 0)) :=
        ⟨g.mate (D.f 4),seam.symm,by rw [g.invol]; exact CubicTrap.PentagonFactor.rim_blocks g D 4⟩
      exact j.succ_ne_zero (hexagon_outside_unique _ floor b inj cycle _ dOff atOrd d)
    let w : O := ⟨b j.succ,occupied j.succ⟩
    have deg := degree j.succ w rfl
    change ((g.quotientGraph.induce O).neighborSet w).ncard+
       (if b j.succ=g.block (g.mate (D.f 4)) then 1 else 0)=(if j.succ=0 then 3 else 4) at deg
    rw [if_neg noSeam,if_neg j.succ_ne_zero,Nat.add_zero] at deg
    refine ⟨loc j,off j,nh,nD,?_,exterior_port_unique g O w (port j) (loc j) (off j) deg⟩
    intro u atU
    have mem := (span u).2 (fun eqv=>nh (atU.symm.trans (congrArg g.block eqv)))
    apply (List.mem_append.mp mem).resolve_right
    intro tail
    simp only [List.mem_cons] at tail
    rcases tail with rfl|rfl|rfl|rest
    · exact nD (atU.symm.trans (CubicTrap.PentagonFactor.rim_blocks g D 2))
    · exact nD (atU.symm.trans (CubicTrap.PentagonFactor.rim_blocks g D 3))
    · exact nD (atU.symm.trans (CubicTrap.PentagonFactor.rim_blocks g D 4))
    · exact off j ⟨u,rest,atU⟩

end CubicTrap.PentagonFactor.CycleFlow
#print axioms CubicTrap.PentagonFactor.CycleFlow.rank_six_five_prefix_blocks
