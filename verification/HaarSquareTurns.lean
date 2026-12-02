import HaarSquarePrime
import CircuitColours
namespace CubicTrap.HaarPentagon
open PentagonFactor Posa PosaExchange Alternating SharpRepair PentEscape
variable {p : ℕ} [Fact p.Prime]

private def far (a b : Fin 5) : Bool := decide (a≠b ∧ b≠a+1 ∧ a≠b+1)

private def profile (a b c d : Fin 5) (t : Fin 4) : Bool :=
  let w : Fin 4 → Fin 5 := ![a,b,c,d]
  far (w t) (w (t+1)) && far (w (t+1)) (w (t+2)) &&
    !far (w (t+2)) (w (t+3)) && !far (w (t+3)) (w t)

private def check (r : ZMod 11) (a b c d : Fin 5) : Bool :=
  !decide (r^5=1 ∧ r≠1 ∧ a≠b ∧ b≠c ∧ c≠d ∧ d≠a ∧
    port r a+port r c=port r b+port r d) || (List.finRange 4).any (profile a b c d)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem table : ∀ (r : Fin 11) (a b c d : Fin 5), check (r:ZMod 11) a b c d=true := by
  decide +kernel

/-- Each prime Haar square has exactly two consecutive nonadjacent-colour
turns. -/
theorem square_turn_pair (r : ZMod p) (ord : orderOf r=5) (b : Block p)
    (c : Fin 4 → Fin 5) (nb : ∀t, c t ≠ c (t+1))
    (closed : cross r (cross r (cross r (cross r b (c 0)) (c 1)) (c 2)) (c 3)=b) :
    ∃t : Fin 4, (c (t+1)≠c t+1 ∧ c t≠c (t+1)+1) ∧
      (c (t+2)≠c (t+1)+1 ∧ c (t+1)≠c (t+2)+1) ∧
      (c (t+3)=c (t+2)+1 ∨ c (t+2)=c (t+3)+1) ∧
      (c t=c (t+3)+1 ∨ c (t+3)=c t+1) := by
  obtain rfl := square_forces_eleven r ord b (c 0) (c 1) (c 2) (c 3) (nb 1) (nb 2) closed
  have eqv : port r (c 0)+port r (c 2)=port r (c 1)+port r (c 3) := by
    rcases b with ⟨side,x⟩
    cases side <;> simp [cross] at closed
    · linear_combination closed
    · linear_combination -closed
  have r1 : r≠1 := by rintro rfl; norm_num at ord
  have found : (List.finRange 4).any (profile (c 0) (c 1) (c 2) (c 3))=true := by
    have h := table (⟨r.val,ZMod.val_lt r⟩ : Fin 11) (c 0) (c 1) (c 2) (c 3)
    change check r (c 0) (c 1) (c 2) (c 3)=true at h
    have all : r^5=1 ∧ r≠1 ∧ c 0≠c 1 ∧ c 1≠c 2 ∧ c 2≠c 3 ∧ c 3≠c 0 ∧
        port r (c 0)+port r (c 2)=port r (c 1)+port r (c 3) :=
      ⟨ord ▸ pow_orderOf_eq_one r,r1,nb 0,nb 1,nb 2,nb 3,eqv⟩
    rw [check,decide_eq_true all] at h
    exact h
  obtain ⟨t,_,h⟩ := List.any_eq_true.mp found
  unfold profile at h
  have vec : (![c 0,c 1,c 2,c 3] : Fin 4 → Fin 5)=c := by funext j; fin_cases j <;> rfl
  dsimp only at h
  rw [vec] at h
  simp only [Bool.and_eq_true,Bool.not_eq_true',far,decide_eq_true_eq,decide_eq_false_iff_not] at h
  have ar : ∀ s : Fin 4, s+2+1=s+3 ∧ s+3+1=s := by decide
  have n3 : c (t+2)≠c (t+3) := by simpa only [(ar t).1] using nb (t+2)
  have n4 : c (t+3)≠c t := by simpa only [(ar t).2] using nb (t+3)
  refine ⟨t,h.1.1.1.2,h.1.1.2.2,?_,?_⟩
  · exact or_iff_not_imp_left.mpr (fun x => Classical.byContradiction (fun y => h.1.2 ⟨n3,x,y⟩))
  · exact or_iff_not_imp_left.mpr (fun x => Classical.byContradiction (fun y => h.2 ⟨n4,x,y⟩))

private def portAt (b : Fin 4 → Block p) (c : Fin 4 → Fin 5) (m : ℕ) : Vertex p :=
  (b (m:Fin 4),c (m:Fin 4))

omit [Fact p.Prime] in
private theorem square_geometry (r : ZMod p) (b : Fin 4 → Block p) (distinct : Function.Injective b)
    (c : Fin 4 → Fin 5) (step : ∀t, cross r (b t) (c t)=b (t+1)) :
    let a:=portAt b c
    (∀m, (frame r).block ((frame r).mate (a m))=(frame r).block (a (m+1))) ∧
    (∀m, (frame r).block (a (m+4))=(frame r).block (a m)) ∧
    (∀m, (frame r).block (a m)≠(frame r).block (a (m+2))) ∧
    (∀m n, 0<n → n<4 → s(a m,(frame r).mate (a m))≠s(a (m+n),(frame r).mate (a (m+n)))) := by
  let a (m : ℕ) : Vertex p := (b (m:Fin 4),c (m:Fin 4))
  have walk (m : ℕ) : (frame r).block ((frame r).mate (a m))=(frame r).block (a (m+1)) :=
    by simpa [a,frame,Frame.block,mate] using step (m:Fin 4)
  have periodic (m : ℕ) : (frame r).block (a (m+4))=(frame r).block (a m) := by
    simp [a,frame,Frame.block]
  have opposite (m : ℕ) : (frame r).block (a m)≠(frame r).block (a (m+2)) := by
    intro eqv
    have ix := congrArg Fin.val (distinct eqv)
    change m%4=(m+2)%4 at ix
    omega
  have unique (m n : ℕ) (pos : 0<n) (small : n<4) :
      s(a m,(frame r).mate (a m))≠s(a (m+n),(frame r).mate (a (m+n))) := by
    intro eqv
    rcases Sym2.eq_iff.mp eqv with ⟨first,_⟩|⟨first,second⟩
    · have idx := congrArg Fin.val (distinct (congrArg Prod.fst first))
      change m%4=(m+n)%4 at idx
      omega
    · have h := congrArg (frame r).block first
      have k := congrArg (frame r).block second
      rw [walk] at h k
      have hi := congrArg Fin.val (distinct h)
      have ki := congrArg Fin.val (distinct k)
      change m%4=(m+n+1)%4 at hi
      change (m+1)%4=(m+n)%4 at ki
      omega
  exact ⟨walk,periodic,opposite,unique⟩

omit [Fact p.Prime] in
/-- Each nonadjacent change of colour on a trapped narrow square forces
all five ports in the block through which that change occurs. -/
theorem square_far_turn_full (r : ZMod p) (b : Fin 4 → Block p) (distinct : Function.Injective b)
    (c : Fin 4 → Fin 5) (step : ∀t, cross r (b t) (c t)=b (t+1))
    (f : Vertex p) (P : List (Vertex p)) (narrow : ∀t, NarrowPort (frame r) f P (b t,c t))
    (base : b 0∈shieldBlocks (frame r) f P) (nd : P.Nodup) (leg : EdgeChain (adj r) P)
    (long : 2≤P.length) (safe : ¬Uses P f (mate r f)) (no : ¬UsableGrowth (frame r) f P)
    (t : Fin 4) (far : c t≠c (t+1) ∧ c (t+1)≠c t+1 ∧ c t≠c (t+1)+1) :
    ∀j : Fin 5, (b (t+1),j)∈P := by
  obtain ⟨walk,periodic,_,unique⟩ := square_geometry r b distinct c step
  have tips := periodic_circuit_tips (g:=frame r) (portAt b c) 4 (by decide) walk periodic unique
    (fun n => narrow (n:Fin 4)) base nd leg long safe no
  have rem (i : Fin 4) : ((i.val:ℕ):Fin 4)=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have one := (tips t.val).2
  have two := (tips (t+1).val).1
  simp only [portAt,rem] at one two
  have block : (frame r).block ((frame r).mate (b t,c t))=(frame r).block (b (t+1),c (t+1)) := step t
  intro j
  exact two_tip_cover block far one two no (_,j) block.symm

/-- Two adjacent blocks on a trapped narrow Haar square must be full. -/
theorem square_full_neighbours (r : ZMod p) (ord : orderOf r=5) (b : Fin 4 → Block p)
    (distinct : Function.Injective b) (c : Fin 4 → Fin 5)
    (step : ∀t, cross r (b t) (c t)=b (t+1)) (f : Vertex p) (P : List (Vertex p))
    (narrow : ∀t, NarrowPort (frame r) f P (b t,c t)) (base : b 0∈shieldBlocks (frame r) f P)
    (nd : P.Nodup) (leg : EdgeChain (adj r) P) (long : 2≤P.length)
    (safe : ¬Uses P f (mate r f)) (no : ¬UsableGrowth (frame r) f P) :
    ∃t : Fin 4, b t≠b (t+1) ∧ (∀j:Fin 5,(b t,j)∈P) ∧ (∀j:Fin 5,(b (t+1),j)∈P) := by
  have nb (t : Fin 4) : c t≠c (t+1) := by
    intro eqv
    have nxt := step (t+1)
    rw [←step t,←eqv,cross_invol] at nxt
    exact (show ∀t:Fin 4, t≠t+1+1 by decide) t (distinct nxt)
  obtain ⟨t,far₁,far₂,_,_⟩ := square_turn_pair r ord (b 0) c nb
    (by rw [step]; change cross r (cross r (cross r (b 1) (c 1)) (c 2)) (c 3)=b 0
        rw [step]; change cross r (cross r (b 2) (c 2)) (c 3)=b 0
        rw [step]; exact step 3)
  have eqv : t+1+1=t+2 := (by decide : ∀t:Fin 4,t+1+1=t+2) t
  have localFull (s : Fin 4) (far : c (s+1)≠c s+1 ∧ c s≠c (s+1)+1) :=
    square_far_turn_full r b distinct c step f P narrow base nd leg long safe no s ⟨nb s,far⟩
  exact ⟨t+1,fun eq => (by decide : ∀t:Fin 4,t+1≠t+1+1) t (distinct eq),
    localFull _ far₁,localFull (t+1) (eqv.symm ▸ far₂)⟩

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.square_turn_pair

#print axioms CubicTrap.HaarPentagon.square_full_neighbours
