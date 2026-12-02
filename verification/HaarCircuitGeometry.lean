import HaarTripleSums
import HaarHexagonBridge
namespace CubicTrap.HaarPentagon
open PentagonFactor Posa PosaExchange Alternating SharpRepair PentEscape
variable {p : ℕ} [Fact p.Prime]

/-- An actual quotient hexagon in cyclic order gives its even--odd voltage
identity by tracing the six successive block coordinates. -/
theorem hexagon_voltage (r : ZMod p) (b : Fin 6 → Block p) (c : Fin 6 → Fin 5)
    (step : ∀t, cross r (b t) (c t)=b (t+1)) :
    port r (c 0)+port r (c 2)+port r (c 4)=port r (c 1)+port r (c 3)+port r (c 5) := by
  have s0 : cross r (b 0) (c 0)=b 1 := step 0
  have s1 : cross r (b 1) (c 1)=b 2 := step 1
  have s2 : cross r (b 2) (c 2)=b 3 := step 2
  have s3 : cross r (b 3) (c 3)=b 4 := step 3
  have s4 : cross r (b 4) (c 4)=b 5 := step 4
  have s5 : cross r (b 5) (c 5)=b 0 := step 5
  rw [←s4,←s3,←s2,←s1,←s0] at s5
  have val := congrArg Prod.snd s5
  cases side : (b 0).1 <;> simp [cross,side] at val
  · linear_combination val
  · linear_combination -val

private def portAt (b : Fin 6 → Block p) (c : Fin 6 → Fin 5) (m : ℕ) : Vertex p :=
  (b (m:Fin 6),c (m:Fin 6))

omit [Fact p.Prime] in
private theorem hexagon_geometry (r : ZMod p) (b : Fin 6 → Block p) (distinct : Function.Injective b)
    (c : Fin 6 → Fin 5) (step : ∀t, cross r (b t) (c t)=b (t+1)) :
    let a:=portAt b c
    (∀m, (frame r).block ((frame r).mate (a m))=(frame r).block (a (m+1))) ∧
    (∀m, (frame r).block (a (m+6))=(frame r).block (a m)) ∧
    (∀m, (frame r).block (a m)≠(frame r).block (a (m+3))) ∧
    (∀m n, 0<n → n<6 → s(a m,(frame r).mate (a m))≠s(a (m+n),(frame r).mate (a (m+n)))) := by
  let a (m : ℕ) : Vertex p := (b (m:Fin 6),c (m:Fin 6))
  have walk (m : ℕ) : (frame r).block ((frame r).mate (a m))=(frame r).block (a (m+1)) :=
    by simpa [a,frame,Frame.block,mate] using step (m:Fin 6)
  have periodic (m : ℕ) : (frame r).block (a (m+6))=(frame r).block (a m) := by
    simp [a,frame,Frame.block]
  have opposite (m : ℕ) : (frame r).block (a m)≠(frame r).block (a (m+3)) := by
    intro eqv
    have ix := congrArg Fin.val (distinct eqv)
    change m%6=(m+3)%6 at ix
    omega
  have unique (m n : ℕ) (pos : 0<n) (small : n<6) :
      s(a m,(frame r).mate (a m))≠s(a (m+n),(frame r).mate (a (m+n))) := by
    intro eqv
    rcases Sym2.eq_iff.mp eqv with ⟨first,_⟩|⟨first,second⟩
    · have idx := congrArg Fin.val (distinct (congrArg Prod.fst first))
      change m%6=(m+n)%6 at idx
      omega
    · have h := congrArg (frame r).block first
      have k := congrArg (frame r).block second
      rw [walk] at h k
      have hi := congrArg Fin.val (distinct h)
      have ki := congrArg Fin.val (distinct k)
      change m%6=(m+n+1)%6 at hi
      change (m+1)%6=(m+n)%6 at ki
      omega
  exact ⟨walk,periodic,opposite,unique⟩

omit [Fact p.Prime] in
/-- Each nonadjacent change of colour on a trapped narrow hexagon forces
all five ports in the block through which that change occurs. -/
theorem hexagon_far_turn_full (r : ZMod p) (b : Fin 6 → Block p) (distinct : Function.Injective b)
    (c : Fin 6 → Fin 5) (step : ∀t, cross r (b t) (c t)=b (t+1))
    (f : Vertex p) (P : List (Vertex p)) (narrow : ∀t, NarrowPort (frame r) f P (b t,c t))
    (base : b 0∈shieldBlocks (frame r) f P) (nd : P.Nodup) (leg : EdgeChain (adj r) P)
    (long : 2≤P.length) (safe : ¬Uses P f (mate r f)) (no : ¬UsableGrowth (frame r) f P)
    (t : Fin 6) (far : c t≠c (t+1) ∧ c (t+1)≠c t+1 ∧ c t≠c (t+1)+1) :
    ∀j : Fin 5, (b (t+1),j)∈P := by
  obtain ⟨walk,periodic,_,unique⟩ := hexagon_geometry r b distinct c step
  have tips := periodic_circuit_tips (g:=frame r) (portAt b c) 6 (by decide) walk periodic unique
    (fun n => narrow (n:Fin 6)) base nd leg long safe no
  have rem (i : Fin 6) : ((i.val:ℕ):Fin 6)=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have one := (tips t.val).2
  have two := (tips (t+1).val).1
  simp only [portAt,rem] at one two
  have block : (frame r).block ((frame r).mate (b t,c t))=(frame r).block (b (t+1),c (t+1)) := step t
  intro j
  exact two_tip_cover block far one two no (_,j) block.symm

/-- Outside the four exceptional primes every actual simple narrow Haar
hexagon of a trapped arm has two opposite full pentagons. No colour word
or quotient detour is prescribed as an input. -/
theorem prime_hexagon_full_opposites (r : ZMod p) (ord : orderOf r=5)
    (exc : p≠11 ∧ p≠31 ∧ p≠41 ∧ p≠61)
    (b : Fin 6 → Block p) (distinct : Function.Injective b) (c : Fin 6 → Fin 5)
    (step : ∀t, cross r (b t) (c t)=b (t+1)) (f : Vertex p) (P : List (Vertex p))
    (narrow : ∀t, NarrowPort (frame r) f P (b t,c t))
    (base : b 0∈shieldBlocks (frame r) f P)
    (nd : P.Nodup) (leg : EdgeChain (adj r) P) (long : 2≤P.length)
    (safe : ¬Uses P f (mate r f)) (no : ¬UsableGrowth (frame r) f P) :
    ∃t : Fin 6, b t≠b (t+3) ∧ (∀j:Fin 5, (b t,j)∈P) ∧ (∀j:Fin 5,(b (t+3),j)∈P) := by
  have diff (t : Fin 6) : t≠t+2 := by revert t; decide
  have nb (t : Fin 6) : c t≠c (t+1) := by
    intro eqv
    have next := step (t+1)
    rw [←step t,←eqv,cross_invol] at next
    exact diff t (by simpa [add_assoc] using distinct next)
  have cover := ColourNorm.three_sum_members r ord exc (c 0) (c 2) (c 4)
    (c 1) (c 3) (c 5) (hexagon_voltage r b c step)
  obtain ⟨ij,jk,ik,col⟩ := balanced_hexagon_period c nb cover
  let a:=portAt b c
  obtain ⟨walk,periodic,opposite,unique⟩ := hexagon_geometry r b distinct c step
  obtain ⟨m,_,pair,one,two⟩ := hexagon_complete_opposite (g:=frame r) a _ _ _ ij jk ik walk
    periodic opposite unique (fun m => ⟨col m,col m⟩) (fun _ => narrow _) base nd leg long safe no
  have ix : ((m+1+3 : ℕ):Fin 6) = (((m+1:ℕ):Fin 6)+3) := by simp
  refine ⟨((m+1:ℕ):Fin 6),?_,fun j => one (_,j) rfl,?_⟩
  · change b ((m+1:ℕ):Fin 6)≠b ((m+1+3:ℕ):Fin 6) at pair
    rwa [ix] at pair
  · intro j
    exact two (_,j) (by change b _=b ((m+1+3:ℕ):Fin 6); rw [ix])

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.prime_hexagon_full_opposites
