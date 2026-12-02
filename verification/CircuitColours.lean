import CyclePorts
namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape
open private force from CyclePorts
variable {α ι : Type} {e : α → α → Bool} {g : Frame α ι e} {f : α} {P : List α}

/-- For an arbitrarily long edge-simple periodic circuit, one reached block
suffices: every oriented matching edge exposes both of its actual labels. -/
theorem periodic_circuit_tips (a : ℕ → α) (n : ℕ) (hn : 0<n)
    (step : ∀i, g.block (g.mate (a i))=g.block (a (i+1)))
    (period : ∀i, g.block (a (i+n))=g.block (a i))
    (unique : ∀i k, 0<k → k<n → s(a i,g.mate (a i))≠s(a (i+k),g.mate (a (i+k))))
    (narrow : ∀i, NarrowPort g f P (a i))
    (base : g.block (a 0) ∈ shieldBlocks g f P)
    (nd : P.Nodup) (leg : EdgeChain e P) (long : 2≤P.length)
    (safe : ¬Uses P f (g.mate f)) (no : ¬UsableGrowth g f P) :
    ∀i, (∃Q, ShieldRoot g f P Q ∧ Q.getLast?=some (a i)) ∧
      (∃Q, ShieldRoot g f P Q ∧ Q.getLast?=some (g.mate (a i))) := by
  have visit (i : ℕ) : g.block (a i)∈shieldBlocks g f P := by
    induction i with
    | zero => exact base
    | succ i ih =>
      obtain ⟨Q,z,hq,last,loc⟩ := ih
      obtain ⟨R,T,qr,rt,_,c⟩ := force (narrow i) nd leg long safe no hq (by simp [last,loc])
      have endp := (cross_blocks c).2
      rw [step] at endp
      cases tail : T.getLast? with
      | none => simp [tail] at endp
      | some x => exact ⟨T,x,(hq.trans qr).trans rt,tail,by simpa [tail] using endp⟩
  intro i
  have piece (d k : ℕ) (hk : 0<k) (hd : k+d≤n) :
      NarrowDetour g f P (a i) (g.block (a (i+k))) (g.block (a (i+(k+d)))) := by
    induction d generalizing k with
    | zero => exact .nil _
    | succ d ih =>
      have nxt := ih (k+1) (by omega) (by omega)
      rw [show i+(k+1)=(i+k)+1 by omega,←step] at nxt
      have rest : NarrowDetour g f P (a i) (g.block (g.mate (a (i+k))))
          (g.block (a (i+(k+(d+1))))) := by
        convert nxt using 1
        congr 3
        omega
      exact .cons (narrow _) (unique i k hk (by omega)) rest
  have ret := piece (n-1) 1 (by omega) (by omega)
  rw [show 1+(n-1)=n by omega,period,←step] at ret
  exact narrow_circuit_port_tips (narrow _) ret nd leg long safe no (visit _)

/-- Colours on the six-edge circuit i,j,k,i,j,k, in its forward direction. -/
def cycleColour (i j k : Fin 5) (s : ℕ) : Fin 5 := ![i,j,k] (s : Fin 3)

private theorem someTurn : ∀ i j k : Fin 5, i≠j → j≠k → i≠k →
    ∃s : Fin 3, let a := cycleColour i j k s.val
                let b := cycleColour i j k (s.val+1)
                a≠b ∧ b≠a+1 ∧ a≠b+1 := by decide

private theorem colour_three (i j k : Fin 5) (m : ℕ) :
    cycleColour i j k (m+3)=cycleColour i j k m := by
  simp [cycleColour]

/-- In the repeated three-colour hexagon, at least two opposite blocks
are complete whenever the six-edge circuit is narrow and trapping.
The two opposite blocks are genuinely distinct under the stated block
separation. -/
theorem hexagon_complete_opposite (a : ℕ → α) (i j k : Fin 5) (ij : i≠j) (jk : j≠k) (ik : i≠k)
    (step : ∀m, g.block (g.mate (a m))=g.block (a (m+1)))
    (period : ∀m, g.block (a (m+6))=g.block (a m))
    (different : ∀m, g.block (a m)≠g.block (a (m+3)))
    (unique : ∀m s, 0<s → s<6 → s(a m,g.mate (a m))≠s(a (m+s),g.mate (a (m+s))))
    (tones : ∀m, (g.coord (a m)).2=cycleColour i j k m ∧
      (g.coord (g.mate (a m))).2=cycleColour i j k m)
    (narrow : ∀m, NarrowPort g f P (a m)) (base : g.block (a 0)∈shieldBlocks g f P)
    (nd : P.Nodup) (leg : EdgeChain e P) (long : 2≤P.length)
    (safe : ¬Uses P f (g.mate f)) (no : ¬UsableGrowth g f P) :
    ∃m : ℕ, m<3 ∧ g.block (a (m+1))≠g.block (a (m+1+3)) ∧
      (∀x, g.block x=g.block (a (m+1)) → x∈P) ∧
      (∀x, g.block x=g.block (a (m+1+3)) → x∈P) := by
  have tips := periodic_circuit_tips a 6 (by decide) step period unique narrow base nd leg long safe no
  obtain ⟨s,far⟩ := someTurn i j k ij jk ik
  have sat (m : ℕ) (left : cycleColour i j k m=cycleColour i j k s.val)
      (right : cycleColour i j k (m+1)=cycleColour i j k (s.val+1)) :
      ∀x, g.block x=g.block (a (m+1)) → x∈P := by
    apply two_tip_cover (step m).symm _ (tips (m+1)).1 (tips m).2 no
    rw [(tones (m+1)).1,(tones m).2,left,right]
    exact ⟨far.1.symm,far.2.2,far.2.1⟩
  refine ⟨s.val,s.isLt,different (s.val+1),sat s.val rfl rfl,?_⟩
  have t := sat (s.val+3) (colour_three ..) (by
    rw [show s.val+3+1=(s.val+1)+3 by omega,colour_three])
  simpa [show s.val+3+1=s.val+1+3 by omega] using t

/-- In particular the two required complete blocks are distinct. -/
theorem hexagon_complete_pair (a : ℕ → α) (i j k : Fin 5) (ij : i≠j) (jk : j≠k) (ik : i≠k)
    (step : ∀m, g.block (g.mate (a m))=g.block (a (m+1)))
    (period : ∀m, g.block (a (m+6))=g.block (a m))
    (different : ∀m, g.block (a m)≠g.block (a (m+3)))
    (unique : ∀m s, 0<s → s<6 → s(a m,g.mate (a m))≠s(a (m+s),g.mate (a (m+s))))
    (tones : ∀m, (g.coord (a m)).2=cycleColour i j k m ∧
      (g.coord (g.mate (a m))).2=cycleColour i j k m)
    (narrow : ∀m, NarrowPort g f P (a m)) (base : g.block (a 0)∈shieldBlocks g f P)
    (nd : P.Nodup) (leg : EdgeChain e P) (long : 2≤P.length)
    (safe : ¬Uses P f (g.mate f)) (no : ¬UsableGrowth g f P) :
    ∃b c, b≠c ∧ (∀x, g.block x=b → x∈P) ∧ (∀x, g.block x=c → x∈P) := by
  obtain ⟨_,_,ne,one,two⟩ := hexagon_complete_opposite a i j k ij jk ik step period different
    unique tones narrow base nd leg long safe no
  exact ⟨_,_,ne,one,two⟩

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.periodic_circuit_tips
#print axioms CubicTrap.PentagonFactor.hexagon_complete_pair

#print axioms CubicTrap.PentagonFactor.hexagon_complete_opposite
