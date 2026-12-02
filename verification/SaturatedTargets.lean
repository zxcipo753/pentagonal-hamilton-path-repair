import HaarLocal

namespace CubicTrap.HaarPentagon
open Posa PosaExchange Alternating SharpRepair PentagonFactor PentEscape
variable {p : ℕ}

/-- A vertex whose mate is the moving end after a departure can expose
the hole exactly across one of its two rim neighbours. -/
theorem departure_sees_hole_iff (r : ZMod p) (h : Vertex p) (C : Block p) (i : Fin 5)
    (fresh : (C,i)≠h) :
    adj r (mate r (C,i)) h=true ↔
      (i=h.2-1 ∨ i=h.2+1) ∧ C=cross r h.1 i := by
  have inv : ∀ a b : Block p, cross r a i=b ↔ a=cross r b i := by
    intro a b
    constructor
    · intro e
      simpa only [cross_invol] using congrArg (fun w => cross r w i) e
    · intro e
      simp [e,cross_invol]
  constructor
  · intro ed
    rcases ((frame r).adj _ _).mp ed with back|⟨block,lane⟩
    · exact (fresh (back.trans ((frame r).invol _)).symm).elim
    · change cross r C i=h.1 at block
      change h.2=i+1 ∨ i=h.2+1 at lane
      exact ⟨lane.imp (fun x => (show ∀ a b : Fin 5, a=b+1 → b=a-1 by decide) _ _ x) id,
        (inv ..).mp block⟩
  · rintro ⟨lane,block⟩
    apply ((frame r).adj _ _).mpr
    refine .inr ⟨(inv ..).mpr block,?_⟩
    change h.2=i+1 ∨ i=h.2+1
    exact lane.imp (fun x => (show ∀ a b : Fin 5, b=a-1 → a=b+1 by decide) _ _ x) id

/-- In a saturated pentagon of a path omitting h, none of its five own
ports sees h. For any set I of possible departures the two displayed tests
give exactly the departures which expose h. -/
theorem saturated_target_ports (r : ZMod p) (h z : Vertex p) {P : List (Vertex p)}
    (miss : h∉P) (sat : ∀i, Uses P ((ringAt r z).f i) (mate r ((ringAt r z).f i))) :
    z.1≠h.1 ∧ z.1≠cross r h.1 h.2 ∧
      (∀i, adj r (z.1,i) h=false) ∧
      ∀I : Set (Fin 5), (∃i∈I, adj r (mate r (z.1,i)) h=true) ↔
        (h.2-1∈I ∧ z.1=cross r h.1 (h.2-1)) ∨
        (h.2+1∈I ∧ z.1=cross r h.1 (h.2+1)) := by
  have all (i : Fin 5) : Uses P (z.1,i) (mate r (z.1,i)) := by
    have hh : (ringAt r z).f (i-z.2)=(z.1,i) := by
      rw [ringAt_val]
      exact Prod.ext rfl (show z.2+(i-z.2)=i by abel)
    simpa only [hh] using sat (i-z.2)
  have fresh (i : Fin 5) : (z.1,i)≠h := fun eqv => miss (eqv ▸ uses_mem (all i))
  have off : z.1≠h.1 := fun he => fresh h.2 (Prod.ext he rfl)
  have away : z.1≠cross r h.1 h.2 := by
    intro he
    have eqv : mate r (z.1,h.2)=h := Prod.ext (by simp [mate,he,cross_invol]) rfl
    exact miss (eqv ▸ uses_mem_right (all h.2))
  refine ⟨off,away,?_,?_⟩
  · intro i
    apply Bool.eq_false_iff.mpr
    intro ed
    rcases ((frame r).adj _ _).mp ed with hm|⟨same,_⟩
    · exact miss (hm.symm ▸ uses_mem_right (all i))
    · exact off same
  · intro I
    constructor
    · rintro ⟨i,mem,ed⟩
      obtain ⟨h₁|h₂,hc⟩ := (departure_sees_hole_iff r h z.1 i (fresh i)).mp ed
      · exact .inl ⟨h₁ ▸ mem,h₁ ▸ hc⟩
      · exact .inr ⟨h₂ ▸ mem,h₂ ▸ hc⟩
    · rintro (⟨mem,hc⟩|⟨mem,hc⟩)
      · exact ⟨_,mem,(departure_sees_hole_iff r h _ _ (fresh _)).mpr ⟨.inl rfl,hc⟩⟩
      · exact ⟨_,mem,(departure_sees_hole_iff r h _ _ (fresh _)).mpr ⟨.inr rfl,hc⟩⟩

/-- On the simple quotient the two candidate blocks differ, so that in
any given saturated block at most one of its five departing ports can expose
the hole as its new end. -/
theorem distinct_target_blocks (r : ZMod p) (ord : orderOf r=5) (h : Vertex p) :
    cross r h.1 (h.2-1) ≠ cross r h.1 (h.2+1) := by
  intro eqv
  have he := simple_ports r ord (h.1,h.2-1) (h.1,h.2+1) rfl eqv
  exact (show ∀ i : Fin 5, i-1≠i+1 by decide) h.2 (congrArg Prod.snd he)

theorem unique_target_port (r : ZMod p) (ord : orderOf r=5) (h : Vertex p) (C : Block p)
    (off : C≠h.1) {i j : Fin 5} (hi : adj r (mate r (C,i)) h=true)
    (hj : adj r (mate r (C,j)) h=true) : i=j := by
  have fresh (s : Fin 5) : (C,s)≠h := fun eqv => off (congrArg Prod.fst eqv)
  obtain ⟨_,ic⟩ := (departure_sees_hole_iff r h C i (fresh i)).mp hi
  obtain ⟨_,jc⟩ := (departure_sees_hole_iff r h C j (fresh j)).mp hj
  exact congrArg Prod.snd (simple_ports r ord (h.1,i) (h.1,j) rfl (ic.symm.trans jc))

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.saturated_target_ports
#print axioms CubicTrap.HaarPentagon.unique_target_port
