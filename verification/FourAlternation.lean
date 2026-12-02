import HaarStatic

namespace CubicTrap.HaarPentagon
open Posa PosaExchange SharpRepair Alternating
open private CubicTrap.Alternating.peel_uses from LadderDegree
variable {p : ℕ}

/-- Delete the missing port colour from the ordering. -/
def dropF (f : Fin 5) (P : List (Vertex p)) := P.filter (fun v => v.2≠f)

/-- The bipartite colour on the four ports of each suppressed block. -/
def sideBit (f : Fin 5) (v : Vertex p) : Bool :=
  Bool.xor v.1.1 (((v.2-(f+1)).val%2)==1)

private theorem keep {f : Fin 5} {v : Vertex p} (t : List (Vertex p)) (ne : v.2≠f) :
    dropF f (v::t)=v::dropF f t := by simp [dropF,ne]

private theorem omit_port {f : Fin 5} {v : Vertex p} (t : List (Vertex p)) (eqv : v.2=f) :
    dropF f (v::t)=dropF f t := by simp [dropF,eqv]

private theorem rim_bits : ∀(b : Bool) (f x y : Fin 5), x≠f → y≠f →
    (y=x+1 ∨ y=x-1) →
    Bool.xor b (((x-(f+1)).val%2)==1) ≠ Bool.xor b (((y-(f+1)).val%2)==1) := by decide

private theorem hop_bits : ∀(b : Bool) (f : Fin 5),
    Bool.xor b ((((f+1)-(f+1)).val%2)==1) ≠ Bool.xor b ((((f-1)-(f+1)).val%2)==1) := by decide

private theorem adjacent_bits (r : ZMod p) (f : Fin 5) {v w : Vertex p}
    (edge : (graph r).Adj v w) (av : v.2≠f) (aw : w.2≠f) : sideBit f v≠sideBit f w := by
  rcases (moves r v w).mp edge with eqv|eqv|eqv
  · subst w
    change Bool.xor v.1.1 (((v.2-(f+1)).val%2)==1) ≠ Bool.xor (!v.1.1) (((v.2-(f+1)).val%2)==1)
    cases v.1.1 <;> cases ((v.2-(f+1)).val%2==1) <;> decide
  · subst w; exact rim_bits v.1.1 f _ _ av aw (.inl rfl)
  · subst w; exact rim_bits v.1.1 f _ _ av aw (.inr rfl)

private theorem sides_bits (f : Fin 5) {a b c : Vertex p} (bf : b.2=f) (ne : a≠c)
    (one : a=up b ∨ a=down b) (two : c=up b ∨ c=down b) :
    c.2≠f ∧ sideBit f a≠sideBit f c := by
  have up_ne : (up b).2≠f := by change b.2+1≠f; rw [bf]; exact (show ∀x:Fin 5,x+1≠x by decide) _
  have down_ne : (down b).2≠f := by change b.2-1≠f; rw [bf]; exact (show ∀x:Fin 5,x-1≠x by decide) _
  have opp : sideBit f (up b)≠sideBit f (down b) := by
    simpa only [sideBit,up,down,bf] using hop_bits b.1.1 f
  rcases one with rfl|rfl <;> rcases two with rfl|rfl
  · exact (ne rfl).elim
  · exact ⟨down_ne,opp⟩
  · exact ⟨up_ne,opp.symm⟩
  · exact (ne rfl).elim

/-- Whenever colour f is absent from the matching edges of a simple path,
deleting its ports gives an ordering with alternating bipartite colours. -/
theorem filtered_alternates (r : ZMod p) (f : Fin 5) {P : List (Vertex p)} (nd : P.Nodup)
    (legal : P.Chain' (graph r).Adj) (abs : ∀v : Vertex p,v.2=f → ¬Uses P v (mate r v)) :
    (dropF f P).Chain' (fun a b => sideBit f a≠sideBit f b) := by
  induction P with
  | nil => simp [dropF]
  | cons a L ih =>
    cases L with
    | nil =>
      by_cases af : a.2=f
      · simp [dropF,af]
      · simp [dropF,af]
    | cons b t =>
      have ab := (List.chain'_cons.mp legal).1
      have lg := (List.chain'_cons.mp legal).2
      have tl := ih (List.nodup_cons.mp nd).2 lg (fun v vf uv =>
        abs v vf ((CubicTrap.Alternating.peel_uses ..).mpr (.inr uv)))
      by_cases af : a.2=f
      · exact (omit_port _ af).symm ▸ tl
      rw [keep _ af]
      by_cases bf : b.2=f
      · rw [omit_port _ bf] at tl ⊢
        cases t with
        | nil => simp [dropF]
        | cons c t =>
          have bc := (List.chain'_cons.mp lg).1
          have ur : Uses (a::b::c::t) b a := (CubicTrap.Alternating.peel_uses ..).mpr (.inl (.inr ⟨rfl,rfl⟩))
          have vr : Uses (a::b::c::t) b c := (CubicTrap.Alternating.peel_uses ..).mpr (.inr
            ((CubicTrap.Alternating.peel_uses ..).mpr (.inl (.inl ⟨rfl,rfl⟩))))
          have first := ((moves r b a).mp ab.symm).resolve_left (fun he => abs b bf (he ▸ ur))
          have second := ((moves r b c).mp bc).resolve_left (fun he => abs b bf (he ▸ vr))
          have ac : a≠c := fun same => (List.nodup_cons.mp nd).1 (by simp [same])
          obtain ⟨cf,h⟩ := sides_bits f bf ac first second
          rw [keep _ cf] at tl ⊢
          exact List.chain'_cons.mpr ⟨h,tl⟩
      · rw [keep _ bf] at tl ⊢
        exact List.chain'_cons.mpr ⟨adjacent_bits r f ab af bf,tl⟩

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.filtered_alternates
