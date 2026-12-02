import PentTruncation
import FiveRings

namespace CubicTrap.PentagonFactor
open CubicTrap.HoleSubdivision.HoleGraph
variable {α ι : Type} {e : α → α → Bool} (g : Frame α ι e)

private theorem edge_cases {x y} (edge : e x y=true) : y=g.mate x ∨ g.block x=g.block y :=
  ((g.adj x y).mp edge).imp_right And.left

/-- A five-cycle in a truncation with simple quotient cannot cross a matching edge. -/
private theorem rim_arc (simple : g.simplePorts) {a b c d t : α}
    (ab : e a b=true) (bc : e b c=true) (cd : e c d=true) (dt : e d t=true) (ta : e t a=true)
    (ac : a≠c) (bt : b≠t) (ct : c≠t) (bc' : b≠c) (at' : a≠t) : g.block a=g.block b := by
  rcases edge_cases g ab with eqb|same
  · subst b
    have Bc : g.block (g.mate a)=g.block c :=
      (edge_cases g bc).resolve_left (by simpa only [g.invol a] using Ne.symm ac)
    have At : g.block a=g.block t :=
      (edge_cases g (g.symm _ _ ta)).resolve_left (Ne.symm bt)
    rcases edge_cases g cd with eqd|Cd
    · subst d
      rcases edge_cases g dt with eqt|Dt
      · exact (ct (by simpa only [g.invol c] using eqt.symm)).elim
      · have same := simple (g.mate a) c Bc (by simpa only [g.invol a] using At.trans Dt.symm)
        exact (bc' same).elim
    · rcases edge_cases g (g.symm _ _ dt) with eqd|Td
      · have same := simple a t At (by rw [←eqd]; exact Bc.trans Cd)
        exact (at' same).elim
      · exact (g.outside a (Bc.trans (Cd.trans (Td.symm.trans At.symm)))).elim
  · exact same

private theorem ring_support (G : SimpleGraph α) (rep : ∀ x y,e x y=true ↔ G.Adj x y)
    (simple : g.simplePorts) {a b c d t} (ring : Ring5 G a b c d t) :
    ({a,b,c,d,t}:Set α)={x | g.block x=g.block a} := by
  classical
  obtain ⟨nd,ab,bc,cd,dt,ta⟩ := ring
  have h₀ := (rep _ _).mpr ab
  have h₁ := (rep _ _).mpr bc
  have h₂ := (rep _ _).mpr cd
  have h₃ := (rep _ _).mpr dt
  have h₄ := (rep _ _).mpr ta
  have ds := nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at ds
  have s₁ := rim_arc g simple h₀ h₁ h₂ h₃ h₄ (by tauto) (by tauto) (by tauto) (by tauto) (by tauto)
  have s₂ := rim_arc g simple h₁ h₂ h₃ h₄ h₀ (by tauto) (by tauto) (by tauto) (by tauto) (by tauto)
  have s₃ := rim_arc g simple h₂ h₃ h₄ h₀ h₁ (by tauto) (by tauto) (by tauto) (by tauto) (by tauto)
  have s₄ := rim_arc g simple h₃ h₄ h₀ h₁ h₂ (by tauto) (by tauto) (by tauto) (by tauto) (by tauto)
  let L := [a,b,c,d,t]
  let S := L.toFinset
  let index (u : α) := (g.coord u).2
  have same {u : α} (mem : u∈S) : g.block u=g.block a := by
    simp only [S,L,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl <;> cc
  have inj : Set.InjOn index S := fun u hu v hv hi =>
    g.coord.injective (Prod.ext ((same hu).trans (same hv).symm) hi)
  have full : S.image index=Finset.univ := Finset.eq_univ_of_card _ (by
    rw [Finset.card_image_of_injOn inj,List.toFinset_card_of_nodup nd]
    rfl)
  ext u
  have mem : u∈({a,b,c,d,t}:Set α) ↔ u∈S := by simp [S,L]
  rw [mem]
  constructor
  · exact same
  · intro block
    obtain ⟨v,hv,eqv⟩ := Finset.mem_image.mp (show index u∈S.image index by simp [full])
    have eqvu : v=u := g.coord.injective (Prod.ext ((same hv).trans (show g.block u=g.block a from block).symm) eqv)
    exact eqvu ▸ hv

theorem frame_unique_pentagon (G : SimpleGraph α) (rep : ∀ x y,e x y=true ↔ G.Adj x y)
    (simple : g.simplePorts) : OnePentagon G := by
  classical
  intro a
  let v (i : Fin 5) := g.coord.symm (g.block a,(g.coord a).2+i)
  have start : v 0=a := by simp [v,Frame.block]
  have inj : Function.Injective v := by
    intro i j h
    exact add_left_cancel (congrArg Prod.snd (g.coord.symm.injective h))
  have edge (i : Fin 5) : G.Adj (v i) (v (i+1)) := by
    apply (rep _ _).mp
    apply (g.adj _ _).mpr
    right
    simp [v,add_assoc]
  have ring : Ring5 G (v 0) (v 1) (v 2) (v 3) (v 4) := by
    refine ⟨?_,edge 0,edge 1,edge 2,edge 3,edge 4⟩
    exact (show ([0,1,2,3,4] : List (Fin 5)).Nodup by decide).map inj
  rw [start] at ring
  refine ⟨{x | g.block x=g.block a},⟨_,_,_,_,ring,(ring_support g G rep simple ring).symm⟩,?_⟩
  rintro S ⟨b,c,d,t,cyc,rfl⟩
  exact ring_support g G rep simple cyc

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.frame_unique_pentagon
