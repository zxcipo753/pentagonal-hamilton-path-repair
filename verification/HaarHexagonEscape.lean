import HaarCircuitGeometry
import HaarSquarePrime
import ShieldPacking
namespace CubicTrap.HaarPentagon
open PentagonFactor Posa PosaExchange Alternating SharpRepair PentEscape
variable {p : ℕ} [Fact p.Prime]

/-- In a square-free prime Haar quotient every hexagon is induced: the
bipartition rules out distance-two chords and a diameter gives a square. -/
theorem hexagon_induced (r : ZMod p) (ord : orderOf r=5) (not11 : p≠11)
    (b : Fin 6 → Block p) (distinct : Function.Injective b) (c : Fin 6 → Fin 5)
    (step : ∀t, cross r (b t) (c t)=b (t+1)) (t j : Fin 6)
    (edge : (frame r).quotientGraph.Adj (b t) (b j)) : j=t+1 ∨ j=t+5 := by
  obtain ⟨⟨v,z⟩,loc,dst⟩ := edge
  change v=b t at loc
  subst v
  change cross r (b t) z=b j at dst
  have f1 : ∀k : Fin 6, k+1+1=k+2 := by decide
  have f2 : ∀k : Fin 6, k+2+1=k+3 := by decide
  have f3 : ∀k : Fin 6, k+2+2=k+4 := by decide
  have ne2 : ∀k : Fin 6, k≠k+2 := by decide
  have s0 := step t
  have s1 := step (t+1)
  rw [f1] at s1
  have s2 := step (t+2)
  rw [f2] at s2
  have side (i : Fin 6) : (b (i+1)).1= !(b i).1 := by
    simpa only [cross] using (congrArg Prod.fst (step i)).symm
  have two (i : Fin 6) : (b (i+2)).1=(b i).1 := by
    rw [←f1,side,side,Bool.not_not]
  have four : (b (t+4)).1=(b t).1 := by rw [←f3,two,two]
  have opp : (b t).1≠(b j).1 := by
    intro he
    have ch := congrArg Prod.fst dst
    change (!(b t).1)=(b j).1 at ch
    rw [←he] at ch
    exact (show ∀s:Bool, (!s)≠s by decide) _ ch
  have nx : j≠t := fun eqv => opp (eqv ▸ rfl)
  have n2 : j≠t+2 := fun eqv => opp (eqv ▸ (two t).symm)
  have n4 : j≠t+4 := fun eqv => opp (eqv ▸ four.symm)
  have n3 : j≠t+3 := by
    intro hit
    rw [hit] at dst
    have back : cross r (b (t+3)) z=b t := by rw [←dst,cross_invol]
    have nb : c (t+1)≠c (t+2) := by
      intro eqv
      have h:=s2
      rw [←s1,←eqv,cross_invol] at h
      exact (ne2 (t+1)) (by simpa only [add_assoc] using distinct h)
    have nz : c (t+2)≠z := by
      intro eqv
      have h:=back
      rw [←s2,←eqv,cross_invol] at h
      exact ne2 t (distinct h).symm
    exact not11 (square_forces_eleven r ord (b t) (c t) (c (t+1)) (c (t+2)) z nb nz
      (by rw [s0,s1,s2,back]))
  exact (show ∀i k:Fin 6, k≠i → k≠i+2 → k≠i+3 → k≠i+4 → k=i+1 ∨ k=i+5 by decide)
    t j nx n2 n3 n4

/-- A static one-cycle test for a rooted arm. Outside four exceptional
primes, an allowed component consisting of a hexagon with pendant trees
forces a usable contact, a protected exit, or two opposite full pentagons.
The starting endpoint may belong to a pendant tree. -/
theorem unicyclic_hexagon_alternative (r : ZMod p) (ord : orderOf r=5)
    (exc : p≠11 ∧ p≠31 ∧ p≠41 ∧ p≠61)
    (b : Fin 6 → Block p) (distinct : Function.Injective b) (c : Fin 6 → Fin 5)
    (step : ∀t, cross r (b t) (c t)=b (t+1)) (W : Set (Block p)) (incl : Set.range b ⊆ W)
    (depth : Block p → ℕ) (root : ∀t, depth (b t)=0)
    (pos : ∀i∈W, i∉Set.range b → 0<depth i)
    (parent : ∀i∈W, i∉Set.range b → ∀j∈W, ∀k∈W, (frame r).quotientGraph.Adj i j →
      (frame r).quotientGraph.Adj i k → depth j≤depth i → depth k≤depth i → j=k)
    (f : Vertex p) (left : f.1∉W) (right : (mate r f).1∉W) (P : List (Vertex p))
    (nd : P.Nodup) (leg : EdgeChain (adj r) P) (long : 2≤P.length) (safe : ¬Uses P f (mate r f)) :
    UsableGrowth (frame r) f P ∨
    (∃Q y, ShieldRoot (frame r) f P Q ∧ Q.getLast?=some y ∧ y.1∉W) ∨
    (∃y : Vertex p, P.getLast?=some y ∧ y.1∈Set.range b) ∧
    (∃t : Fin 6, b t≠b (t+3) ∧ (∀j:Fin 5, (b t,j)∈P) ∧ (∀j:Fin 5,(b (t+3),j)∈P)) := by
  classical
  by_cases no : UsableGrowth (frame r) f P
  · exact .inl no
  right
  by_cases exit : ∃Q y, ShieldRoot (frame r) f P Q ∧ Q.getLast?=some y ∧ y.1∉W
  · exact .inl exit
  right
  have cover : shieldBlocks (frame r) f P ⊆ W := by
    rintro i ⟨Q,y,hq,yl,rfl⟩
    by_contra absent
    exact exit ⟨Q,y,hq,yl,absent⟩
  have core := trim_ranked_branches (simple_ports r ord) depth
    (show ∀i∈Set.range b, depth i=0 by rintro _ ⟨t,rfl⟩; exact root t)
    pos parent left right nd leg long safe no cover
  have detour (t : Fin 6) : cross r (b t) (c (t+5))=b (t+5) := by
    have ce := step (t+5)
    rw [(show ∀i:Fin 6, i+5+1=i by decide) t] at ce
    rw [←ce,cross_invol]
  have narrow (t : Fin 6) : NarrowPort (frame r) f P (b t,c t) := by
    have inside := incl (show b t∈Set.range b from ⟨t,rfl⟩)
    apply narrowPort_of_two_neighbours (u:=(b t,c t)) (v:=(b t,c (t+5))) (simple_ports r ord) core rfl
      (fun (h : f.1=b t) => left (h.symm ▸ inside))
      (fun (h : (mate r f).1=b t) => right (h.symm ▸ inside))
    rintro i ⟨j,rfl⟩ edge
    have opts := hexagon_induced r ord exc.1 b distinct c step t j edge
    change b j=cross r (b t) (c t) ∨ b j=cross r (b t) (c (t+5))
    rw [step,detour]
    exact opts.imp (congrArg b) (congrArg b)
  have ne : P≠[] := by rintro rfl; simp at long
  obtain ⟨i,ih⟩ := core (show (P.getLast ne).1∈shieldBlocks (frame r) f P from
    ⟨P,_,.refl,List.getLast?_eq_getLast ne,rfl⟩)
  have first : b i∈shieldBlocks (frame r) f P :=
    ⟨P,_,.refl,List.getLast?_eq_getLast ne,ih.symm⟩
  -- Relabel the cycle so that the starting attainable block has index zero.
  let b' := fun t : Fin 6 => b (i+t)
  let c' := fun t : Fin 6 => c (i+t)
  have di : Function.Injective b' := fun _ _ h => add_left_cancel (distinct h)
  have st (t : Fin 6) : cross r (b' t) (c' t)=b' (t+1) := by
    simpa only [b',c',add_assoc] using step (i+t)
  obtain ⟨t,distinct',one,two⟩ := prime_hexagon_full_opposites r ord exc b' di c' st f P
    (fun t => narrow (i+t)) (by simpa [b'] using first) nd leg long safe no
  refine ⟨⟨_,List.getLast?_eq_getLast ne,i,ih⟩,?_⟩
  exact ⟨i+t,by simpa [b',add_assoc] using distinct',one,by simpa [b',add_assoc] using two⟩

/-- Take the allowed region to contain the original arm's dense nontarget
blocks (and its nontarget root). A protected exit then gives an actual
target visit, unless a usable exterior contact was already possible. -/
theorem target_or_full_opposite (r : ZMod p) (ord : orderOf r=5)
    (exc : p≠11 ∧ p≠31 ∧ p≠41 ∧ p≠61)
    (b : Fin 6 → Block p) (distinct : Function.Injective b) (c : Fin 6 → Fin 5)
    (step : ∀t, cross r (b t) (c t)=b (t+1)) (W D : Set (Block p)) (incl : Set.range b ⊆ W)
    (depth : Block p → ℕ) (root : ∀t, depth (b t)=0)
    (pos : ∀i∈W, i∉Set.range b → 0<depth i)
    (parent : ∀i∈W, i∉Set.range b → ∀j∈W, ∀k∈W, (frame r).quotientGraph.Adj i j →
      (frame r).quotientGraph.Adj i k → depth j≤depth i → depth k≤depth i → j=k)
    (f : Vertex p) (left : f.1∉W) (right : (mate r f).1∉W) (P : List (Vertex p)) (u : Vertex p)
    (head : P.head?=some u) (eligible : denseComplement (frame r) P u D ⊆ W)
    (nd : P.Nodup) (leg : EdgeChain (adj r) P) (long : 2≤P.length) (safe : ¬Uses P f (mate r f)) :
    ArmArrival (frame r) f P D ∨
    (∃y : Vertex p, P.getLast?=some y ∧ y.1∈Set.range b) ∧
    (∃t : Fin 6, b t≠b (t+3) ∧ (∀j:Fin 5, (b t,j)∈P) ∧ (∀j:Fin 5,(b (t+3),j)∈P)) := by
  classical
  by_cases hit : ArmArrival (frame r) f P D
  · exact .inl hit
  right
  rcases unicyclic_hexagon_alternative r ord exc b distinct c step W incl depth root pos parent
    f left right P nd leg long safe with growth|⟨Q,y,arr,last,out⟩|ok
  · exact (hit (.inl growth)).elim
  · have access : y.1∈shieldBlocks (frame r) f P := ⟨Q,y,arr,last,rfl⟩
    have den : y.1∈denseComplement (frame r) P u D :=
      ⟨or_iff_not_imp_left.mpr (fun diff => usable_four_in_trapped_block (frame r) head nd leg
        (fun h => hit (.inl h)) access diff),fun inD => hit (.inr ⟨_,access,inD⟩)⟩
    exact (out (eligible den)).elim
  · exact ok

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.hexagon_induced
#print axioms CubicTrap.HaarPentagon.unicyclic_hexagon_alternative

#print axioms CubicTrap.HaarPentagon.target_or_full_opposite
