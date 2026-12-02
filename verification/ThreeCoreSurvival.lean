import SwitchArrival
import PentTruncation
namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape
open private DoubleNbr one_leaf_cycle from ShieldCycle
variable {ι α : Type} {e : α → α → Bool}

/-- The indicated region has induced minimum degree at least three. -/
def ThreeCore (H : SimpleGraph ι) (S : Set ι) : Prop :=
  ∀b∈S, ∃N : Fin 3 ↪ ι, ∀j, N j∈S ∧ H.Adj b (N j)

private theorem two_after_skip {H : SimpleGraph ι} {S : Set ι} (core : ThreeCore H S)
    (i : ι) (w : {b // b∈S ∧ b≠i}) :
    DoubleNbr (H.induce {b | b∈S ∧ b≠i}) w := by
  obtain ⟨N,rows⟩ := core w.val w.property.1
  have pick (a b : Fin 3) (ab : a≠b) (na : N a≠i) (nb : N b≠i) :
      DoubleNbr (H.induce {b | b∈S ∧ b≠i}) w := by
    refine ⟨⟨N a,(rows a).1,na⟩,⟨N b,(rows b).1,nb⟩,?_,(rows a).2,(rows b).2⟩
    exact fun eqv => ab (N.injective (congrArg Subtype.val eqv))
  by_cases a : N 0=i
  · exact pick 1 2 (by decide) (fun eqv => (by decide : (1:Fin 3)≠0) (N.injective (eqv.trans a.symm)))
      (fun eqv => (by decide : (2:Fin 3)≠0) (N.injective (eqv.trans a.symm)))
  by_cases b : N 1=i
  · exact pick 0 2 (by decide) a (fun eqv => (by decide : (2:Fin 3)≠1) (N.injective (eqv.trans b.symm)))
  exact pick 0 1 (by decide) a b

/-- All distinct pairs in a minimum-degree-three region survive every
quotient phase if the target accepts none of those distinct pairs. -/
theorem three_core_survives [Finite ι] (H : SimpleGraph ι) (K S : Set ι) (T : ι → ι → Prop)
    (dense : S⊆K) (core : ThreeCore H S)
    (avoid : ∀i∈S,∀j∈S,i≠j → ¬T i j) (n : ℕ) :
    ∀i∈S,∀j∈S,i≠j → survivesPhases H K T n i j := by
  classical
  induction n with
  | zero => exact avoid
  | succ n ih =>
    intro i hi j hj diff
    let U : Set ι := {b | b∈S ∧ b≠i}
    let W : Set ι := {z | (z=i ∨ z∈K) ∧ survivesPhases H K T n z i}
    have inc : U⊆W := fun z hz => ⟨.inr (dense hz.1),ih z hz.1 i hi hz.2⟩
    let base : U := ⟨j,hj,diff.symm⟩
    have nbr (w : U) := two_after_skip core i w
    obtain ⟨v,reach,c,cy⟩ := one_leaf_cycle (H.induce U) base (fun w => by
      obtain ⟨u,_,_,adj,_⟩:=nbr w;exact ⟨u,adj⟩) (fun w _ bad _ => (bad (nbr w)).elim)
    let emb:=H.induceHomOfLE inc
    exact ⟨avoid i hi j hj diff,inc base.property,emb v,reach.map emb.toHom,
      c.map emb.toHom,cy.map emb.injective⟩

private theorem all_ports_dense (g : Frame α ι e) {P : List α} {h : α}
    (span : ∀v,v∈P ↔ v≠h) (b : ι) : FourIn g P b := by
  let skip:=(g.coord h).2
  let pos : Fin 4 ↪ Fin 5 := skip.succAboveEmb
  let atPort : Fin 4 → α := fun i => g.coord.symm (b,pos i)
  have inj : Function.Injective atPort := fun i j eqv =>
    pos.injective (congrArg Prod.snd (g.coord.symm.injective eqv))
  refine ⟨⟨atPort,inj⟩,fun i => ⟨(span _).mpr ?_,?_⟩⟩
  · intro eqv
    have xy := congrArg (fun v => (g.coord v).2) eqv
    change (g.coord (g.coord.symm (b,skip.succAbove i))).2=skip at xy
    rw [Equiv.apply_symm_apply] at xy
    exact Fin.succAbove_ne skip i xy
  · simp [atPort,Frame.block]

private theorem all_blocks_core (g : Frame α ι e) (simple : g.simplePorts) :
    ThreeCore g.quotientGraph Set.univ := by
  intro b _
  let pick : Fin 3 → α := fun i => g.coord.symm (b,(i.castLE (by decide : 3≤5)))
  have row i : g.block (pick i)=b := by simp [pick,Frame.block]
  let move : Fin 3 → ι:=fun i => g.block (g.mate (pick i))
  have inj : Function.Injective move := by
    intro i j eqv
    have same:=simple (pick i) (pick j) ((row i).trans (row j).symm) eqv
    exact Fin.ext (congrArg (fun z => (g.coord z).2.val) same |> (by simpa [pick] using ·))
  exact ⟨⟨move,inj⟩,fun i => ⟨Set.mem_univ _,pick i,row i,rfl⟩⟩

/-- On a full punctured path every block is dense and the simple quotient
has five neighbours per block. A meeting-only target can never eliminate
two distinct initial blocks, at any phase depth. -/
theorem distinct_blocks_survive_puncture [Finite ι] (g : Frame α ι e) (simple : g.simplePorts)
    {P : List α} {h : α} (span : ∀v,v∈P ↔ v≠h) (K : Set ι) (T : ι → ι → Prop)
    (dense : ∀b,FourIn g P b → b∈K) (diagonal : ∀i j,T i j → i=j)
    (i j : ι) (diff : i≠j) (n : ℕ) : survivesPhases g.quotientGraph K T n i j :=
  three_core_survives g.quotientGraph K Set.univ T (fun b _ => dense b (all_ports_dense g span b))
    (all_blocks_core g simple) (fun u _ v _ ne hit => ne (diagonal u v hit)) n i (Set.mem_univ _)
    j (Set.mem_univ _) diff

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.three_core_survives
#print axioms CubicTrap.PentagonFactor.distinct_blocks_survive_puncture
