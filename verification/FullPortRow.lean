import PhysicalCyclePorts
import PentagonRun

namespace CubicTrap.HaarPentagon
open PentagonFactor PentagonFactor.ShieldPort Posa PosaExchange Alternating SharpRepair
open private CubicTrap.PentagonFactor.CycleFlow.list_word from PentagonRun
variable {p : ℕ}

private theorem five_walk (a b c d e : Fin 5) :
    [a,b,c,d,e].Nodup → [a,b,c,d,e].Chain' (fun x y=>y=x+1 ∨ x=y+1) →
    (e=a+1 ∨ a=e+1) ∧ [a,b,c,d,e]=(List.finRange 5).map (fun m=>a+m*(a-e)) := by
  revert a b c d e
  decide +kernel

/-- In a full Haar pentagon the first and last ports of a single row
are neighbours; those two ports determine the entire physical order. -/
theorem full_port_row (r : ZMod p) (b : Block p) (X : List (Vertex p)) (nd : X.Nodup)
    (law : EdgeChain (adj r) X) (row : ∀v∈X,v.1=b) (full : ∀k : Fin 5,(b,k)∈X)
    {a d : Fin 5} (head : X.head?=some (b,a)) (last : X.getLast?=some (b,d)) :
    (d=a+1 ∨ a=d+1) ∧ X=(List.finRange 5).map (fun m=>(b,a+m*(a-d))) := by
  classical
  let W := X.map Prod.snd
  have coords : W.map (fun k=>(b,k))=X := by
    change (X.map Prod.snd).map _=X
    rw [List.map_map]
    conv_rhs => rw [←List.map_id X]
    apply List.map_congr_left
    intro v h
    exact Prod.ext (row v h).symm rfl
  have nw : W.Nodup := List.Nodup.of_map _ (coords ▸ nd)
  have allW : W.toFinset=Finset.univ := by
    ext k
    simp only [List.mem_toFinset,Finset.mem_univ,iff_true]
    exact List.mem_map.mpr ⟨(b,k),full k,rfl⟩
  have len : W.length=5 := by rw [←List.toFinset_card_of_nodup nw,allW]; decide
  have legal : W.Chain' (fun x y=>y=x+1 ∨ x=y+1) := by
    rw [←coords] at law
    apply (List.chain'_map _).mp law |>.imp
    intro u v edge
    rcases (graph_adj r _ _).mp edge with match'|inside
    · exact (cross_ne r b u (congrArg Prod.fst match').symm).elim
    · exact inside.2
  obtain ⟨x,y,z,u,v,form⟩ := CubicTrap.PentagonFactor.CycleFlow.list_word len
  have hd : W.head?=some a := by simp [W,List.head?_map,head]
  have tl : W.getLast?=some d := by simp [W,List.getLast?_map,last]
  rw [form] at hd tl nw legal
  have ea : x=a := Option.some.inj hd
  have ed : v=d := Option.some.inj tl
  subst x v
  obtain ⟨near,word⟩ := five_walk _ _ _ _ _ nw legal
  refine ⟨near,?_⟩
  rw [←coords,form,word,List.map_map]
  rfl

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.full_port_row
