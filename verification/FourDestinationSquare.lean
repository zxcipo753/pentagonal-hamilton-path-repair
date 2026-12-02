import SparseMantel

namespace CubicTrap.HaarPentagon.FourDestinations
open PentagonFactor PentagonFactor.ShieldPort Posa PosaExchange SharpRepair Alternating PentEscape

private def first (k : Fin 6) : Fin 4 := ![0,0,0,1,1,2] k
private def last (k : Fin 6) : Fin 4 := ![1,2,3,2,3,3] k
private def Ends (k : Fin 6) (i j : Fin 4) : Prop :=
  (first k=i ∧ last k=j) ∨ (first k=j ∧ last k=i)

private instance (k : Fin 6) (i j : Fin 4) : Decidable (Ends k i j) := by unfold Ends; infer_instance
private def Has (S : Finset (Fin 6)) (i j : Fin 4) : Prop := ∃k∈S, Ends k i j
private instance (S : Finset (Fin 6)) (i j : Fin 4) : Decidable (Has S i j) := by unfold Has; infer_instance

private theorem code_pair : ∀i j : Fin 4,i≠j → ∃k : Fin 6,Ends k i j := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
private theorem square_table : ∀S : Finset (Fin 6), S.card=4 →
    (∀i j k : Fin 4,Has S i j → Has S j k → Has S k i → False) →
    ∀a : Fin 4,∃v : Fin 4 → Fin 4,v 0=a ∧ Function.Injective v ∧ ∀j,Has S (v j) (v (j+1)) := by
  decide +kernel

set_option maxHeartbeats 1400000 in
/-- Four distinct sparse pairs on four nonsparse blocks form a square of
destinations based at any prescribed nonsparse block. The sparse sources
subdivide its four edges. -/
theorem sparse_destination_square {p : ℕ} [Fact p.Prime] (r : ZMod p) (ord : orderOf r=5)
    (no11 : p≠11) (no31 : p≠31) {f a : Vertex p} {A : List (Vertex p)}
    (nd : A.Nodup) (law : EdgeChain (adj r) A) (long : 2≤A.length)
    (absent : mate r f∉A) (stuck : ¬UsableGrowth (frame r) f A) (root : A.head?=some a) :
    let S := shieldBlocks (frame r) f A
    let sp := SparseTerminal (frame r) f A a
    let C := S ∩ {v | sp v}
    let D := S \ {v | sp v}
    C.ncard=4 → D.ncard=4 → ∀ F∈D,
      ∃ (d c : Fin 4 → Block p), Function.Injective d ∧ Function.Injective c ∧ d 0=F ∧
        (∀j,d j∈D) ∧ (∀j,c j∈C) ∧ ∀j,FarDestinations r (c j) {d j,d (j+1)} := by
  classical
  intro S sp C D sc sd F hf
  obtain ⟨assign,unique,good⟩ := sparse_pair_assignment r ord nd law long absent stuck root
  let eqv : D ≃ Fin 4 := Fintype.equivFinOfCardEq (by rw [←Nat.card_eq_fintype_card]; exact sd)
  let vertex (j : Fin 4) := (eqv.symm j).val
  have vinj : Function.Injective vertex := fun _ _ h=>eqv.symm.injective (Subtype.ext h)
  let pair (k : Fin 6) : Finset (Block p) := {vertex (first k),vertex (last k)}
  have codes (b : C) : ∃k,pair k=assign b := by
    obtain ⟨incl,sz⟩ := Finset.mem_powersetCard.mp (good b).1
    obtain ⟨x,y,ne,xy⟩ := Finset.card_eq_two.mp sz
    have xd : x∈D := Set.mem_toFinset.mp (incl (xy ▸ (by simp)))
    have yd : y∈D := Set.mem_toFinset.mp (incl (xy ▸ (by simp)))
    let i := eqv ⟨x,xd⟩
    let j := eqv ⟨y,yd⟩
    have vi : vertex i=x := by simp [vertex,i]
    have vj : vertex j=y := by simp [vertex,j]
    have distinct : i≠j := fun h=>ne (vi.symm.trans ((congrArg vertex h).trans vj))
    obtain ⟨k,matchup⟩ := code_pair i j distinct
    refine ⟨k,?_⟩
    rcases matchup with ⟨l,t⟩|⟨l,t⟩
    · simp only [pair,l,t,vi,vj,xy]
    · simp only [pair,l,t,vj,vi,xy]
      exact Finset.pair_comm _ _
  let code (b : C) := (codes b).choose
  have cert (b : C) : pair (code b)=assign b := (codes b).choose_spec
  have inject : Function.Injective code := fun x y h=>unique ((cert x).symm.trans ((congrArg pair h).trans (cert y)))
  let E := Finset.univ.image code
  have ct : E.card=4 := by dsimp only [E]; rw [Finset.card_image_of_injective _ inject,Finset.card_univ,←Nat.card_eq_fintype_card]; exact sc
  have get {i j : Fin 4} (edge : Has E i j) :
      ∃b : C, assign b={vertex i,vertex j} := by
    obtain ⟨k,hk,orient⟩ := edge
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hk
    refine ⟨b,(cert b).symm.trans ?_⟩
    rcases orient with ⟨l,t⟩|⟨l,t⟩
    · simp [pair,l,t]
    · simp only [pair,l,t]
      exact Finset.pair_comm _ _
  have diff {i j : Fin 4} (edge : Has E i j) : vertex i≠vertex j := by
    obtain ⟨b,hb⟩ := get edge
    have sz := (Finset.mem_powersetCard.mp (good b).1).2
    intro h
    rw [hb,h] at sz
    simp at sz
  have tri : ∀i j k : Fin 4,Has E i j → Has E j k → Has E k i → False := by
    intro i j k ij jk ki
    obtain ⟨x,hx⟩ := get ij
    obtain ⟨y,hy⟩ := get jk
    obtain ⟨z,hz⟩ := get ki
    exact (far_destination_triangle r ord (diff ij) (diff jk) (diff ki)
      (hx ▸ (good x).2) (hy ▸ (good y).2) (hz ▸ (good z).2)).elim no11 no31
  obtain ⟨order,base,oi,edges⟩ := square_table E ct tri (eqv ⟨F,hf⟩)
  let d (j : Fin 4) := vertex (order j)
  let pick (j : Fin 4) := (get (edges j)).choose
  have dest (j : Fin 4) : assign (pick j)={d j,d (j+1)} := (get (edges j)).choose_spec
  have di : Function.Injective d := vinj.comp oi
  have ci : Function.Injective (fun j=>(pick j).val) := by
    intro i j he
    have peq : pick i=pick j := Subtype.ext he
    have pairEq := (dest i).symm.trans ((congrArg assign peq).trans (dest j))
    have left : d i=d j ∨ d i=d (j+1) := by
      have h : d i∈({d i,d (i+1)} : Finset _) := by simp
      simpa only [pairEq,Finset.mem_insert,Finset.mem_singleton] using h
    have right : d (i+1)=d j ∨ d (i+1)=d (j+1) := by
      have h : d (i+1)∈({d i,d (i+1)} : Finset _) := by simp
      simpa only [pairEq,Finset.mem_insert,Finset.mem_singleton] using h
    rcases left with h|h
    · exact di h
    rcases right with k|k
    · exact (show ∀i j : Fin 4,i=j+1 → i+1=j → False by decide) i j (di h) (di k) |>.elim
    · exact (show ∀i j : Fin 4,i=j+1 → i+1=j+1 → False by decide) i j (di h) (di k) |>.elim
  exact ⟨d,fun j=>(pick j).val,di,ci,by simp [d,vertex,base],fun j=>(eqv.symm (order j)).property,
    fun j=>(pick j).property,fun j=>dest j ▸ (good (pick j)).2⟩

end CubicTrap.HaarPentagon.FourDestinations
#print axioms CubicTrap.HaarPentagon.FourDestinations.sparse_destination_square
