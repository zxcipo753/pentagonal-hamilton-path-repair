import OrderedBlockChunks
import HaarFamily

namespace CubicTrap.HaarPentagon
open PentagonFactor PentagonFactor.ShieldPort Posa PosaExchange Alternating SharpRepair
variable {p : ℕ}

/-- Split a physical circuit into nonempty, constant-block rows. Every
transition in the indexed circuit comes from one actual matching port,
the last port of its source row and the first port of its target row. -/
theorem physical_cycle_ports (r : ZMod p) (v : Fin 26 → Block p) (inj : Function.Injective v)
    (X : Fin 26 → List (Vertex p)) (inh : ∀j,X j≠[]) (row : ∀j,∀a∈X j,a.1=v j)
    (law : EdgeChain (adj r) (List.ofFn X).flatten)
    (back : ∀x∈(X 25).getLast?,∀y∈(X 0).head?,adj r x y=true) :
    ∃d : Fin 26 → Fin 5, (∀j,cross r (v j) (d j)=v (j+1)) ∧
      (∀j,(X j).getLast?=some (v j,d j)) ∧ (∀j,(X (j+1)).head?=some (v (j+1),d j)) ∧
      (∀j, EdgeChain (adj r) (X j)) := by
  have no : [] ∉ List.ofFn X := by
    intro h
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
    exact inh i hi
  obtain ⟨laws,steps⟩ := (List.chain'_flatten no).mp law
  have turn (j : Fin 26) : ∀x∈(X j).getLast?,∀y∈(X (j+1)).head?,adj r x y=true := by
    by_cases endSite : j=25
    · subst j
      exact back
    · have hj : j.val<25 := by have := j.isLt; by_contra! neg; exact endSite (Fin.ext (by omega))
      have next : (j+1).val=j.val+1 := Fin.val_add_one_of_lt hj
      have st := List.chain'_iff_get.mp steps j.val (by simpa using hj)
      simp only [List.get_ofFn] at st
      let b : Fin 26 := ⟨j.val+1,by omega⟩
      change ∀x∈(X j).getLast?,∀y∈(X b).head?,adj r x y=true at st
      have eqv : b=j+1 := Fin.ext next.symm
      rwa [eqv] at st
  let lastV (j : Fin 26) := (X j).getLast (inh j)
  let firstV (j : Fin 26) := (X j).head (inh j)
  have lv (j) : (X j).getLast?=some (lastV j) := List.getLast?_eq_getLast (inh j)
  have fv (j) : (X j).head?=some (firstV j) := by cases hh : X j with
    | nil => exact (inh j hh).elim
    | cons x t => simp [firstV,hh]
  have lb (j) : (lastV j).1=v j := row j _ (List.mem_of_getLast? (lv j))
  have fb (j) : (firstV j).1=v j := row j _ (List.mem_of_mem_head? (Option.mem_def.mpr (fv j)))
  have matchV (j) : firstV (j+1)=mate r (lastV j) := by
    have hit := turn j (lastV j) (lv j) (firstV (j+1)) (fv (j+1))
    apply ((graph_adj r _ _).mp hit).resolve_right
    intro inside
    have eqv := (lb j).symm.trans (inside.1.trans (fb (j+1)))
    exact (by decide : ∀j : Fin 26,j≠j+1) j (inj eqv)
  refine ⟨fun j=>(lastV j).2,?_,?_,?_,fun j=>laws _ (List.mem_ofFn.mpr ⟨j,rfl⟩)⟩
  · intro j
    have equal := congrArg Prod.fst (matchV j)
    change (firstV (j+1)).1=cross r (lastV j).1 (lastV j).2 at equal
    rw [lb,fb] at equal
    exact equal.symm
  · intro j
    rw [lv,←lb]
  · intro j
    rw [fv]
    have co : (firstV (j+1)).2=(lastV j).2 := by
      have projected := congrArg (fun x : Vertex p=>x.2) (matchV j)
      exact projected
    exact congrArg some (Prod.ext (fb _) co)

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.physical_cycle_ports
