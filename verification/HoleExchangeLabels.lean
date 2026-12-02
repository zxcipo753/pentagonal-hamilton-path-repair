import HoleFullProtocol

namespace CubicTrap.HoleSubdivision.HoleGraph
open Posa PosaExchange SharpRepair
open private map_budget from HoleFullProtocol
variable {V : Type} {G : SimpleGraph V} {h : V}
open scoped Classical

/-- The original protocol, with tags distinguishing the three neighbours
of the hole from the surviving vertices of the suppressed graph. -/
def TaggedRepair (G : SimpleGraph V) (h : V) (k : ℕ) (p : List (Tag (Old G h) (New G h))) : Prop :=
  ∃ a b, Reach (raw G h) p a ∧ a.Perm b ∧ AtMost k a b ∧
    b.Chain' (fun x y => raw G h x y=true) ∧ exposed (raw G h) b

theorem tag_translation (G : SimpleGraph V) (h : V) {k : ℕ}
    {p : List (Tag (Old G h) (New G h))} (nd : p.Nodup) (span : ∀ t, t∈p)
    (seed : Tag (Old G h) (New G h))
    (unmap : ∀ (t : List (Tag (Old G h) (New G h))) q, Reach (edge G) (t.map (vertex G h)) q →
      ∃ s, Reach (raw G h) t s ∧ s.map (vertex G h)=q)
    (back : ∀ b : List (Tag (Old G h) (New G h)), b.Nodup →
      b.Chain' (fun x y => raw G h x y=true) → (∀ v,v∈b) →
      HamiltonRepair G h (b.map (vertex G h)) → exposed (raw G h) b) :
    ExchangeRepair G h k (p.map (vertex G h)) ↔ TaggedRepair G h k p := by
  classical
  have inv : Function.Injective (vertex G h) := vertex_inj G h
  letI : Nonempty (Tag (Old G h) (New G h)) := ⟨seed⟩
  let get := Function.invFun (vertex G h)
  have read (u : List (Tag (Old G h) (New G h))) : (u.map (vertex G h)).map get=u := by
    have eqv : get ∘ vertex G h=id := (Function.leftInverse_invFun inv).comp_eq_id
    simp [eqv]
  have ok {x y : Tag (Old G h) (New G h)} : raw G h x y=true ↔ G.Adj (vertex G h x) (vertex G h y) :=
    decide_eq_true_iff
  constructor
  · rintro ⟨a,b,run,pm,co,lg,ext⟩
    obtain ⟨s,r,rfl⟩ := unmap _ _ run
    have away : h∉b := fun mem =>
      (List.mem_map.mp (pm.mem_iff.mpr mem)).elim (fun z prop => vertex_ne G h z prop.2)
    obtain ⟨t,rfl⟩ := encode_path G h b away
    have perm : s.Perm t := by simpa only [read] using pm.map get
    have cost : AtMost k s t := by simpa only [read] using map_budget get co
    have legal := (List.chain'_map _).mp lg
    have seq : t.Chain' (fun x y => raw G h x y=true) := legal.imp fun _ _ eqv => ok.mpr eqv
    have all := (reach_perm r).symm.trans perm
    exact ⟨s,t,r,perm,cost,seq,back t (all.nodup_iff.mp nd) seq (fun v => all.mem_iff.mp (span v)) ext⟩
  · rintro ⟨s,t,rs,st,co,leg,ex⟩
    have all := (reach_perm rs).symm.trans st
    exact ⟨_,_,map_run G h rs,st.map _,map_budget _ co,(List.chain'_map _).mpr
      (leg.imp fun _ _ eqv => ok.mp eqv),exposed_repairs G h (all.nodup_iff.mp nd) leg
        (fun v => all.mem_iff.mp (span v)) ex⟩

end CubicTrap.HoleSubdivision.HoleGraph
#print axioms CubicTrap.HoleSubdivision.HoleGraph.tag_translation
