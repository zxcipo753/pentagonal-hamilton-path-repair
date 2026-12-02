import EightExcluded
import HexagonExterior

namespace CubicTrap.HaarPentagon
open PentagonFactor PentagonFactor.ShieldPort PentagonFactor.CycleFlow Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.PentagonFactor.CrossedContacts.girth_le_walk CubicTrap.PentagonFactor.CrossedContacts.shortest_edges from LongTailEquality
open private CubicTrap.HaarPentagon.even_closed from FirstContactQuotientDistance
open private CubicTrap.PentagonFactor.hop_has_two CubicTrap.PentagonFactor.chosen_hop CubicTrap.PentagonFactor.hop_data
  CubicTrap.PentagonFactor.Hop CubicTrap.PentagonFactor.shield_lift_missing from SquareRouteDisagreement
variable {p : ℕ} [Fact p.Prime]

/-- At least one actual crossing is available after quiet preparation even at the protected block. -/
private theorem one_hop {α ι : Type} {e : α → α → Bool} (g : Frame α ι e) {A Q : List α} {f z : α}
    (nd : A.Nodup) (law : EdgeChain e A) (long : 2≤A.length) (absent : g.mate f∉A)
    (stuck : ¬UsableGrowth g f A) (run : ShieldRoot g f A Q) (tip : Q.getLast?=some z) :
    ∃u U,CubicTrap.PentagonFactor.Hop g Q U u := by
  have pm := reach_perm run.ordinary.reach
  have legal := reach_path g.symm law run.ordinary.reach
  have localN {V : List α} {y} (rv : Rooted e A V) (tv : V.getLast?=some y) (x) (ed : e y x=true) :
      x∈V ∨ y=f ∧ x=g.mate f := by
    by_cases mem : x∈V
    · exact Or.inl mem
    have shieldEq : s(y,x)=s(f,g.mate f) := Classical.byContradiction (fun diff=>stuck
      ⟨V,y,x,CubicTrap.PentagonFactor.shield_lift_missing absent rv,tv,fun h=>mem ((reach_perm rv.reach).mem_iff.mpr h),ed,diff⟩)
    rcases Sym2.eq_iff.mp shieldEq with h|h
    · exact .inr h
    · exact (absent (h.1 ▸ (reach_perm rv.reach).mem_iff.mp (List.mem_of_getLast? tv))).elim
  rcases two_routes_local g (pm.nodup_iff.mpr nd) legal tip (pm.length_eq ▸ long) with
    ⟨V,y,x,quiet,tv,out,edge⟩|⟨u,_,_,⟨V,U,quiet,cross⟩,_⟩
  · have rv : Rooted e A V := run.ordinary.trans quiet.root
    obtain ⟨rfl,_⟩ := (localN rv tv x edge).resolve_left (fun mem=>out ((reach_perm quiet.root.reach).mem_iff.mp mem))
    have vp := reach_perm rv.reach
    obtain ⟨u,L,U,q,c⟩ := single_missing_departure g (vp.nodup_iff.mpr nd) (reach_path g.symm law rv.reach)
      tv (vp.length_eq ▸ long) (fun m=>absent (vp.mem_iff.mp m))
      (fun _ _ q tv y ed=>localN (rv.trans q.root) tv y ed)
    exact ⟨u,U,L,quiet.trans q,c⟩
  · exact ⟨u,U,V,quiet,cross⟩

/-- Seven attained blocks form a hexagon of ordinary blocks and an extra protected leaf.
Only the site numbered zero can meet the leaf. Its three incident edges all carry physical crossings. -/
theorem seven_attained_geometry (r : ZMod p) (ord : orderOf r=5) (away : p≠11)
    {A : List (Vertex p)} {f a : Vertex p} (nd : A.Nodup) (law : EdgeChain (adj r) A)
    (long : 2≤A.length) (absent : mate r f∉A) (stuck : ¬UsableGrowth (frame r) f A)
    (root : A.head?=some a) :
    let g := frame r
    let S := shieldBlocks g f A
    S.ncard=7 → ∃b : Fin 6 → Block p, Function.Injective b ∧
      (∀j,b j∈S) ∧ (∀j,b j≠g.block f) ∧ (∀j,g.quotientGraph.Adj (b j) (b (j+1))) ∧
      (∀j,j≠0 → ∀v∈S,g.quotientGraph.Adj (b j) v → v=b (j-1) ∨ v=b (j+1)) ∧
      (∀v∈S,g.quotientGraph.Adj (b 0) v → v=b 5 ∨ v=b 1 ∨ v=g.block f) ∧
      g.block f∈S ∧ ¬SparseTerminal g f A a (b 0) := by
  classical
  intro g S seven
  have safe : ¬Uses A f (g.mate f) := fun u=>absent (uses_mem_right u)
  have simple := simple_ports r ord
  have floor : 6≤g.quotientGraph.girth := by simpa [g,away] using contact_quotient_girth_floor r ord
  obtain ⟨a0,w,cy⟩ := (usable_or_quotient_cycle g simple f nd law long safe).resolve_left stuck
  let emb := SimpleGraph.Embedding.induce (G:=g.quotientGraph) S
  let walk := w.map emb.toHom
  have cv : walk.IsCycle := cy.map emb.injective
  have wl : walk.length=w.length := SimpleGraph.Walk.length_map _ _
  have wt : w.support.tail.toFinset.card=w.length := by
    rw [List.toFinset_card_of_nodup cy.support_nodup,List.length_tail,SimpleGraph.Walk.length_support]; omega
  have size : Fintype.card S=7 := by rw [←Nat.card_eq_fintype_card]; exact seven
  have ub := Finset.card_le_univ w.support.tail.toFinset
  change w.support.tail.toFinset.card ≤ Fintype.card S at ub
  have lb := CubicTrap.PentagonFactor.CrossedContacts.girth_le_walk walk cv
  have parity : walk.length%2=0 := (CubicTrap.HaarPentagon.even_closed r walk).resolve_right
    (fun h=>(show ∀v:Bool,v≠ !v by decide) _ h.2) |>.1
  have len : walk.length=6 := by omega
  let C : Set (Block p) := {x | x∈walk.support.tail}
  have inside : C⊆S := by
    intro x hx
    have mapped : x∈w.support.tail.map emb.toHom := by
      simpa only [walk,SimpleGraph.Walk.support_map,List.map_tail] using (show x∈walk.support.tail from hx)
    obtain ⟨x',_,rfl⟩ := List.mem_map.mp mapped
    exact x'.property
  have cardC : C.ncard=6 := by
    rw [Set.ncard_eq_toFinset_card']
    have eqv : C.toFinset = walk.support.tail.toFinset := by ext x; simp [C]
    rw [eqv,List.toFinset_card_of_nodup cv.support_nodup,List.length_tail,SimpleGraph.Walk.length_support,len]
  obtain ⟨leaf,diff⟩ := Set.ncard_eq_one.mp (show (S\C).ncard=1 by
    rw [Set.ncard_diff inside,seven,cardC])
  have leafSC : leaf∈S\C := diff ▸ (Set.mem_singleton _)
  have cover {x} (mem : x∈S) : x∈C ∨ x=leaf := by
    by_cases hc : x∈C
    · exact .inl hc
    · exact .inr (Set.mem_singleton_iff.mp (diff ▸ (show x∈S\C from ⟨mem,hc⟩)))
  let Actual (u : Vertex p) := ∃ Q U,ShieldRoot g f A Q ∧ Cross g Q U u
  have exits {v : Block p} (hit : v∈S) :
      ∃u, g.block u=v ∧ g.block (g.mate u)∈S ∧ Actual u ∧ Actual (g.mate u) := by
    obtain ⟨Q,z,rv,tv,loc⟩ := hit
    obtain ⟨u,U,hop⟩ := one_hop g nd law long absent stuck rv tv
    obtain ⟨src,rr,y,ty,by'⟩ := CubicTrap.PentagonFactor.hop_data absent law rv tv hop
    obtain ⟨V,quiet,cr⟩ := hop
    have rz := CubicTrap.PentagonFactor.shield_lift_missing (g:=g) (f:=f) absent (rv.ordinary.trans quiet.root)
    exact ⟨u,src.trans loc,⟨U,y,rr,ty,by'⟩,⟨V,U,rz,cr⟩,⟨U,V,rr,cr.flip (reach_path g.symm law rz.ordinary.reach)⟩⟩
  obtain ⟨uL,sL,dL,_,revL⟩ := exits leafSC.1
  have edL : g.quotientGraph.Adj leaf (g.block (g.mate uL)) := ⟨uL,sL,rfl⟩
  have meet : g.block (g.mate uL)∈C := (cover dL).resolve_right (fun eqv=>edL.ne eqv.symm)
  obtain ⟨b,inj,b0,on,along,pair,allC⟩ := induced_hexagon_coordinates g.quotientGraph C meet walk cv len
    (fun _=>Iff.rfl) (fun x hx y hy ed=>CubicTrap.PentagonFactor.CrossedContacts.shortest_edges _ walk cv
      (by omega) (List.mem_of_mem_tail hx) hy ed)
  have awayL (j) : b j≠leaf := fun eql=>leafSC.2 (eql ▸ on j)
  have edge0 : g.quotientGraph.Adj (b 0) leaf := b0 ▸ edL.symm
  have unique {i j : Fin 6} := @hexagon_outside_unique _ g.quotientGraph floor b inj along leaf awayL i j
  have single (x) (mem : x∈S) (edge : g.quotientGraph.Adj leaf x) : x=b 0 := by
    obtain ⟨j,rfl⟩ := allC x ((cover mem).resolve_right (fun eqv=>edge.ne eqv.symm))
    exact congrArg b (unique edge.symm edge0)
  have shieldEq : leaf=g.block f := by
    apply Classical.byContradiction
    intro notF
    obtain ⟨Q,z,rv,tv,loc⟩ := leafSC.1
    obtain ⟨u,v,uv,⟨U,first⟩,⟨V,second⟩⟩ := CubicTrap.PentagonFactor.hop_has_two nd law long absent stuck rv tv (fun eqv=>notF (loc.symm.trans eqv))
    obtain ⟨su,ru,y,uy,yb⟩ := CubicTrap.PentagonFactor.hop_data absent law rv tv first
    obtain ⟨sv,rv',t,vt,tb⟩ := CubicTrap.PentagonFactor.hop_data absent law rv tv second
    have du := single _ ⟨U,y,ru,uy,yb⟩ ⟨u,su.trans loc,rfl⟩
    have dv := single _ ⟨V,t,rv',vt,tb⟩ ⟨v,sv.trans loc,rfl⟩
    exact uv (simple u v (su.trans sv.symm) (du.trans dv.symm))
  have ordinary (j) : b j≠g.block f := fun eqv=>awayL j (eqv.trans shieldEq.symm)
  have regular (j) (off : j≠0) (x) (xs : x∈S) (ed : g.quotientGraph.Adj (b j) x) :
      x=b (j-1) ∨ x=b (j+1) := by
    rcases cover xs with inc|rfl
    · exact pair j x inc ed
    · exact (off (unique ed edge0)).elim
  have side (j : Fin 6) (other : Fin 6) (nz : j≠0)
      (choice : ∀x,x=b (j-1) ∨ x=b (j+1) → x=b 0 ∨ x=b other) :
      ∃v,g.block v=b 0 ∧ g.block (g.mate v)=b j ∧ Actual v := by
    obtain ⟨Q,z,rv,tv,loc⟩ := inside (on j)
    obtain ⟨v,U,y,hop,sv,dv,rr,_,_⟩ := CubicTrap.PentagonFactor.chosen_hop simple nd law long absent stuck rv tv
      (fun eqv=>ordinary j (loc.symm.trans eqv)) (fun x xs ed=>choice x (regular j nz x xs (loc ▸ ed)))
    obtain ⟨V,quiet,cross⟩ := hop
    exact ⟨g.mate v,dv,by rw [g.invol,sv,loc],U,V,rr,cross.flip (reach_path g.symm law (Rooted.reach (rv.ordinary.trans quiet.root)))⟩
  obtain ⟨u1,s1,d1,a1⟩ := side 1 2 (by decide) (fun _ h=>h)
  obtain ⟨u5,s5,d5,a5⟩ := side 5 4 (by decide) (fun _ h=>h.symm)
  have s0 : g.block (g.mate uL)=b 0 := b0.symm
  have d0 : g.block (g.mate (g.mate uL))=leaf := by rw [g.invol,sL]
  have notSparse : ¬SparseTerminal g f A a (b 0) := by
    intro sp
    have far {u v : Vertex p} (su : g.block u=b 0) (sv : g.block v=b 0) (au : Actual u) (av : Actual v)
        (ne : g.block (g.mate u)≠g.block (g.mate v)) :
        u.2≠v.2 ∧ v.2≠u.2+1 ∧ u.2≠v.2+1 := by
      obtain ⟨Q,U,run,c⟩ := au
      obtain ⟨V,T,rr,d⟩ := av
      have diff : u≠v := fun eqv=>ne (congrArg (fun w=>g.block (g.mate w)) eqv)
      exact ⟨fun eqv=>diff (Prod.ext (su.trans sv.symm) eqv),sparse_two_cross_far g nd law safe stuck root run rr c d
        (su.trans sv.symm) diff (su ▸ sp)⟩
    have h15 := far s1 s5 a1 a5 (by rw [d1,d5]; exact inj.ne (by decide))
    have h10 := far s1 s0 a1 revL (by rw [d1,d0]; exact awayL 1)
    have h50 := far s5 s0 a5 revL (by rw [d5,d0]; exact awayL 5)
    have max2 : ∀x y z : Fin 5, ¬((x≠y ∧ y≠x+1 ∧ x≠y+1) ∧
        (x≠z ∧ z≠x+1 ∧ x≠z+1) ∧ (y≠z ∧ z≠y+1 ∧ y≠z+1)) := by decide
    exact max2 _ _ _ ⟨h15,h10,h50⟩
  refine ⟨b,inj,fun j=>inside (on j),ordinary,along,regular,?_,shieldEq ▸ leafSC.1,notSparse⟩
  intro v vs adj
  rcases cover vs with onC|rfl
  · exact (pair 0 v onC adj).imp_right Or.inl
  · exact .inr (.inr shieldEq)

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.seven_attained_geometry
