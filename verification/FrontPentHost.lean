import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic

namespace CubicTrap.Pentagon

abbrev V := Fin 5 × Fin 5 × Bool

def mate (v : V) : V := (v.1, v.2.1, !v.2.2)

def neighbours (v : V) : List V :=
  if v.2.2 then [mate v,(v.1 + 1,v.2.1,true),(v.1 - 1,v.2.1,true)]
  else [mate v,(v.1,v.2.1+1,false),(v.1,v.2.1-1,false)]

def adj (u v : V) : Bool := (neighbours u).contains v

def decode (n : ℕ) : V := (↑(n / 10), ↑(n / 2), n%2 == 1)

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

private theorem local_sym : ∀ u, (neighbours u).all (fun v => adj v u) = true := by decide +kernel

def G : SimpleGraph V where
  Adj u v := adj u v = true
  symm := by
    intro u v h
    exact List.all_eq_true.mp (local_sym u) v (List.contains_iff_mem.mp h)
  loopless := by change ∀ u, ¬adj u u = true; decide +kernel

instance : DecidableRel G.Adj := fun _ _ => inferInstanceAs (Decidable (_ = true))

theorem order : Fintype.card V = 50 := by decide

theorem cubic (v : V) : G.degree v = 3 := by
  have eqv : G.neighborFinset v = (neighbours v).toFinset := by
    ext x
    rw [G.mem_neighborFinset,List.mem_toFinset]
    exact List.contains_iff_mem
  have deg : ∀ u : V, (neighbours u).toFinset.card = 3 := by decide +kernel
  simpa only [SimpleGraph.degree,eqv] using deg v

private theorem adj_member {u v : V} : G.Adj u v ↔ v ∈ neighbours u := List.contains_iff_mem

private theorem mate_adj (u : V) : G.Adj u (mate u) := by
  apply adj_member.mpr
  cases u with | mk i t => rcases t with ⟨j,f⟩; cases f <;> simp [neighbours]

private theorem each_fin {P : Fin 5 → Prop} (z : P 0) (succ : ∀ i, P i → P (i+1)) : ∀ i, P i := by
  have p1 := succ 0 z
  have p2 := succ 1 p1
  have p3 := succ 2 p2
  have p4 := succ 3 p3
  intro i
  fin_cases i <;> first | exact z | exact p1 | exact p2 | exact p3 | exact p4

private abbrev origin : V := (0,0,false)

private theorem from_origin (v : V) : G.Reachable origin v := by
  have first : ∀ j : Fin 5, G.Reachable origin (0,j,false) := each_fin .rfl (by
    intro j h
    exact h.trans ((adj_member.mpr (by simp [neighbours,origin]) : G.Adj (0,j,false) (0,j+1,false)).reachable))
  obtain ⟨i,j,f⟩ := v
  have second : ∀ i : Fin 5, G.Reachable origin (i,j,true) := each_fin
    ((first j).trans (mate_adj (0,j,false)).reachable) (by
      intro k h
      exact h.trans ((adj_member.mpr (by simp [neighbours]) : G.Adj (k,j,true) (k+1,j,true)).reachable))
  cases f
  · exact (second i).trans (mate_adj (i,j,true)).reachable
  · exact second i

theorem connected : G.Connected := ⟨fun u v => (from_origin u).symm.trans (from_origin v)⟩

private def translation (i j : Fin 5) : V ≃ V where
  toFun v := (v.1+i,v.2.1+j,v.2.2)
  invFun v := (v.1-i,v.2.1-j,v.2.2)
  left_inv v := by simp
  right_inv v := by simp

private def flip : V ≃ V where
  toFun v := (v.2.1,v.1,!v.2.2)
  invFun v := (v.2.1,v.1,!v.2.2)
  left_inv v := by simp
  right_inv v := by simp

private def ofPerm (f : V ≃ V) (h : ∀ v, (neighbours v).map f = neighbours (f v)) : G ≃g G where
  toEquiv := f
  map_rel_iff' := by
    intro u v
    rw [adj_member, adj_member, ← h]
    exact List.mem_map_of_injective f.injective

private def transIso (i j : Fin 5) : G ≃g G := ofPerm (translation i j) (by
  intro v
  rcases v with ⟨x,y,f⟩
  cases f <;> simp [neighbours,translation,mate,sub_eq_add_neg,add_assoc,add_comm,add_left_comm])

private def flipIso : G ≃g G := ofPerm flip (by
  rintro ⟨x,y,f⟩
  cases f <;> rfl)

private theorem origin_to (v : V) : ∃ f : G ≃g G, f origin = v := by
  rcases v with ⟨x,y,b⟩
  cases b
  · exact ⟨transIso x y,by simp [transIso,ofPerm,translation,origin]⟩
  · exact ⟨flipIso.trans (transIso x y),by simp [transIso,ofPerm,translation,origin,flipIso,flip]⟩

theorem vertex_transitive (u v : V) : ∃ f : G ≃g G, f u = v := by
  obtain ⟨a,ha⟩ := origin_to u
  obtain ⟨b,hb⟩ := origin_to v
  exact ⟨a.symm.trans b,by rw [← ha]; simpa using hb⟩

private def localTest (a : V) : Bool :=
  (neighbours a).all fun b => (neighbours b).all fun c =>
    c == a || (!adj c a && (neighbours c).all (fun d => d == b || !adj d a))

private theorem localTest_ok : ∀ a, localTest a = true := by decide +kernel

private theorem short_paths {a b c : V} (ab : G.Adj a b) (bc : G.Adj b c) (sep : c ≠ a) :
    ¬G.Adj c a ∧ ∀ d, G.Adj c d → d ≠ b → ¬G.Adj d a := by
  have h := List.all_eq_true.mp (localTest_ok a) b (adj_member.mp ab)
  have h' := List.all_eq_true.mp h c (adj_member.mp bc)
  simp only [Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true'] at h'
  obtain ⟨h1,h2⟩ := h'.resolve_left sep
  refine ⟨by change adj c a ≠ true; simp [h1],?_⟩
  intro d cd db
  have h3 := (h2 d (adj_member.mp cd)).resolve_left db
  change adj d a ≠ true
  simp [h3]

private theorem cycle_lower {a : V} (w : G.Walk a a) (cycle : w.IsCycle) : 5 ≤ w.length := by
  have lo := cycle.three_le_length
  by_contra! small
  have ca : w.getVert 2 ≠ w.getVert 0 := by
    intro h
    have bad := cycle.getVert_injOn' (show 2 ≤ w.length-1 by omega) (show 0 ≤ w.length-1 by omega) h
    omega
  have ⟨tri,square⟩ := short_paths (w.adj_getVert_succ (show 0 < w.length by omega))
    (w.adj_getVert_succ (show 1 < w.length by omega)) ca
  by_cases three : w.length = 3
  · apply tri
    have h := w.adj_getVert_succ (show 2 < w.length by omega)
    simpa [← three] using h
  · have four : w.length = 4 := by omega
    have db : w.getVert 3 ≠ w.getVert 1 := by
      intro h
      have bad := cycle.getVert_injOn' (show 3 ≤ w.length - 1 by omega) (show 1 ≤ w.length-1 by omega) h
      omega
    apply square (w.getVert 3) (w.adj_getVert_succ (show 2 < w.length by omega)) db
    have h := w.adj_getVert_succ (show 3 < w.length by omega)
    simpa [← four] using h

private abbrev corner (j : Fin 5) : V := (0,j,false)

private def pentagon : G.Walk (corner 0) (corner 0) :=
  .cons (v := corner 1) (by decide) (.cons (v := corner 2) (by decide)
    (.cons (v := corner 3) (by decide) (.cons (v := corner 4) (by decide) (.cons (by decide) .nil))))

private theorem pentagon_cycle : pentagon.IsCycle := by
  unfold pentagon
  apply (SimpleGraph.Walk.cons_isCycle_iff _ _).mpr
  exact ⟨.mk' (by decide),by decide⟩

theorem girth_five : G.girth = 5 := by
  have lower : (5 : ℕ∞) ≤ G.egirth := SimpleGraph.le_egirth.mpr fun _ w h => by exact_mod_cast cycle_lower w h
  have upper := (SimpleGraph.le_egirth.mp (le_refl G.egirth)) _ _ pentagon_cycle
  have eqv : G.egirth = 5 := le_antisymm upper lower
  simp [SimpleGraph.girth,eqv]

end CubicTrap.Pentagon

#print axioms CubicTrap.Pentagon.girth_five
#print axioms CubicTrap.Pentagon.connected
#print axioms CubicTrap.Pentagon.cubic
#print axioms CubicTrap.Pentagon.vertex_transitive
