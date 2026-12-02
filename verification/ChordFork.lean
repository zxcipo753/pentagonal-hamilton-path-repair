import SwitchCatalogue

namespace CubicTrap.SwitchGeometry
open Posa PosaExchange SharpRepair Alternating ExchangeGeometry RootMoves PentagonFactor
open private pivot_used from SwitchSimulation

variable {α : Type} {e : α → α → Bool}

/-- Alternating difference for a rooted exchange, read from its old tip z. -/
structure Fork (p q : List α) (z a b c y : α) where
  common : Multiset (Sym2 α)
  distinct : [z,a,b,c,y].Nodup
  oldEdges : edges p = common + ({s(a,b)}+{s(c,y)})
  newEdges : edges q = common + ({s(z,a)}+{s(b,c)})

theorem Fork.chords_unused {p q : List α} {z a b c y : α}
    (f : Fork p q z a b c y) (nd : q.Nodup) :
    ¬Uses p z a ∧ ¬Uses p b c := by
  have ds := f.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at ds
  have distinct := edges_nodup nd
  rw [f.newEdges] at distinct
  have outside {w} (win : w∈({s(z,a)}+{s(b,c)} : Multiset (Sym2 α))) : w∉f.common :=
    fun inside => Multiset.disjoint_left.mp (Multiset.nodup_add.mp distinct).2.2 inside win
  have x := outside (show s(z,a)∈({s(z,a)}+{s(b,c)} : Multiset (Sym2 α)) by simp)
  have w := outside (show s(b,c)∈({s(z,a)}+{s(b,c)} : Multiset (Sym2 α)) by simp)
  simp [Uses,f.oldEdges,Sym2.eq_iff,x,w]
  tauto

/-- Deleting the successor at the first pivot makes the entire exchange a
pair of ordinary rotations, always with the same end fixed. -/
theorem Fork.forward {p q t : List α} {r z a b c y : α} (f : Fork p q z a b c y)
    (nd : p.Nodup) (pm : p.Perm q) (head : p.head?=some r) (qh : q.head?=some r)
    (ql : q.getLast?=some y) (piv : Pivot e p z a b t) (bc : e b c=true) :
    Rotations e 2 p q := by
  classical
  have ds := f.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at ds
  have reach : Rooted e p t := .tail .refl piv.move
  have same := reach_perm reach.reach
  have bal : edges t + {s(b,c)} = edges q + {s(y,c)} := by
    ext u
    have orig := congrArg (Multiset.count u) piv.balance
    rw [f.oldEdges] at orig
    rw [f.newEdges]
    simp only [Multiset.count_add,Sym2.eq_swap] at orig ⊢
    omega
  have step := single_root_move (same.nodup_iff.mpr nd) (same.trans pm)
    (reach.head.trans (head.trans qh.symm)) piv.last ql ds.2.2.1.2 bal bc
  exact .right (.right .start piv.move) step

/-- For a fixed first chord, the deleted neighbour of its pivot is determined
in every exchange which escapes the two-ended rotation component. -/
theorem unique_second {p q t : List α} {r z a b c y b' c' y' : α}
    (f : Fork p q z a b c y) (g : Fork p t z a b' c' y')
    (sym : ∀ u v, e u v=true → e v u=true) (sub : Subcubic e)
    (nd : p.Nodup) (pq : p.Perm q) (pt : p.Perm t)
    (lp : p.Chain' (fun u v => e u v=true)) (lq : q.Chain' (fun u v => e u v=true))
    (lt : t.Chain' (fun u v => e u v=true))
    (ph : p.head?=some r) (pz : p.getLast?=some z)
    (qh : q.head?=some r) (qy : q.getLast?=some y) (th : t.head?=some r) (ty : t.getLast?=some y')
    (outQ : ¬∃ n, UpTo e n p q) (outT : ¬∃ n, UpTo e n p t) : b=b' := by
  have used : Uses p a b := by simp [Uses,f.oldEdges]
  have used' : Uses p a b' := by simp [Uses,g.oldEdges]
  have za : e z a=true := uses_legal sym lq (show Uses q z a by simp [Uses,f.newEdges])
  have bz := f.chords_unused (pq.nodup_iff.mp nd)
  have nz : a≠z := by
    have ds := f.distinct
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at ds
    exact Ne.symm ds.1.1
  obtain ⟨d,w,hw⟩ := pivot_at pz (uses_mem used) nz za
  have dw := pivot_used hw
  have noB : d≠b := by
    rintro rfl
    exact outQ ⟨2,.inl (f.forward nd pq ph qh qy hw (uses_legal sym lq (by simp [Uses,f.newEdges])))⟩
  have noB' : d≠b' := by
    rintro rfl
    exact outT ⟨2,.inl (g.forward nd pt ph th ty hw (uses_legal sym lt (by simp [Uses,g.newEdges])))⟩
  have notZ {w} (h : Uses p a w) : z≠w := fun eqv => bz.1 (uses_symm (eqv ▸ h))
  rcases sub a z d b b' (sym _ _ za) (uses_legal sym lp dw)
    (uses_legal sym lp used) (uses_legal sym lp used') with h|h|h|h|h|h
  · exact (notZ dw h).elim
  · exact (notZ used h).elim
  · exact (notZ used' h).elim
  · exact (noB h).elim
  · exact (noB' h).elim
  · exact h

theorem unique_third {p q t : List α} {r z a b c y c' y' : α}
    (f : Fork p q z a b c y) (g : Fork p t z a b c' y')
    (sym : ∀ u v, e u v=true → e v u=true) (sub : Subcubic e)
    (nd : p.Nodup) (pq : p.Perm q) (pt : p.Perm t)
    (lp : p.Chain' (fun u v => e u v=true)) (lq : q.Chain' (fun u v => e u v=true))
    (lt : t.Chain' (fun u v => e u v=true)) (ph : p.head?=some r)
    (pz : p.getLast?=some z) (nr : b≠r) : c=c' := by
  have ds := f.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at ds
  obtain ⟨u,v,uv,bu,bv⟩ := interior_two nd (uses_mem_right (show Uses p a b by simp [Uses,f.oldEdges]))
    (by simpa [ph] using nr.symm) (by simpa [pz] using ds.1.2.1)
  have cFree := (f.chords_unused (pq.nodup_iff.mp nd)).2
  have c'Free := (g.chords_unused (pt.nodup_iff.mp nd)).2
  have no {w s : α} (use : Uses p b w) (free : ¬Uses p b s) : w≠s := fun h => free (h ▸ use)
  rcases sub b u v c c' (uses_legal sym lp bu) (uses_legal sym lp bv)
    (uses_legal sym lq (by simp [Uses,f.newEdges])) (uses_legal sym lt (by simp [Uses,g.newEdges]))
    with h|h|h|h|h|h
  · exact (uv h).elim
  · exact (no bu cFree h).elim
  · exact (no bu c'Free h).elim
  · exact (no bv cFree h).elim
  · exact (no bv c'Free h).elim
  · exact h

end CubicTrap.SwitchGeometry
#print axioms CubicTrap.SwitchGeometry.unique_second
#print axioms CubicTrap.SwitchGeometry.unique_third
