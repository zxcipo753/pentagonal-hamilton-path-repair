import PentMatchingMove

namespace CubicTrap.RootMoves
open Posa PosaExchange SharpRepair Alternating PentagonFactor
variable {α : Type} {e : α → α → Bool}

theorem Pivot.deletes_successor {p q : List α} {z x y : α} (nd : p.Nodup)
    (pv : Pivot e p z x y q) (ne : z≠y) : ¬Uses q x y := by
  classical
  have diff : s(x,z) ≠ s(x,y) := by
    intro eqv
    rcases Sym2.eq_iff.mp eqv with h|h
    · exact ne h.2
    · exact ne (h.2.trans h.1)
  have bal := congrArg (Multiset.count s(x,y)) pv.balance
  have lim := Multiset.nodup_iff_count_le_one.mp (edges_nodup nd) s(x,y)
  simp [Multiset.count_add,Multiset.count_singleton,diff,Ne.symm diff] at bal
  intro mem
  have pos := Multiset.count_pos.mpr mem
  omega

/-- For a right rotation, deleting the used edge uv is equivalent to the old
tip being a genuine chord to the first of u,v in path order and rotating at
that vertex. The second vertex becomes the new tip. -/
theorem right_deletes_iff {p q : List α} {u v : α} (nd : p.Nodup) (used : Uses p u v) :
    (q∈rightMoves e p ∧ ¬Uses q u v) ↔
      (∃ z, Pivot e p z u v q ∧ z≠v) ∨ (∃ z, Pivot e p z v u q ∧ z≠u) := by
  constructor
  · rintro ⟨mv,gone⟩
    rw [rightMoves] at mv
    cases last : p.getLast? with
    | none => simp [last] at mv
    | some z =>
      rw [last] at mv
      obtain ⟨l,x,t,hp,arc,hq⟩ := turnsFrom_iff.mp mv
      cases t with
      | nil => exact (gone ((hp.trans hq.symm) ▸ used)).elim
      | cons y t =>
        have pv : Pivot e p z x y q := ⟨last,arc,l,t,hp,hq⟩
        have mem : s(u,v) ∈ edges q + {s(x,y)} :=
          pv.balance ▸ (Multiset.mem_add.mpr (.inl used) : s(u,v)∈edges p+{s(x,z)})
        have eqv := Multiset.mem_singleton.mp ((Multiset.mem_add.mp mem).resolve_left gone)
        have ne : z ≠ y := by
          rintro rfl
          have eqs := add_right_cancel pv.balance
          exact gone (show s(u,v) ∈ edges q by rw [←eqs]; exact used)
        rcases Sym2.eq_iff.mp eqv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact .inl ⟨z,pv,ne⟩
        · exact .inr ⟨z,pv,ne⟩
  · rintro (⟨z,pv,ne⟩|⟨z,pv,ne⟩)
    · exact ⟨pv.move,Pivot.deletes_successor nd pv ne⟩
    · exact ⟨pv.move,fun h => Pivot.deletes_successor nd pv ne (uses_symm h)⟩

/-- With the right end fixed, reverse the input and output to apply the
same oriented condition. -/
theorem left_deletes_iff {p q : List α} {u v : α} (nd : p.Nodup) (used : Uses p u v) :
    (q.reverse∈rightMoves e p.reverse ∧ ¬Uses q u v) ↔
      (∃ z, Pivot e p.reverse z u v q.reverse ∧ z≠v) ∨
      (∃ z, Pivot e p.reverse z v u q.reverse ∧ z≠u) := by
  simpa only [Uses,reverse_edges] using
    (right_deletes_iff (e:=e) (q:=q.reverse) (u:=u) (v:=v) (List.nodup_reverse.mpr nd)
      (by simpa only [Uses,reverse_edges] using used))

/-- An edge absent before a pivot remains absent unless it is exactly the
new chord. -/
theorem Pivot.keeps_absent {p q : List α} {z x y a b : α} (pv : Pivot e p z x y q)
    (absent : ¬Uses p a b) (other : s(a,b)≠s(x,z)) : ¬Uses q a b := by
  intro had
  have mem : s(a,b) ∈ edges p + {s(x,z)} :=
    pv.balance.symm ▸ (Multiset.mem_add.mpr (.inl had) : s(a,b)∈edges q+{s(x,y)})
  exact other (Multiset.mem_singleton.mp ((Multiset.mem_add.mp mem).resolve_left absent))

/-- Cutting an edge of an involutive matching in a proper rotation
preserves the absence of every previously unused matching edge. -/
theorem Pivot.cutting_match_keeps_absent {m : α → α} (inv : Function.Involutive m)
    {p q : List α} {z x y : α} (pv : Pivot e p z x y q) (cut : y=m x) (ne : z≠y)
    {w : α} (absent : ¬Uses p w (m w)) : ¬Uses q w (m w) := by
  apply pv.keeps_absent absent
  intro eqv
  rcases Sym2.eq_iff.mp eqv with ⟨same,other⟩|⟨same,other⟩
  · exact ne (other.symm.trans ((congrArg m same).trans cut.symm))
  · exact ne (same.symm.trans (((inv w).symm.trans (congrArg m other)).trans cut.symm))

end CubicTrap.RootMoves
#print axioms CubicTrap.RootMoves.right_deletes_iff
#print axioms CubicTrap.RootMoves.left_deletes_iff
#print axioms CubicTrap.RootMoves.Pivot.keeps_absent
#print axioms CubicTrap.RootMoves.Pivot.cutting_match_keeps_absent
