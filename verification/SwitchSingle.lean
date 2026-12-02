import PentRootMoves
import PentagonRigidity

namespace CubicTrap.SwitchGeometry
open Posa PosaExchange SharpRepair Alternating
open private CubicTrap.PentagonFactor.list_of_edges from PentagonRigidity
open private CubicTrap.Alternating.first_uses from LadderDegree

variable {α : Type} {e : α → α → Bool}

private theorem suffix_form {p q : List α} {a c x : α} (nd : p.Nodup) (same : p.Perm q)
    (head : p.head?=q.head?) (pa : p.getLast?=some a) (qc : q.getLast?=some c)
    (ne : a≠c)
    (bal : edges p + {s(a,x)} = edges q + {s(c,x)}) :
    ∃ l r, p=l++x::r ∧ q=l++x::r.reverse := by
  induction p generalizing q with
  | nil => simp at pa
  | cons h p ih =>
    cases q with
    | nil => simp at head
    | cons h' q =>
      have hh : h=h' := Option.some.inj head
      subst h'
      have perm := List.Perm.cons_inv same
      have nq := same.nodup_iff.mp nd
      cases p with
      | nil =>
        have emp : q=[] := List.perm_nil.mp perm.symm
        subst q
        exact (ne (Option.some.inj (pa.symm.trans qc))).elim
      | cons b t =>
        cases q with
        | nil => simp at perm
        | cons d s =>
          have hc : h≠c := by
            intro eqv
            have cm : c ∈ d::s := List.mem_of_getLast? (by simpa using qc)
            exact (List.nodup_cons.mp nq).1 (eqv ▸ cm)
          have hard : ∀ {u v}, s(u,x) ≠ s(v,x) ↔ u ≠ v := by
            intro u v
            constructor
            · intro h eqv; subst v; exact h rfl
            · intro h eqv
              rcases Sym2.eq_iff.mp eqv with ⟨hh,_⟩|⟨hh,kk⟩
              · exact h hh
              · exact h (hh.trans kk)
          by_cases hx : h=x
          · subst h
            have uc : Uses (x::b::t) x c := by
              have mb : s(c,x) ∈ edges (x::b::t) + {s(a,x)} := bal ▸ Multiset.mem_add.mpr (.inr (by simp))
              exact uses_symm ((Multiset.mem_add.mp mb).resolve_right (by simpa using hard.mpr ne.symm))
            have ua : Uses (x::d::s) x a := by
              have mb : s(a,x) ∈ edges (x::d::s) + {s(c,x)} := bal.symm ▸ Multiset.mem_add.mpr (.inr (by simp))
              exact uses_symm ((Multiset.mem_add.mp mb).resolve_right (by simpa using hard.mpr ne))
            have hb : b=c := Option.some.inj ((CubicTrap.Alternating.first_uses (List.nodup_cons.mp nd).1).mp uc)
            have hd : d=a := Option.some.inj ((CubicTrap.Alternating.first_uses (List.nodup_cons.mp nq).1).mp ua)
            subst b; subst d
            change {s(x,c)} + edges (c::t) + {s(a,x)} = {s(x,a)} + edges (a::s) + {s(c,x)} at bal
            have ee : edges (c::t) = edges (a::s) := by
              rw [Sym2.eq_swap (a:=x) (b:=c),Sym2.eq_swap (a:=x) (b:=a)] at bal
              apply add_left_cancel (a := ({s(c,x)}+{s(a,x)} : Multiset (Sym2 α)))
              convert bal using 1 <;> simp only [add_assoc,add_left_comm,add_comm]
            have rr : (c::t).reverse = a::s :=
              CubicTrap.PentagonFactor.list_of_edges (List.nodup_reverse.mpr (List.nodup_cons.mp nd).2)
                (List.nodup_cons.mp nq).2 ((List.reverse_perm _).trans perm)
                (by rw [List.head?_reverse]; exact pa) ((reverse_edges _).trans ee)
            exact ⟨[],c::t,rfl,congrArg (x::·) rr.symm⟩
          · have u : Uses (h::d::s) h b := by
              have mb : s(h,b) ∈ edges (h::d::s) + {s(c,x)} :=
                bal.symm ▸ Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl (by simp))))
              apply (Multiset.mem_add.mp mb).resolve_right
              simp [Sym2.eq_iff,hc,hx]
            have eqv : d=b := Option.some.inj ((CubicTrap.Alternating.first_uses (List.nodup_cons.mp nq).1).mp u)
            subst d
            change {s(h,b)} + edges (b::t) + {s(a,x)} = {s(h,b)} + edges (b::s) + {s(c,x)} at bal
            simp only [add_assoc,add_right_inj] at bal
            obtain ⟨l,r,hp,hq⟩ := ih (List.nodup_cons.mp nd).2 perm rfl (by simpa using pa)
              (by simpa using qc) bal
            exact ⟨h::l,r,congrArg (h::·) hp,congrArg (h::·) hq⟩

/-- The exact one-edge exchange keeping the given left endpoint is a single
right rotation. -/
theorem single_root_move {p q : List α} {a c x : α} (nd : p.Nodup) (same : p.Perm q)
    (head : p.head?=q.head?) (pa : p.getLast?=some a) (qc : q.getLast?=some c)
    (ne : a≠c)
    (bal : edges p + {s(a,x)} = edges q + {s(c,x)}) (join : e a x = true) :
    q ∈ rightMoves e p := by
  obtain ⟨l,r,hp,hq⟩ := suffix_form nd same head pa qc ne bal
  rw [rightMoves,pa]
  exact turnsFrom_iff.mpr ⟨l,x,r,hp,join,hq⟩

end CubicTrap.SwitchGeometry
#print axioms CubicTrap.SwitchGeometry.single_root_move
