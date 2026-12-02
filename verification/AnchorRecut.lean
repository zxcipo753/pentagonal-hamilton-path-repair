import SwitchNormal
import HoleEndProjection

namespace CubicTrap.SwitchGeometry
open Posa PosaExchange SharpRepair Alternating PentagonFactor
open private PosaExchange.join_edges from DoubleShortcut
open private CubicTrap.Alternating.first_uses from LadderDegree
variable {α : Type} {e : α → α → Bool}

/-- Change the attachment of a root to a cycle from a to c by rotating
first at c from the left, then at a from the right. -/
theorem reanchor_cycle {r a c z : α} (l t : List α)
    (last : (c::t).getLast?=some z) (rc : e r c=true) (za : e z a=true) :
    Rotations e 2 (r::((a::l)++(c::t))) (r::((c::t)++(a::l))).reverse := by
  let mid := (a::l).reverse ++ (r::c::t)
  have first : mid.reverse∈rightMoves e (r::((a::l)++(c::t))).reverse := by
    rw [rightMoves,List.getLast?_reverse]
    change _∈turnsFrom e r _
    apply turnsFrom_iff.mpr
    refine ⟨t.reverse,c,(a::l).reverse++[r],?_,rc,?_⟩ <;>
      simp [mid,List.reverse_append,List.append_assoc]
  have h1 : Rotations e 1 (r::((a::l)++(c::t))) mid := by
    simpa using Rotations.left (.start : Rotations e 0 _ (r::((a::l)++(c::t)))) first
  have mz : mid.getLast?=some z := by simp [mid,List.getLast?_append,last]
  apply h1.right
  rw [rightMoves,mz]
  apply turnsFrom_iff.mpr
  refine ⟨l.reverse,a,r::c::t,?_,za,?_⟩ <;>
    simp [mid,List.reverse_append,List.append_assoc]

private theorem rooted_edges {r a c w : α} {A B : List α}
    (ha : A.head?=some a) (la : A.getLast?=some w) (hb : B.head?=some c) :
    edges (r::(A++B))=edges A + edges B + {s(r,a)} + {s(w,c)} := by
  have eq₁ := PosaExchange.join_edges (show [r].getLast?=some r by rfl)
    (show (A++B).head?=some a by simp [List.head?_append,ha])
  have eq₂ := PosaExchange.join_edges la hb
  simpa only [List.singleton_append,edges,zero_add,eq₂,add_assoc,add_comm,add_left_comm] using eq₁

/-- If the retained root is the middle vertex of the alternating four-edge
switch, the old and new orderings already belong to one rotation component.
The cycle attachment costs at most three rotations up to reversal. -/
theorem tip_root_middle (sym : ∀ x y,e x y=true → e y x=true)
    {p q : List α} {r z a c y : α} {K : Multiset (Sym2 α)}
    (nd : p.Nodup) (perm : p.Perm q) (legal : q.Chain' (fun u v => e u v=true))
    (ph : p.head?=some r) (pl : p.getLast?=some z) (qh : q.head?=some r)
    (distinct : [z,a,r,c,y].Nodup)
    (old : edges p=K+{s(a,r)}+{s(c,y)})
    (new : edges q=K+{s(z,a)}+{s(r,c)})
    (za : e z a=true) (rc : e r c=true) :
    ∃ n≤3, UpTo e n p q := by
  classical
  obtain ⟨rest,rfl⟩ := List.head?_eq_some_iff.mp ph
  have used : Uses (r::rest) r a := by
    show s(r,a)∈edges _
    rw [old,Sym2.eq_swap (a:=r) (b:=a)]
    simp
  obtain ⟨tail,rfl⟩ := List.head?_eq_some_iff.mp ((CubicTrap.Alternating.first_uses
    (List.nodup_cons.mp nd).1).mp used)
  have cm : c∈r::a::tail := uses_mem (show Uses (r::a::tail) c y from by show s(c,y)∈edges _; rw [old]; simp)
  have ca : c≠a := by
    have nb := (List.nodup_cons.mp (List.nodup_cons.mp distinct).2).1
    intro eqv; exact nb (by simp [eqv])
  have cr : c≠r := by
    have nb := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp distinct).2).2).1
    intro eqv; exact nb (by simp [eqv])
  obtain ⟨l,t,ht⟩ := List.append_of_mem (show c∈tail by simpa [ca,cr] using cm)
  subst tail
  let A := a::l
  let B := c::t
  let P := r::(A++B)
  let Q := r::(B++A)
  have endB : B.getLast?=some z := by
    change ((r::a::l)++B).getLast?=some z at pl
    rwa [List.getLast?_append_of_ne_nil _ (by simp [B])] at pl
  have shift : UpTo e 2 P Q := .inr (reanchor_cycle l t endB rc za)
  have pq : Q.Perm q := by
    exact ((List.perm_append_comm (l₁:=B) (l₂:=A)).cons r).trans perm
  obtain ⟨w,lw⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr (show A≠[] by simp [A]))
  have ep := rooted_edges (r:=r) (show A.head?=some a from rfl) lw (show B.head?=some c by rfl)
  have eq := rooted_edges (r:=r) (show B.head?=some c from rfl) endB (show A.head?=some a by rfl)
  have middle : edges A+edges B+{s(w,c)}=K+{s(c,y)} := by
    apply add_right_cancel (b:={s(r,a)})
    calc
      edges A + edges B + {s(w,c)} + {s(r,a)} = edges P := by rw [show edges P=_ from ep]; abel
      _ = _ := by rw [show edges P=_ from old,Sym2.eq_swap (a:=r) (b:=a)]; abel
  have bal : edges Q+{s(w,c)}=edges q+{s(c,y)} := by
    change edges (r::(B++A))+_=_
    rw [eq,new]
    calc
      _ = (edges A+edges B+{s(w,c)})+{s(r,c)}+{s(z,a)} := by abel
      _ = _ := by rw [middle]; abel
  have cost : AtMost 1 Q q := (HoleSubdivision.budget_iff_insertions pq.length_eq).mpr (by
    have le : edges q - edges Q ≤ {s(w,c)} := (Multiset.sub_le_iff_le_add').mpr (by
      exact (Multiset.le_add_right _ _).trans_eq bal.symm)
    simpa only [Multiset.card_singleton] using Multiset.card_le_card le)
  obtain ⟨n,bound,run⟩ := unit_share (e:=e) sym (pq.nodup_iff.mpr (perm.nodup_iff.mp nd)) pq cost legal
    (show IsEnd Q r from .inl rfl) (.inl qh)
  exact ⟨2+n,by omega,shift.trans run⟩

end CubicTrap.SwitchGeometry
#print axioms CubicTrap.SwitchGeometry.tip_root_middle
