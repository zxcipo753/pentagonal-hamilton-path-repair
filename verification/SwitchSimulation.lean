import SwitchSingle
import SwitchHinges
import PentMatchingMove
import PentReach

namespace CubicTrap.SwitchGeometry
open Posa PosaExchange Alternating SharpRepair RootMoves PentagonFactor
open private CubicTrap.Alternating.pair_mem from LadderLocal
variable {α : Type} {e : α → α → Bool}

def Subcubic (e : α → α → Bool) : Prop := ∀ v a b c d, e v a=true → e v b=true →
    e v c=true → e v d=true → a=b ∨ a=c ∨ a=d ∨ b=c ∨ b=d ∨ c=d

private theorem left_hinge {p q : List α} {a c x : α} (nd : p.Nodup) (perm : p.Perm q)
    (same : p.getLast?=q.getLast?) (pa : p.head?=some a) (qc : q.head?=some c)
    (ne : a≠c) (bal : edges p + {s(a,x)} = edges q + {s(c,x)}) (adj : e a x=true) :
    Rotations e 1 p q := by
  have m := single_root_move (List.nodup_reverse.mpr nd) ((List.reverse_perm _).trans (perm.trans (List.reverse_perm _).symm))
    (by simpa only [List.head?_reverse] using same)
    (by simpa only [List.getLast?_reverse] using pa) (by simpa only [List.getLast?_reverse] using qc)
    ne (by simpa only [reverse_edges] using bal) adj
  simpa only [List.reverse_reverse] using (Rotations.left (.start : Rotations e 0 p p) m)

private theorem pivot_used {p q : List α} {z x w : α} (piv : Pivot e p z x w q) :
    Uses p x w := by
  obtain ⟨_,_,l,t,rfl,_⟩ := piv
  exact CubicTrap.Alternating.pair_mem l x w t

private theorem nonshared {shared : Multiset (Sym2 α)} {u v : Sym2 α} {p : List α}
    (nd : p.Nodup) (eqv : edges p = shared+{u}+{v}) : v∉shared := by
  have h := edges_nodup nd
  rw [eqv,add_comm (shared+{u}) ({v} : Multiset (Sym2 α)),Multiset.singleton_add,Multiset.nodup_cons] at h
  exact fun hv => h.1 (Multiset.mem_add.mpr (.inl hv))

private theorem aligned {p q : List α} {a b c d x y : α} {shared : Multiset (Sym2 α)}
    (sym : ∀ u v, e u v=true → e v u=true) (sub : Subcubic e) (ir : ∀ z, e z z=false)
    (nd : p.Nodup) (pp : p.Chain' (fun u v => e u v=true)) (qq : q.Chain' (fun u v => e u v=true))
    (perm : p.Perm q) (pa : p.head?=some a) (pb : p.getLast?=some b)
    (qc : q.head?=some c) (qd : q.getLast?=some d)
    (ac : a≠c) (bd : b≠d) (bc : b≠c) (ad : a≠d)
    (oc : ¬Uses q a b) (nc : ¬Uses p c d)
    (pr : edges p = shared+{s(c,x)}+{s(d,y)}) (qt : edges q = shared+{s(a,x)}+{s(b,y)}) :
    ∃ n ≤ 3, Rotations e n p q := by
  classical
  have cx : Uses p c x := by simp [Uses,pr]
  have dy : Uses p d y := by simp [Uses,pr]
  have ax : Uses q a x := by simp [Uses,qt]
  have by_ : Uses q b y := by simp [Uses,qt]
  have yb : y≠b := by
    intro eqv; have h := uses_legal sym qq by_; simp [eqv,ir] at h
  have yd : y≠d := by
    intro eqv; have h := uses_legal sym pp dy; simp [eqv,ir] at h
  have xb : x≠b := by
    intro eqv; exact oc (eqv ▸ ax)
  have xd : x≠d := by
    intro eqv; exact nc (eqv ▸ cx)
  have nq := perm.nodup_iff.mp nd
  have notP : ¬ Uses p y b := by
    have no := nonshared nq qt
    intro ht
    have memb := uses_symm ht
    simp [Uses,pr,Sym2.eq_iff,no,bc,xb.symm,bd,yb.symm] at memb
  have notQ : ¬ Uses q y d := by
    have no := nonshared nd pr
    intro ht
    have memb := uses_symm ht
    simp [Uses,qt,Sym2.eq_iff,no,ad.symm,xd.symm,bd.symm,yd.symm] at memb
  obtain ⟨t,r,pm⟩ := pivot_at pb (uses_mem_right dy) yb (uses_legal sym qq by_)
  obtain ⟨s,l,qm⟩ := pivot_at qd (uses_mem_right by_) yd (uses_legal sym pp dy)
  have rp : Rooted e p r := .tail .refl pm.move
  have rq : Rooted e q l := .tail .refl qm.move
  have lr := (reach_perm rp.reach).symm
  have ll := (reach_perm rq.reach).symm
  have inverse := right_move_inverse sym qq qd (ir d) qm.move
  have pt := pivot_used pm
  have qs := pivot_used qm
  have ebp := pm.balance
  have ebq := qm.balance
  have ar := rp.head.trans pa
  have cl := rq.head.trans qc
  have edge := uses_legal sym qq ax
  have moveP : Rotations e 1 p r := .right .start pm.move
  have backQ : Rotations e 1 l q := .right .start inverse
  by_cases td : t=d
  · subst t
    have diff : edges r + {s(a,x)} = edges q + {s(c,x)} := by
      ext f
      have h := congrArg (Multiset.count f) ebp
      rw [pr] at h
      rw [qt]
      simp only [Multiset.count_add,Sym2.eq_swap] at h ⊢
      omega
    have step := left_hinge (lr.nodup_iff.mp nd) (lr.symm.trans perm) (pm.last.trans qd.symm)
      ar qc ac diff edge
    exact ⟨2,by decide,moveP.trans step⟩
  by_cases sb : s=b
  · subst s
    have diff : edges p + {s(a,x)} = edges l + {s(c,x)} := by
      ext f
      have h := congrArg (Multiset.count f) ebq
      rw [qt] at h
      rw [pr]
      simp only [Multiset.count_add,Sym2.eq_swap] at h ⊢
      omega
    have step := left_hinge nd (perm.trans ll) (pb.trans qm.last.symm) pa cl ac diff edge
    exact ⟨2,by decide,step.trans backQ⟩
  have tb : t≠b := fun eqv => notP (eqv ▸ pt)
  have sd : s≠d := fun eqv => notQ (eqv ▸ qs)
  have ts : t=s := by
    rcases sub y b d t s (sym _ _ (uses_legal sym qq by_)) (sym _ _ (uses_legal sym pp dy))
      (uses_legal sym pp pt) (uses_legal sym qq qs) with h|h|h|h|h|h
    · exact (bd h).elim
    · exact (tb h.symm).elim
    · exact (sb h.symm).elim
    · exact (td h.symm).elim
    · exact (sd h.symm).elim
    · exact h
  subst s
  have diff : edges r + {s(a,x)} = edges l + {s(c,x)} := by
    ext f
    have h := congrArg (Multiset.count f) ebq
    have j := congrArg (Multiset.count f) ebp
    rw [qt] at h
    rw [pr] at j
    simp only [Multiset.count_add,Sym2.eq_swap] at h j ⊢
    omega
  have step := left_hinge (lr.nodup_iff.mp nd) (lr.symm.trans (perm.trans ll)) (pm.last.trans qm.last.symm)
    ar cl ac diff edge
  exact ⟨3,by decide,(moveP.trans step).trans backQ⟩

private theorem self_chain (p : List α) : p.Chain' (Uses p) := by
  induction p with
  | nil => trivial
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      exact List.chain'_cons.mpr ⟨Multiset.mem_add.mpr (.inl (by simp)),
        ih.imp (fun _ _ h => Multiset.mem_add.mpr (.inr h))⟩

/-- A true two-end change admits a simulation by at most three ordinary
rotations unless one of the opposite endpoint pairs is itself a path edge.
The graph can have arbitrary girth and need only have maximum degree three. -/
theorem simulate_disjoint_open (sym : ∀ u v, e u v=true → e v u=true) (sub : Subcubic e)
    (ir : ∀ z, e z z=false) {p q : List α} {a b c d : α} (nd : p.Nodup)
    (pp : p.Chain' (fun u v => e u v=true)) (qq : q.Chain' (fun u v => e u v=true))
    (perm : p.Perm q) (budget : AtMost 2 p q)
    (pa : p.head?=some a) (pb : p.getLast?=some b) (qc : q.head?=some c) (qd : q.getLast?=some d)
    (ab : a≠b) (cd : c≠d) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d)
    (oc : ¬Uses q a b) (nc : ¬Uses p c d) :
    ∃ n ≤ 3, Rotations e n p q ∨ Rotations e n p q.reverse := by
  obtain ⟨s,x,y,tgt,from_⟩ := disjoint_hinges (fun _ _ => uses_symm) (fun _ _ => uses_symm)
    (self_chain p) (self_chain q) perm budget pa pb qc qd ab cd ac ad bc bd oc nc
  rcases from_ with reg|rev
  · obtain ⟨n,bound,h⟩ := aligned sym sub ir nd pp qq perm pa pb qc qd ac bd bc ad oc nc reg tgt
    exact ⟨n,bound,.inl h⟩
  · have path := List.chain'_reverse.mpr (qq.imp (fun u v => sym u v))
    obtain ⟨n,bound,h⟩ := aligned sym sub ir nd pp path (perm.trans (List.reverse_perm _).symm)
      pa pb (by simpa using qd) (by simpa using qc) ad bc bd ac
      (by simpa only [Uses,reverse_edges] using oc) (fun m => nc (uses_symm m))
      rev (by simpa only [reverse_edges] using tgt)
    exact ⟨n,bound,.inr h⟩

end CubicTrap.SwitchGeometry
#print axioms CubicTrap.SwitchGeometry.simulate_disjoint_open
