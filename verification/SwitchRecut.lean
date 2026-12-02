import SwitchUnit
import FrontCloseBound
import PentRootMoves

namespace CubicTrap.SwitchGeometry
open Posa PosaExchange SharpRepair Alternating RootMoves ExchangeGeometry
open private CubicTrap.Alternating.shift_cut_steps from FrontCloseBound
open private PosaExchange.join_edges from DoubleShortcut
open private CubicTrap.Alternating.first_uses from LadderDegree
open private CubicTrap.SwitchGeometry.inc_mem from SwitchHinges
open private CubicTrap.ExchangeGeometry.incidences CubicTrap.ExchangeGeometry.incidence_balance from PentDifference
variable {α : Type} {e : α → α → Bool}

private theorem cut_shift {seed : List α} (x : α) (l r : List α) (n : ℕ)
    (legal : (l ++ [x]).Chain' (fun u v => e u v=true))
    (closed : ∀ a ∈ (l ++ x::r).head?, ∀ b ∈ (l ++ x::r).getLast?, e b a=true)
    (run : UpTo e n seed (l ++ x::r)) :
    UpTo e (n+l.length) seed ((x::r)++l) := by
  induction l generalizing r n with
  | nil => simpa using run
  | cons a l ih =>
    let t := l ++ x :: r
    obtain ⟨b,hb⟩ : ∃ b, (a::t).getLast?=some b :=
      Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr (by simp))
    have step := CubicTrap.Alternating.shift_cut_steps a t hb (closed a rfl b hb) run
    have step' : UpTo e (n+1) seed (l ++ x::(r++[a])) := by
      simpa only [t,List.append_assoc,List.cons_append] using step
    have cl : ∀ c ∈ (l ++ x::(r++[a])).head?, ∀ d ∈ (l ++ x::(r++[a])).getLast?, e d c=true := by
      intro c hc d hd
      have tail : (l ++ x::(r++[a])).getLast?=some a := by
        simpa only [List.append_assoc,List.cons_append] using List.getLast?_concat (l:=l ++ x::r) (a:=a)
      have da := Option.some.inj (hd.symm.trans tail)
      subst d
      apply (List.chain'_cons'.mp legal).1 c
      cases l <;> simpa using hc
    have take := ih (r++[a]) (n+1) legal.tail cl step'
    rw [show n+(a::l).length = n+1+l.length by simp; omega]
    simpa only [List.cons_append,List.append_assoc,List.singleton_append] using take

private theorem split_used {p : List α} {u v : α} (h : Uses p u v) :
    (∃ l r, p=l++u::v::r) ∨ (∃ l r, p=l++v::u::r) := by
  induction p with
  | nil => simp [Uses,edges] at h
  | cons a p ih =>
    cases p with
    | nil => simp [Uses,edges] at h
    | cons b t =>
      rcases (Multiset.mem_add.mp h) with hit|inside
      · rcases Sym2.eq_iff.mp (Multiset.mem_singleton.mp hit) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact .inl ⟨[],t,rfl⟩
        · exact .inr ⟨[],t,rfl⟩
      · rcases ih inside with ⟨l,r,eqv⟩|⟨l,r,eqv⟩
        · exact .inl ⟨a::l,r,congrArg (a::·) eqv⟩
        · exact .inr ⟨a::l,r,congrArg (a::·) eqv⟩

/-- Recut a closable ordering at any prescribed path edge, keeping an exact
edge identity and the number of two-ended rotations. -/
theorem recut_at {p : List α} {a b c x : α} (legal : p.Chain' (fun u v => e u v=true))
    (pa : p.head?=some a) (pb : p.getLast?=some b) (closed : e b a=true) (target : Uses p c x) :
    ∃ n < p.length, ∃ w, UpTo e n p w ∧ p.Perm w ∧ IsEnd w c ∧
      edges p + {s(a,b)} = edges w + {s(c,x)} := by
  have work {u v : α} (l r : List α) (cut : p=l++u::v::r) :
      ∃ n < p.length, ∃ w, UpTo e n p w ∧ p.Perm w ∧ w.head?=some v ∧ w.getLast?=some u ∧
        edges p+{s(a,b)}=edges w+{s(u,v)} := by
    let A := l++[u]
    let B := v::r
    have mem : p=A++B := by simpa [A,B] using cut
    have nz : A≠[] := by simp [A]
    have first : A.head?=some a := by
      rw [mem,List.head?_append_of_ne_nil A nz] at pa; exact pa
    have last : B.getLast?=some b := by
      rw [mem,List.getLast?_append_of_ne_nil _ (by simp [B])] at pb; exact pb
    have endA : A.getLast?=some u := by simp [A]
    have startB : B.head?=some v := rfl
    have ca : (A ++ [v]).Chain' (fun u v => e u v=true) := by
      apply (List.chain'_append.mp (show ((A++[v])++r).Chain' _ by simpa [mem,B] using legal)).1
    have cl : ∀ z ∈ (A++v::r).head?, ∀ y ∈ (A++v::r).getLast?, e y z=true := by
      rw [←show p=A++v::r from mem,pa,pb]
      simpa using closed
    have run := cut_shift v A r 0 ca cl (show UpTo e 0 p (A++v::r) from .inl (mem ▸ Rotations.start))
    have length_bound : A.length < p.length := by
      rw [mem]
      simp only [A,B,List.length_append,List.length_cons,List.length_singleton]
      omega
    refine ⟨A.length,length_bound,B++A,by simpa using run,
      mem ▸ List.perm_append_comm,?_,?_,?_⟩
    · rfl
    · rw [List.getLast?_append_of_ne_nil _ nz]; exact endA
    · rw [mem,PosaExchange.join_edges endA startB,PosaExchange.join_edges last first]
      simp only [Sym2.eq_swap,add_assoc,add_left_comm,add_comm]
  rcases split_used target with ⟨l,r,h⟩|⟨l,r,h⟩
  · obtain ⟨n,lm,w,tr,pm,_,tail,bal⟩ := work l r h
    exact ⟨n,lm,w,tr,pm,.inr tail,bal⟩
  · obtain ⟨n,lm,w,tr,pm,head,_,bal⟩ := work l r h
    exact ⟨n,lm,w,tr,pm,.inl head,by simpa only [Sym2.eq_swap] using bal⟩

private theorem not_own_ends {p : List α} {a b c : α} (nd : p.Nodup) (pa : p.head?=some a)
    (pb : p.getLast?=some b) (hc : c∈p) (ca : c≠a) (cb : c≠b) : ¬Uses p a b := by
  intro hit
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp pa
  obtain ⟨l,rfl⟩ := List.head?_eq_some_iff.mp ((CubicTrap.Alternating.first_uses (List.nodup_cons.mp nd).1).mp hit)
  cases l with
  | nil => simp [ca,cb] at hc
  | cons z l =>
    exact (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (List.mem_of_getLast? (by simpa using pb))

/-- If the new path uses the edge joining the old ends, the exchange can
be simulated by recutting the old support cycle and one further rotation. -/
theorem opposite_closes (sym : ∀ u v, e u v=true → e v u=true)
    {p q : List α} {a b c d : α} (nd : p.Nodup) (pp : p.Chain' (fun u v => e u v=true))
    (qq : q.Chain' (fun u v => e u v=true)) (perm : p.Perm q) (budget : AtMost 2 p q)
    (pa : p.head?=some a) (pb : p.getLast?=some b) (qc : q.head?=some c) (qd : q.getLast?=some d)
    (ca : c≠a) (cb : c≠b) (closing : Uses q a b) : ∃ n ≤ p.length, UpTo e n p q := by
  classical
  have absent := not_own_ends nd pa pb (perm.mem_iff.mpr (by obtain ⟨t,ht⟩ := List.head?_eq_some_iff.mp qc; simp [ht])) ca cb
  obtain ⟨shared,red,blue,pr,qt,rc,bc⟩ := budget
  have incl : s(a,b)∈shared+blue := qt ▸ (show s(a,b)∈edges q from closing)
  have hit : s(a,b)∈blue := (Multiset.mem_add.mp incl).resolve_left (fun hs =>
    absent (show s(a,b)∈edges p from pr ▸ Multiset.mem_add.mpr (.inl hs)))
  have bal := CubicTrap.ExchangeGeometry.incidence_balance perm pr qt
  have ep : endBag p={a}+{b} := by simp [endBag,pa,pb]
  have eqv : endBag q={c}+{d} := by simp [endBag,qc,qd]
  rw [ep,eqv] at bal
  have hc : c∈CubicTrap.ExchangeGeometry.incidences red := by
    have hm : c∈CubicTrap.ExchangeGeometry.incidences red+({a}+{b}) :=
      bal.symm ▸ (show c∈CubicTrap.ExchangeGeometry.incidences blue+({c}+{d}) by simp)
    simpa [ca,cb] using hm
  obtain ⟨x,hx⟩ := (CubicTrap.SwitchGeometry.inc_mem red).mp hc
  have ux : Uses p c x := (show s(c,x)∈edges p from pr ▸ Multiset.mem_add.mpr (.inr hx))
  obtain ⟨n,bound,w,walk,orig,wh,rel⟩ := recut_at pp pa pb (sym _ _ (uses_legal sym qq closing)) ux
  obtain ⟨r,hr⟩ := Multiset.exists_cons_of_mem hx
  obtain ⟨t,ht⟩ := Multiset.exists_cons_of_mem hit
  rw [hr,←Multiset.singleton_add] at pr
  rw [ht,←Multiset.singleton_add] at qt
  have unit : AtMost 1 w q := by
    refine ⟨shared+{s(a,b)},r,t,?_,by simpa only [add_assoc] using qt,?_,?_⟩
    · apply add_right_cancel (b:=({s(c,x)} : Multiset (Sym2 α)))
      rw [←rel,pr]
      simp only [add_assoc,add_left_comm,add_comm]
    · rw [hr,Multiset.card_cons] at rc; omega
    · rw [ht,Multiset.card_cons] at bc; omega
  obtain ⟨k,small,tail⟩ := unit_share sym (orig.nodup_iff.mp nd) (orig.symm.trans perm) unit qq wh (.inl qc)
  exact ⟨n+k,by omega,walk.trans tail⟩

end CubicTrap.SwitchGeometry
#print axioms CubicTrap.SwitchGeometry.recut_at
#print axioms CubicTrap.SwitchGeometry.opposite_closes
