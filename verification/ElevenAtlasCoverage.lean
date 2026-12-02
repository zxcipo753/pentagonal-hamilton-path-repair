import ElevenChartFormula

namespace CubicTrap.HaarPentagon.ElevenAtlasCoverage
open ElevenAtlas
open Std.Sat

def Follows (P : List Nat) (x y : Nat) : Prop := (x,y)∈P.zip P.tail

private theorem fol_cons {u v : Nat} {T : List Nat} {x y : Nat} :
    Follows (u::v::T) x y ↔ (x=u ∧ y=v) ∨ Follows (v::T) x y := by
  simp [Follows, and_comm]

theorem follows_strip {A T : List Nat} {x y : Nat} : Follows (A++x::y::T) x y := by
  induction A with
  | nil => exact fol_cons.mpr (.inl ⟨rfl,rfl⟩)
  | cons a A ih =>
    cases A with
    | nil => exact fol_cons.mpr (.inr ih)
    | cons b A => exact fol_cons.mpr (.inr ih)

private theorem fol_mem {P : List Nat} {x y : Nat} (h : Follows P x y) : x∈P ∧ y∈P := by
  induction P with
  | nil => simp [Follows] at h
  | cons u U ih =>
    cases U with
    | nil => simp [Follows] at h
    | cons v T =>
      rcases fol_cons.mp h with ⟨rfl,rfl⟩|ht
      · simp
      · exact ⟨.tail _ (ih ht).1,.tail _ (ih ht).2⟩

private theorem fol_out {P : List Nat} {x y z : Nat} (nd : P.Nodup)
    (h : Follows P x y) (k : Follows P x z) : y=z := by
  induction P with
  | nil => simp [Follows] at h
  | cons u U ih =>
    cases U with
    | nil => simp [Follows] at h
    | cons v T =>
      obtain ⟨nu,nt⟩ := List.nodup_cons.mp nd
      rcases fol_cons.mp h with ⟨rfl,rfl⟩|ht <;> rcases fol_cons.mp k with ⟨e1,e2⟩|kt
      · exact e2.symm
      · exact False.elim (nu (fol_mem kt).1)
      · exact False.elim (nu (e1 ▸ (fol_mem ht).1))
      · exact ih nt ht kt

private theorem no_head {u x : Nat} {T : List Nat} (nd : (u::T).Nodup) :
    ¬ Follows (u::T) x u := by
  cases T with
  | nil => simp [Follows]
  | cons v S =>
    obtain ⟨nu,_⟩ := List.nodup_cons.mp nd
    rintro hu
    rcases fol_cons.mp hu with ⟨_,e⟩|h
    · exact nu (e ▸ .head _)
    · exact nu (fol_mem h).2

private theorem fol_in {P : List Nat} {x y z : Nat} (nd : P.Nodup)
    (h : Follows P x z) (k : Follows P y z) : x=y := by
  induction P with
  | nil => simp [Follows] at h
  | cons u U ih =>
    cases U with
    | nil => simp [Follows] at h
    | cons v T =>
      obtain ⟨_,nt⟩ := List.nodup_cons.mp nd
      rcases fol_cons.mp h with ⟨rfl,rfl⟩|ht <;> rcases fol_cons.mp k with ⟨e1,e2⟩|kt
      · exact e1.symm
      · exact False.elim (no_head nt kt)
      · exact False.elim (no_head nt (e2 ▸ ht))
      · exact ih nt ht kt

private theorem fol_oneway {P : List Nat} {x y : Nat} (nd : P.Nodup)
    (h : Follows P x y) : ¬ Follows P y x := by
  intro k
  induction P with
  | nil => simp [Follows] at h
  | cons u U ih =>
    cases U with
    | nil => simp [Follows] at h
    | cons v T =>
      obtain ⟨nu,nt⟩ := List.nodup_cons.mp nd
      rcases fol_cons.mp h with ⟨rfl,rfl⟩|ht <;> rcases fol_cons.mp k with ⟨e1,_⟩|kt
      · exact nu (e1 ▸ .head _)
      · exact nu (fol_mem kt).2
      · rename_i e2
        exact nu (e1 ▸ (fol_mem ht).2)
      · exact ih nt ht kt

/-- A directed simple path that visits a set and starts outside must cross into it. -/
private theorem enters {C : List Nat} {v : Nat} {T : List Nat}
    (outside : v∉C) (vis : ∃w∈v::T,w∈C) :
    ∃ y∈C, ∃ x, x∉C ∧ Follows (v::T) x y := by
  induction T generalizing v with
  | nil => exact False.elim (outside (by simpa using vis))
  | cons a T ih =>
    by_cases ha : a∈C
    · exact ⟨a,ha,v,outside,fol_cons.mpr (.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨w,wm,wc⟩ := vis
      obtain ⟨y,yc,x,xc,xy⟩ := ih ha ⟨w,(List.mem_cons.mp wm).resolve_left (fun e => outside (e ▸ wc)),wc⟩
      exact ⟨y,yc,x,xc,fol_cons.mpr (.inr xy)⟩

instance (P : List Nat) (x y : Nat) : Decidable (Follows P x y) := inferInstanceAs (Decidable (_ ∈ _))

structure Physical (r hh miss : Nat) (P : List Nat) : Prop where
  nodup : P.Nodup
  head : P.head?=some 0
  size : P.length=109
  span : ∀x,x∈P ↔ x<110 ∧ x≠hole r hh
  legal : ∀x y,Follows P x y → y∈nbhd r x
  omitted : ∀x,x%5=miss → ¬Follows P x (step r x 2)
  strip12 : Follows P 1 2
  strip23 : Follows P 2 3
  strip34 : Follows P 3 4
  departs4 : ∃y,Follows P 4 y

private def aval (P : List Nat) (e : Arc) : Bool := decide (Follows P e.1 e.2)

private def Valid (P : List Nat) (c : Clause) : Prop := c.eval (aval P)=true

private theorem good_single {P : List Nat} {e : Arc} :
    Valid P [yes e] ↔ Follows P e.1 e.2 := by simp [Valid,aval,yes]

private theorem good_negative {P : List Nat} {e : Arc} :
    Valid P [no e] ↔ ¬Follows P e.1 e.2 := by simp [Valid,aval,no]

private theorem good_apart {P : List Nat} {e f : Arc} :
    Valid P [no e,no f] ↔ ¬(Follows P e.1 e.2 ∧ Follows P f.1 f.2) := by
  simp [Valid,aval,no]; tauto

private theorem good_some {P : List Nat} {E : List Arc} :
    Valid P (E.map yes) ↔ ∃e∈E,Follows P e.1 e.2 := by
  simp [Valid,CNF.Clause.eval,List.any_eq_true,aval,yes]

private theorem valid_trivial (P : List Nat) : Valid P trivialClause := by
  by_cases h : Follows P 0 1 <;> simp [Valid,trivialClause,aval,yes,no,h]

private theorem neighbor_data {r : Nat} (hr : r∈[3,4,5,9]) {x : Nat} (bound : x<110) :
    (nbhd r x).Nodup ∧ ∀y∈nbhd r x, x∈nbhd r y := by
  have tab : ∀r∈[3,4,5,9], ∀i : Fin 110, (nbhd r i.val).Nodup ∧
      (nbhd r i.val).all (fun y => (nbhd r y).contains i.val) := by decide +kernel
  obtain ⟨nd,hs⟩ := tab r hr ⟨x,bound⟩
  exact ⟨nd,fun y hy=>by simpa using List.all_eq_true.mp hs y hy⟩

private theorem path_departs_zero {r hh m : Nat} {P : List Nat} (p : Physical r hh m P) :
    ∃y,Follows P 0 y := by
  obtain ⟨T,e⟩ := List.head?_eq_some_iff.mp p.head
  obtain _|⟨y,S⟩ := T
  · have := p.size; simp [e] at this
  · exact ⟨y, e ▸ fol_cons.mpr (.inl ⟨rfl,rfl⟩)⟩

private theorem path_incoming {r hh m : Nat} {P : List Nat} (p : Physical r hh m P)
    {x : Nat} (hx : x∈P) (hz : x≠0) : ∃y,Follows P y x := by
  obtain ⟨T,e⟩ := List.head?_eq_some_iff.mp p.head
  subst P
  have vis : ∃w∈0::T,w∈[x] := ⟨x,hx,by simp⟩
  obtain ⟨_,h,y,_,f⟩ := enters (C:=[x]) (by simpa using Ne.symm hz) vis
  obtain rfl := List.mem_singleton.mp h
  exact ⟨y,f⟩

private theorem local_valid {r hh m : Nat} (hr : r∈[3,4,5,9]) {P : List Nat}
    (p : Physical r hh m P) {x : Nat} (bound : x<110) :
    ∀c∈localClauses r hh m x, Valid P c := by
  let a := step r x 0
  let b := step r x 1
  let d := step r x 2
  have dist := (neighbor_data hr bound).1
  change [a,b,d].Nodup at dist
  obtain ⟨ab,ad,bd⟩ : a≠b ∧ a≠d ∧ b≠d := by simpa [List.nodup_cons,and_assoc] using dist
  have failout {u v : Nat} (ne : u≠v) : Valid P [no (x,u),no (x,v)] :=
    good_apart.mpr (fun h=>ne (fol_out p.nodup h.1 h.2))
  have failin {u v : Nat} (ne : u≠v) : Valid P [no (u,x),no (v,x)] :=
    good_apart.mpr (fun h=>ne (fol_in p.nodup h.1 h.2))
  have into (u : Nat) (us : Follows P u x) : u∈[a,b,d] :=
    (neighbor_data hr ((p.span u).mp (fol_mem us).1).1).2 x (p.legal _ _ us)
  have fromx (u : Nat) (us : Follows P x u) : u∈[a,b,d] := p.legal _ _ us
  have iv {u : Nat} (us : Follows P u x) : Valid P [yes (a,x),yes (b,x),yes (d,x)] := by
    have hu := into u us
    rcases List.mem_cons.mp hu with e|hu
    · subst u; simp [Valid,aval,yes,us]
    rcases List.mem_cons.mp hu with e|hu
    · subst u; simp [Valid,aval,yes,us]
    obtain rfl := List.mem_singleton.mp hu
    simp [Valid,aval,yes,us]
  have ov {u : Nat} (us : Follows P x u) : Valid P [yes (x,a),yes (x,b),yes (x,d)] := by
    have hu := fromx u us
    rcases List.mem_cons.mp hu with e|hu
    · subst u; simp [Valid,aval,yes,us]
    rcases List.mem_cons.mp hu with e|hu
    · subst u; simp [Valid,aval,yes,us]
    obtain rfl := List.mem_singleton.mp hu
    simp [Valid,aval,yes,us]
  unfold localClauses
  simp only [List.forall_mem_append]
  refine ⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · simpa [apart] using And.intro (failout ab) (And.intro (failout ad) (failout bd))
  · simpa [apart] using And.intro (failin ab) (And.intro (failin ad) (failin bd))
  · split
    next hx =>
      have ni (u : Nat) : ¬Follows P u x := by
        rcases hx with rfl|rfl
        · obtain ⟨T,e⟩ := List.head?_eq_some_iff.mp p.head
          exact e ▸ no_head (e ▸ p.nodup)
        · exact fun h=>(p.span _ |>.mp (fol_mem h).2).2 rfl
      simp [good_negative,ni]
    next hx =>
      obtain ⟨u,us⟩ := path_incoming p ((p.span x).mpr ⟨bound,fun e=>hx (.inr e)⟩) (fun e=>hx (.inl e))
      simpa using iv us
  · split
    next e =>
      have nh (u : Nat) : ¬Follows P x u := fun h=>(p.span _ |>.mp (fol_mem h).1).2 e
      simp [good_negative,nh]
    next => simp
  · split
    next e =>
      obtain ⟨u,hs⟩ := path_departs_zero p
      simpa using ov (e ▸ hs)
    next => simp
  · split
    next e => simpa [good_negative] using p.omitted x e
    next => simp
  · simp only [List.mem_map, List.mem_filter, forall_exists_index, and_imp]
    rintro c y _ _ rfl
    exact good_apart.mpr (fun h => fol_oneway p.nodup h.1 h.2)


theorem Physical.of_strip {r hh m : Nat} {P A T : List Nat} {u : Nat}
    (nd : P.Nodup) (head : P.head?=some 0) (size : P.length=109)
    (span : ∀x,x∈P ↔ x<110 ∧ x≠hole r hh)
    (legal : ∀x y,Follows P x y → y∈nbhd r x)
    (omitted : ∀x,x%5=m → ¬Follows P x (step r x 2))
    (shape : P=A++1::2::3::4::u::T) : Physical r hh m P := by
  have lift {x y : Nat} (h : Follows (1::2::3::4::u::T) x y) : Follows P x y := by
    rw [shape]
    generalize eqn : (1::2::3::4::u::T) = B at h ⊢
    clear eqn shape
    induction A with
    | nil => exact h
    | cons a A ih =>
      cases eq : A++B with
      | nil => simp [eq,Follows] at ih
      | cons b S =>
        simpa only [List.cons_append,eq] using fol_cons.mpr (.inr (eq ▸ ih) :
            (x=a ∧ y=b) ∨ Follows (b::S) x y)
  refine ⟨nd,head,size,span,legal,omitted,lift ?_,lift ?_,lift ?_,⟨u,lift ?_⟩⟩ <;>
    simp [fol_cons]

private theorem cut_valid {r hh m : Nat} (hr : r∈[3,4,5,9]) {P : List Nat}
    (p : Physical r hh m P) (C : List Nat) : Valid P (cutClause r hh C) := by
  unfold cutClause
  split
  next hc =>
    obtain ⟨w,wc,hw⟩ := List.any_eq_true.mp hc.2
    obtain ⟨bound,nh⟩ : w<110 ∧ w≠hole r hh := by simpa using hw
    obtain ⟨T,hp⟩ := List.head?_eq_some_iff.mp p.head
    have vis : ∃w∈0::T,w∈C := ⟨w,hp ▸ (p.span w).mpr ⟨bound,nh⟩,wc⟩
    obtain ⟨y,yc,x,xc,edge⟩ := enters hc.1 vis
    have ed : Follows P x y := hp ▸ edge
    have ybound := ((p.span x).mp (fol_mem ed).1).1
    have xy := (neighbor_data hr ybound).2 y (p.legal _ _ ed)
    apply List.any_eq_true.mpr
    refine ⟨yes (x,y),List.mem_flatMap.mpr ⟨y,yc,List.mem_map.mpr
      ⟨x,List.mem_filter.mpr ⟨xy,by simpa using xc⟩,rfl⟩⟩,?_⟩
    simp [yes,aval,ed]
  next => exact valid_trivial _

private theorem rowPart_valid_or_key {r hh m : Nat} {P : List Nat}
    (p : Physical r hh m P) (T : List Nat) (x k : Nat)
    (along : ∀u v,Follows (x::T) u v → Follows P u v) :
    Valid P (rowPart T.length x k) ∨ k=pack T := by
  induction T generalizing x k with
  | nil =>
    by_cases eq : k=0
    · exact .inr (by simpa [pack] using eq)
    · exact .inl (by simpa [rowPart,eq] using valid_trivial P)
  | cons t T ih =>
    by_cases zero : k%128=0
    · left; simpa [rowPart,zero] using valid_trivial P
    · have xt := along x t (fol_cons.mpr (.inl ⟨rfl,rfl⟩))
      by_cases used : Follows P x (k%128-1)
      · have same := fol_out p.nodup used xt
        obtain valid|key := ih t (k/128) (fun u v arc=>along u v (fol_cons.mpr (.inr arc)))
        · left
          simpa [rowPart,zero,same,Valid] using
            (Bool.or_eq_true_iff.mpr (.inr valid) :
              (aval P (x,k%128-1) == false || (rowPart T.length t (k/128)).eval (aval P))=true)
        · right
          have digits := Nat.mod_add_div k 128
          simp only [pack]
          omega
      · left
        simp [rowPart,zero,Valid,aval,no,used]

private theorem row_valid {r hh m : Nat} {P : List Nat}
    (p : Physical r hh m P) (row : Nat×Nat) (miss : row.1≠pack P) : Valid P (rowClause row) := by
  unfold rowClause
  split
  next digit =>
    obtain ⟨T,shape⟩ := List.head?_eq_some_iff.mp p.head
    have len : T.length=108 := by have n:=p.size; rw [shape,List.length_cons] at n; omega
    have res := rowPart_valid_or_key p T 0 (row.1/128) (fun u v f=>shape ▸ f)
    rw [len] at res
    rcases res with valid|key
    · exact valid
    · exact False.elim (miss (by
        have digits := Nat.mod_add_div row.1 128
        rw [shape,pack]
        omega))
  next => exact valid_trivial _

private theorem strip_valid {r hh m : Nat} {P : List Nat} (p : Physical r hh m P) :
    ∀c∈stripClauses r, Valid P c := by
  obtain ⟨y,ed⟩ := p.departs4
  have goal : Valid P ((nbhd r 4).map (fun y=>yes (4,y))) := by
    apply List.any_eq_true.mpr
    exact ⟨yes (4,y),List.mem_map.mpr ⟨y,p.legal _ _ ed,rfl⟩,by simp [yes,aval,ed]⟩
  simpa [stripClauses] using
    And.intro (good_single.mpr p.strip12) (And.intro (good_single.mpr p.strip23)
      (And.intro (good_single.mpr p.strip34) goal))

private def assign (r : Nat) (P : List Nat) (i : Nat) :=
  if i<330 then aval P (i/3,(nbhd r (i/3))[i%3]!) else false

private theorem assign_var {r hh m : Nat} {P : List Nat} (p : Physical r hh m P) (e : Arc) :
    assign r P (var r e) = aval P e := by
  obtain ⟨x,y⟩ := e
  change assign r P (if x<110 ∧ y∈nbhd r x then 3*x+(nbhd r x).idxOf y else 330) = aval P (x,y)
  split
  next h =>
    let i := (nbhd r x).idxOf y
    have hi : i<3 := by simpa [i,nbhd] using List.idxOf_lt_length_iff.mpr h.2
    have hl : (nbhd r x)[i]? = some y := by
      simpa [i] using List.getElem?_idxOf h.2
    have vv : (nbhd r x)[i]! = y := by
      exact (List.getElem!_eq_getElem?_getD).trans (by simp [hl])
    have div : (3*x+i)/3=x := by omega
    have rem : (3*x+i)%3=i := by omega
    change assign r P (3*x+i) = aval P (x,y)
    simp [assign,show 3*x+i<330 by omega,div,rem,vv]
  next h =>
    have noedge : ¬Follows P x y := fun f => h ⟨((p.span x).mp (fol_mem f).1).1,p.legal _ _ f⟩
    simp [assign,aval,noedge]

/-- Coverage is derived from an independently checked UNSAT proof.
Every input cut is a valid entering-cut inequality, and the only path-dependent
clauses exclude the named simple orders themselves. -/
theorem coverage_of_unsat {r hh m : Nat} (hr : r∈[3,4,5,9]) {P : List Nat}
    (p : Physical r hh m P) (rows : List (Nat×Nat)) (cuts : List (List Nat))
    (cert : (chartCNF r hh m rows cuts).Unsat) :
    ∃row∈rows,row.1=pack P := by
  by_contra missing
  have allc : ∀c∈chartClauses r hh m rows cuts, Valid P c := by
    simp only [chartClauses,List.forall_mem_append]
    refine ⟨⟨⟨?_,strip_valid p⟩,?_⟩,?_⟩
    · intro c hc
      obtain ⟨x,hx,hu⟩ := List.mem_flatMap.mp hc
      exact local_valid hr p (List.mem_range.mp hx) c hu
    · intro c hc
      obtain ⟨row,hrw,rfl⟩ := List.mem_map.mp hc
      exact row_valid p row (fun h=> missing ⟨row,hrw,h⟩)
    · intro c hc
      obtain ⟨C,_,rfl⟩ := List.mem_map.mp hc
      exact cut_valid hr p C
  have model : (chartCNF r hh m rows cuts).eval (assign r P)=true := by
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨c,cm,rfl⟩ := List.mem_map.mp hc
    obtain ⟨⟨e,b⟩,em,val⟩ := List.any_eq_true.mp (allc c cm)
    apply List.any_eq_true.mpr
    exact ⟨(var r e,b),List.mem_map.mpr ⟨(e,b),em,rfl⟩,by simpa [assign_var p] using val⟩
  rw [cert _] at model
  contradiction

end CubicTrap.HaarPentagon.ElevenAtlasCoverage

#print axioms CubicTrap.HaarPentagon.ElevenAtlasCoverage.coverage_of_unsat
