import MinimumEndpointOrders
import PaletteThree
import SquareRouteDisagreement

namespace CubicTrap.PentagonFactor.PortApproach
open Posa PosaExchange Alternating SharpRepair RootMoves
open private PosaExchange.join_edges from DoubleShortcut
variable {α ι : Type} {e : α → α → Bool}

private theorem pivot_tail (A T : List α) (b z y : α) (tip : T.getLast?=some z)
    (next : T.head?=some y) (ed : e z b=true) :
    Rotations e 1 (A++b::T) (A++b::T.reverse) := by
  obtain ⟨S,rfl⟩:=List.head?_eq_some_iff.mp next
  have pv : Pivot e (A++b::y::S) z b y (A++b::(y::S).reverse) :=
    ⟨by rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        rw [show b::y::S=[b]++(y::S) by rfl,List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; exact tip,
      ed,A,S,rfl,rfl⟩
  exact .right .start pv.move

private theorem pivot_front (T A : List α) (b z y : α) (tip : T.head?=some z)
    (next : T.getLast?=some y) (ed : e z b=true) :
    Rotations e 1 (T++b::A) (T.reverse++b::A) := by
  have mv:=pivot_tail A.reverse T.reverse b z y (by simpa using tip) (by simpa using next) ed
  simpa [List.reverse_append,List.reverse_cons,List.append_assoc] using SwitchGeometry.reverse_run mv

/-- Two crossed tip chords interchange the two outer intervals in three
ordinary rotations. The same target is within one two-edge exchange. -/
theorem crossed_terminals {A B C : List α} {a b x y z : α}
    (head : A.head?=some x) (tail : C.getLast?=some z)
    {u v : α} (leftMate : A.getLast?=some u) (rightMate : C.head?=some v)
    (inner : B.getLast?=some y) (leftChord : e x a=true) (rightChord : e z b=true)
    (innerEdge : e y a=true) :
    let P := A++b::(B++a::C)
    let Q := C++b::(B++a::A)
    Rotations e 3 P Q ∧ AtMost 2 P Q ∧ Q.head?=some v ∧ Q.getLast?=some u ∧
    ∃common : Multiset (Sym2 α),
      edges P=common+{s(u,b)}+{s(a,v)} ∧ edges Q=common+{s(z,b)}+{s(a,x)} := by
  dsimp only
  let one:=B.reverse++b::(A.reverse++a::C)
  let two:=B.reverse++b::(C.reverse++a::A)
  have st1 : Rotations e 1 (A++b::(B++a::C)) one := by
    have hd : (A++b::B).head?=some x := by simp [List.head?_append,head]
    have endB : (A++b::B).getLast?=some y := by
      have nB : B≠[] := by rintro rfl; cases inner
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),show b::B=[b]++B by rfl,List.getLast?_append_of_ne_nil _ nB]
      exact inner
    simpa [one,List.reverse_append,List.reverse_cons,List.append_assoc] using
      pivot_front (A++b::B) C a x y hd endB leftChord
  have st2 : Rotations e 1 one two := by
    have hd : (A.reverse++a::C).head?=some u := by simp [List.head?_append,leftMate]
    have tl : (A.reverse++a::C).getLast?=some z := by
      have nC : C≠[] := by rintro rfl; cases tail
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),show a::C=[a]++C by rfl,List.getLast?_append_of_ne_nil _ nC]
      exact tail
    simpa [one,two,List.reverse_append,List.reverse_cons,List.append_assoc] using
      pivot_tail B.reverse (A.reverse++a::C) b z u tl hd rightChord
  have st3 : Rotations e 1 two (C++b::(B++a::A)) := by
    have hd : (B.reverse++b::C.reverse).head?=some y := by simp [List.head?_append,inner]
    have tl : (B.reverse++b::C.reverse).getLast?=some v := by
      have nc0 : C≠[] := by rintro rfl; cases rightMate
      have nC : C.reverse≠[] := by simpa using nc0
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),show b::C.reverse=[b]++C.reverse by rfl,List.getLast?_append_of_ne_nil _ nC]
      simpa using rightMate
    simpa [two,List.reverse_append,List.reverse_cons,List.append_assoc] using
      pivot_front (B.reverse++b::C.reverse) A a y v hd tl innerEdge
  let M:=b::(B++[a])
  let E:=edges A+edges M+edges C
  have mh : M.head?=some b := rfl
  have mt : M.getLast?=some a := by simp [M,List.getLast?_cons]
  have calcEdges (X Y : List α) (x y : α) (lx : X.getLast?=some x) (hy : Y.head?=some y) :
      edges (X++b::(B++a::Y))=edges X+edges M+edges Y+{s(x,b)}+{s(a,y)} := by
    have ne : M≠[] := List.cons_ne_nil _ _
    have endXM : (X++M).getLast?=some a := (List.getLast?_append_of_ne_nil _ ne).trans mt
    have form : X++b::(B++a::Y)=(X++M)++Y := by simp [M,List.append_assoc]
    rw [form,PosaExchange.join_edges endXM hy,PosaExchange.join_edges lx mh]; simp only [add_assoc,add_comm,add_left_comm]
  have ep:=calcEdges A C u v leftMate rightMate
  have eqv : edges (C++b::(B++a::A))=E+{s(z,b)}+{s(a,x)} := by rw [calcEdges C A z x tail head]; dsimp [E]; simp only [add_assoc,add_comm,add_left_comm]
  have same : AtMost 2 (A++b::(B++a::C)) (C++b::(B++a::A)) :=
    ⟨E,{s(u,b)}+{s(a,v)},{s(z,b)}+{s(a,x)},by simpa [E,add_assoc] using ep,
      by simpa [add_assoc] using eqv,by simp,by simp⟩
  have nA : A≠[] := by rintro rfl; cases head
  have endQ : (C++b::(B++a::A)).getLast?=some u := by
    rw [show C++b::(B++a::A)=(C++M)++A by simp [M,List.append_assoc],List.getLast?_append_of_ne_nil _ nA]
    exact leftMate
  exact ⟨(st1.trans st2).trans st3,same,by simp [List.head?_append,rightMate],endQ,E,ep,eqv⟩

end CubicTrap.PentagonFactor.PortApproach
#print axioms CubicTrap.PentagonFactor.PortApproach.crossed_terminals

namespace CubicTrap.HaarPentagon
open Posa PosaExchange Alternating SharpRepair PentagonFactor PortApproach HoleSubdivision.HoleGraph
variable {p : ℕ} [Fact p.Prime]

/-- If the only matching edges outside a three-colour palette enter two
interleaved tip pivots, the two-colour loss is achieved by rotations and
the single allowed exchange remains available for completion. -/
theorem crossed_two_colour_repair (r : ZMod p) (ord : orderOf r=5) (h : Vertex p)
    (A B C : List (Vertex p)) (a b x y z : Vertex p) (S : Finset (Fin 5)) (small : S.card≤3)
    (head : A.head?=some x) (tail : C.getLast?=some z) (leftMate : A.getLast?=some (mate r b))
    (rightMate : C.head?=some (mate r a)) (inner : B.getLast?=some y)
    (lc : adj r x a=true) (rc : adj r z b=true) (mid : adj r y a=true)
    (lrim : mate r a≠x) (rrim : mate r b≠z) :
    let P:=A++b::(B++a::C)
    P.Nodup → P.Chain' (graph r).Adj → (∀v,v∈P ↔ v≠h) →
    (∀w,Uses P w (mate r w) → w.2∈S ∨ s(w,mate r w)=s(mate r b,b) ∨ s(w,mate r w)=s(a,mate r a)) →
    ExchangeRepair (graph r) h 2 P := by
  intro P nd leg span palette
  classical
  let Q:= C++b::(B++a::A)
  obtain ⟨steps,_,_,_,E,old,new⟩:=crossed_terminals head tail leftMate rightMate inner lc rc mid
  have nod:=PentagonFactor.edges_nodup nd
  change (edges P).Nodup at nod
  change edges P=_ at old
  change edges Q=_ at new
  rw [old] at nod
  have outA := (Multiset.nodup_add.mp nod).2.2
  have outB := (Multiset.nodup_add.mp (Multiset.nodup_add.mp nod).1).2.2
  have nonmatch {u v w : Vertex p} (guard : mate r u≠v) : s(w,mate r w)≠s(u,v) := by
    intro eqv
    rcases Sym2.eq_iff.mp eqv with ⟨wu,mv⟩|⟨wv,mu⟩
    · exact guard (wu ▸ mv)
    · exact guard (mu ▸ ((frame r).invol w).trans wv)
  have three (w) (u : Uses Q w (mate r w)) : w.2∈S := by
    change s(w,mate r w)∈edges Q at u
    rw [new] at u
    simp only [Multiset.mem_add,Multiset.mem_singleton] at u
    have cc : s(w,mate r w)∈E := by
      rcases u with (keep|bad)|bad
      · exact keep
      · exact False.elim ((nonmatch rrim) (bad.trans Sym2.eq_swap))
      · exact False.elim ((nonmatch lrim) bad)
    have used : Uses P w (mate r w) := by simp only [Uses,old,Multiset.mem_add]; exact .inl (.inl cc)
    rcases palette _ used with yes|eb|ea
    · exact yes
    · exact False.elim (Multiset.disjoint_left.mp outB cc (Multiset.mem_singleton.mpr eb))
    · exact False.elim (Multiset.disjoint_left.mp outA (Multiset.mem_add.mpr (.inl cc)) (Multiset.mem_singleton.mpr ea))
  by_contra fail
  have bound:=four_colours_necessary r ord h nd leg span fail steps.reach S three
  omega

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.crossed_two_colour_repair
