import FirstContactObstruction
import LongTailRingRepair
import HaarReferenceExchange

namespace CubicTrap.PentagonFactor.ThetaDistance
open Posa PosaExchange Alternating SharpRepair RootMoves CrossedContacts
open private PosaExchange.join_edges from DoubleShortcut
open private CubicTrap.PentagonFactor.CrossedContacts.disjoint_ends from FirstContactObstruction

variable {α : Type} {e : α → α → Bool}

def strand {b c : α} {S : Fin 3 → List α} (d : ContactData e b c S) (i : Fin 3) :=
  edges (S i)+{s(b,d.first i)}+{s(c,d.last i)}

def inventory {b c : α} {S : Fin 3 → List α} (d : ContactData e b c S) :=
  strand d 0 + strand d 1 + strand d 2

private theorem layout_edges {b c : α} {S : Fin 3 → List α} (d : ContactData e b c S) (i m j : Fin 3) :
    edges (layout b c S i m j)=edges (S i)+edges (S m)+edges (S j)+
      {s(b,d.first i)}+{s(b,d.first m)}+{s(c,d.last m)}+{s(c,d.last j)} := by
  have front : (S i).reverse.getLast?=some (d.first i) := by simpa using d.front i
  have tip : (S j).reverse.head?=some (d.last j) := by simpa using d.back j
  have ne : S m≠[] := by rintro eq; have h:=d.back m; simp [eq] at h
  have middle : ((S i).reverse ++ b :: S m).getLast? = some (d.last m) := by
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    change ([b]++S m).getLast?=_
    rw [List.getLast?_append_of_ne_nil _ ne,d.back]
  unfold layout
  rw [PosaExchange.join_edges middle (show (c::(S j).reverse).head?=some c from rfl)]
  rw [PosaExchange.join_edges front (show (b::S m).head?=some b from rfl)]
  have mid := PosaExchange.join_edges (show [b].getLast?=some b by simp) (d.front m)
  have endp := PosaExchange.join_edges (show [c].getLast?=some c by simp) tip
  simp only [List.singleton_append] at mid endp
  rw [mid,endp,reverse_edges,reverse_edges]
  simp only [edges,zero_add]
  rw [show s(d.first i,b)=s(b,d.first i) from Sym2.eq_swap,show s(d.last m,c)=s(c,d.last m) from Sym2.eq_swap]
  abel

private theorem edge_row {b c : α} {S : Fin 3 → List α} (d : ContactData e b c S) (i m j : Fin 3) :
    edges (layout b c S i m j)+{s(c,d.last i)}+{s(b,d.first j)}=strand d i+strand d m+strand d j := by
  rw [layout_edges d]
  unfold strand
  abel

theorem layout_inventory {b c : α} {S : Fin 3 → List α} (d : ContactData e b c S)
    (i m j : Fin 3) (im : i≠m) (mj : m≠j) (ij : i≠j) :
    edges (layout b c S i m j)+{s(c,d.last i)}+{s(b,d.first j)}=inventory d := by
  rw [edge_row,inventory]
  have six : ∀ i m j : Fin 3,i≠m → m≠j → i≠j →
      (i=0 ∧ m=1 ∧ j=2) ∨ (i=0 ∧ m=2 ∧ j=1) ∨ (i=1 ∧ m=0 ∧ j=2) ∨
      (i=1 ∧ m=2 ∧ j=0) ∨ (i=2 ∧ m=0 ∧ j=1) ∨ (i=2 ∧ m=1 ∧ j=0) := by decide
  rcases six i m j im mj ij with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> abel

private theorem opposite_cost {k : ℕ} {P Q : List α} (cost : AtMost k P Q) : AtMost k Q P := by
  obtain ⟨s,r,a,pr,qa,cr,ca⟩ := cost
  exact ⟨s,a,r,qa,pr,ca,cr⟩

private theorem raise_cost {k l : ℕ} {P Q : List α} (cost : AtMost k P Q) (le : k≤l) : AtMost l P Q := by
  obtain ⟨s,r,a,pr,qa,cr,ca⟩ := cost
  exact ⟨s,r,a,pr,qa,cr.trans le,ca.trans le⟩

/-- The layout cost is paid only by used external edges and by the two
cut edges if the target actually uses them. -/
theorem layout_cost [DecidableEq α] {b c : α} {S : Fin 3 → List α} (d : ContactData e b c S)
    (i m j : Fin 3) (im : i≠m) (mj : m≠j) (ij : i≠j) (Q : List α)
    (nd : Q.Nodup) (len : Q.length=(layout b c S i m j).length) :
    let R := (edges Q).toFinset
    let U := R\(inventory d).toFinset
    let cuts : Finset (Sym2 α) := {s(c,d.last i),s(b,d.first j)}
    AtMost (U.card+(R∩cuts).card) (layout b c S i m j) Q := by
  let R := (edges Q).toFinset
  let U := R\(inventory d).toFinset
  let cuts : Finset (Sym2 α) := {s(c,d.last i),s(b,d.first j)}
  let pay := U ∪ (R∩cuts)
  have cover (a) (ha : a∈edges Q) (off : a∉edges (layout b c S i m j)) : a∈pay.val := by
    have r : a∈R := Multiset.mem_toFinset.mpr ha
    by_cases core : a∈inventory d
    · rw [←layout_inventory d i m j im mj ij] at core
      simp only [Multiset.mem_add,Multiset.mem_singleton,off,false_or] at core
      exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨r,by simpa [cuts] using core⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨r,fun h=>core (Multiset.mem_toFinset.mp h)⟩)
  exact raise_cost (opposite_cost (atMost_of_exceptional_edges nd len pay.val cover)) (Finset.card_union_le _ _)



private theorem absent_cuts {b c : α} {S : Fin 3 → List α} (d : ContactData e b c S)
    (nd : (layout b c S 0 1 2).Nodup) (i m j : Fin 3) (im : i≠m) (mj : m≠j) (ij : i≠j) :
    ¬Uses (layout b c S i m j) c (d.last i) ∧ ¬Uses (layout b c S i m j) b (d.first j) := by
  have ff := CubicTrap.PentagonFactor.CrossedContacts.disjoint_ends
    (fun t=>List.mem_of_mem_head? (Option.mem_def.mpr (d.front t))) nd
  have ll := CubicTrap.PentagonFactor.CrossedContacts.disjoint_ends
    (fun t=>List.mem_of_getLast? (d.back t)) nd
  obtain ⟨_,_,rot⟩ := arrange d i m j im mj ij
  have np := (reach_perm rot.reach).nodup_iff.mpr nd
  let P := layout b c S i m j
  have front : Uses P b (d.first i) ∧ Uses P b (d.first m) := by
    simp [P,Uses,layout_edges d]
  have back : Uses P c (d.last m) ∧ Uses P c (d.last j) := by
    simp [P,Uses,layout_edges d]
  constructor
  · intro use
    rcases neighbors_of_two np (fun eqv=>mj (ll eqv)) back.1 back.2 use with eqv|eqv
    · exact im (ll eqv)
    · exact ij (ll eqv)
  · intro use
    rcases neighbors_of_two np (fun eqv=>im (ff eqv)) front.1 front.2 use with eqv|eqv
    · exact ij (ff eqv).symm
    · exact mj (ff eqv).symm

/-- Exact simultaneous exchange cost for a prescribed pair of theta cuts. -/
theorem layout_cost_iff [DecidableEq α] {b c : α} {S : Fin 3 → List α} (d : ContactData e b c S)
    (nd : (layout b c S 0 1 2).Nodup) (i m j : Fin 3) (im : i≠m) (mj : m≠j) (ij : i≠j)
    (Q : List α) (perm : (layout b c S 0 1 2).Perm Q) (k : ℕ) :
    let R := (edges Q).toFinset
    let U := R\(inventory d).toFinset
    let cuts : Finset (Sym2 α) := {s(c,d.last i),s(b,d.first j)}
    AtMost k (layout b c S i m j) Q ↔ U.card+(R∩cuts).card≤k := by
  let P := layout b c S i m j
  let R := (edges Q).toFinset
  let E := (inventory d).toFinset
  let U := R\E
  let cuts : Finset (Sym2 α) := {s(c,d.last i),s(b,d.first j)}
  obtain ⟨_,_,rot⟩ := arrange d i m j im mj ij
  have perms := (reach_perm rot.reach).trans perm
  have nq := perm.nodup_iff.mp nd
  have inventory' := layout_inventory d i m j im mj ij
  have notCuts := absent_cuts d nd i m j im mj ij
  have core : (edges P).toFinset⊆E := by
    intro a h
    apply Multiset.mem_toFinset.mpr
    rw [←inventory']
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl (Multiset.mem_toFinset.mp h))))
  have inCore : cuts⊆E := by
    intro a h
    apply Multiset.mem_toFinset.mpr
    rw [←inventory']
    rcases Finset.mem_insert.mp h with rfl|second
    · simp
    · obtain rfl := Finset.mem_singleton.mp second
      simp
  have cutExcludes {a} (inside : a∈cuts) : a∉(edges P).toFinset := by
    rcases Finset.mem_insert.mp inside with rfl|one
    · exact fun h=>notCuts.1 (Multiset.mem_toFinset.mp h)
    · obtain rfl := Finset.mem_singleton.mp one
      exact fun h=>notCuts.2 (Multiset.mem_toFinset.mp h)
  constructor
  · rintro ⟨shared,removed,added,old,new,_,bound⟩
    have dis : Disjoint U (R∩cuts) := Finset.disjoint_left.mpr (fun _ unm cm =>
      (Finset.mem_sdiff.mp unm).2 (inCore (Finset.mem_inter.mp cm).2))
    have inc : U∪(R∩cuts)⊆added.toFinset := by
      intro a ha
      have side : a∈R ∧ a∉(edges P).toFinset := by
        rcases Finset.mem_union.mp ha with ext|atc
        · obtain ⟨ar,ao⟩ := Finset.mem_sdiff.mp ext
          exact ⟨ar,fun h=>ao (core h)⟩
        · obtain ⟨ar,ac⟩ := Finset.mem_inter.mp atc
          exact ⟨ar,cutExcludes ac⟩
      have ar := Multiset.mem_toFinset.mp side.1
      rw [new] at ar
      exact Multiset.mem_toFinset.mpr ((Multiset.mem_add.mp ar).resolve_left (fun held=>side.2
        (Multiset.mem_toFinset.mpr (old ▸ Multiset.mem_add.mpr (.inl held)))))
    change U.card+(R∩cuts).card≤k
    rw [←Finset.card_union_of_disjoint dis]
    exact ((Finset.card_le_card inc).trans added.toFinset_card_le).trans bound
  · exact raise_cost (layout_cost d i m j im mj ij Q nq perms.length_eq.symm)

private theorem misses (Q : List α) (nd : Q.Nodup) (p : α) (N : Fin 3 → α) (inj : Function.Injective N) :
    ∃i, ¬Uses Q p (N i) := by
  by_contra! allUsed
  have either := neighbors_of_two nd (show N 0≠N 1 from fun same=>(by decide : (0 : Fin 3)≠1) (inj same))
    (allUsed 0) (allUsed 1) (allUsed 2)
  rcases either with u|u
  all_goals have := inj u; contradiction

open scoped Classical in
/-- The least exchange cost over all six theta preparations is the number
of used external chords, with a surcharge of one exactly when no distinct
cut corridors can avoid target edges at both poles. -/
theorem optimal_theta_cost [DecidableEq α] {b c : α} {S : Fin 3 → List α}
    (d : ContactData e b c S) (nd : (layout b c S 0 1 2).Nodup)
    (Q : List α) (perm : (layout b c S 0 1 2).Perm Q) (k : ℕ) :
    let U := (edges Q).toFinset \ (inventory d).toFinset
    let free := ∃i j : Fin 3, i≠j ∧ ¬Uses Q c (d.last i) ∧ ¬Uses Q b (d.first j)
    (∃i m j : Fin 3,i≠m ∧ m≠j ∧ i≠j ∧ AtMost k (layout b c S i m j) Q) ↔
      U.card + (if free then 0 else 1) ≤ k := by
  classical
  let R := (edges Q).toFinset
  let U := R\(inventory d).toFinset
  let free := ∃i j : Fin 3, i≠j ∧ ¬Uses Q c (d.last i) ∧ ¬Uses Q b (d.first j)
  let hit (i j : Fin 3) := R ∩ {s(c,d.last i),s(b,d.first j)}
  have empty (i j : Fin 3) : (hit i j).card=0 ↔ ¬Uses Q c (d.last i) ∧ ¬Uses Q b (d.first j) := by
    rw [Finset.card_eq_zero]
    constructor
    · intro eq
      constructor
      · intro use
        have m : s(c,d.last i)∈hit i j := Finset.mem_inter.mpr ⟨Multiset.mem_toFinset.mpr use,by simp⟩
        simp [eq] at m
      · intro use
        have m : s(b,d.first j)∈hit i j := Finset.mem_inter.mpr ⟨Multiset.mem_toFinset.mpr use,by simp⟩
        simp [eq] at m
    · rintro ⟨l,r⟩
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro a ha
      obtain ⟨inside,opt⟩ := Finset.mem_inter.mp ha
      rcases Finset.mem_insert.mp opt with rfl|atb
      · exact l (Multiset.mem_toFinset.mp inside)
      · obtain rfl := Finset.mem_singleton.mp atb
        exact r (Multiset.mem_toFinset.mp inside)
  have third (i j : Fin 3) (ne : i≠j) : ∃m,i≠m ∧ m≠j :=
    (show ∀i j:Fin 3,i≠j → ∃m,i≠m ∧ m≠j by decide) i j ne
  change _ ↔ U.card + (if free then 0 else 1) ≤ k
  constructor
  · rintro ⟨i,m,j,im,mj,ij,cost⟩
    have bound := (layout_cost_iff d nd i m j im mj ij Q perm k).mp cost
    change U.card+(hit i j).card≤k at bound
    by_cases f : free
    · rw [if_pos f]; omega
    · have positive : (hit i j).card≠0 := fun z=>f ⟨i,j,ij,(empty i j).mp z⟩
      rw [if_neg f]; omega
  · intro bound
    by_cases f : free
    · obtain ⟨i,j,ij,li,rj⟩:=f
      obtain ⟨m,im,mj⟩:=third i j ij
      refine ⟨i,m,j,im,mj,ij,(layout_cost_iff d nd i m j im mj ij Q perm k).mpr ?_⟩
      change U.card+(hit i j).card≤k
      rw [(empty i j).mpr ⟨li,rj⟩]
      simpa [if_pos (show free from ⟨i,j,ij,li,rj⟩)] using bound
    · have inj := CubicTrap.PentagonFactor.CrossedContacts.disjoint_ends
        (fun i=>List.mem_of_getLast? (d.back i)) nd
      obtain ⟨i,off⟩:=misses Q (perm.nodup_iff.mp nd) c d.last inj
      obtain ⟨j,ij⟩ := (show ∀i : Fin 3, ∃j : Fin 3, i≠j by decide) i
      obtain ⟨m,im,mj⟩:=third i j ij
      refine ⟨i,m,j,im,mj,ij,(layout_cost_iff d nd i m j im mj ij Q perm k).mpr ?_⟩
      have inc : hit i j ⊆ ({s(b,d.first j)} : Finset (Sym2 α)) := by
        intro x hx
        obtain ⟨inside,can⟩ := Finset.mem_inter.mp hx
        rcases Finset.mem_insert.mp can with rfl|r
        · exact (off (Multiset.mem_toFinset.mp inside)).elim
        · exact r
      have cap := Finset.card_le_card inc
      rw [Finset.card_singleton] at cap
      rw [if_neg f] at bound
      exact (Nat.add_le_add_left cap _).trans bound

/-- A target spending at most one external chord admits a genuine terminal
two-edge repair from the given original theta order. Two external chords
suffice when its two free cuts can be chosen on different corridors. -/
theorem repair_by_one_or_two [DecidableEq α] {b c h : α} {S : Fin 3 → List α}
    {k : α → α → Bool} (d : ContactData k b c S)
    (sub : ∀ x y,k x y=true → e x y=true)
    (nd : (layout b c S 0 1 2).Nodup) (Q : List α) (perm : (layout b c S 0 1 2).Perm Q)
    (legal : EdgeChain e Q) (expose : ∃z, IsEnd Q z ∧ e z h=true)
    (small : let w:=((edges Q).toFinset\(inventory d).toFinset).card
       w≤1 ∨ (w≤2 ∧ ∃i j : Fin 3,i≠j ∧ ¬Uses Q c (d.last i) ∧ ¬Uses Q b (d.first j))) :
    TerminalRepair e (layout b c S 0 1 2) h := by
  classical
  let w:=((edges Q).toFinset\(inventory d).toFinset).card
  let free:=∃i j : Fin 3,i≠j ∧ ¬Uses Q c (d.last i) ∧ ¬Uses Q b (d.first j)
  have budget : w+(if free then 0 else 1)≤2 := by
    rcases small with one|⟨two,hf⟩
    · change w≤1 at one
      split <;> omega
    · simpa [show free from hf] using two
  obtain ⟨i,m,j,im,mj,ij,cost⟩ := (optimal_theta_cost d nd Q perm 2).mpr budget
  obtain ⟨_,_,rot⟩ := arrange d i m j im mj ij
  exact ⟨_,Q,CubicTrap.PentagonFactor.Reach.change_relation rot.reach sub,
    (reach_perm rot.reach).trans perm,cost,legal,expose⟩

end CubicTrap.PentagonFactor.ThetaDistance
#print axioms CubicTrap.PentagonFactor.ThetaDistance.layout_cost
#print axioms CubicTrap.PentagonFactor.ThetaDistance.repair_by_one_or_two
#print axioms CubicTrap.PentagonFactor.ThetaDistance.layout_cost_iff
#print axioms CubicTrap.PentagonFactor.ThetaDistance.optimal_theta_cost
