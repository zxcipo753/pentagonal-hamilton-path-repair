import PentagonGate

namespace CubicTrap.HoleSubdivision.HoleGraph
open private ordinary_next unmarked_adj from HoleCoreCycles
open private from_mark from HoleCoverage
open private between_pair from HoleGraph
open private old_ne_new from PentagonGate
variable {V : Type} (G : SimpleGraph V) (h : V)
open scoped Classical

private theorem turn {a b c d e : V} (ring : Ring5 G a b c d e) : Ring5 G b c d e a := by
  obtain ⟨nd,ab,bc,cd,de,ea⟩ := ring
  have perm : [a,b,c,d,e].Perm [b,c,d,e,a] := List.perm_append_comm (l₁:=[a]) (l₂:=[b,c,d,e])
  exact ⟨perm.nodup_iff.mp nd,bc,cd,de,ea,ab⟩

theorem five_support {x S} (fy : FiveAt G x S) : x∈S := by
  obtain ⟨a,b,c,d,_,rfl⟩ := fy
  simp

theorem five_reroot {x v S} (fy : FiveAt G x S) (mem : v∈S) : FiveAt G v S := by
  obtain ⟨a,b,c,d,ring,rfl⟩ := fy
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact ⟨a,b,c,d,ring,rfl⟩
  · refine ⟨b,c,d,x,turn G ring,?_⟩
    ext; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; tauto
  · refine ⟨c,d,x,a,turn G (turn G ring),?_⟩
    ext; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; tauto
  · refine ⟨d,x,a,b,turn G (turn G (turn G ring)),?_⟩
    ext; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; tauto
  · refine ⟨x,a,b,c,turn G (turn G (turn G (turn G ring))),?_⟩
    ext; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; tauto

structure CoreRim (a b c d : Old G h) : Prop where
  ab : core G h a b=true
  bc : core G h b c=true
  cd : core G h c d=true
  da : core G h d a=true
  ac : a≠c
  bd : b≠d

def CoreSquare (S : Set (Old G h)) : Prop :=
  ∃ a b c d,CoreRim G h a b c d ∧ S={a,b,c,d}

private theorem successor {a b c d : Old G h} (u : CoreRim G h a b c d) :
    CoreRim G h b c d a := ⟨u.bc,u.cd,u.da,u.ab,u.bd,u.ac.symm⟩

private theorem apart {a b : Old G h} (arc : core G h a b=true) : a≠b := by
  rintro rfl
  rw [loopless] at arc
  contradiction

private theorem expand_square [Fintype V] [DecidableRel G.Adj] (cub : ∀ v,G.degree v=3)
    (girth : 5≤G.egirth) (unique : ∃! S,FiveAt G h S)
    {a b c d : Old G h} (sq : CoreRim G h a b c d) {i : New G h}
    (lab : mark G h s(a,b)=some i) :
    FiveAt G i.val (insert i.val (Subtype.val '' ({a,b,c,d} : Set (Old G h)))) := by
  classical
  have sys := core_mark_system G h cub girth
  have ba : mark G h s(b,a)=some i := by rwa [Sym2.eq_swap]
  have bc := ordinary_next G h cub girth ba sq.ac sq.bc
  have da := (ordinary_next G h cub girth lab sq.bd (sys.symmetric _ _ sq.da)).symm
  have cd : G.Adj c.val d.val := by
    cases m : mark G h s(c,d) with
    | none => exact unmarked_adj G h sq.cd m
    | some j =>
      have iv := (between_pair G h a b i).mp (from_mark G h lab)
      have jv := (between_pair G h c d j).mp (from_mark G h m)
      have ij : i≠j := by
        rintro rfl
        rcases Sym2.eq_iff.mp (sys.unique _ _ _ lab m) with eqv|eqv
        · exact sq.ac eqv.1
        · exact (apart G h sq.da) eqv.1.symm
      obtain ⟨_,_,only⟩ := unique_gate G h girth unique
      have g1 := only s(b,c) ⟨b,c,i,j,rfl,ij,iv.2.2.symm,bc,jv.2.1⟩
      have g2 := only s(a,d) ⟨a,d,i,j,rfl,ij,iv.2.1.symm,da.symm,jv.2.2⟩
      rcases Sym2.eq_iff.mp (g1.trans g2.symm) with e|e
      · exact ((apart G h sq.ab) e.1.symm).elim
      · exact (sq.bd e.1).elim
  obtain ⟨_,ai,bi⟩ := (between_pair G h a b i).mp (from_mark G h lab)
  have ac : a.val ≠ c.val := fun h => sq.ac (Subtype.ext h)
  have bd : b.val ≠ d.val := fun h => sq.bd (Subtype.ext h)
  have ab : a.val ≠ b.val := fun h => apart G _ sq.ab (Subtype.ext h)
  have out (u : Old G h) := (old_ne_new G h u i).symm
  refine ⟨b.val,c.val,d.val,a.val,⟨?_,bi.symm,bc,cd,da,ai⟩,?_⟩
  · simp [out,bc.ne,cd.ne,da.ne,bd,ac.symm,ab.symm]
  · ext v
    simp only [Set.image_insert_eq,Set.image_singleton,Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto

/-- When the pentagon through h is unique, every core square expands to a
five-cycle at one neighbour of h; all other vertices lie outside its star. -/
theorem square_expands_at_one_mark [Fintype V] [DecidableRel G.Adj] (cub : ∀ v,G.degree v=3)
    (girth : 5≤G.egirth) (unique : ∃! S,FiveAt G h S) {S} (qs : CoreSquare G h S) :
    ∃ i : New G h, FiveAt G i.val (insert i.val (Subtype.val '' S)) := by
  obtain ⟨a,b,c,d,sq,rfl⟩ := qs
  rcases core_square_has_mark G h girth a b c d sq.ab sq.bc sq.cd sq.da sq.ac sq.bd with edge|edge|edge|edge
  all_goals obtain ⟨i,lab⟩ := Option.isSome_iff_exists.mp edge
  · exact ⟨i,expand_square G h cub girth unique sq lab⟩
  all_goals refine ⟨i,?_⟩
  · have s : ({a,b,c,d}:Set (Old G h))={b,c,d,a} := by ext; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; tauto
    rw [s]; exact expand_square G h cub girth unique (successor G h sq) lab
  · have s : ({a,b,c,d}:Set (Old G h))={c,d,a,b} := by ext; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; tauto
    rw [s]; exact expand_square G h cub girth unique (successor G h (successor G h sq)) lab
  · have s : ({a,b,c,d}:Set (Old G h))={d,a,b,c} := by ext; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; tauto
    rw [s]; exact expand_square G h cub girth unique (successor G h (successor G h (successor G h sq))) lab

end CubicTrap.HoleSubdivision.HoleGraph
#print axioms CubicTrap.HoleSubdivision.HoleGraph.square_expands_at_one_mark
