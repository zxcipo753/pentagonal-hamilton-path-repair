import FiveRings
import HoleCoreCycles
import SealedSwitch

namespace CubicTrap.HoleSubdivision.HoleGraph
open private triangle from HoleGraph
open private unmarked_adj from HoleCoreCycles
open private from_mark from HoleCoverage
open private between_pair from HoleGraph
open private core_iff from HoleDegree
variable {V : Type} (G : SimpleGraph V) (h : V)
open scoped Classical

private theorem old_ne_new (a : Old G h) (m : New G h) : a.val ≠ m.val :=
  fun eqv => a.property.2 (eqv ▸ m.property)

/-- Ordinary edge linking two of the six ports, with their subdivision labels. -/
def Gate (f : Sym2 (Old G h)) : Prop :=
  ∃ (a b : Old G h) (i j : New G h), f=s(a,b) ∧ i≠j ∧
    G.Adj i.val a.val ∧ G.Adj a.val b.val ∧ G.Adj b.val j.val

private theorem gate_five {a b : Old G h} {i j : New G h} (ij : i≠j)
    (ia : G.Adj i.val a.val) (ab : G.Adj a.val b.val) (bj : G.Adj b.val j.val) :
    FiveAt G h {h,i.val,a.val,b.val,j.val} := by
  refine ⟨i.val,a.val,b.val,j.val,⟨?_,i.property,ia,ab,bj,j.property.symm⟩,rfl⟩
  have iv : i.val≠j.val := fun eqv => ij (Subtype.ext eqv)
  have na := old_ne_new G h
  simp [a.property.1.symm,b.property.1.symm,i.property.ne,j.property.ne,ab.ne,iv,
    na a j,na b j,(na a i).symm,(na b i).symm]

private theorem gate_exists (cyc : ∃ S, FiveAt G h S) (large : 5≤G.egirth) :
    ∃ f, Gate G h f := by
  obtain ⟨_,i,a,b,j,⟨nd,hi,ia,ab,bj,jh⟩,_⟩ := cyc
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at nd
  have oa : a≠h ∧ ¬G.Adj h a := ⟨Ne.symm nd.1.2.1,fun ha => triangle G large hi ia ha.symm⟩
  have ob : b≠h ∧ ¬G.Adj h b := ⟨Ne.symm nd.1.2.2.1,fun hb => triangle G large hb bj jh⟩
  have ij : i≠j := nd.2.1.2.2
  exact ⟨_,⟨a,oa⟩,⟨b,ob⟩,⟨i,hi⟩,⟨j,jh.symm⟩,rfl,fun hv => ij (congrArg Subtype.val hv),ia,ab,bj⟩

private theorem old_in_five (a b x : Old G h) (i j : New G h)
    (mem : x.val∈({h,i.val,a.val,b.val,j.val}: Set V)) : x=a ∨ x=b := by
  have na := old_ne_new G h
  rcases mem with (_|_|_|_|_)
  all_goals first | exact (x.property.1 (by assumption)).elim
                  | exact (na x i (by assumption)).elim
                  | exact (na x j (by assumption)).elim
                  | exact .inl (Subtype.ext (by assumption))
                  | exact .inr (Subtype.ext (by assumption))

/-- A unique pentagon through h gives exactly one unmarked cross-edge on
the six vertices incident to the marked matching. -/
theorem unique_gate (large : 5≤G.egirth) (unique : ∃! S, FiveAt G h S) :
    ∃! f, Gate G h f := by
  obtain ⟨f,gf⟩ := gate_exists G h unique.exists large
  refine ⟨f,gf,?_⟩
  rintro _ ⟨a,b,i,j,rfl,ij,ia,ab,bj⟩
  obtain ⟨x,y,k,l,rfl,kl,kx,xy,yl⟩ := gf
  have eqv := unique.unique (gate_five G h ij ia ab bj) (gate_five G h kl kx xy yl)
  have old (v : Old G h) (on : v.val∈({h,i.val,a.val,b.val,j.val}: Set V)) : v=x ∨ v=y :=
    old_in_five G h x y v k l (eqv ▸ on)
  rcases old a (by simp) with na|na <;> rcases old b (by simp) with nb|nb
  · exact (ab.ne (congrArg Subtype.val (na.trans nb.symm))).elim
  · exact Sym2.eq_iff.mpr (.inl ⟨na,nb⟩)
  · exact Sym2.eq_iff.mpr (.inr ⟨na,nb⟩)
  · exact (ab.ne (congrArg Subtype.val (na.trans nb.symm))).elim

def MarkPort (x : Old G h) : Prop := ∃ y i, mark G h s(x,y)=some i

/-- The induced graph on the six marked endpoints consists of the three
marked matching edges together with exactly one ordinary edge. -/
theorem induced_mark_ports [Fintype V] [DecidableRel G.Adj] (cub : ∀ x,G.degree x=3)
    (large : 5≤G.egirth) (uniq : ∃! S, FiveAt G h S) :
    ∃ e, Gate G h e ∧ ∀ a b : Old G h, MarkPort G h a → MarkPort G h b →
      (core G h a b=true ↔ (mark G h s(a,b)).isSome=true ∨ s(a,b)=e) := by
  obtain ⟨e,ge,one⟩ := unique_gate G h large uniq
  refine ⟨e,ge,?_⟩
  rintro a b ⟨c,i,mi⟩ ⟨d,j,mj⟩
  constructor
  · intro arc
    cases lab : mark G h s(a,b) with
    | some k => exact .inl rfl
    | none =>
      have ab := unmarked_adj G h arc lab
      have ai := ((between_pair G h a c i).mp (from_mark G h mi)).2.1
      have bj := ((between_pair G h b d j).mp (from_mark G h mj)).2.1
      have ij : i≠j := by rintro rfl; exact triangle G large ab bj ai.symm
      exact .inr (one _ ⟨a,b,i,j,rfl,ij,ai.symm,ab,bj⟩)
  · rintro (marked|same)
    · obtain ⟨m,lm⟩ := Option.isSome_iff_exists.mp marked
      exact (core_mark_system G h cub large).edge _ _ _ lm
    · obtain ⟨x,y,k,l,edge,_,_,xy,_⟩ := ge
      rcases Sym2.eq_iff.mp (same.trans edge) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact (core_iff G h ..).mpr (.inl xy)
      · exact (core_iff G h ..).mpr (.inl xy.symm)

end CubicTrap.HoleSubdivision.HoleGraph
#print axioms CubicTrap.HoleSubdivision.HoleGraph.induced_mark_ports
