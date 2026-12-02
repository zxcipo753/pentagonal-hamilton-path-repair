import SquareExpansion

namespace CubicTrap.HoleSubdivision.HoleGraph
open private triangle between_pair from HoleGraph
open private core_iff from HoleDegree
open private markAt from HoleNeighborhood
open scoped Classical
variable {V : Type} (G : SimpleGraph V) (h : V)

private theorem third {α : Type} [Fintype α] (size : Fintype.card α=3) (i j : α) (ij : i≠j) :
    ∃ k : α, k≠i ∧ k≠j ∧ ∀ v,v=i ∨ v=j ∨ v=k := by
  classical
  let U := (Finset.univ.erase i).erase j
  have memJ : j∈(Finset.univ.erase i) := by simp [Ne.symm ij]
  have one : U.card=1 := by simp [U,Finset.card_erase_of_mem memJ,size]
  obtain ⟨k,eqv⟩ := Finset.card_eq_one.mp one
  have mem : k∈U := by simp [eqv]
  have distinct (v) : v∈U ↔ v≠j ∧ v≠i := by simp [U]
  refine ⟨k,((distinct k).mp mem).2,((distinct k).mp mem).1,?_⟩
  intro v
  by_cases vi : v=i
  · exact .inl vi
  by_cases vj : v=j
  · exact .inr (.inl vj)
  · have yes := (distinct v).mpr ⟨vj,vi⟩
    exact .inr (.inr (by simpa [eqv] using yes))

private theorem external_label [Fintype V] [DecidableRel G.Adj] (cub : ∀ v,G.degree v=3)
    (large : 5≤G.egirth) {S} (atH : FiveAt G h S) :
    ∃ k : New G h, ∀ i : New G h, i.val∈S ↔ i≠k := by
  classical
  obtain ⟨i,a,b,j,⟨nd,hi,ia,ab,bj,jh⟩,rfl⟩ := atH
  have ai : ¬G.Adj h a := fun ha => triangle G large hi ia ha.symm
  have bi : ¬G.Adj h b := fun hb => triangle G large hb bj jh
  have ij : i≠j := by simp at nd; tauto
  let L : New G h := ⟨i,hi⟩
  let R : New G h := ⟨j,jh.symm⟩
  have card : Fintype.card (New G h)=3 := (G.card_neighborSet_eq_degree h).trans (cub h)
  obtain ⟨k,kl,kr,all⟩ := third card L R (fun eqv => ij (congrArg Subtype.val eqv))
  refine ⟨k,?_⟩
  intro t
  have classify : t.val ∈ ({h,i,a,b,j} : Set V) ↔ t=L ∨ t=R := by
    constructor
    · rintro (th|ti|ta|tb|tj)
      · exact (t.property.ne th.symm).elim
      · exact .inl (Subtype.ext ti)
      · exact (ai (ta ▸ t.property)).elim
      · exact (bi (tb ▸ t.property)).elim
      · exact .inr (Subtype.ext tj)
    · rintro (rfl|rfl) <;> simp [L,R]
  rw [classify]
  constructor
  · rintro (rfl|rfl)
    · exact Ne.symm kl
    · exact Ne.symm kr
  · intro ne
    exact (all t).elim Or.inl (fun rest => .inr (rest.resolve_right ne))

private theorem disjoint_or_equal (unique : OnePentagon G) {S T : Set V} {x y}
    (left : FiveAt G x S) (right : FiveAt G y T) {v} (vs : v∈S) (vt : v∈T) : S=T :=
  (unique v).unique (five_reroot G left vs) (five_reroot G right vt)

private theorem square_from_external [Fintype V] [DecidableRel G.Adj] (cub : ∀v,G.degree v=3)
    (large : 5≤G.egirth) (uniq : OnePentagon G) {S} (parent : FiveAt G h S)
    {k : New G h} (ext : ∀ i : New G h,i.val∈S ↔ i≠k) {T} (child : FiveAt G k.val T) :
    ∃ U : Set (Old G h), CoreSquare G h U ∧ T=insert k.val (Subtype.val '' U) := by
  classical
  have kn : k.val∉S := fun mem => ((ext k).mp mem) rfl
  have apart {y} (inS : y∈S) (inT : y∈T) : False :=
    kn (disjoint_or_equal G uniq parent child inS inT ▸ five_support G child)
  have old {v : V} (vt : v∈T) (vk : v≠k.val) : v≠h ∧ ¬G.Adj h v := by
    refine ⟨fun eqv => apart (five_support G parent) (eqv ▸ vt),?_⟩
    intro near
    let m : New G h := ⟨v,near⟩
    have mk : m≠k := fun eqv => vk (congrArg Subtype.val eqv)
    exact apart ((ext m).mpr mk) vt
  obtain ⟨a,b,c,d,⟨nd,ka,ab,bc,cd,dk⟩,rfl⟩ := child
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at nd
  let A : Old G h := ⟨a,old (by simp) (Ne.symm nd.1.1)⟩
  let B : Old G h := ⟨b,old (by simp) (Ne.symm nd.1.2.1)⟩
  let C : Old G h := ⟨c,old (by simp) (Ne.symm nd.1.2.2.1)⟩
  let D : Old G h := ⟨d,old (by simp) (Ne.symm nd.1.2.2.2)⟩
  refine ⟨{A,B,C,D},⟨A,B,C,D,?_,rfl⟩,by simp only [Set.image_insert_eq,Set.image_singleton]; rfl⟩
  refine ⟨(core_iff G h ..).mpr (.inl ab),(core_iff G h ..).mpr (.inl bc),(core_iff G h ..).mpr (.inl cd),?_,
    fun eqv => nd.2.1.2.1 (congrArg Subtype.val eqv),fun eqv => nd.2.2.1.2 (congrArg Subtype.val eqv)⟩
  have da : D≠A := fun eqv => nd.2.1.2.2 (congrArg Subtype.val eqv.symm)
  exact (core_mark_system G h cub large).edge D A k (markAt G h large da dk ka)

/-- In a finite cubic graph of girth at least five with exactly one
pentagon through each vertex, puncturing at any vertex and suppressing its
neighbours leaves exactly one square. Its expansion is the pentagon of the
unique external neighbour of the hole. -/
theorem unique_core_square [Fintype V] [DecidableRel G.Adj] (cub : ∀v,G.degree v=3)
    (large : 5≤G.egirth) (uniq : OnePentagon G) : ∃! S, CoreSquare G h S := by
  classical
  obtain ⟨S,parent,_⟩ := uniq h
  obtain ⟨k,ext⟩ := external_label G h cub large parent
  obtain ⟨T,child,_⟩ := uniq k.val
  obtain ⟨U,square,supp⟩ := square_from_external G h cub large uniq parent ext child
  refine ⟨U,square,?_⟩
  intro W sw
  obtain ⟨i,other⟩ := square_expands_at_one_mark G h cub large (uniq h) sw
  have noH : h∉insert i.val (Subtype.val '' W) := by
    rintro (hi|⟨v,_,eqv⟩)
    · exact i.property.ne hi
    · exact v.property.1 eqv
  have ik : i=k := by
    by_contra diff
    have same := disjoint_or_equal G uniq parent other ((ext i).mpr diff) (five_support G other)
    exact noH (same ▸ five_support G parent)
  subst i
  have same := (uniq k.val).unique other child
  rw [supp] at same
  have members (u : Old G h) (A : Set (Old G h)) :
      u.val∈insert k.val (Subtype.val '' A) ↔ u∈A := by
    have ne : u.val≠k.val := fun h' => u.property.2 (h' ▸ k.property)
    constructor
    · rintro (bad|⟨v,hv,eqv⟩)
      · exact (ne bad).elim
      · exact Subtype.ext eqv ▸ hv
    · intro mem
      exact .inr ⟨u,mem,rfl⟩
  ext u
  exact (members u W).symm.trans (same ▸ members u U)

end CubicTrap.HoleSubdivision.HoleGraph
#print axioms CubicTrap.HoleSubdivision.HoleGraph.unique_core_square
