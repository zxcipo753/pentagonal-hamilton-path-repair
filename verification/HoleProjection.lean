import HoleFullProtocol

namespace CubicTrap.HoleSubdivision.HoleGraph
open Posa PosaExchange SharpRepair Alternating RootMoves PentagonFactor
open private already_used from HoleCoreOrbit
open private pieces_edges from HoleExchange
open private between_pair from HoleGraph
open private from_mark project_nodup from HoleCoverage
variable {V : Type} {G : SimpleGraph V} {h : V}
open scoped Classical

private theorem raw_adj {a b : Tag (Old G h) (New G h)} :
    raw G h a b=true ↔ G.Adj (vertex G h a) (vertex G h b) := by classical exact decide_eq_true_iff

private theorem must_use [Fintype V] [DecidableRel G.Adj] (large : 5≤G.egirth)
    (cubic : ∀ v, G.degree v=3) (u : List (Old G h)) {x : Old G h} {m : New G h}
    (inside : Sum.inr m ∈ expand (mark G h) u) (incident : G.Adj x.val m.val) :
    s(Sum.inr m,Sum.inl x) ∈ edges (expand (mark G h) u) := by
  obtain ⟨f,mem,tag⟩ := (tag_occurs _ _).mp inside
  obtain ⟨a,b,distinct,eqv,am,bm⟩ := from_mark G h tag
  subst f
  have one : x=a ∨ x=b := by
    by_cases eqx : x=a
    · exact .inl eqx
    · right
      have tag' := (model G h large).through x m a eqx (raw_adj.mpr incident) (raw_adj.mpr am.symm)
      have eqv := unique_mark G h cubic _ _ m tag' tag
      rcases Sym2.eq_iff.mp eqv with pair|pair
      · exact (eqx pair.1).elim
      · exact pair.1
  rw [pieces_edges]
  apply Multiset.mem_bind.mpr
  refine ⟨_,mem,?_⟩
  rw [show s(Sum.inr m,Sum.inl x) = s(Sum.inl x,Sum.inr m) from Sym2.eq_swap]
  simp only [pieces,Sym2.lift_mk,tag]
  rcases one with rfl|rfl <;> simp [halves]

private theorem project_right [Fintype V] [DecidableRel G.Adj] (large : 5≤G.egirth)
    (cubic : ∀ v, G.degree v=3) {p q : List (Tag (Old G h) (New G h))}
    {a z : Old G h} (first : p.head?=some (.inl a)) (last : p.getLast?=some (.inl z))
    (nd : p.Nodup) (legal : p.Chain' (fun x y => raw G h x y=true))
    (mv : q∈rightMoves (raw G h) p) :
    project p=project q ∨ project q∈rightMoves (core G h) (project p) := by
  have nl : raw G h (.inl z) (.inl z)=false := by
    classical simp [raw]
  obtain ⟨x,y,pv⟩ := move_data last nl mv
  have backup := recover (model G h large) nd legal first last
  cases x with
  | inr m =>
    left
    have mx := pv.2.1
    have mem : Sum.inr m ∈ p := by
      obtain ⟨_,_,l,t,rfl,_⟩ := pv
      simp
    have forced := must_use large cubic (project p) (by rw [backup]; exact mem) (raw_adj.mp mx)
    rw [backup] at forced
    exact congrArg project (already_used nd pv forced)
  | inl x =>
    right
    have init : (project p).getLast?=some z := by
      have tail := expand_last (mark G h) (project p)
      rw [backup,last] at tail
      cases hz : (project p).getLast? with
      | none => simp [hz] at tail
      | some w => simpa [hz] using tail.symm
    obtain ⟨_,arc,l,t,rfl,rfl⟩ := pv
    rw [rightMoves,init]
    apply turnsFrom_iff.mpr
    refine ⟨project l,x,project (y::t),?_,?_,?_⟩
    · simp [project,List.filterMap_append,old?]
    · have core_of_old {z x : Old G h} (adj : G.Adj z.val x.val) : core G h z x = true := by
        classical simp [core,adj]
      exact core_of_old (raw_adj.mp arc)
    · cases y <;> simp [project,List.filterMap_append,old?,List.filterMap_reverse]

private theorem missing_right (large : 5≤G.egirth) {p : List (Tag (Old G h) (New G h))}
    (nd : p.Nodup) (legal : p.Chain' (fun x y => raw G h x y=true))
    {a : Old G h} {m : New G h} (first : p.head?=some (.inl a))
    (last : p.getLast?=some (.inr m)) {f : Sym2 (Old G h)}
    (tag : mark G h f=some m) : f∉edges (project p) := by
  obtain ⟨l,rfl⟩ := List.getLast?_eq_some_iff.mp last
  cases eqv : l.getLast? with
  | none =>
    obtain rfl := List.getLast?_eq_none_iff.mp eqv
    simp at first
  | some w =>
    have le := (List.chain'_append.mp legal)
    have left : l.head?=some (.inl a) := by
      cases l with
      | nil => simp at eqv
      | cons t ts => exact first
    have ne : Sum.inr m∉l := by
      intro used
      exact (List.nodup_append.mp nd).2.2 used (List.mem_cons_self)
    cases w with
    | inr n =>
      have adj := le.2.2 (.inr n) eqv (.inr m) (by simp)
      rw [(model G h large).independent] at adj
      contradiction
    | inl b =>
      have back := recover (model G h large) (List.nodup_append.mp nd).1 le.1 left eqv
      have same : project (l++[Sum.inr m]) = project l := by simp [project,old?]
      rw [same]
      intro member
      have has := (tag_occurs (project l) m).mpr ⟨f,member,tag⟩
      exact ne (back ▸ has)


private def SealedTips (t : List (Tag α β)) : Prop :=
  ∃ a z : α, t.head?=some (.inl a) ∧ t.getLast?=some (.inl z)

private theorem reverse_tips {t : List (Tag α β)} (s : SealedTips t) : SealedTips t.reverse := by
  obtain ⟨a,z,f,l⟩ := s
  exact ⟨z,a,by simpa using l,by simpa using f⟩

private theorem project_reverse (t : List (Tag α β)) : project t.reverse=(project t).reverse := by
  simp [project,List.filterMap_reverse]

private theorem raw_sym (a b : Tag (Old G h) (New G h)) (ed : raw G h a b=true) :
    raw G h b a=true := raw_adj.mpr (raw_adj.mp ed).symm

private theorem one_exit [Fintype V] [DecidableRel G.Adj] (large : 5≤G.egirth)
    (cubic : ∀ v, G.degree v=3) {p q : List (Tag (Old G h) (New G h))}
    (nd : p.Nodup) (legal : p.Chain' (fun x y => raw G h x y=true))
    (tags : ∀ m : New G h, ∃ f, mark G h f=some m)
    (sealed : SealedTips p) (step : q∈rightMoves (raw G h) p) :
    (project p=project q ∨ project q∈rightMoves (core G h) (project p)) ∧
      (SealedTips q ∨ ¬Covers (mark G h) (project q)) := by
  obtain ⟨a,z,pa,pz⟩ := sealed
  refine ⟨project_right large cubic pa pz nd legal step,?_⟩
  have rm : Rooted (raw G h) p q := Relation.ReflTransGen.single step
  have qa := rm.head.trans pa
  cases tip : q.getLast? with
  | none =>
    have emp := List.getLast?_eq_none_iff.mp tip
    simp [emp] at qa
  | some y =>
    cases y with
    | inl x => exact .inl ⟨a,x,qa,tip⟩
    | inr m =>
      right
      obtain ⟨f,tag⟩ := tags m
      exact fun all => missing_right large ((reach_perm rm.reach).nodup_iff.mpr nd)
        (reach_path raw_sym legal rm.reach) qa tip tag (all _ (by simp [tag]))

private theorem project_until_exit [Fintype V] [DecidableRel G.Adj] (large : 5≤G.egirth)
    (cubic : ∀ v, G.degree v=3) {p q : List (Tag (Old G h) (New G h))}
    (nd : p.Nodup) (legal : p.Chain' (fun x y => raw G h x y=true))
    (tags : ∀ m : New G h, ∃ f, mark G h f=some m)
    (init : SealedTips p) (run : Reach (raw G h) p q) :
    (Reach (core G h) (project p) (project q) ∧ SealedTips q) ∨
      ∃ t, Reach (core G h) (project p) t ∧ ¬Covers (mark G h) t := by
  induction run with
  | start => exact .inl ⟨.start,init⟩
  | @right u v hist step ih =>
    rcases ih with ⟨r,s⟩|hit
    · obtain ⟨proj,done⟩ := one_exit large cubic ((reach_perm hist).nodup_iff.mpr nd)
        (reach_path raw_sym legal hist) tags s step
      have rv : Reach (core G h) (project p) (project v) := proj.elim (fun h => h ▸ r) (.right r)
      exact done.elim (fun good => .inl ⟨rv,good⟩) (fun miss => .inr ⟨_,rv,miss⟩)
    · exact .inr hit
  | @left u v hist step ih =>
    rcases ih with ⟨r,s⟩|hit
    · obtain ⟨proj,done⟩ := one_exit large cubic
        (List.nodup_reverse.mpr ((reach_perm hist).nodup_iff.mpr nd))
        (List.chain'_reverse.mpr ((reach_path raw_sym legal hist).imp raw_sym))
        tags (reverse_tips s) step
      rw [project_reverse] at proj
      have rv : Reach (core G h) (project p) (project v.reverse) := by
        rw [project_reverse]
        rcases proj with eqv|actual
        · rw [←eqv,List.reverse_reverse]; exact r
        · exact .left r actual
      rcases done with good|miss
      · exact .inl ⟨rv,reverse_tips good⟩
      · exact .inr ⟨_,rv,fun h => miss (covers_reverse.mp (by rwa [project_reverse] at h))⟩
    · exact .inr hit

/-- Any initial raw rotation sequence either reaches an earlier omission in
the core or projects to a reachable core ordering retaining all marked edges. -/
theorem project_reach_until_first [Fintype V] [DecidableRel G.Adj]
    (cubic : ∀ v, G.degree v=3) (large : 5≤G.egirth)
    {p q : List (Tag (Old G h) (New G h))} (nd : p.Nodup)
    (legal : p.Chain' (fun x y => raw G h x y=true))
    (used : ∀ m : New G h, Sum.inr m∈p)
    {a z : Old G h} (first : p.head?=some (.inl a)) (last : p.getLast?=some (.inl z))
    (run : Reach (raw G h) p q) :
    (Reach (core G h) (project p) (project q) ∧
      (∃ x y : Old G h, q.head?=some (.inl x) ∧ q.getLast?=some (.inl y)) ∧
      Covers (mark G h) (project q)) ∨
    ∃ t, Reach (core G h) (project p) t ∧ ¬Covers (mark G h) t := by
  have tags (i : New G h) : ∃ f, mark G h f=some i := by
    have tag : Sum.inr i ∈ expand (mark G h) (project p) := by
      rw [recover (model G h large) nd legal first last]
      exact used i
    obtain ⟨f,_,mf⟩ := (tag_occurs _ _).mp tag
    exact ⟨f,mf⟩
  rcases project_until_exit large cubic nd legal tags ⟨a,z,first,last⟩ run with ⟨r,x,y,hx,hy⟩|yes
  · have perm := reach_perm run
    have eqv := recover (model G h large) (perm.nodup_iff.mpr nd) (reach_path raw_sym legal run) hx hy
    exact .inl ⟨r,⟨x,y,hx,hy⟩,covers_of_tags (unique_mark G h cubic)
      (fun m => by rw [eqv]; exact perm.mem_iff.mpr (used m))⟩
  · exact .inr yes

/-- Starting at a sealed simple ordering containing every neighbour of h, a
rotation exposes a neighbour of h exactly when the core orbit omits a mark. -/
theorem exposure_iff_core_omission [Fintype V] [DecidableRel G.Adj]
    (cubic : ∀ v, G.degree v=3) (large : 5≤G.egirth)
    {p : List (Tag (Old G h) (New G h))} (nd : p.Nodup)
    (legal : p.Chain' (fun x y => raw G h x y=true))
    (used : ∀ m : New G h, Sum.inr m∈p)
    {a z : Old G h} (first : p.head?=some (.inl a)) (last : p.getLast?=some (.inl z)) :
    exposed (raw G h) p ↔ ∃ t, Reach (core G h) (project p) t ∧ ¬Covers (mark G h) t := by
  constructor
  · rintro ⟨q,r,m,tips⟩
    rcases project_reach_until_first cubic large nd legal used first last r with ⟨_,⟨x,y,hx,hy⟩,_⟩|yes
    · rcases tips with pos|pos <;> simp_all
    · exact yes
  · rintro ⟨t,r,miss⟩
    exact core_omission_exposes G h cubic large nd legal used first last r miss

end CubicTrap.HoleSubdivision.HoleGraph
#print axioms CubicTrap.HoleSubdivision.HoleGraph.project_reach_until_first
#print axioms CubicTrap.HoleSubdivision.HoleGraph.exposure_iff_core_omission
