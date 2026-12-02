import ShieldPackingTrace
import FirstContactObstruction

namespace CubicTrap.PentagonFactor.CrossedContacts
open Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.PentagonFactor.rim_three from ShieldPacking
open private CubicTrap.PentagonFactor.prefix_uses from ArmFive
open private CubicTrap.PentagonFactor.ends_separate from PentSaturation
variable {α ι : Type} {e : α → α → Bool}

/-- Each reachable block of a protected rooted segment costs four vertices.
The block of the fixed vertex can save one of these vertices. -/
theorem protected_density [Finite ι] (g : Frame α ι e) {A : List α} {f w : α}
    (head : A.head?=some w) (nd : A.Nodup) (leg : EdgeChain e A)
    (stuck : ¬UsableGrowth g f A) :
    4 * Nat.card (shieldBlocks g f A) ≤ A.length+1 := by
  classical
  let T := shieldBlocks g f A
  letI := Fintype.ofFinite T
  by_cases root : g.block w∈T
  · let R := {b : T // b.val ≠g.block w}
    letI := Fintype.ofFinite R
    obtain ⟨F,hF⟩ := CubicTrap.PentagonFactor.rim_three g stuck root
    choose E hE using (show ∀ b : R, FourIn g A b.1.val from fun b =>
      usable_four_in_trapped_block g head nd leg stuck b.val.property b.property)
    let send : Fin 3 ⊕ (R × Fin 4) → A.toFinset
      | .inl j => ⟨F j, List.mem_toFinset.mpr (hF j).1⟩
      | .inr (b,j) => ⟨E b j, List.mem_toFinset.mpr (hE b j).1⟩
    have inj : Function.Injective send := by
      rintro (i|⟨b,i⟩) (j|⟨c,j⟩) eqv
      · exact congrArg Sum.inl (F.injective (congrArg Subtype.val eqv))
      · have u : F i=E c j := congrArg Subtype.val eqv
        exact (c.property (((hE c j).2.symm.trans (congrArg g.block u.symm)).trans (hF i).2)).elim
      · have u : E b i=F j := congrArg Subtype.val eqv
        exact (b.property (((hE b i).2.symm.trans (congrArg g.block u)).trans (hF j).2)).elim
      · have u : E b i=E c j := congrArg Subtype.val eqv
        have bc : b=c := Subtype.ext (Subtype.ext (((hE b i).2.symm.trans (congrArg g.block u)).trans (hE c j).2))
        obtain rfl := bc
        exact congrArg (fun k => Sum.inr (b,k)) ((E b).injective u)
    have count := Fintype.card_le_of_injective send inj
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe] at count
    let assign (b : T) : Option R := if h : b.val=g.block w then none else some ⟨b,h⟩
    have injA : Function.Injective assign := by
      intro b c eqv
      by_cases h : b.val=g.block w <;> by_cases j : c.val=g.block w
      · exact Subtype.ext (h.trans j.symm)
      · simp [assign,h,j] at eqv
      · simp [assign,h,j] at eqv
      · change (if m : b.val=g.block w then none else some (⟨b,m⟩ : R)) = (if m : c.val=g.block w then none else some (⟨c,m⟩ : R)) at eqv
        rw [dif_neg h,dif_neg j] at eqv
        exact congrArg Subtype.val (Option.some.inj eqv)
    have countT := Fintype.card_le_of_injective assign injA
    rw [Fintype.card_option] at countT
    change 4*Nat.card T≤_
    rw [Nat.card_eq_fintype_card]
    have le := A.toFinset_card_le
    omega
  · choose F hF using (show ∀ b : T, FourIn g A b.val from fun b =>
      usable_four_in_trapped_block g head nd leg stuck b.property
        (fun eqv => root (eqv ▸ b.property)))
    let send (x : T × Fin 4) : A.toFinset :=
      ⟨F x.1 x.2, List.mem_toFinset.mpr (hF x.1 x.2).1⟩
    have inj : Function.Injective send := by
      rintro ⟨b,i⟩ ⟨d,j⟩ eqv
      have u : F b i=F d j := congrArg Subtype.val eqv
      have eqb : b=d := Subtype.ext (((hF b i).2.symm.trans (congrArg g.block u)).trans (hF d j).2)
      obtain rfl := eqb
      exact congrArg (fun k => (b,k)) ((F b).injective u)
    have count := Fintype.card_le_of_injective send inj
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] at count
    change 4*Nat.card T≤_
    rw [Nat.card_eq_fintype_card]
    have card := A.toFinset_card_le
    omega

/-- A short protected segment can produce an exterior contact along an
allowed edge, even if its original moving end belongs to the shield. -/
theorem short_protected_segment [Finite ι] (g : Frame α ι e) (simple : g.simplePorts)
    {A : List α} {f w : α} (head : A.head?=some w) (nd : A.Nodup) (leg : EdgeChain e A)
    (long : 2≤A.length) (safe : ¬Uses A f (g.mate f))
    (short : A.length+1<4*g.quotientGraph.girth) : UsableGrowth g f A := by
  classical
  by_contra stuck
  obtain ⟨i,v,cy⟩ := (usable_or_quotient_cycle g simple f nd leg long safe).resolve_left stuck
  let S := shieldBlocks g f A
  letI := Fintype.ofFinite S
  let emb : g.quotientGraph.induce S ↪g g.quotientGraph := SimpleGraph.Embedding.induce S
  have lower := (SimpleGraph.le_egirth.mp (le_refl g.quotientGraph.egirth)) _
    (v.map emb.toHom) (cy.map emb.injective)
  rw [SimpleGraph.Walk.length_map] at lower
  have bound : g.quotientGraph.girth≤v.length := ENat.toNat_le_toNat lower (ENat.coe_ne_top _)
  have upper := cy.support_nodup.length_le_card
  simp only [List.length_tail,SimpleGraph.Walk.length_support,Nat.add_sub_cancel] at upper
  have dens := protected_density g head nd leg stuck
  change 4*Nat.card S≤A.length+1 at dens
  rw [Nat.card_eq_fintype_card] at dens
  change v.length≤Fintype.card S at upper
  omega

/-- After the first chord reaches the pivot c, allow protected right turns
strictly beyond it. An exterior contact must then return strictly before c
or expose the hole. In particular the initial opposite end may be shielded. -/
theorem classify_suffix_exit [DecidableEq α] (g : Frame α ι e)
    {A T : List α} {a b c y h f : α}
    (front : A.head?=some a) (back : A.getLast?=some b) (distinct : a≠b)
    (root : T.head?=some y) (long : 2≤T.length)
    (nd : (A++c::T).Nodup) (leg : EdgeChain e (A++c::T))
    (span : ∀x,x≠h → x∈A++c::T) (first : withoutEdge e f (g.mate f) a c=true)
    {Q : List α} {z x : α} (run : ShieldRoot g f T Q) (last : Q.getLast?=some z)
    (away : x∉T) (adj : e z x=true) (unmarked : s(z,x)≠s(f,g.mate f)) :
    Rooted (withoutEdge e f (g.mate f)) (A++c::T) (A++c::Q) ∧
      (withoutEdge e f (g.mate f) z h=true ∨ ∃x∈A,withoutEdge e f (g.mate f) z x=true) := by
  have full := rooted_prefix (A++[c]) run.deleted
  have action : Rooted (withoutEdge e f (g.mate f)) (A++c::T) (A++c::Q) := by
    simpa [List.append_assoc] using full
  have clear : withoutEdge e f (g.mate f) z x=true := by
    simp only [withoutEdge,adj,Bool.true_and,decide_eq_true_eq]
    exact fun eqv => unmarked ((Sym2.eq_swap).trans eqv)
  refine ⟨action,?_⟩
  by_cases hole : x=h
  · exact .inl (hole ▸ clear)
  right
  rcases List.mem_append.mp (span x hole) with pre|tail
  · exact ⟨x,pre,clear⟩
  have eqv : x=c := (List.mem_cons.mp tail).resolve_right away
  subst x
  have n := List.nodup_append.mp nd
  have lt := (List.nodup_cons.mp n.2.1).2
  have pt := reach_perm run.ordinary.reach
  have zt := pt.mem_iff.mp (List.mem_of_getLast? last)
  have yt := List.mem_of_mem_head? (Option.mem_def.mpr root)
  have am := List.mem_of_mem_head? (Option.mem_def.mpr front)
  have bm := List.mem_of_getLast? back
  have apart {u v : α} (hu : u∈A) (hv : v∈T) : u≠v := fun k => n.2.2 hu (.tail c (k ▸ hv))
  have yz := CubicTrap.PentagonFactor.ends_separate (pt.nodup_iff.mpr lt)
    (pt.length_eq ▸ long) (run.ordinary.head.trans root) last
  have lg := List.chain'_append.mp leg
  have bc := lg.2.2 _ back c (by simp)
  have cy := (List.chain'_cons'.mp lg.2.1).1 y root
  rcases CubicTrap.SwitchGeometry.frame_subcubic g c a b y z
      (g.symm _ _ (withoutEdge_le _ _ _ first)) (g.symm _ _ bc) cy (g.symm _ _ adj)
      with k|k|k|k|k|k
  all_goals first | exact (distinct k).elim | exact (apart am yt k).elim |
    exact (apart am zt k).elim | exact (apart bm yt k).elim | exact (apart bm zt k).elim | exact (yz k).elim

theorem rotated_return_of_usable [DecidableEq α] (g : Frame α ι e)
    {A T : List α} {a b c y h f : α}
    (front : A.head?=some a) (back : A.getLast?=some b) (distinct : a≠b)
    (root : T.head?=some y) (long : 2≤T.length)
    (nd : (A++c::T).Nodup) (leg : EdgeChain e (A++c::T))
    (span : ∀x,x≠h → x∈A++c::T) (first : withoutEdge e f (g.mate f) a c=true)
    (go : UsableGrowth g f T) :
    ∃ Q z, ShieldRoot g f T Q ∧ Rooted (withoutEdge e f (g.mate f)) (A++c::T) (A++c::Q) ∧
      Q.getLast?=some z ∧ (withoutEdge e f (g.mate f) z h=true ∨
        ∃x∈A,withoutEdge e f (g.mate f) z x=true) := by
  obtain ⟨Q,z,x,run,last,away,adj,unmarked⟩ := go
  obtain ⟨lift,exit⟩ := classify_suffix_exit g front back distinct root long nd leg span first
    run last away adj unmarked
  exact ⟨Q,z,run,lift,last,exit⟩

theorem rotated_return_below_four_girth [DecidableEq α] [Finite ι] (g : Frame α ι e)
    (simple : g.simplePorts) {A T : List α} {a b c y h f : α}
    (front : A.head?=some a) (back : A.getLast?=some b) (distinct : a≠b)
    (root : T.head?=some y) (long : 2≤T.length)
    (nd : (A++c::T).Nodup) (leg : EdgeChain e (A++c::T))
    (span : ∀x,x≠h → x∈A++c::T) (safe : ¬Uses (A++c::T) f (g.mate f))
    (first : withoutEdge e f (g.mate f) a c=true)
    (short : T.length+1<4*g.quotientGraph.girth) :
    ∃ Q z, ShieldRoot g f T Q ∧ Rooted (withoutEdge e f (g.mate f)) (A++c::T) (A++c::Q) ∧
      Q.getLast?=some z ∧ (withoutEdge e f (g.mate f) z h=true ∨
        ∃x∈A,withoutEdge e f (g.mate f) z x=true) := by
  have safeT : ¬Uses T f (g.mate f) := by
    intro used
    apply safe
    simpa [List.append_assoc] using CubicTrap.PentagonFactor.prefix_uses (A++[c]) used
  exact rotated_return_of_usable g front back distinct root long nd leg span first
    (short_protected_segment g simple root (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).2
      (List.chain'_cons'.mp (List.chain'_append.mp leg).2.1).2 long safeT short)

open RootMoves
open private CubicTrap.PentEscape.listing from PentEscapeFrame
open private CubicTrap.PentagonFactor.impossible_end from PentSaturation
open private CubicTrap.SwitchGeometry.pivot_used from SwitchSimulation
open private CubicTrap.PentagonFactor.CrossedContacts.rim_neighbours from FirstContactObstruction

/-- One protected turn suffices to leave both vertices of the shield,
unless the original tip already has a usable exterior neighbour. -/
theorem release_shielded_tip (g : Frame α ι e) {P : List α} {f z : α}
    (nd : P.Nodup) (leg : EdgeChain e P) (tip : P.getLast?=some z) (safe : ¬Uses P f (g.mate f)) :
    (∃ x∉P,e z x=true ∧ s(z,x)≠s(f,g.mate f)) ∨
    ∃ Q y,(Q=P ∨ Q∈rightMoves e P ∧ ¬Uses Q f (g.mate f)) ∧
      Q.getLast?=some y ∧ y≠f ∧ y≠g.mate f := by
  classical
  by_cases shield : z=f ∨ z=g.mate f
  case neg => exact .inr ⟨P,z,.inl rfl,tip,fun eqv => shield (.inl eqv),fun eqv => shield (.inr eqv)⟩
  let B := frameRim g z
  have zero : B.f 0=z := by simp [B,frameRim,CubicTrap.PentEscape.listing]
  have rim : ∃i : Fin 5, (i=1 ∨ i=4) ∧ ¬Uses P z (B.f i) := by
    by_cases use : Uses P z (B.f 1)
    · exact ⟨4,.inr rfl,fun use' => CubicTrap.PentagonFactor.impossible_end nd
        (fun eqv => (by decide : (1:Fin 5)≠4) (B.f.injective eqv)) use use' (.inr tip)⟩
    · exact ⟨1,.inl rfl,use⟩
  obtain ⟨i,idx,nouse⟩ := rim
  have diff : B.f i≠z := fun eqv => by
    have bad := B.f.injective (eqv.trans zero.symm)
    rcases idx with rfl|rfl <;> contradiction
  have same : g.block z=g.block (B.f i) := by simp [B,frameRim,CubicTrap.PentEscape.listing,Frame.block]
  have adj : e z (B.f i)=true := by
    rw [←zero]
    rcases idx with rfl|rfl
    · exact (B.adj ..).mpr (.inr (.inl rfl))
    · exact (B.adj ..).mpr (.inl rfl)
  have clear := same_block_unmarked (f:=f) g same
  by_cases inside : B.f i∈P
  case neg => exact .inl ⟨_,inside,adj,clear⟩
  obtain ⟨y,Q,pivot⟩ := pivot_at tip inside diff adj
  have used := CubicTrap.SwitchGeometry.pivot_used pivot
  have yz : y≠z := fun eqv => nouse (uses_symm (eqv ▸ used))
  have ym : y≠g.mate z := by
    intro eqv
    rcases (g.adj _ _).mp (uses_legal g.symm leg used) with m|⟨block,_⟩
    · exact diff (g.invol.injective (m.symm.trans eqv))
    · exact g.outside z ((congrArg g.block eqv.symm).trans (same.trans block).symm)
  have guard := pivot.keeps_absent safe (fun eqv => clear (Sym2.eq_swap.trans eqv.symm))
  refine .inr ⟨Q,y,.inr ⟨pivot.move,guard⟩,pivot.last,?_⟩
  rcases shield with rfl|rfl
  · exact ⟨yz,ym⟩
  · exact ⟨fun eqv => ym (eqv.trans (g.invol f).symm),yz⟩

/-- If the allowed graph induced by a segment has at most as many edges
as vertices, its moving end can grow after at most one protected turn. -/
theorem sparse_segment_exit [DecidableEq α] (g : Frame α ι e) {P : List α} {f z : α}
    (nd : P.Nodup) (leg : EdgeChain e P) (tip : P.getLast?=some z) (safe : ¬Uses P f (g.mate f))
    (E : Finset (Sym2 α))
    (covers : ∀ u∈P,∀ v∈P, e u v=true → s(u,v)≠s(f,g.mate f) → s(u,v)∈E)
    (small : E.card≤P.length) :
    ∃ Q y x, (Q=P ∨ Q∈rightMoves e P ∧ ¬Uses Q f (g.mate f)) ∧ Q.getLast?=some y ∧
      x∉P ∧ e y x=true ∧ s(y,x)≠s(f,g.mate f) := by
  classical
  rcases release_shielded_tip g nd leg tip safe with ⟨x,out,ed,ok⟩|⟨Q,y,step,last,fy,my⟩
  · exact ⟨P,z,x,.inl rfl,tip,out,ed,ok⟩
  have run : ShieldRoot g f P Q := step.elim (fun eqv => eqv ▸ .refl) (fun pair => .single pair)
  have perm := reach_perm run.ordinary.reach
  have nq := perm.nodup_iff.mpr nd
  have lq := reach_path g.symm leg run.ordinary.reach
  have safeQ : ¬Uses Q f (g.mate f) := step.elim (fun eqv => eqv ▸ safe) And.right
  have zq := List.mem_of_getLast? last
  have clear (v) : s(y,v)≠s(f,g.mate f) := fun eqv =>
    (Sym2.eq_iff.mp eqv).elim (fun k => fy k.1) (fun k => my k.1)
  obtain ⟨N,inj,adj⟩ := CubicTrap.PentagonFactor.CrossedContacts.rim_neighbours g y
  by_cases exit : ∃i,N i∉P
  · obtain ⟨i,away⟩ := exit
    exact ⟨Q,y,N i,step,last,away,adj i,clear _⟩
  push_neg at exit
  exfalso
  have many (i j : Fin 3) (diff : i≠j) : Uses Q y (N i) → ¬Uses Q y (N j) :=
    fun a b => CubicTrap.PentagonFactor.impossible_end nq (fun h => diff (inj h)) a b (.inr last)
  have two : ∃i j : Fin 3,i≠j ∧ ¬Uses Q y (N i) ∧ ¬Uses Q y (N j) := by
    by_cases a : Uses Q y (N 0)
    · exact ⟨1,2,by decide,many 0 1 (by decide) a,many 0 2 (by decide) a⟩
    by_cases b : Uses Q y (N 1)
    · exact ⟨0,2,by decide,a,many 1 2 (by decide) b⟩
    exact ⟨0,1,by decide,a,b⟩
  obtain ⟨i,j,ij,fi,fj⟩ := two
  let S := (edges Q).toFinset
  have sub : S⊆E := by
    intro u
    induction u using Sym2.inductionOn with | _ v w =>
      intro hv
      have used : Uses Q v w := Multiset.mem_toFinset.mp hv
      exact covers _ (perm.mem_iff.mp (uses_mem used)) _ (perm.mem_iff.mp (uses_mem_right used))
        (uses_legal g.symm lq used) (fun eqv => safeQ (show s(f,g.mate f)∈edges Q from eqv ▸ used))
  have outer (i : Fin 3) := covers y (perm.mem_iff.mp zq) (N i) (exit i) (adj i) (clear _)
  have dif : s(y,N i)≠s(y,N j) := fun eqv => ij (inj ((Sym2.eq_iff.mp eqv).elim And.right
    (fun pair => pair.2.trans pair.1)))
  have size := Finset.card_le_card (Finset.insert_subset (outer i) (Finset.insert_subset (outer j) sub))
  have offj : s(y,N j)∉S := fun h => fj (Multiset.mem_toFinset.mp h)
  have offi : s(y,N i)∉insert s(y,N j) S := by
    rw [Finset.mem_insert]
    exact fun m => m.elim dif (fun h => fi (Multiset.mem_toFinset.mp h))
  rw [Finset.card_insert_of_not_mem offi,Finset.card_insert_of_not_mem offj] at size
  have sc : S.card=Q.length-1 := (Multiset.toFinset_card_of_nodup (edges_nodup nq)).trans (edges_card Q)
  have eqL := perm.length_eq
  omega

/-- Distinct quotient edges for which both physical matching ports
are present. This graph can have fewer edges than the induced quotient. -/
def occupied_crossings [DecidableEq α] [DecidableEq ι] (g : Frame α ι e) (X : Finset α) :
    Finset (Sym2 ι) :=
  (X.filter (fun u => g.mate u∈X)).image (fun u => s(g.block u,g.block (g.mate u)))

/-- A rim gap starts at an occupied port and ends at its unoccupied clockwise successor. -/
def rimGaps [DecidableEq α] (g : Frame α ι e) (X : Finset α) : Finset α :=
  X \ X.filter (fun u => g.coord.symm (g.block u,(g.coord u).2+1)∈X)

/-- Matching edges with both ends in the segment, with the shield removed,
counted as unordered quotient edges. -/
def allowedCrossings [DecidableEq α] [DecidableEq ι] (g : Frame α ι e) (f : α) (X : Finset α) :
    Finset (Sym2 ι) :=
  (X.filter (fun u => g.mate u∈X ∧ s(u,g.mate u)≠s(f,g.mate f))).image
    (fun u => s(g.block u,g.block (g.mate u)))

/-- Occupied vertices contribute at most one clockwise edge apiece and a
rim gap saves exactly one. Distinct matching edges project injectively. -/
theorem gap_segment_budget [DecidableEq α] [DecidableEq ι] (g : Frame α ι e)
    (simple : g.simplePorts) (f : α) (X : Finset α)
    (budget : (allowedCrossings g f X).card≤(rimGaps g X).card) :
    ∃ E : Finset (Sym2 α), E.card≤X.card ∧
      ∀u∈X,∀v∈X,e u v=true → s(u,v)≠s(f,g.mate f) → s(u,v)∈E := by
  classical
  let next (u : α) := g.coord.symm (g.block u,(g.coord u).2+1)
  let R := X.filter (fun u => next u∈X)
  let M := (X.filter (fun u => g.mate u∈X ∧ s(u,g.mate u)≠s(f,g.mate f))).image (fun u => s(u,g.mate u))
  have project : Set.InjOn (Sym2.map g.block) M := by
    intro a ha b hb eqv
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hb
    change s(g.block u,g.block (g.mate u))=s(g.block v,g.block (g.mate v)) at eqv
    rcases Sym2.eq_iff.mp eqv with ⟨l,r⟩|⟨l,r⟩
    · rw [simple u v l r]
    · have rev := simple u (g.mate v) l (r.trans (congrArg g.block (g.invol v).symm))
      rw [rev,g.invol v,Sym2.eq_swap]
  have mcard : M.card=(allowedCrossings g f X).card := by
    rw [← Finset.card_image_of_injOn project]
    simp [M,allowedCrossings,Finset.image_image,Function.comp_def,Sym2.map_pair_eq]
  have rplus := Finset.card_sdiff_add_card_eq_card (show R⊆X from Finset.filter_subset _ _)
  change (allowedCrossings g f X).card≤(X\R).card at budget
  let rim := R.image (fun u => s(u,next u))
  refine ⟨rim ∪ M,?_,?_⟩
  · have cap := Finset.card_union_le rim M
    have rimCap : rim.card≤R.card := Finset.card_image_le
    omega
  intro u hu v hv arc unmarked
  rcases (g.adj u v).mp arc with rfl|⟨block,lv|rv⟩
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨hu,hv,unmarked⟩,rfl⟩)
  · have vn : next u=v := g.coord.injective (by simp only [next,Equiv.apply_symm_apply]; exact Prod.ext block lv.symm)
    exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨u,Finset.mem_filter.mpr ⟨hu,vn ▸ hv⟩,congrArg (fun a => s(u,a)) vn⟩)
  · have un : next v=u := g.coord.injective (by simp only [next,Equiv.apply_symm_apply]; exact Prod.ext block.symm rv.symm)
    exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨v,Finset.mem_filter.mpr ⟨hv,un ▸ hu⟩,(congrArg (fun a => s(v,a)) un).trans Sym2.eq_swap⟩)

/-- Every occupied punctured pentagon contributes at least one rim gap. -/
theorem gaps_of_punctured [DecidableEq α] [DecidableEq ι] (g : Frame α ι e) (X : Finset α)
    (punctured : ∀b∈X.image g.block,∃j : Fin 5,g.coord.symm (b,j)∉X) :
    (X.image g.block).card≤(rimGaps g X).card := by
  classical
  let next (u : α) := g.coord.symm (g.block u,(g.coord u).2+1)
  let R := X.filter (fun u => next u∈X)
  have coversGaps : X.image g.block ⊆ (X\R).image g.block := by
    intro b bh
    obtain ⟨u,hu,bu⟩ := Finset.mem_image.mp bh
    obtain ⟨absent,ha⟩ := punctured b bh
    let F := Finset.univ.filter (fun j : Fin 5 => g.coord.symm (b,j)∈X)
    have re : g.coord.symm (b,(g.coord u).2)=u := by
      rw [←bu]
      exact g.coord.symm_apply_apply u
    have inside : (g.coord u).2∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rwa [re]⟩
    have missing : absent∉F := fun k => ha (Finset.mem_filter.mp k).2
    have table : ∀ F : Finset (Fin 5), F.Nonempty → (∃j,j∉F) → ∃j∈F,j+1∉F := by decide
    obtain ⟨j,hj,gap⟩ := table F ⟨_,inside⟩ ⟨_,missing⟩
    let v := g.coord.symm (b,j)
    have vb : g.block v=b := by simp [v,Frame.block]
    have vn : next v=g.coord.symm (b,j+1) := by simp [next,v,Frame.block]
    refine Finset.mem_image.mpr ⟨v,Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hj).2,?_⟩,vb⟩
    exact fun inR => gap (Finset.mem_filter.mpr ⟨Finset.mem_univ _,vn ▸ (Finset.mem_filter.mp inR).2⟩)
  exact (Finset.card_le_card coversGaps).trans Finset.card_image_le

/-- A tail of any length can produce a return within one protected turn if
its number of allowed crossings does not exceed its number of rim gaps. -/
theorem gap_suffix_return [DecidableEq α] [DecidableEq ι]
    (g : Frame α ι e) (simple : g.simplePorts) {A T : List α} {a b c y h f : α}
    (front : A.head?=some a) (back : A.getLast?=some b) (distinct : a≠b)
    (root : T.head?=some y) (long : 2≤T.length)
    (nd : (A++c::T).Nodup) (leg : EdgeChain e (A++c::T))
    (span : ∀x,x≠h → x∈A++c::T) (safe : ¬Uses (A++c::T) f (g.mate f))
    (first : withoutEdge e f (g.mate f) a c=true)
    (budget : (allowedCrossings g f T.toFinset).card≤(rimGaps g T.toFinset).card) :
    ∃ Q z, (Q=T ∨ Q∈rightMoves e T ∧ ¬Uses Q f (g.mate f)) ∧
      Rooted (withoutEdge e f (g.mate f)) (A++c::T) (A++c::Q) ∧ Q.getLast?=some z ∧
      (withoutEdge e f (g.mate f) z h=true ∨ ∃x∈A,withoutEdge e f (g.mate f) z x=true) := by
  obtain ⟨E,small,cover⟩ := gap_segment_budget g simple f T.toFinset budget
  have nt := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).2
  have lt := (List.chain'_cons'.mp (List.chain'_append.mp leg).2.1).2
  have st : ¬Uses T f (g.mate f) := fun used => safe (by
    simpa [List.append_assoc] using CubicTrap.PentagonFactor.prefix_uses (A++[c]) used)
  have ne : T≠[] := by rintro rfl; simp at long
  obtain ⟨Q,z,x,step,last,out,ed,ok⟩ := sparse_segment_exit g nt lt (List.getLast?_eq_getLast ne) st E
    (fun u hu v hv uv ok => cover u (List.mem_toFinset.mpr hu) v (List.mem_toFinset.mpr hv) uv ok)
    (small.trans T.toFinset_card_le)
  have run : ShieldRoot g f T Q := step.elim (fun eqv => eqv ▸ .refl) (fun pair => .single pair)
  obtain ⟨lift,exit⟩ := classify_suffix_exit g front back distinct root long nd leg span first run last out ed ok
  exact ⟨Q,z,step,lift,last,exit⟩

/-- For any length, a strict suffix of punctured pentagons whose surviving
quotient is a tree or unicyclic returns to the prefix or the hole after
at most one protected suffix turn. -/
theorem punctured_unicyclic_suffix_return [DecidableEq α] [DecidableEq ι]
    (g : Frame α ι e) (simple : g.simplePorts) {A T : List α} {a b c y h f : α}
    (front : A.head?=some a) (back : A.getLast?=some b) (distinct : a≠b)
    (root : T.head?=some y) (long : 2≤T.length)
    (nd : (A++c::T).Nodup) (leg : EdgeChain e (A++c::T))
    (span : ∀x,x≠h → x∈A++c::T) (safe : ¬Uses (A++c::T) f (g.mate f))
    (first : withoutEdge e f (g.mate f) a c=true)
    (punctured : ∀b∈T.toFinset.image g.block,∃j : Fin 5,g.coord.symm (b,j)∉T.toFinset)
    (one : (occupied_crossings g T.toFinset).card≤(T.toFinset.image g.block).card) :
    ∃ Q z, (Q=T ∨ Q∈rightMoves e T ∧ ¬Uses Q f (g.mate f)) ∧
      Rooted (withoutEdge e f (g.mate f)) (A++c::T) (A++c::Q) ∧ Q.getLast?=some z ∧
      (withoutEdge e f (g.mate f) z h=true ∨ ∃x∈A,withoutEdge e f (g.mate f) z x=true) := by
  apply gap_suffix_return g simple front back distinct root long nd leg span safe first
  have sub : allowedCrossings g f T.toFinset ⊆ occupied_crossings g T.toFinset := by
    intro a h
    obtain ⟨u,inside,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hu,hm,_⟩ := Finset.mem_filter.mp inside
    exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨hu,hm⟩,rfl⟩
  exact (Finset.card_le_card sub).trans (one.trans (gaps_of_punctured g _ punctured))

end CubicTrap.PentagonFactor.CrossedContacts
#print axioms CubicTrap.PentagonFactor.CrossedContacts.rotated_return_below_four_girth

#print axioms CubicTrap.PentagonFactor.CrossedContacts.punctured_unicyclic_suffix_return

#print axioms CubicTrap.PentagonFactor.CrossedContacts.gap_suffix_return
