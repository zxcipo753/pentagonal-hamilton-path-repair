import ShieldUsableCycle

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape
open private quiet_protected cross_safe route_or_shield ShieldRoot.safe from ShieldDepartures
variable {α ι : Type} {e : α → α → Bool}
variable {g : Frame α ι e} {f : α} {P : List α}

private abbrev key (g : Frame α ι e) (a : α) := s(a,g.mate a)

/-- At a port on a two-way corridor, at most one other port can lead to
the protected endpoint support or attempt to traverse the shield. -/
structure NarrowPort (g : Frame α ι e) (f : α) (P : List α) (u : α) : Prop where
  shieldAtLeft : g.block f=g.block u → g.mate f∈P
  shieldAtRight : g.block (g.mate f)=g.block u → f∈P
  openEdge : s(f,g.mate f)≠s(u,g.mate u)
  narrow : ∃v, ∀w, g.block w=g.block u →
    (g.block (g.mate w)∈shieldBlocks g f P ∨ s(f,g.mate f)=s(w,g.mate w)) → w=u ∨ w=v

/-- A static sufficient test for a narrow gate. Away from both ends of the
shield it is enough that every allowed neighbour of the current block is
one of the two listed quotient neighbours. -/
theorem narrowPort_of_two_neighbours {u v : α} {W : Set ι}
    (simple : g.simplePorts) (cover : shieldBlocks g f P ⊆ W)
    (same : g.block u=g.block v)
    (left : g.block f≠g.block u) (right : g.block (g.mate f)≠g.block u)
    (two : ∀j∈W, g.quotientGraph.Adj (g.block u) j →
      j=g.block (g.mate u) ∨ j=g.block (g.mate v)) : NarrowPort g f P u := by
  have diff {w : α} (loc : g.block w=g.block u) : s(f,g.mate f)≠s(w,g.mate w) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨a,_⟩|⟨_,b⟩
    · exact left ((congrArg g.block a).trans loc)
    · exact right ((congrArg g.block b).trans loc)
  refine ⟨fun h => (left h).elim,fun h => (right h).elim,diff rfl,v,?_⟩
  intro w loc dest
  obtain h|h := two _ (cover (dest.resolve_right (diff loc))) ⟨w,loc,rfl⟩
  · exact .inl (simple _ _ loc h)
  · exact .inr (simple _ _ (loc.trans same) h)

private theorem force {u : α} (can : NarrowPort g f P u) (nd : P.Nodup)
    (leg : EdgeChain e P) (long : 2≤P.length) (safe : ¬Uses P f (g.mate f))
    (stuck : ¬UsableGrowth g f P) {Q : List α} (arr : ShieldRoot g f P Q)
    (here : Q.getLast?.map g.block=some (g.block u)) :
    ∃R T, ShieldRoot g f Q R ∧ ShieldRoot g f R T ∧ Quiet g Q R ∧ Cross g R T u := by
  classical
  cases last : Q.getLast? with
  | none => simp [last] at here
  | some z =>
    have loc : g.block z=g.block u := by simpa [last] using here
    have pm := reach_perm arr.ordinary.reach
    have valid := reach_path g.symm leg arr.ordinary.reach
    rcases two_routes_local g (pm.nodup_iff.mpr nd) valid last (pm.length_eq ▸ long) with
      ⟨R,y,x,q,hy,out,adj⟩|⟨a,b,dif,one,two⟩
    · have absent : x∉P := fun mem => out (pm.mem_iff.mpr mem)
      have localB : g.block y=g.block u := by
        have eqB := q.block g valid
        rw [last,hy] at eqB
        exact (Option.some.inj eqB).symm.trans loc
      refine (stuck ⟨R,y,x,arr.trans (quiet_protected g f q (ShieldRoot.safe arr safe)),hy,
        absent,adj,?_⟩).elim
      intro he
      rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨l,rfl⟩
      · exact absent (can.shieldAtLeft localB)
      · exact absent (can.shieldAtRight (l ▸ localB))
    obtain ⟨v,only⟩ := can.narrow
    have test {w : α} (h : ∃R T, Quiet g Q R ∧ Cross g R T w) : w=u ∨ w=v := by
      obtain ⟨src,dst⟩ := route_or_shield g safe arr valid last h
      exact only w (src.trans loc) dst
    have hk : ∃R T, Quiet g Q R ∧ Cross g R T u := by
      rcases test one with rfl|av
      · exact one
      rcases test two with rfl|bv
      · exact two
      exact (dif (av.trans bv.symm)).elim
    obtain ⟨R,T,quiet,c⟩ := hk
    have qr := quiet_protected g f quiet (ShieldRoot.safe arr safe)
    exact ⟨R,T,qr,.tail .refl ⟨c.move,cross_safe g f c (ShieldRoot.safe (arr.trans qr) safe)
      can.openEdge⟩,quiet,c⟩

private theorem other_cross {u a : α} {Q T : List α} (c : Cross g Q T a)
    (dif : key g u ≠ key g a) :
    (key g u ∈ matchingEdges g.mate Q ↔ key g u ∈ matchingEdges g.mate T) := by
  classical
  have sw : s(g.mate a,g.mate (g.mate a))=key g a := by rw [g.invol,Sym2.eq_swap]
  rcases c.kind with ⟨_,_,_,h,_⟩|⟨_,_,_,h,_⟩
  · rw [h]; simp [dif,key] at *
  · rw [sw] at h
    rw [h]; simp [dif,key] at *

/-- An oriented walk of forced narrow ports that avoids both orientations
of the distinguished matching edge. The empty walk is based at any block. -/
inductive NarrowDetour (g : Frame α ι e) (f : α) (P : List α) (u : α) : ι → ι → Prop
  | nil (b) : NarrowDetour g f P u b b
  | cons {a j} : NarrowPort g f P a → s(u,g.mate u)≠s(a,g.mate a) →
      NarrowDetour g f P u (g.block (g.mate a)) j → NarrowDetour g f P u (g.block a) j

private theorem follow {u : α} {i j : ι} (w : NarrowDetour g f P u i j) (nd : P.Nodup)
    (leg : EdgeChain e P) (long : 2≤P.length) (safe : ¬Uses P f (g.mate f))
    (stuck : ¬UsableGrowth g f P) {Q : List α} (arr : ShieldRoot g f P Q)
    (here : Q.getLast?.map g.block=some i) :
    ∃T, ShieldRoot g f Q T ∧ T.getLast?.map g.block=some j ∧
      (key g u ∈ matchingEdges g.mate Q ↔ key g u ∈ matchingEdges g.mate T) := by
  induction w generalizing Q with
  | nil => exact ⟨_,.refl,here,Iff.rfl⟩
  | cons narrow dif _ ih =>
    obtain ⟨R,T,qr,rt,q,c⟩ := force narrow nd leg long safe stuck arr here
    obtain ⟨Z,tz,last,m⟩ := ih (arr.trans (qr.trans rt)) (cross_blocks c).2
    refine ⟨Z,qr.trans (rt.trans tz),last,?_⟩
    rw [q.signature]
    exact (other_cross c dif).trans m

/-- Crossing a specified port, returning by a forced detour which avoids
that edge, and crossing it once more exposes both individual endpoint
labels, in actual shield-preserving rooted orders. -/
theorem narrow_circuit_port_tips {u : α} (gate : NarrowPort g f P u)
    (back : NarrowDetour g f P u (g.block (g.mate u)) (g.block u))
    (nd : P.Nodup) (leg : EdgeChain e P) (long : 2≤P.length)
    (safe : ¬Uses P f (g.mate f)) (stuck : ¬UsableGrowth g f P)
    (visit : g.block u ∈ shieldBlocks g f P) :
    (∃R, ShieldRoot g f P R ∧ R.getLast?=some u) ∧
    (∃T, ShieldRoot g f P T ∧ T.getLast?=some (g.mate u)) := by
  classical
  obtain ⟨Q,z,arr,last,loc⟩ := visit
  obtain ⟨R,T,qr,rt,_,c⟩ := force gate nd leg long safe stuck arr (by simp [last,loc])
  have pr := arr.trans qr
  have pt := pr.trans rt
  obtain ⟨Z,tz,here,m⟩ := follow back nd leg long safe stuck pt (cross_blocks c).2
  obtain ⟨A,B,za,ab,quiet,c'⟩ := force gate nd leg long safe stuck (pt.trans tz) here
  have pa := (pt.trans tz).trans za
  have pb := pa.trans ab
  have bit : key g u ∈ matchingEdges g.mate T ↔ key g u ∈ matchingEdges g.mate A := by
    rw [←quiet.signature]
    exact m
  have sw : s(g.mate u,g.mate (g.mate u))=key g u := by rw [g.invol,Sym2.eq_swap]
  rcases c.kind with ⟨_,h,_,gain,_⟩|⟨_,h,_,_,lost⟩ <;>
    rcases c'.kind with ⟨_,k,_,_,empty⟩|⟨_,k,_,before,_⟩
  · exact (empty (bit.mp (gain ▸ Multiset.mem_add.mpr (.inr (by simp [key]))))).elim
  · exact ⟨⟨R,pr,h.1⟩,⟨B,pb,k.1⟩⟩
  · exact ⟨⟨A,pa,k.1⟩,⟨T,pt,h.1⟩⟩
  · rw [sw] at before lost
    exact (lost (bit.mpr (before ▸ Multiset.mem_add.mpr (.inr (by simp))))).elim


/-- A reached base block may be carried to a different gate by a specified
itinerary of narrow ports. -/
theorem narrow_detour_blocks {u : α} {i j : ι} (route : NarrowDetour g f P u i j)
    (nd : P.Nodup) (leg : EdgeChain e P) (long : 2≤P.length)
    (safe : ¬Uses P f (g.mate f)) (stuck : ¬UsableGrowth g f P)
    (visit : i∈shieldBlocks g f P) : j∈shieldBlocks g f P := by
  obtain ⟨Q,z,arr,last,loc⟩ := visit
  obtain ⟨T,qt,here,_⟩ := follow route nd leg long safe stuck arr (by simp [last,loc])
  cases tail : T.getLast? with
  | none => simp [tail] at here
  | some x => exact ⟨T,x,arr.trans qt,tail,by simpa [tail] using here⟩

/-- Closed rim neighbourhoods of both exposed cycle ports belong to the
original arm: any missing rim neighbour would be a usable contact. -/
theorem trapped_tip_rim {u x : α} (no : ¬UsableGrowth g f P)
    (tip : ∃Q, ShieldRoot g f P Q ∧ Q.getLast?=some u)
    (loc : g.block x=g.block u) (near : x=u ∨ e u x=true) : x∈P := by
  classical
  obtain ⟨Q,arr,last⟩ := tip
  rcases near with rfl|edge
  · exact (reach_perm arr.ordinary.reach).mem_iff.mp (List.mem_of_getLast? last)
  by_contra out
  exact no ⟨Q,u,x,arr,last,out,edge,same_block_unmarked g loc.symm⟩

private theorem five_cover : ∀ a b x : Fin 5, a≠b → b≠a+1 → a≠b+1 →
    x=a ∨ x=a+1 ∨ a=x+1 ∨ x=b ∨ x=b+1 ∨ b=x+1 := by decide

/-- Two nonadjacent named moving tips in a common pentagon require the
entire pentagon if there is no usable contact. -/
theorem two_tip_cover {u v : α} (same : g.block u=g.block v)
    (far : (g.coord u).2≠(g.coord v).2 ∧ (g.coord v).2≠(g.coord u).2+1 ∧
      (g.coord u).2≠(g.coord v).2+1)
    (tu : ∃Q, ShieldRoot g f P Q ∧ Q.getLast?=some u)
    (tv : ∃Q, ShieldRoot g f P Q ∧ Q.getLast?=some v)
    (no : ¬UsableGrowth g f P) : ∀x, g.block x=g.block u → x∈P := by
  intro x loc
  have loc' := loc.trans same
  rcases five_cover _ _ (g.coord x).2 far.1 far.2.1 far.2.2 with a|a|a|b|b|b
  · exact trapped_tip_rim no tu loc (.inl (g.coord.injective (Prod.ext loc a)))
  · exact trapped_tip_rim no tu loc (.inr ((g.adj u x).mpr (.inr ⟨loc.symm,.inl a⟩)))
  · exact trapped_tip_rim no tu loc (.inr ((g.adj u x).mpr (.inr ⟨loc.symm,.inr a⟩)))
  · exact trapped_tip_rim no tv loc' (.inl (g.coord.injective (Prod.ext loc' b)))
  · exact trapped_tip_rim no tv loc' (.inr ((g.adj v x).mpr (.inr ⟨loc'.symm,.inl b⟩)))
  · exact trapped_tip_rim no tv loc' (.inr ((g.adj v x).mpr (.inr ⟨loc'.symm,.inr b⟩)))

/-- When consecutive corridor edges use nonadjacent ports in a pentagon,
that pentagon is entirely contained in the arm, unless a usable protected
contact exists. Both tips are attained on concrete path orders. -/
theorem circuit_turn_saturates {u v : α} (first : NarrowPort g f P u)
    (return₁ : NarrowDetour g f P u (g.block (g.mate u)) (g.block u))
    (second : NarrowPort g f P v)
    (return₂ : NarrowDetour g f P v (g.block (g.mate v)) (g.block v))
    (same : g.block u=g.block v) (uv : u≠v) (far : e u v≠true)
    (nd : P.Nodup) (leg : EdgeChain e P) (long : 2≤P.length)
    (safe : ¬Uses P f (g.mate f)) (visit : g.block u ∈ shieldBlocks g f P) :
    UsableGrowth g f P ∨ ∀x, g.block x=g.block u → x∈P := by
  classical
  by_cases ok : UsableGrowth g f P
  · exact .inl ok
  right
  have tu := (narrow_circuit_port_tips first return₁ nd leg long safe ok visit).1
  have tv := (narrow_circuit_port_tips second return₂ nd leg long safe ok (same ▸ visit)).1
  have dif : (g.coord u).2 ≠ (g.coord v).2 := fun eqv =>
    uv (g.coord.injective (Prod.ext same eqv))
  have sep (h : (g.coord v).2=(g.coord u).2+1 ∨ (g.coord u).2=(g.coord v).2+1) : False :=
    far ((g.adj u v).mpr (.inr ⟨same,h⟩))
  exact two_tip_cover same ⟨dif,fun h => sep (.inl h),fun h => sep (.inr h)⟩ tu tv ok

/-- At a deficient turn the missing vertex lies outside both closed rim
neighbourhoods, and the two ports used by the circuit are adjacent. -/
theorem deficient_turn_ports {u v x : α} (first : NarrowPort g f P u)
    (return₁ : NarrowDetour g f P u (g.block (g.mate u)) (g.block u))
    (second : NarrowPort g f P v)
    (return₂ : NarrowDetour g f P v (g.block (g.mate v)) (g.block v))
    (same : g.block u=g.block v) (uv : u≠v) (loc : g.block x=g.block u) (out : x∉P)
    (nd : P.Nodup) (leg : EdgeChain e P) (long : 2≤P.length) (no : ¬UsableGrowth g f P)
    (safe : ¬Uses P f (g.mate f)) (visit : g.block u∈shieldBlocks g f P) :
    e u v=true ∧ ¬(x=u ∨ e u x=true) ∧ ¬(x=v ∨ e v x=true) := by
  classical
  have tu := (narrow_circuit_port_tips first return₁ nd leg long safe no visit).1
  have tv := (narrow_circuit_port_tips second return₂ nd leg long safe no (same ▸ visit)).1
  refine ⟨?_,fun near => out (trapped_tip_rim no tu loc near),
    fun near => out (trapped_tip_rim no tv (loc.trans same) near)⟩
  by_contra far
  exact out (((circuit_turn_saturates first return₁ second return₂ same uv far nd leg long
    safe visit).resolve_left no) _ loc)

/-- Pendant trees of an allowed region can be removed before testing narrow
circuits if their depth increases away from the proposed core, and neither
shield endpoint block is in the allowed region. -/
theorem trim_ranked_branches [Finite ι] (simple : g.simplePorts) {W C : Set ι}
    (rank : ι → ℕ) (root : ∀i∈C, rank i=0) (pos : ∀i∈W, i∉C → 0<rank i)
    (parent : ∀i∈W, i∉C → ∀ j∈W, ∀ k∈W,
      g.quotientGraph.Adj i j → g.quotientGraph.Adj i k →
      rank j≤rank i → rank k≤rank i → j=k)
    (left : g.block f∉W) (right : g.block (g.mate f)∉W)
    (nd : P.Nodup) (leg : EdgeChain e P) (long : 2≤P.length)
    (safe : ¬Uses P f (g.mate f)) (no : ¬UsableGrowth g f P)
    (cover : shieldBlocks g f P ⊆ W) : shieldBlocks g f P ⊆ C := by
  classical
  have noGrowth : ¬ShieldGrowth g f P := by
    rintro ⟨Q,z,x,arr,last,out,edge⟩
    refine no ⟨Q,z,x,arr,last,out,edge,?_⟩
    have inside := cover (show g.block z∈shieldBlocks g f P from ⟨Q,z,arr,last,rfl⟩)
    intro eqv
    rcases Sym2.eq_iff.mp eqv with ⟨rfl,_⟩|⟨l,_⟩
    · exact left inside
    · exact right (l ▸ inside)
  intro i hi
  by_contra outside
  obtain ⟨v,hv,bound⟩ := Set.exists_max_image (shieldBlocks g f P) rank
    (Set.toFinite _) ⟨i,hi⟩
  have vw := cover hv
  have vc : v∉C := by
    intro inC
    have h := bound _ hi
    rw [root _ inC] at h
    have hp := pos _ (cover hi) outside
    omega
  obtain ⟨a,b,ab,al,bl,ha,hb⟩ := shield_departures g f nd leg long safe noGrowth ⟨v,hv⟩
  have clean {x : α} (lx : g.block x=v) : s(f,g.mate f)≠s(x,g.mate x) := by
    intro eqv
    rcases Sym2.eq_iff.mp eqv with ⟨h,_⟩|⟨_,h⟩
    · exact left (((congrArg g.block h).trans lx).symm ▸ vw)
    · exact right (((congrArg g.block h).trans lx).symm ▸ vw)
  have ma := ha.resolve_right (clean al)
  have mb := hb.resolve_right (clean bl)
  exact ab (simple _ _ (al.trans bl.symm) (parent _ vw vc _ (cover ma) _ (cover mb)
    ⟨a,al,rfl⟩ ⟨b,bl,rfl⟩ (bound _ ma) (bound _ mb)))

/-- A gate test referring only to a supplied quotient region. -/
def RegionGate (g : Frame α ι e) (W : Set ι) (a : α) : Prop :=
  g.block a∈W ∧ ∃b, g.block a=g.block b ∧ ∀j∈W, g.quotientGraph.Adj (g.block a) j →
    j=g.block (g.mate a) ∨ j=g.block (g.mate b)

/-- An explicit quotient port itinerary. The avoided edge is undirected. -/
inductive RegionDetour (g : Frame α ι e) (W : Set ι) (u : α) : ι → ι → Prop
  | nil (b) : RegionDetour g W u b b
  | cons {a j} : RegionGate g W a → s(u,g.mate u)≠s(a,g.mate a) →
      RegionDetour g W u (g.block (g.mate a)) j → RegionDetour g W u (g.block a) j

private theorem RegionGate.toNarrow {W : Set ι} {a : α} (gate : RegionGate g W a)
    (simple : g.simplePorts) (cover : shieldBlocks g f P ⊆ W)
    (left : g.block f∉W) (right : g.block (g.mate f)∉W) : NarrowPort g f P a := by
  obtain ⟨mem,b,loc,nb⟩ := gate
  exact narrowPort_of_two_neighbours simple cover loc (fun h => left (h.symm ▸ mem))
    (fun h => right (h.symm ▸ mem)) nb

private theorem RegionDetour.toNarrow {W : Set ι} {a : α} {i j : ι} (w : RegionDetour g W a i j)
    (simple : g.simplePorts) (cover : shieldBlocks g f P ⊆ W)
    (left : g.block f∉W) (right : g.block (g.mate f)∉W) : NarrowDetour g f P a i j := by
  induction w with
  | nil => exact .nil _
  | cons gate dif _ ih => exact .cons (gate.toNarrow simple cover left right) dif ih

/-- A static obstruction certificate. A missing rim neighbour at a gate on
a labelled quotient circuit forces an actual protected contact or exit,
even when the supplied allowed region contains pendant branches. -/
theorem circuit_contact_or_exit [Finite ι] {W C : Set ι} {u x z : α}
    (simple : g.simplePorts) (sub : C⊆W) (rank : ι → ℕ)
    (root : ∀i∈C, rank i=0) (pos : ∀i∈W, i∉C → 0<rank i)
    (parent : ∀i∈W, i∉C → ∀j∈W, ∀k∈W, g.quotientGraph.Adj i j →
      g.quotientGraph.Adj i k → rank j≤rank i → rank k≤rank i → j=k)
    (left : g.block f∉W) (right : g.block (g.mate f)∉W)
    (last : P.getLast?=some z) (gate : RegionGate g C u)
    (start : g.block z∈C → RegionDetour g C u (g.block z) (g.block u))
    (back : RegionDetour g C u (g.block (g.mate u)) (g.block u))
    (same : g.block x=g.block u) (rim : e u x=true) (out : x∉P)
    (nd : P.Nodup) (leg : EdgeChain e P) (long : 2≤P.length) (safe : ¬Uses P f (g.mate f)) :
    UsableGrowth g f P ∨ ∃Q y, ShieldRoot g f P Q ∧ Q.getLast?=some y ∧ g.block y∉W := by
  classical
  by_cases ok : UsableGrowth g f P
  · exact .inl ok
  right
  by_contra blocked
  have cover : shieldBlocks g f P ⊆ W := by
    rintro i ⟨Q,y,hq,ly,rfl⟩
    by_contra outside
    exact blocked ⟨Q,y,hq,ly,outside⟩
  have core := trim_ranked_branches simple rank root pos parent left right nd leg long safe ok cover
  have l : g.block f∉C := fun b => left (sub b)
  have r : g.block (g.mate f)∉C := fun b => right (sub b)
  have base : g.block z∈shieldBlocks g f P := ⟨P,z,.refl,last,rfl⟩
  have visit := narrow_detour_blocks ((start (core base)).toNarrow simple core l r) nd leg long safe ok base
  have tips := narrow_circuit_port_tips (gate.toNarrow simple core l r)
    (back.toNarrow simple core l r) nd leg long safe ok visit
  exact out (trapped_tip_rim ok tips.1 same (.inr rim))

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.narrow_circuit_port_tips
#print axioms CubicTrap.PentagonFactor.circuit_turn_saturates

#print axioms CubicTrap.PentagonFactor.narrowPort_of_two_neighbours

#print axioms CubicTrap.PentagonFactor.narrow_detour_blocks
#print axioms CubicTrap.PentagonFactor.deficient_turn_ports

#print axioms CubicTrap.PentagonFactor.trim_ranked_branches

#print axioms CubicTrap.PentagonFactor.circuit_contact_or_exit
