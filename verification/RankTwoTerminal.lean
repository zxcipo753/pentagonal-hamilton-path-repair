import AdverseTailRank

namespace CubicTrap.PentagonFactor.ShieldPort
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open private CubicTrap.PentEscape.Next CubicTrap.PentEscape.next_used from PentEscape
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
open private CubicTrap.PentagonFactor.ShieldRoot.safe from ShieldDepartures
open private CubicTrap.Alternating.split_uses from LadderDegree
variable {α ι : Type} {e : α → α → Bool}

private abbrev Port := Fin 5
private abbrev Dir := Port → Fin 3

/-- The two directions of one rim edge are recorded by 1 and 2. -/
private def incoming (s : Dir) (i : Port) := s (i-1)=1 ∨ s i=2
private def outgoing (s : Dir) (i : Port) := s i=1 ∨ s (i-1)=2
private def matching (s : Dir) (t i : Port) :=
  ¬incoming s i ∨ (i≠t ∧ ¬outgoing s i)
private def adjacent (i j : Port) := i=j-1 ∨ i=j+1
private def successor (s : Dir) (i j : Port) :=
  (j=i+1 ∧ s i=1) ∨ (j=i-1 ∧ s (i-1)=2)
private def accessible (s : Dir) (t j : Port) :=
  j=t ∨ ∃i,adjacent i t ∧ successor s i j
private def valid (s : Dir) (t : Port) :=
  ¬outgoing s t ∧
  (∀i,¬(s (i-1)=1 ∧ s i=2) ∧ ¬(s i=1 ∧ s (i-1)=2)) ∧
  (∀i,i≠t → incoming s i ∨ outgoing s i)

private instance (s : Dir) (i : Port) : Decidable (incoming s i) := by unfold incoming; infer_instance
private instance (s : Dir) (i : Port) : Decidable (outgoing s i) := by unfold outgoing; infer_instance
private instance (s : Dir) (t i : Port) : Decidable (matching s t i) := by unfold matching; infer_instance
private instance (i j : Port) : Decidable (adjacent i j) := by unfold adjacent; infer_instance
private instance (s : Dir) (i j : Port) : Decidable (successor s i j) := by unfold successor; infer_instance
private instance (s : Dir) (t j : Port) : Decidable (accessible s t j) := by unfold accessible; infer_instance
private instance (s : Dir) (t : Port) : Decidable (valid s t) := by unfold valid; infer_instance

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1500000 in
private theorem rim_table : ∀(s : Dir) (t : Port), valid s t →
    ((Finset.univ.filter (matching s t)).card≤2) →
    ∃x, (∀i,matching s t i ↔ i=x) ∧ ∀j,adjacent j x → accessible s t j := by
  decide

private theorem incompatible : ∀a b f : Port,a≠b →
    (∀i, adjacent i a → i=a ∨ i=b ∨ i=f) →
    (∀i, adjacent i b → i=a ∨ i=b ∨ i=f) → False := by decide

private theorem next_after {L R : List α} {x y : α} (nd : (L++x::R).Nodup) :
    CubicTrap.PentEscape.Next (L++x::R) x y ↔ R.head?=some y := by
  constructor
  · rintro ⟨A,B,same⟩
    have parts := List.nodup_append.mp nd
    have cut := (List.append_cons_inj_of_not_mem (fun m=>parts.2.2 m (.head _))
      (List.nodup_cons.mp parts.2.1).1).mp same
    rw [cut.2.2]; rfl
  · intro h
    obtain ⟨S,rfl⟩ := List.head?_eq_some_iff.mp h
    exact ⟨L,S,rfl⟩

private theorem next_before {L R : List α} {x y : α} (nd : (L++x::R).Nodup) :
    CubicTrap.PentEscape.Next (L++x::R) y x ↔ L.getLast?=some y := by
  constructor
  · rintro ⟨A,B,same⟩
    have parts := List.nodup_append.mp nd
    have eqv : L++x::R = (A++[y])++x::B := by simpa using same
    have cut := (List.append_cons_inj_of_not_mem (fun m=>parts.2.2 m (.head _))
      (List.nodup_cons.mp parts.2.1).1).mp eqv
    simp [cut.1]
  · intro h
    rcases List.eq_nil_or_concat L with rfl|⟨S,v,rfl⟩
    · simp at h
    have eqv : v=y := by simpa [List.concat_eq_append] using h
    subst v
    exact ⟨S,R,by simp [List.concat_eq_append]⟩

private theorem opposed {Q : List α} {x y : α} (nd : Q.Nodup)
    (forward : CubicTrap.PentEscape.Next Q x y) (backward : CubicTrap.PentEscape.Next Q y x) : False := by
  obtain ⟨L,R,rfl⟩ := forward
  have prev := next_before nd |>.mp backward
  exact (List.nodup_append.mp nd).2.2 (List.mem_of_getLast? prev) (by simp)

private noncomputable def directions (Q : List α) (H : Rim e m) : Dir := by
  classical
  exact fun i=> if CubicTrap.PentEscape.Next Q (H.f i) (H.f (i+1)) then 1
    else if CubicTrap.PentEscape.Next Q (H.f (i+1)) (H.f i) then 2 else 0

private theorem clockwise (Q : List α) (H : Rim e m) (i : Port) :
    directions Q H i=1 ↔ CubicTrap.PentEscape.Next Q (H.f i) (H.f (i+1)) := by
  classical
  unfold directions
  split
  · simp_all
  · split <;> simp_all

private theorem counter (Q : List α) (nd : Q.Nodup) (H : Rim e m) (i : Port) :
    directions Q H i=2 ↔ CubicTrap.PentEscape.Next Q (H.f (i+1)) (H.f i) := by
  classical
  unfold directions; split
  · rename_i yes
    exact ⟨fun h=>(by decide : (1:Fin 3)≠2) h |>.elim,fun h=>(opposed nd yes h).elim⟩
  · split <;> simp_all

private theorem local_data (g : Frame α ι e) (H : Rim e g.mate) {Q : List α} {r : α}
    (nd : Q.Nodup) (legal : EdgeChain e Q) (head : Q.head?=some r)
    (off : g.block r≠g.block (H.f 0)) (full : ∀j,H.f j∈Q) {t : Port}
    (last : Q.getLast?=some (H.f t)) (i : Port) :
    let s := directions Q H
    (i=t → ¬outgoing s i) ∧
    (¬(s (i-1)=1 ∧ s i=2)) ∧ (¬(s i=1 ∧ s (i-1)=2)) ∧
    (i≠t → incoming s i ∨ outgoing s i) ∧
    (matching s t i ↔ Uses Q (H.f i) (g.mate (H.f i))) := by
  classical
  obtain ⟨L,R,form⟩ := List.append_of_mem (full i)
  have nd' : (L++H.f i::R).Nodup := form ▸ nd
  have dist : (i-1 : Port)≠i+1 := (by decide : ∀k : Fin 5, k-1 ≠ k+1) i
  have lr := fun eqv=>dist (H.f.injective eqv)
  have ml := H.external i (i-1)
  have mr := H.external i (i+1)
  let x := H.f i
  let a := H.f (i-1)
  let b := H.f (i+1)
  let c := g.mate (H.f i)
  have parts := List.nodup_append.mp nd'
  have nr : L≠[] := by
    rintro rfl
    have eqv : H.f i=r := by simpa [form] using head
    exact off ((congrArg g.block eqv.symm).trans (CubicTrap.PentagonFactor.rim_blocks g H i))
  let u := L.getLast nr
  have prev : L.getLast?=some u := List.getLast?_eq_getLast nr
  have after (v) : CubicTrap.PentEscape.Next Q x v ↔ R.head?=some v := form.symm ▸ next_after nd'
  have before (v) : CubicTrap.PentEscape.Next Q v x ↔ L.getLast?=some v := form.symm ▸ next_before nd'
  have cw := (clockwise Q H i).trans (after b)
  have ccw := (counter Q nd H i).trans (before b)
  have step : (i-1)+1=i := sub_add_cancel _ _
  have oldcw := (clockwise Q H (i-1)); rw [step] at oldcw
  have oldccw := (counter Q nd H (i-1)); rw [step] at oldccw
  have oc := oldcw.trans (before a)
  have ob := oldccw.trans (after a)
  have which : u=a ∨ u=b ∨ u=c :=
    (H.adj i u).mp (uses_legal g.symm legal (uses_symm (CubicTrap.PentEscape.next_used ((before _).mpr prev))))
  have right : R.head?=none ∨ R.head?=some a ∨ R.head?=some b ∨ R.head?=some c := by
    cases hr : R.head? with
    | none => exact .inl rfl
    | some v =>
      have opt := (H.adj i v).mp (uses_legal g.symm legal (CubicTrap.PentEscape.next_used ((after _).mpr hr)))
      rcases opt with rfl|rfl|rfl <;> simp [a,b,c]
  have same : R.head?≠some u := fun h=>parts.2.2 (List.mem_of_getLast? prev)
    (List.mem_cons_of_mem _ (List.mem_of_mem_head? (Option.mem_def.mpr h)))
  have endI : i=t ↔ R.head?=none := by
    cases R with
    | nil =>
      have term : H.f i=H.f t := by simpa [form] using last
      simp [H.f.injective term]
    | cons v R =>
      have tail : (v::R).getLast?=some (H.f t) := by simpa [form] using last
      have ne : i≠t := by
        intro eqv
        exact (List.nodup_cons.mp parts.2.1).1 (eqv ▸ List.mem_of_getLast? tail)
      simp [ne]
  have use : Uses Q (H.f i) c ↔ L.getLast?=some c ∨ R.head?=some c :=
    form.symm ▸ CubicTrap.Alternating.split_uses L R (H.f i) c nd'
  change (i=t → ¬outgoing (directions Q H) i) ∧ _
  change Uses Q (H.f i) (g.mate (H.f i)) ↔ _ at use
  simp only [matching,incoming,outgoing,cw,ccw,oc,ob,use,ne_eq,endI,prev,Option.some.injEq]
  change (R.head?=none → ¬(R.head?=some b ∨ R.head?=some a)) ∧
    ¬(u=a ∧ u=b) ∧ ¬(R.head?=some b ∧ R.head?=some a) ∧
    (¬R.head?=none → (u=a ∨ u=b) ∨ R.head?=some b ∨ R.head?=some a) ∧
    ((¬(u=a ∨ u=b) ∨ (¬R.head?=none ∧ ¬(R.head?=some b ∨ R.head?=some a))) ↔ u=c ∨ R.head?=some c)
  have ac : a≠c := Ne.symm ml
  have bc : b≠c := Ne.symm mr
  have diff : a≠b := lr
  have ca := Ne.symm ac
  have cb := Ne.symm bc
  have ba := Ne.symm diff
  rcases which with wh|wh|wh <;> rcases right with rg|rg|rg|rg <;>
    simp [wh,rg,diff,ac,bc,ba,ca,cb] at same ⊢

/-- With at most two resident matching partners, a complete terminal pentagon
has a unique attachment. Both neighbours of this attachment can become the tip
by a protected rotation inside the pentagon. -/
private theorem terminal_signature (g : Frame α ι e) (H : Rim e g.mate)
    {A Q : List α} {r : α} {a b f t : Port} (nd : A.Nodup)
    (leg : EdgeChain e A) (safe : ¬Uses A (H.f f) (g.mate (H.f f)))
    (stuck : ¬UsableGrowth g (H.f f) A) (root : A.head?=some r)
    (off : g.block r≠g.block (H.f 0)) (full : ∀j,H.f j∈A)
    (arr : ShieldRoot g (H.f f) A Q) (last : Q.getLast?=some (H.f t))
    (resident : ∀j,g.mate (H.f j)∈A → j=a ∨ j=b) :
    ∃x, (∀i,Uses Q (H.f i) (g.mate (H.f i)) ↔ i=x) ∧ (x=a ∨ x=b) ∧
      ∀j,adjacent j x → j=a ∨ j=b ∨ j=f := by
  classical
  let s := directions Q H
  have perm := reach_perm arr.ordinary.reach
  have localLaw := local_data g H (perm.nodup_iff.mpr nd) (reach_path g.symm leg arr.ordinary.reach)
    (arr.ordinary.head.trans root) off (fun j=>perm.mem_iff.mpr (full j)) last
  have validS : valid s t :=
    ⟨(localLaw t).1 rfl,fun i=>⟨(localLaw i).2.1,(localLaw i).2.2.1⟩,fun i=>(localLaw i).2.2.2.1⟩
  have use (i) : matching s t i ↔ Uses Q (H.f i) (g.mate (H.f i)) := (localLaw i).2.2.2.2
  have subset : Finset.univ.filter (matching s t) ⊆ {a,b} := by
    intro i mem
    simpa using resident i (perm.mem_iff.mp (uses_mem_right ((use i).mp (Finset.mem_filter.mp mem).2)))
  have ct := Finset.card_le_card subset
  have low : ({a,b} : Finset Port).card≤2 := Finset.card_insert_le _ _ |>.trans (by simp)
  obtain ⟨x,sole,exposed⟩ := rim_table s t validS (ct.trans low)
  have access (j) (hj : accessible s t j) : ∃V, ShieldRoot g (H.f f) A V ∧ V.getLast?=some (H.f j) := by
    rcases hj with rfl|⟨k,near,nxt⟩
    · exact ⟨Q,arr,last⟩
    have chord : e (H.f t) (H.f k)=true := (H.adj t _).mpr
      (near.elim (fun eqv=>.inl (congrArg H.f eqv)) (fun eqv=>.inr (.inl (congrArg H.f eqv))))
    have dir : CubicTrap.PentEscape.Next Q (H.f k) (H.f j) := by
      rcases nxt with ⟨rfl,c⟩|⟨rfl,c⟩
      · exact (clockwise Q H k).mp c
      · simpa using (counter Q (perm.nodup_iff.mpr nd) H (k-1)).mp c
    obtain ⟨L,R,form⟩ := dir
    let V := L++H.f k::(H.f j::R).reverse
    have pv : Pivot e Q (H.f t) (H.f k) (H.f j) V := ⟨last,chord,L,R,form,rfl⟩
    have same := (CubicTrap.PentagonFactor.rim_blocks g H t).trans
      (CubicTrap.PentagonFactor.rim_blocks g H k).symm
    exact ⟨V,arr.tail ⟨pv.move,pv.keeps_absent (CubicTrap.PentagonFactor.ShieldRoot.safe arr safe)
      (fun eqv=>same_block_unmarked (f:=H.f f) g same (Sym2.eq_swap.trans eqv.symm))⟩,pv.last⟩
  refine ⟨x,fun i=>(use i).symm.trans (sole i),resident x
    (perm.mem_iff.mp (uses_mem_right ((use x).mp ((sole x).mpr rfl)))),?_⟩
  intro j near
  obtain ⟨V,run,endAt⟩ := access j (exposed j near)
  by_cases inside : g.mate (H.f j)∈A
  · exact (resident j inside).elim Or.inl (fun h=>.inr (.inl h))
  · right; right
    by_contra ne
    apply stuck ⟨V,H.f j,g.mate (H.f j),run,endAt,inside,(g.adj ..).mpr (.inl rfl),?_⟩
    intro eqv
    rcases Sym2.eq_iff.mp eqv with pair|pair
    · exact ne (H.f.injective pair.1)
    · exact H.external f j pair.1.symm

/-- Two attainable visits to a full terminal pentagon cannot disagree on
one of its two possible matching attachments while exterior growth is blocked. -/
theorem terminal_attachment_rigidity (g : Frame α ι e) (H : Rim e g.mate)
    {A Q U : List α} {r : α} {a b f t v : Fin 5} (nd : A.Nodup)
    (leg : EdgeChain e A) (safe : ¬Uses A (H.f f) (g.mate (H.f f)))
    (stuck : ¬UsableGrowth g (H.f f) A) (root : A.head?=some r)
    (off : g.block r≠g.block (H.f 0)) (full : ∀j,H.f j∈A)
    (arr : ShieldRoot g (H.f f) A Q) (endQ : Q.getLast?=some (H.f t))
    (arrU : ShieldRoot g (H.f f) A U) (endU : U.getLast?=some (H.f v))
    (ab : a≠b) (resident : ∀j,g.mate (H.f j)∈A → j=a ∨ j=b) :
    Uses Q (H.f a) (g.mate (H.f a)) ↔ Uses U (H.f a) (g.mate (H.f a)) := by
  obtain ⟨x,sx,ax,nearX⟩ := terminal_signature g H nd leg safe stuck root off full arr endQ resident
  obtain ⟨y,sy,ay,nearY⟩ := terminal_signature g H nd leg safe stuck root off full arrU endU resident
  rw [sx,sy]
  rcases ax with rfl|rfl <;> rcases ay with rfl|rfl <;>
    first | rfl | exact (incompatible _ _ _ ab nearX nearY).elim | exact (incompatible _ _ _ ab nearY nearX).elim

end CubicTrap.PentagonFactor.ShieldPort
#print axioms CubicTrap.PentagonFactor.ShieldPort.terminal_attachment_rigidity
