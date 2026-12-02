import SingleMissingPort
namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.PentEscape.listing from PentEscapeFrame
open private forced_two impossible_end from PentSaturation
open private rim_blocks from PentFourLocal
open private one_leaf_cycle DoubleNbr from ShieldCycle
variable {α ι : Type} {e : α → α → Bool}

/-- A tip reaches a fresh vertex by an edge other than the shield. -/
def UsableGrowth (g : Frame α ι e) (f : α) (P : List α) : Prop :=
  ∃ Q z x, ShieldRoot g f P Q ∧ Q.getLast?=some z ∧ x∉P ∧ e z x=true ∧
    s(z,x)≠s(f,g.mate f)

private theorem absent_mate_cycle [Finite ι] (g : Frame α ι e) (simple : g.simplePorts)
    (f a : α) (P : List α) (nd : P.Nodup) (leg : EdgeChain e P) (long : 2≤P.length)
    (absent : g.mate a∉P) (shield : s(f,g.mate f)=s(a,g.mate a))
    (no : ¬UsableGrowth g f P) :
    ∃j, ∃v : (g.quotientGraph.induce (shieldBlocks g f P)).Walk j j,v.IsCycle := by
  classical
  let S:=shieldBlocks g f P
  let G:=g.quotientGraph.induce S
  have lift {T : List α} (ordinary : Rooted e P T) : ShieldRoot g f P T := by
    induction ordinary with
    | refl => exact .refl
    | @tail R T prev step ih =>
      refine ih.tail ⟨step,fun use => absent ((reach_perm (Rooted.reach (prev.tail step))).mem_iff.mp
        (uses_mem_right (show Uses T a (g.mate a) from ?_)))⟩
      change s(a,g.mate a)∈edges T
      exact shield ▸ (show s(f,g.mate f)∈edges T from use)
  have localN {T : List α} {z : α} (t : Rooted e P T) (last : T.getLast?=some z)
      (x : α) (edge : e z x=true) : x∈T ∨ z=a ∧ x=g.mate a := by
    by_cases m : x∈T
    · exact .inl m
    right
    have sep : s(z,x)=s(f,g.mate f) := Classical.byContradiction (fun diff =>
      no ⟨T,z,x,lift t,last,fun hp => m ((reach_perm t.reach).mem_iff.mpr hp),edge,diff⟩)
    rcases Sym2.eq_iff.mp (sep.trans shield) with l|r
    · exact l
    · exact (absent (r.1 ▸ (reach_perm t.reach).mem_iff.mp (List.mem_of_getLast? last))).elim
  have degree (i : S) : (∃j,G.Adj i j) ∧ (i.val≠g.block a → DoubleNbr G i) := by
    obtain ⟨Q,z,access,tail,blk⟩:=i.property
    have orig:=access.ordinary
    have pm:=reach_perm orig.reach
    have valid:=reach_path g.symm leg orig.reach
    have finish {R T : List α} {u : α} (quiet : Quiet g Q R) (cr : Cross g R T u) :
        g.block u=i.val ∧ g.block (g.mate u)∈S := by
      have bm:=(quiet.block g valid).trans (cross_blocks cr).1
      rw [tail] at bm
      have loc:=(Option.some.inj bm).symm.trans blk
      have reached:=lift ((orig.trans quiet.root).tail cr.move)
      have far:=(cross_blocks cr).2
      cases hs : T.getLast? with
      | none => simp [hs] at far
      | some y => exact ⟨loc,⟨T,y,reached,hs,by simpa [hs] using far⟩⟩
    have ext {u : α} (loc : g.block u=i.val) (mem : g.block (g.mate u)∈S) :
        G.Adj i ⟨_,mem⟩ := ⟨u,loc,rfl⟩
    rcases two_routes_local g (pm.nodup_iff.mpr nd) valid tail (pm.length_eq ▸ long) with
      ⟨R,y,x,quiet,rl,out,edge⟩|⟨u,v,uv,⟨U,U',uRun,uCross⟩,⟨V,V',vRun,vCross⟩⟩
    · have rt : Rooted e P R := orig.trans quiet.root
      obtain ⟨ya,_⟩: y=a ∧ x=g.mate a := (localN rt rl x edge).resolve_left
        (fun m => out ((reach_perm quiet.root.reach).mem_iff.mp m))
      subst y
      have iq : i.val=g.block a := by
        have qb:=quiet.block g valid
        rw [tail,rl] at qb
        exact blk.symm.trans (Option.some.inj qb)
      have rp:=reach_perm rt.reach
      obtain ⟨u,V,T,qv,cv⟩ := single_missing_departure g (rp.nodup_iff.mpr nd)
        (reach_path g.symm leg rt.reach) rl (rp.length_eq ▸ long)
        (fun mem => absent (rp.mem_iff.mp mem))
        (fun Z s q ls t ev => (localN (rt.trans q.root) ls t ev))
      obtain ⟨ow,arr⟩:=finish (quiet.trans qv) cv
      exact ⟨⟨_,ext ow arr⟩,fun ne => (ne iq).elim⟩
    · obtain ⟨bu,um⟩:=finish uRun uCross
      obtain ⟨bv,vm⟩:=finish vRun vCross
      have diff : g.block (g.mate u)≠g.block (g.mate v) :=
        fun eqv => uv (simple _ _ (bu.trans bv.symm) eqv)
      exact ⟨⟨_,ext bu um⟩,fun _ => ⟨_,_,fun eqv => diff (congrArg Subtype.val eqv),ext bu um,ext bv vm⟩⟩
  have ne : P≠[] := by rintro rfl; simp at long
  let base : S:=⟨g.block (P.getLast ne),P,_,.refl,List.getLast?_eq_getLast ne,rfl⟩
  have except {w : S} (notTwo : ¬DoubleNbr G w) : w.val=g.block a :=
    Classical.byContradiction (fun diff => notTwo ((degree w).2 diff))
  obtain ⟨i,_,v,cy⟩ := one_leaf_cycle G base (fun i => (degree i).1)
    (fun i j bi bj => Subtype.ext ((except bi).trans (except bj).symm))
  exact ⟨i,v,cy⟩

/-- The protected endpoint blocks still contain a quotient cycle if the
only candidate exterior contact would traverse the protected edge. -/
theorem usable_or_quotient_cycle [Finite ι] (g : Frame α ι e) (simple : g.simplePorts)
    (f : α) {P : List α} (nd : P.Nodup) (leg : EdgeChain e P) (long : 2≤P.length)
    (safe : ¬Uses P f (g.mate f)) :
    UsableGrowth g f P ∨ ∃i, ∃v : (g.quotientGraph.induce (shieldBlocks g f P)).Walk i i,v.IsCycle := by
  classical
  by_cases ok : UsableGrowth g f P
  · exact .inl ok
  right
  rcases protected_quotient_cycle g simple f nd leg long safe with ⟨Q,z,x,t,last,out,edge⟩|⟨cycle,_⟩
  · have eqv : s(z,x)=s(f,g.mate f) := Classical.byContradiction
      (fun other => ok ⟨Q,z,x,t,last,out,edge,other⟩)
    have matchEdge : x=g.mate z := by
      rcases Sym2.eq_iff.mp eqv with same|rev
      · exact same.2.trans (congrArg g.mate same.1.symm)
      · rw [rev.1,rev.2,g.invol]
    subst x
    exact absent_mate_cycle g simple f z P nd leg long out eqv.symm ok
  · exact cycle
/-- Every contact within a pentagon avoids the specified matching edge. -/
theorem same_block_unmarked (g : Frame α ι e) {f z x : α} (same : g.block z=g.block x) :
    s(z,x)≠s(f,g.mate f) := by
  intro eqv
  rcases Sym2.eq_iff.mp eqv with ⟨a,b⟩|⟨a,b⟩
  · exact g.outside f ((congrArg g.block b.symm).trans (same.symm.trans (congrArg g.block a)))
  · exact g.outside f ((congrArg g.block a.symm).trans (same.trans (congrArg g.block b)))

/-- Three consecutive vertices surrounding a trapped moving end cannot
be all of its block support, away from the fixed end. Otherwise both rim
neighbours would be forced to use their edge to the same terminal vertex. -/
theorem usable_four_in_trapped_block (g : Frame α ι e) {A : List α} {r : α} (head : A.head?=some r)
    (nd : A.Nodup) (legal : A.Chain' (fun x y => e x y=true)) {f : α} (bad : ¬UsableGrowth g f A)
    {b : ι} (access : b∈shieldBlocks g f A) (nonroot : b≠g.block r) : FourIn g A b := by
  classical
  obtain ⟨q,z,run,last,eqv⟩ := access
  let B := frameRim g z
  have zero : B.f 0=z := by simp [B,frameRim,CubicTrap.PentEscape.listing]
  have row (i : Fin 5) : g.block (B.f i)=b := (rim_blocks g B i).trans ((congrArg g.block zero).trans eqv)
  have perm := reach_perm (ShieldRoot.ordinary run).reach
  have nq := perm.nodup_iff.mpr nd
  have lq := reach_path g.symm legal (ShieldRoot.ordinary run).reach
  have at₀ : q.getLast?=some (B.f 0) := zero ▸ last
  have nb (i : Fin 5) (adj : e (B.f 0) (B.f i)=true) : B.f i∈A := by
    by_contra no
    exact bad ⟨q,z,B.f i,run,last,no,zero ▸ adj, same_block_unmarked g (eqv.trans (row i).symm)⟩
  have m₀ := perm.mem_iff.mp (List.mem_of_getLast? at₀)
  have m₁ := nb 1 ((B.adj ..).mpr (.inr (.inl rfl)))
  have m₄ := nb 4 ((B.adj ..).mpr (.inl rfl))
  have int (i : Fin 5) (ne : i≠0) : ¬IsEnd q (B.f i) := by
    rintro (atR|atZ)
    · have eqr := Option.some.inj (atR.symm.trans ((ShieldRoot.ordinary run).head.trans head))
      exact nonroot ((row i).symm.trans (congrArg g.block eqr))
    · exact ne (B.f.injective (Option.some.inj (atZ.symm.trans at₀)))
  have either : B.f 2∈A ∨ B.f 3∈A := by
    by_contra! no
    have one := (forced_two (a:=B.f 0) (b:=g.mate (B.f 1)) nq (perm.mem_iff.mpr m₁) (int 1 (by decide)) (by
      intro u used
      rcases (B.adj 1 _).mp (uses_legal g.symm lq used) with h|h|h
      · exact .inl h
      · exact (no.1 (h ▸ perm.mem_iff.mp (uses_mem (uses_symm used)))).elim
      · exact .inr h)).1
    have four := (forced_two (a:=B.f 0) (b:=g.mate (B.f 4)) nq (perm.mem_iff.mpr m₄) (int 4 (by decide)) (by
      intro u used
      rcases (B.adj 4 _).mp (uses_legal g.symm lq used) with h|h|h
      · exact (no.2 (h ▸ perm.mem_iff.mp (uses_mem (uses_symm used)))).elim
      · exact .inl h
      · exact .inr h)).1
    exact impossible_end nq (fun t => (by decide : (1:Fin 5)≠4) (B.f.injective t))
      (uses_symm one) (uses_symm four) (.inr at₀)
  rcases either with m₂|m₃
  · let f : Fin 4 → Fin 5 := ![0,1,2,4]
    have inj : Function.Injective f := by decide
    refine ⟨⟨fun i => B.f (f i),B.f.injective.comp inj⟩,fun i => ⟨?_,row _⟩⟩
    fin_cases i <;> first | exact m₀ | exact m₁ | exact m₂ | exact m₄
  · let f : Fin 4 → Fin 5 := ![0,1,3,4]
    have inj : Function.Injective f := by decide
    refine ⟨⟨fun i => B.f (f i),B.f.injective.comp inj⟩,fun i => ⟨?_,row _⟩⟩
    fin_cases i <;> first | exact m₀ | exact m₁ | exact m₃ | exact m₄

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.usable_or_quotient_cycle
