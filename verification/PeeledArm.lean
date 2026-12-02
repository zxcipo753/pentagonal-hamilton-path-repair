import OuterArm
namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.PentagonFactor.ends_separate from PentSaturation
variable {α ι : Type} {e : α→α→Bool}

/-- The artificial root at port 2 can be removed. The remaining path is a
rooted nongrowing arm entirely outside the mate block, with its actual
external attachment as root. -/
theorem peel_trapped_arm [Finite ι] (g : Frame α ι e) (B : Rim e g.mate) {S : List α}
    (hs : S.head?=some (B.f 2)) (nd : S.Nodup)
    (lg : EdgeChain e S) (bad : ¬CanGrowRight e S)
    (inside : ∀i, B.f i∈S ↔ i=2) (size : 4*Nat.card (g.tipBlocks S)+2≤ S.length) :
    ∃U, S=B.f 2::U ∧ U.head?=some (g.mate (B.f 2)) ∧
      (∀i,B.f i∉U) ∧ ¬CanGrowRight e U := by
  classical
  obtain ⟨u,rfl⟩ := List.head?_eq_some_iff.mp hs
  let z₀ := (B.f 2::u).getLast (by simp)
  have member : (B.f 2::u).getLast?=some z₀ := List.getLast?_eq_getLast _
  have mem : g.block z₀∈g.tipBlocks (B.f 2::u) := ⟨_,z₀,.refl,member,rfl⟩
  letI : Nonempty (g.tipBlocks (B.f 2::u)) := ⟨⟨_,mem⟩⟩
  have card : 0<Nat.card (g.tipBlocks (B.f 2::u)) := Nat.card_pos
  have length : 2≤u.length := by simp only [List.length_cons] at size; omega
  have out (i) (atU : B.f i∈u) : False := by
    have eqv := (inside i).mp (List.mem_cons_of_mem _ atU)
    exact (List.nodup_cons.mp nd).1 (eqv ▸ atU)
  obtain ⟨a,t,vu⟩ := List.exists_cons_of_ne_nil (show u≠[] by rintro rfl; simp at length)
  have adj : e (B.f 2) a=true := (List.chain'_cons.mp (show EdgeChain e (B.f 2::a::t) from vu ▸ lg)).1
  have am := List.mem_cons_self (a:=a) (l:=t)
  have aIn : a∈u := vu ▸ am
  have ay : a=g.mate (B.f 2) := ((B.adj 2 _).mp adj).resolve_left (fun eqv => out _ (eqv ▸ aIn))
      |>.resolve_left (fun eqv => out _ (eqv ▸ aIn))
  have head : u.head?=some (g.mate (B.f 2)) := by rw [vu]; simp [ay]
  refine ⟨u,rfl,head,out,?_⟩
  rintro ⟨T,z,w,run,tip,away,hit⟩
  have ex := rooted_prefix [B.f 2] run
  have nonT : T≠[] := by rintro rfl; simp at tip
  have fulltip : ([B.f 2]++T).getLast?=some z :=
    (List.getLast?_append_of_ne_nil _ nonT).trans tip
  have bound : w∈B.f 2::u := by
    by_contra miss
    exact bad ⟨_,z,w,ex,fulltip,miss,hit⟩
  obtain rfl := (List.mem_cons.mp bound).resolve_right away
  have perm := reach_perm run.reach
  have uz := perm.mem_iff.mp (List.mem_of_getLast? tip)
  have zb : z=g.mate (B.f 2) :=
    ((B.adj 2 _).mp (g.symm _ _ hit)).resolve_left (fun eqv => out _ (eqv ▸ uz))
      |>.resolve_left (fun eqv => out _ (eqv ▸ uz))
  exact CubicTrap.PentagonFactor.ends_separate (perm.nodup_iff.mpr (List.nodup_cons.mp nd).2)
    (by rw [perm.length_eq]; exact length) (run.head.trans head) tip zb.symm

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.peel_trapped_arm
