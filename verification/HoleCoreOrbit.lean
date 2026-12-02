import HoleReplay
import PentMatchingMove
import PentReach

namespace CubicTrap.HoleSubdivision
open Posa PosaExchange Alternating SharpRepair RootMoves PentagonFactor
open private CubicTrap.PentagonFactor.list_of_edges from PentagonRigidity
variable {α β : Type} {μ : Sym2 α → Option β}
variable {core : α → α → Bool} {raw : Tag α β → Tag α β → Bool}

/-- A path uses every edge designated for subdivision. -/
def Covers (μ : Sym2 α → Option β) (p : List α) : Prop :=
  ∀ f, (μ f).isSome=true → f∈edges p

private theorem already_used {p q : List α} {z x y : α} (nd : p.Nodup)
    (pv : Pivot core p z x y q) (used : s(x,z)∈edges p) : p=q := by
  classical
  let root : Rooted core p q := Relation.ReflTransGen.single pv.move
  have perm := reach_perm root.reach
  have nq := perm.nodup_iff.mpr nd
  have same : s(x,z)=s(x,y) := by
    by_contra diff
    have bal := congrArg (Multiset.count s(x,z)) pv.balance
    have cu := Multiset.count_eq_one_of_mem (edges_nodup nd) used
    have cap := Multiset.nodup_iff_count_le_one.mp (edges_nodup nq) s(x,z)
    simp [Multiset.count_add,Multiset.count_singleton,cu,diff,Ne.symm diff] at bal
    omega
  have bal := pv.balance
  rw [same] at bal
  exact CubicTrap.PentagonFactor.list_of_edges nd nq perm.symm root.head.symm (add_right_cancel bal)

private theorem protected_step {p q : List α} (nd : p.Nodup) (covers : Covers μ p)
    (loopless : ∀ x, core x x=false)
    (lift : ∀ z x, core z x=true → μ s(x,z)=none → raw (.inl z) (.inl x)=true)
    (mv : q ∈ rightMoves core p) :
    ((p=q ∨ expand μ q ∈ rightMoves raw (expand μ p)) ∧ Covers μ q) ∨
      ∃ r ∈ rightMoves raw (expand μ p), ∃ m : β, r.getLast?=some (.inr m) := by
  cases last : p.getLast? with
  | none => simp [rightMoves,last] at mv
  | some z =>
    obtain ⟨x,y,pv⟩ := move_data last (loopless z) mv
    cases chord : μ s(x,z) with
    | some m =>
      have eqv := already_used nd pv (covers _ (by simp [chord]))
      exact .inl ⟨.inl eqv,eqv ▸ covers⟩
    | none =>
      cases cut : μ s(x,y) with
      | some m =>
        obtain ⟨_,arc,l,t,rfl,rfl⟩ := pv
        have tail : (y::t).getLast?=some z := by simpa using last
        obtain ⟨r,v,ex⟩ := lift_pivot_exposes μ raw l x y z t tail chord (lift _ _ arc chord) cut
        exact .inr ⟨r,v,m,ex⟩
      | none =>
        have still : Covers μ q := by
          intro f hf
          have old := covers f hf
          have inc := pv.balance ▸ (Multiset.mem_add.mpr (Or.inl old) : f ∈ edges p + {s(x,z)})
          rcases Multiset.mem_add.mp inc with yes|no
          · exact yes
          · have eqv := Multiset.mem_singleton.mp no
            rw [eqv,cut] at hf
            contradiction
        obtain ⟨_,arc,l,t,rfl,rfl⟩ := pv
        have tail : (y::t).getLast?=some z := by simpa using last
        have step := lift_pivot μ raw l x y z t tail chord (lift _ _ arc chord)
        exact .inl ⟨.inr (by simpa [link,cut] using step),still⟩

theorem covers_reverse {p : List α} : Covers μ p.reverse ↔ Covers μ p := by
  simp only [Covers,reverse_edges]

/-- The unrestricted two-ended rotation dynamics of the cubic core lift
until the first omission of any marked edge. -/
theorem core_replay {p q : List α} (nd : p.Nodup) (all : Covers μ p)
    (loopless : ∀ x, core x x=false)
    (lift : ∀ z x, core z x=true → μ s(x,z)=none → raw (.inl z) (.inl x)=true)
    (r : Reach core p q) :
    (Reach raw (expand μ p) (expand μ q) ∧ Covers μ q) ∨ exposed raw (expand μ p) := by
  induction r with
  | start => exact .inl ⟨.start,all⟩
  | right path m ih =>
    rcases ih with ⟨run,covered⟩|found
    · rcases protected_step ((reach_perm path).nodup_iff.mpr nd) covered loopless lift m with
        ⟨eqv|mv,good⟩|⟨s,move,tag,endpt⟩
      · exact .inl ⟨eqv ▸ run,good⟩
      · exact .inl ⟨.right run mv,good⟩
      · exact .inr ⟨s,.right run move,tag,.inr endpt⟩
    · exact .inr found
  | left path m ih =>
    rcases ih with ⟨run,covered⟩|found
    · have nod := List.nodup_reverse.mpr ((reach_perm path).nodup_iff.mpr nd)
      rcases protected_step nod (covers_reverse.mpr covered) loopless lift m with
        ⟨eqv|mv,good⟩|⟨s,move,tag,endpt⟩
      · rw [←eqv,List.reverse_reverse]; exact .inl ⟨run,covered⟩
      · rw [expand_reverse] at mv ⊢
        exact .inl ⟨.left run mv,covers_reverse.mpr good⟩
      · rw [expand_reverse] at move
        exact .inr ⟨s.reverse,.left run move,tag,.inl (by simpa using endpt)⟩
    · exact .inr found

theorem first_missing_mark {p q : List α} (nd : p.Nodup) (all : Covers μ p)
    (loopless : ∀ x, core x x=false)
    (lift : ∀ z x, core z x=true → μ s(x,z)=none → raw (.inl z) (.inl x)=true)
    (r : Reach core p q) (miss : ¬Covers μ q) : exposed raw (expand μ p) :=
  (core_replay nd all loopless lift r).resolve_left (fun h => miss h.2)

end CubicTrap.HoleSubdivision
#print axioms CubicTrap.HoleSubdivision.first_missing_mark
