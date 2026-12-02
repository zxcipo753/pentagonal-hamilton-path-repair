import HoleMarkedTest
import HoleEndProjection
import HoleRotationIff
import HoleExchangeLabels

namespace CubicTrap.HoleSubdivision.HoleGraph
open Posa PosaExchange SharpRepair Alternating
open private project_nodup from HoleCoverage
open private CubicTrap.HoleSubdivision.start from HoleSubdivision
variable {V : Type} (G : SimpleGraph V) (h : V)
open scoped Classical

private theorem old_tips {p : List (Tag α β)} (ne : p≠[]) (unmarked : ¬ markedEnd p) :
    ∃ x y : α, p.head?=some (.inl x) ∧ p.getLast?=some (.inl y) := by
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (List.isSome_head?.mpr ne)
  obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr ne)
  cases v with
  | inr i => exact (unmarked ⟨i,.inl hv⟩).elim
  | inl x =>
    cases w with
    | inr j => exact (unmarked ⟨j,.inr hw⟩).elim
    | inl y => exact ⟨x,y,hv,hw⟩

/-- Exact core test, allowing arbitrary rotations on both sides of one
exchange, including an exchange which itself exposes the missing vertex. -/
theorem protocol_iff_core_test [Fintype V] [DecidableRel G.Adj]
    (cub : ∀ v,G.degree v=3) (large : 5≤G.egirth) {k : ℕ}
    {p : List (Tag (Old G h) (New G h))} (nd : p.Nodup)
    (legal : p.Chain' (fun x y => raw G h x y=true)) (span : ∀ t,t∈p)
    {x z : Old G h} (first : p.head?=some (.inl x)) (last : p.getLast?=some (.inl z)) :
    ExchangeRepair G h k (p.map (vertex G h)) ↔ CoreTest (core G h) (mark G h) k (project p) := by
  classical
  let seed : Tag (Old G h) (New G h) := .inl x
  have nonempty {s : List (Tag (Old G h) (New G h))} (all : ∀ v,v∈s) : s≠[] := by
    rintro rfl
    exact List.not_mem_nil (all seed)
  rw [tag_translation G h nd span seed (fun _ _ r => unmap_run G h r)
    (fun _ ns ls cover => (repair_iff_exposed G h ns ls cover (nonempty cover)).mp)]
  have sym (a b : Tag (Old G h) (New G h)) (ab : raw G h a b=true) : raw G h b a=true := by
    have rel (u v) : raw G h u v=true ↔ G.Adj (vertex G h u) (vertex G h v) := by
      unfold raw
      simp only [decide_eq_true_eq]
    exact (rel b a).mpr ((rel a b).mp ab).symm
  have none_needed (hit : exposed (raw G h) p) : TaggedRepair G h k p :=
    ⟨p,p,.start,.refl _,⟨edges p,0,0,by simp,by simp,by simp,by simp⟩,legal,hit⟩
  have toTagged := marked_adjacent_iff G h cub large
  have initial := recover (model G h large) nd legal first last
  have initMarks : Covers (mark G h) (project p) := covers_of_tags (unique_mark G h cub)
    (fun i => by rw [initial]; exact span (.inr i))
  constructor
  · rintro ⟨u,v,run,perm,cost,lv,ex⟩
    rcases project_reach_until_first cub large nd legal (fun i => span (.inr i)) first last run with
      ⟨pre,⟨ux,uz,uf,ul⟩,ku⟩|exit
    · right
      have pu := (reach_perm run).symm
      have nu := pu.nodup_iff.mp nd
      have lu := reach_path sym legal run
      have su := fun t => pu.mem_iff.mp (span t)
      have sv := fun t => perm.mem_iff.mp (su t)
      have nv := perm.nodup_iff.mp nu
      obtain ⟨shape,law⟩ := cap_normal_form G h large nv lv (sv (.inl x))
      change v=decorate (mark G h) (project v) (endTag v.head?) (endTag v.getLast?) at shape
      refine ⟨project u,project v,endTag v.head?,endTag v.getLast?,pre,ku,perm.filterMap _,law,
        (spanning_exchange_iff G h cub large nu lu su uf ul perm lv).mp cost,?_⟩
      dsimp only
      rw [←shape]
      refine ⟨nv,lv.imp (fun a b l => (toTagged a b).mpr l),sv,?_⟩
      by_cases hit : markedEnd v
      · exact .inl hit
      · obtain ⟨a,b,ha,hb⟩ := old_tips (nonempty sv) hit
        exact .inr ((exposure_iff_core_omission cub large nv lv (fun i => sv (.inr i)) ha hb).mp ex)
    · exact .inl exit
  · rintro (⟨q,r,miss⟩|⟨a,b,l,r,pre,_,_,_,cost,nv,lv,sv,goal⟩)
    · exact none_needed (core_omission_exposes G h cub large nd legal (fun i => span _) first last r miss)
    · let d := decorate (mark G h) b l r
      have pd : project d=b := project_decoration _ _ _ _
      have ok : d.Chain' (fun x y => raw G h x y=true) := lv.imp fun x y ed => (toTagged x y).mp ed
      have either := core_replay (project_nodup p nd) initMarks (loopless G h) (chord_lift G h) pre
      rw [initial] at either
      rcases either with ⟨rr,_⟩|early
      · let u := expand (mark G h) a
        have pu := (reach_perm rr).symm
        have nu : u.Nodup := pu.nodup_iff.mp nd
        have lu := reach_path sym legal rr
        have su := fun t => pu.mem_iff.mp (span t)
        have uv : u.Perm d := (List.perm_ext_iff_of_nodup nu nv).mpr fun t => ⟨fun _ => sv t,fun _ => su t⟩
        have ane : a≠[] := by
          rintro rfl
          have hx := su (.inl x)
          simp [expand] at hx
        obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (List.isSome_head?.mpr ane)
        obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr ane)
        have hf : u.head?=some (.inl v) := by
          obtain ⟨tail,ht⟩ := List.head?_eq_some_iff.mp hv
          simpa only [u,ht] using (CubicTrap.HoleSubdivision.start (mark G h) v tail)
        have hl : u.getLast?=some (.inl w) := by simp [u,expand_last,hw]
        have co : AtMost k u d := (spanning_exchange_iff G h cub large nu lu su hf hl uv ok).mpr
          (by simpa only [u,project_expand,pd] using cost)
        refine ⟨u,d,rr,uv,co,ok,?_⟩
        by_cases hit : markedEnd d
        · exact ⟨d,.start,hit⟩
        · obtain ⟨v0,v1,h0,h1⟩ := old_tips (nonempty sv) hit
          have drops : Drops (core G h) (mark G h) (project d) := pd.symm ▸ goal.resolve_left hit
          exact (exposure_iff_core_omission cub large nv ok (fun i => sv (.inr i)) h0 h1).mpr drops
      · exact none_needed early

end CubicTrap.HoleSubdivision.HoleGraph
#print axioms CubicTrap.HoleSubdivision.HoleGraph.protocol_iff_core_test
