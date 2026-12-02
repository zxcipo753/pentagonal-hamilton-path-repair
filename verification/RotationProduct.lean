import ProtectedArm

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair RootMoves
open CubicTrap.HaarPentagon
open private CubicTrap.PentagonFactor.flip_reach from PentSaturation
variable {α : Type} {e : α → α → Bool}

/-- Only chords to vertices of the other pieces are excluded. An edge
to a vertex outside the original whole path is permitted. -/
def AvoidsPrefix (e : α → α → Bool) (A outside : List α) : Prop :=
  ∀ T z, Rooted e A T → T.getLast?=some z → ∀v∈outside, e z v=false

private theorem tail_turns (L R : List α) (z : α) (none : ∀v∈L,e z v=false) :
    turnsFrom e z (L++R)=(turnsFrom e z R).map (L++·) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.cons_append,turnsFrom,none x (.head _),Bool.false_eq_true,
      if_false,List.nil_append,ih (fun v m => none v (.tail _ m)),List.map_map]
    rfl

private theorem split_right {L R T : List α} (rt : R≠[]) (move : T∈rightMoves e (L++R))
    (apart : ∀ z,R.getLast?=some z → ∀v∈L,e z v=false) :
    ∃ U, U∈rightMoves e R ∧ T=L++U := by
  obtain ⟨z,last⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr rt)
  rw [rightMoves,List.getLast?_append_of_ne_nil L rt,last] at move
  change T∈turnsFrom e z (L++R) at move
  rw [tail_turns L R z (apart z last)] at move
  obtain ⟨U,inU,rfl⟩ := List.mem_map.mp move
  exact ⟨U,by simpa only [rightMoves,last] using inU,rfl⟩

/-- Exact component on a path with a fixed middle segment. When neither
rooted arm can pivot outside itself on the support, the two ends move
independently. Each possible pair of rooted orderings is attained. -/
theorem rotation_product (L M R : List α) (nl : L≠[]) (nr : R≠[])
    (sl : AvoidsPrefix e L (R++M)) (sr : AvoidsPrefix e R (L++M)) (T : List α) :
    Reach e ((L.reverse++M)++R) T ↔
      ∃ U V, Rooted e L U ∧ Rooted e R V ∧ T=(U.reverse++M)++V := by
  constructor
  · intro path
    induction path with
    | start => exact ⟨L,R,.refl,.refl,rfl⟩
    | right _ mv ih =>
      obtain ⟨U,V,lu,rv,rfl⟩ := ih
      have um {x : α} := (reach_perm lu.reach).mem_iff (a:=x)
      have vn : V≠[] := by
        intro h
        have len := (reach_perm rv.reach).length_eq
        rw [h,List.length_nil] at len
        exact nr (List.length_eq_zero_iff.mp len.symm)
      obtain ⟨W,mw,rfl⟩ := split_right vn mv (by
        intro z last v mem
        apply sr V z rv last v
        rcases List.mem_append.mp mem with a|a
        · exact List.mem_append_left _ (um.mp (List.mem_reverse.mp a))
        · exact List.mem_append_right _ a)
      exact ⟨U,W,lu,rv.tail mw,rfl⟩
    | left _ mv ih =>
      obtain ⟨U,V,lu,rv,rfl⟩ := ih
      have vm {x : α} := (reach_perm rv.reach).mem_iff (a:=x)
      have un : U≠[] := by
        intro h
        have len := (reach_perm lu.reach).length_eq
        rw [h,List.length_nil] at len
        exact nl (List.length_eq_zero_iff.mp len.symm)
      simp only [List.reverse_append,List.reverse_reverse,←List.append_assoc] at mv
      obtain ⟨W,mw,rfl⟩ := split_right un mv (by
        intro z last v mem
        apply sl U z lu last v
        rcases List.mem_append.mp mem with a|a
        · exact List.mem_append_left _ (vm.mp (List.mem_reverse.mp a))
        · exact List.mem_append_right _ (List.mem_reverse.mp a))
      exact ⟨W,V,lu.tail mw,rv,by simp [List.reverse_append,List.append_assoc]⟩
  · rintro ⟨U,V,lu,rv,rfl⟩
    have left := CubicTrap.PentagonFactor.flip_reach (rooted_prefix (R.reverse++M.reverse) lu).reach
    have right := (rooted_prefix (U.reverse++M) rv).reach
    exact tailReach (by simpa [List.reverse_append,List.append_assoc] using left) right

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.rotation_product
