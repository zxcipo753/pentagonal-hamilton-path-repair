import ProtectedDrop
import TerminalCycle
namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair RootMoves
open private flip_reach from PentSaturation
variable {α : Type} {e k : α → α → Bool}

/-- Both list orientations represent the same reached path. -/
def UpToReverse (e : α → α → Bool) (P Q : List α) :=
  Reach e P Q ∨ Reach e P Q.reverse

theorem UpToReverse.follow {P Q T : List α} (a : UpToReverse e P Q) (r : Reach e Q T) :
    UpToReverse e P T := by
  rcases a with a|a
  · exact .inl (tailReach a r)
  · exact .inr (tailReach a (flip_reach r))

theorem UpToReverse.flip {P Q : List α} (a : UpToReverse e P Q) : UpToReverse e P Q.reverse := by
  simpa only [UpToReverse,List.reverse_reverse,or_comm] using a

private theorem UpToReverse.perm {P Q : List α} (a : UpToReverse e P Q) : Q.Perm P := by
  rcases a with r|r
  · exact reach_perm r
  · exact (List.reverse_perm _).symm.trans (reach_perm r)

theorem right_change_relation {P Q : List α} (turn : Q∈rightMoves e P)
    (allow : ∀ z∈P, ∀ x∈P,e z x=true → k z x=true) : Q∈rightMoves k P := by
  cases hz : P.getLast? with
  | none => simp [rightMoves,hz] at turn
  | some z =>
    rw [rightMoves,hz] at turn ⊢
    obtain ⟨u,x,v,shape,edge,reshape⟩ := turnsFrom_iff.mp turn
    exact turnsFrom_iff.mpr ⟨u,x,v,shape,allow z (List.mem_of_getLast? hz) x
      (shape ▸ List.mem_append_right _ (.head _)) edge,reshape⟩

theorem Rooted.change_relation {P Q : List α} (run : Rooted e P Q)
    (allow : ∀ z∈P, ∀ x∈P,e z x=true → k z x=true) : Rooted k P Q := by
  induction run with
  | refl => exact .refl
  | tail pre mv ih =>
    have pm := reach_perm (Rooted.reach pre)
    exact ih.tail (right_change_relation mv (fun z hz x hx => allow _ (pm.mem_iff.mp hz) _ (pm.mem_iff.mp hx)))

private theorem transfer (M : List α) {K T : List α} {d z x : α}
    (last : K.getLast?=some d) (tip : T.getLast?=some z) (edge : e z x=true)
    (xm : x∈K) (other : x≠d) :
    ∃ V W, V <:+ K ∧ V.length<K.length ∧ V.getLast?=some d ∧
      W.head?=T.head? ∧ (∀w∈T,w∈W) ∧ T.length≤W.length ∧
      UpToReverse e (K++M++T) (V++M++W) := by
  obtain ⟨U,V,split⟩ := List.append_of_mem xm
  subst K
  have vn : V≠[] := by rintro rfl; exact other (by simpa using last)
  have tn : T≠[] := by rintro rfl; simp at tip
  let W := T++x::U.reverse
  have mv : U++[x]++(V++M++T).reverse ∈ rightMoves e ((U++x::V)++M++T) := by
    rw [rightMoves,List.getLast?_append_of_ne_nil _ tn,tip]
    apply turnsFrom_iff.mpr
    exact ⟨U,x,V++M++T,by simp [List.append_assoc],edge,by simp [List.append_assoc]⟩
  have shape : (V++M++W).reverse=U++[x]++(V++M++T).reverse := by
    simp [W,List.reverse_append,List.append_assoc]
  have vl : V.getLast?=some d := by
    cases V with
    | nil => exact (vn rfl).elim
    | cons t v => simpa using last
  exact ⟨V,W,⟨U++[x],by simp⟩,by simp; omega,vl,List.head?_append_of_ne_nil _ tn,
    fun w hw => List.mem_append_left _ hw,by simp [W],.inr (shape.symm ▸ Reach.right .start mv)⟩

private def Outcome (e k : α → α → Bool) (P L M Y : List α) (d b h : α) :=
  ∃ K S, K <:+ L ∧ K.getLast?=some d ∧ S.head?=some b ∧ (∀v∈Y,v∈S) ∧
    Y.length≤S.length ∧ UpToReverse k P (K++M++S) ∧
    (¬CanGrowRight e S ∨ ∃z,S.getLast?=some z ∧ (e z h=true ∨ e z d=true ∨ ∃v∈M,e z v=true))

private theorem descend {P L M Y K S : List α} {d b h : α}
    (allow : ∀z,z∉M → ∀x,x∉M → e z x=true → k z x=true)
    (arrived : UpToReverse k P (K++M++S)) (suffix : K <:+ L) (inc : ∀v∈Y,v∈S)
    (len : Y.length≤S.length) (last : K.getLast?=some d) (head : S.head?=some b)
    (nd : P.Nodup) (sup : ∀v,v∈P ↔ v≠h) : Outcome e k P L M Y d b h := by
  classical
  by_cases grow : CanGrowRight e S
  · obtain ⟨T,z,x,run,tip,away,edge⟩ := grow
    have pm := reach_perm run.reach
    have perm := arrived.perm
    have nod := List.nodup_append.mp (perm.nodup_iff.mpr nd)
    have outside (v) (vs : v∈S) (vm : v∈M) : False :=
      nod.2.2 (List.mem_append_right K vm) vs
    have rk := run.change_relation (fun z hz x hx => allow z (outside z hz) x (outside x hx))
    have pre := arrived.follow (rooted_prefix (K++M) rk).reach
    have stop (hit : e z h=true ∨ e z d=true ∨ ∃v∈M,e z v=true) :
        Outcome e k P L M Y d b h :=
      ⟨K,T,suffix,last,run.head.trans head,fun v hv => pm.mem_iff.mpr (inc v hv),
        pm.length_eq.symm ▸ len,pre,.inr ⟨z,tip,hit⟩⟩
    by_cases hole : x=h
    · exact stop (.inl (hole ▸ edge))
    by_cases gate : x=d
    · exact stop (.inr (.inl (gate ▸ edge)))
    by_cases middle : x∈M
    · exact stop (.inr (.inr ⟨x,middle,edge⟩))
    have all := perm.mem_iff.mpr ((sup x).mpr hole)
    have xm := (List.mem_append.mp ((List.mem_append.mp all).resolve_right away)).resolve_right middle
    have ok := allow z (outside z (pm.mem_iff.mp (List.mem_of_getLast? tip))) x middle edge
    obtain ⟨V,W,sv,small,vl,wh,more,sz,m⟩ := transfer M last tip ok xm gate
    have advance : UpToReverse k P (V++M++W) := by
      rcases m with go|go
      · exact pre.follow go
      · simpa only [List.reverse_reverse] using (pre.follow go).flip
    exact descend allow advance (sv.trans suffix) (fun v hv => more v (pm.mem_iff.mpr (inc v hv)))
      ((pm.length_eq.symm ▸ len).trans sz) vl (wh.trans (run.head.trans head)) nd sup
  · exact ⟨K,S,suffix,last,head,inc,len,arrived,.inl grow⟩
termination_by K.length

/-- The pivot chords may be restricted to k: only chords with both ends
outside the prescribed middle segment need be allowed. The terminal growth
test is in the original graph e, including all edges into the middle. -/
theorem buffer_descent_guarded (e k : α → α → Bool) (L M Y : List α) {d b h : α}
    (allow : ∀z,z∉M → ∀x,x∉M → e z x=true → k z x=true)
    (last : L.getLast?=some d) (head : Y.head?=some b) (nd : (L++M++Y).Nodup)
    (sup : ∀v,v∈L++M++Y ↔ v≠h) :
    ∃ K S, K <:+ L ∧ K.getLast?=some d ∧ S.head?=some b ∧ (∀v∈Y,v∈S) ∧
      Y.length≤S.length ∧ UpToReverse k (L++M++Y) (K++M++S) ∧
      (¬CanGrowRight e S ∨ ∃z,S.getLast?=some z ∧ (e z h=true ∨ e z d=true ∨ ∃v∈M,e z v=true)) :=
  descend allow (.inl .start) (by rfl) (fun _ v => v) (by rfl) last head nd sup

theorem buffer_descent (e : α → α → Bool) (L M Y : List α) {d b h : α}
    (last : L.getLast?=some d) (head : Y.head?=some b) (nd : (L++M++Y).Nodup)
    (sup : ∀v,v∈L++M++Y ↔ v≠h) :
    ∃ K S, K <:+ L ∧ K.getLast?=some d ∧ S.head?=some b ∧ (∀v∈Y,v∈S) ∧
      Y.length≤S.length ∧ UpToReverse e (L++M++Y) (K++M++S) ∧
      (¬CanGrowRight e S ∨ ∃z,S.getLast?=some z ∧ (e z h=true ∨ e z d=true ∨ ∃v∈M,e z v=true)) :=
  buffer_descent_guarded e e L M Y (fun _ _ _ _ h => h) last head nd sup

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.buffer_descent_guarded
