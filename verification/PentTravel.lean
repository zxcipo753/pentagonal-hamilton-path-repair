import PentCore
import PentTwoPorts
import PentShort

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating PentEscape
variable {α ι : Type} {e : α → α → Bool} {g : Frame α ι e}

/-- The list records the successive destination blocks. Every crossing
follows an actual constant-signature run on the current ordering. The next
crossing must avoid the block just left. -/
inductive Travel (g : Frame α ι e) : Option ι → List α → List ι → List α → Prop where
  | done {avoid p} : Travel g avoid p [] p
  | go {avoid p r t q u blocks} :
      Quiet g p r → Cross g r t u → some (g.block (g.mate u)) ≠ avoid →
      Travel g (some (g.block u)) t blocks q →
      Travel g avoid p (g.block (g.mate u) :: blocks) q

/-- A bounded loss is imposed at every intermediate rotation in the
actual path-ordering trace. -/
def GrowthWithin (g : Frame α ι e) (p : List α) (d : ℕ) :=
  ∃ n q z x, n < 5*d ∧ RightRun e g.mate (matchCount g.mate p - d) n p q ∧
    q.getLast?=some z ∧ x ∉ p ∧ e z x=true

theorem Travel.floor {avoid p blocks q} (route : Travel g avoid p blocks q) :
    ∃ n, RightRun e g.mate (matchCount g.mate p - blocks.length) n p q := by
  induction route with
  | done => exact ⟨0,.start (by simp)⟩
  | go quiet cross _ _ ih =>
    obtain ⟨n,run⟩ := route_cost quiet cross
    obtain ⟨j,nxt⟩ := ih
    exact ⟨n+j,by simpa only [List.length_cons,Nat.add_comm 1] using append_relative run nxt⟩

theorem Travel.short {avoid p blocks q} (route : Travel g avoid p blocks q)
    (nd : p.Nodup) (legal : p.Chain' (fun a b => e a b=true)) :
    ∃ n ≤ 5*blocks.length, RightRun e g.mate (matchCount g.mate p - blocks.length) n p q := by
  induction route with
  | done => exact ⟨0,by simp,.start (by simp)⟩
  | go quiet cross _ _ ih =>
    have rt := Rooted.reach (quiet.root.tail cross.move)
    obtain ⟨n,b₁,run⟩ := short_route quiet cross nd legal
    obtain ⟨j,b₂,nxt⟩ := ih ((reach_perm rt).nodup_iff.mpr nd) (reach_path g.symm legal rt)
    exact ⟨n+j,by simp only [List.length_cons]; omega,
      by simpa only [List.length_cons,Nat.add_comm 1] using append_relative run nxt⟩

private theorem route_blocks {p r t u z}
    (legal : p.Chain' (fun a b => e a b=true)) (last : p.getLast? = some z)
    (quiet : Quiet g p r) (cross : Cross g r t u) : g.block z = g.block u := by
  have h := (quiet.block g legal).trans (cross_blocks cross).1
  simpa [last] using h

private theorem choose_forward (g : Frame α ι e) (simple : g.simplePorts)
    {p z u v} (legal : p.Chain' (fun a b => e a b=true)) (last : p.getLast?=some z)
    (ne : u≠v) (one : ∃ r t, Quiet g p r ∧ Cross g r t u)
    (two : ∃ r t, Quiet g p r ∧ Cross g r t v) (avoid : Option ι) :
    ∃ w r t, Quiet g p r ∧ Cross g r t w ∧ some (g.block (g.mate w)) ≠ avoid := by
  obtain ⟨a,b,qa,ab⟩ := one
  obtain ⟨c,d,qc,cd⟩ := two
  by_cases h : some (g.block (g.mate u)) = avoid
  · refine ⟨v,c,d,qc,cd,?_⟩
    intro h'
    exact ne (simple _ _ ((route_blocks legal last qa ab).symm.trans (route_blocks legal last qc cd))
      (Option.some.inj (h.trans h'.symm)))
  · exact ⟨u,a,b,qa,ab,h⟩

/-- Either an unvisited neighbour becomes available, or a single sequence
of rooted rotations realizes exactly d nonbacktracking crossings. Allowing
loss d is sufficient for the whole sequence, independently of the order. -/
theorem grow_or_travel (g : Frame α ι e) (simple : g.simplePorts)
    (d : ℕ) (avoid : Option ι) {p : List α} {z : α} (nd : p.Nodup)
    (legal : p.Chain' (fun a b => e a b=true)) (last : p.getLast?=some z)
    (size : 2 ≤ p.length) :
    GrowthWithin g p d ∨ ∃ blocks q, blocks.length=d ∧ Travel g avoid p blocks q := by
  induction d generalizing avoid p z with
  | zero => exact Or.inr ⟨[],p,rfl,.done⟩
  | succ d ih =>
    rcases two_routes_local g nd legal last size with ⟨q,y,x,quiet,ly,out,adj⟩|routes
    · obtain ⟨n,short,run⟩ := quiet.short nd legal
      exact Or.inl ⟨n,q,y,x,by omega,run.lower (Nat.sub_le ..),ly,out,adj⟩
    obtain ⟨u,v,ne,one,two⟩ := routes
    obtain ⟨w,r,t,quiet,cross,forward⟩ := choose_forward g simple legal last ne one two avoid
    have rt := Rooted.reach (quiet.root.tail cross.move)
    have perm := reach_perm rt
    obtain ⟨n,short,first⟩ := short_route quiet cross nd legal
    cases lt : t.getLast? with
    | none =>
      have h := (cross_blocks cross).2
      simp [lt] at h
    | some endpoint =>
      rcases ih (some (g.block w)) (perm.nodup_iff.mpr nd)
        (reach_path g.symm legal rt) lt (by simpa [perm.length_eq] using size) with
        ⟨j,q,y,x,cost,nxt,lq,out,adj⟩|⟨blocks,q,len,rest⟩
      · refine Or.inl ⟨n+j,q,y,x,by omega,?_,lq,fun hx => out (perm.mem_iff.mpr hx),adj⟩
        simpa only [Nat.add_comm 1] using append_relative first nxt
      · exact Or.inr ⟨_,q,by simp [len],.go quiet cross forward rest⟩

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.grow_or_travel
#print axioms CubicTrap.PentagonFactor.Travel.floor

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating PentEscape
variable {α ι : Type} {e : α → α → Bool} {g : Frame α ι e}

/-- The starting block and the first two destinations on an actual itinerary
are pairwise distinct. -/
theorem Travel.first_three {avoid p q b c more z}
    (h : Travel g avoid p (b::c::more) q) (last : p.getLast?=some z)
    (legal : p.Chain' (fun a b => e a b=true)) :
    g.block z ≠ b ∧ g.block z ≠ c ∧ b ≠ c := by
  cases h with
  | @go _ _ r t _ u _ quiet cross _ rest =>
    have src := route_blocks legal last quiet cross
    have dst := (cross_blocks cross).2
    have rt := Rooted.reach (quiet.root.tail cross.move)
    cases rest with
    | @go _ _ r' t' _ v _ quiet' cross' avoid' _ =>
      have second := (quiet'.block g (reach_path g.symm legal rt)).trans (cross_blocks cross').1
      have same := Option.some.inj (dst.symm.trans second)
      refine ⟨?_,?_,?_⟩
      · rw [src]; exact (g.outside u).symm
      · intro eq;apply avoid';exact congrArg some (eq.symm.trans src)
      · rw [same]; exact (g.outside v).symm

theorem grow_or_three_blocks (g : Frame α ι e) (simple : g.simplePorts)
    {p : List α} {z : α} (nd : p.Nodup)
    (legal : p.Chain' (fun a b => e a b=true)) (last : p.getLast?=some z) (size : 2 ≤ p.length) :
    GrowthWithin g p 2 ∨ ∃ b c q n, g.block z ≠ b ∧ g.block z ≠ c ∧ b ≠ c ∧
      Travel g none p [b,c] q ∧ n ≤ 10 ∧ RightRun e g.mate (matchCount g.mate p-2) n p q := by
  rcases grow_or_travel g simple 2 none nd legal last size with success|⟨blocks,q,n,travel⟩
  · exact .inl success
  obtain ⟨b,c,rfl⟩ := List.length_eq_two.mp n
  obtain ⟨s,cost,bound⟩ := travel.short nd legal
  obtain ⟨first,second,third⟩ := travel.first_three last legal
  exact .inr ⟨b,c,q,s,first,second,third,travel,cost,bound⟩

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.grow_or_three_blocks
