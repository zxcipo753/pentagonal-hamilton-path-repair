import LadderFrame
import LadderLocal
import LadderDegree

namespace CubicTrap.Alternating
open Posa PosaExchange

/-- Every path missing the specified vertex in a ladder frame exposes a
neighbour of that vertex by two-ended rotations alone. -/
theorem ladder_escape_counted {α : Type} {e : α → α → Bool} {a b : ℕ → α} {N : ℕ}
    (g : LadderFrame e a b N) (p : List α) (simple : p.Nodup)
    (legal : p.Chain' (fun x y => e x y = true)) (support : ∀ x, x ∈ p ↔ x ≠ a 0) :
    ∃ q z n, n ≤ N-1 ∧ Rotations e n p q ∧ IsEnd q z ∧ e (a 0) z = true := by
  classical
  by_contra none
  let seen (i : ℕ) (q : List α) := ∃ n, n+i ≤ N-1 ∧ Rotations e n p q
  let never (i : ℕ) (x : α) := ∀ q, seen i q → ¬IsEnd q x
  let forced (i : ℕ) (x y : α) := ∀ q, seen i q → Uses q x y
  have weak {i q} (h : seen (i+1) q) : seen i q := by
    obtain ⟨n,hn,r⟩ := h
    exact ⟨n,by omega,r⟩
  have reach {i q} (h : seen i q) : Reach e p q := by
    obtain ⟨_,_,r⟩ := h
    exact r.reach
  have near {i x} (h : e x (a 0) = true) : never i x := by
    rintro q ⟨n,hn,r⟩ hx
    exact none ⟨q,x,n,by omega,r,hx,g.symm _ _ h⟩
  have memq {i q x} (h : seen i q) : x ∈ q ↔ x ≠ a 0 :=
    (reach_perm (reach h)).mem_iff.trans (support x)
  have nd {i q} (h : seen i q) : q.Nodup := (reach_perm (reach h)).nodup_iff.mpr simple
  have allowed {i q x y} (h : seen i q) (he : Uses q x y) : e x y = true :=
    uses_legal g.symm (reach_path g.symm legal (reach h)) he
  have flipF {i x y} (h : forced i x y) : forced i y x := fun q hq => uses_symm (h q hq)
  have pair {i x u v} (present : x ≠ a 0) (closed : never i x)
      (opts : ∀ q, seen i q → ∀ z, Uses q x z → z = u ∨ z = v) :
      forced i x u ∧ forced i x v := by
    have both {q} (h : seen i q) : Uses q x u ∧ Uses q x v := by
      obtain ⟨l,r,sep,hl,hr⟩ := interior_two (nd h) ((memq h).mpr present)
        (fun hh => closed q h (Or.inl hh)) (fun hh => closed q h (Or.inr hh))
      rcases opts q h l hl with rfl|rfl <;> rcases opts q h r hr with he|he <;> subst_vars <;> tauto
    exact ⟨fun _ h => (both h).1,fun _ h => (both h).2⟩
  have forced_end {i x u v} (sep : u ≠ v) (hu : forced i x u) (hv : forced i x v) : never i x := by
    intro q h hEnd
    have hh := not_end_of_two (nd h) sep (hu q h) (hv q h)
    exact hEnd.elim hh.1 hh.2
  have b0 : never 0 (b 0) := near (g.rim 0)
  have b1 : never 0 (b 1) := near (g.behind 0)
  have root_edge : forced 0 (b 0) (a 1) := by
    obtain ⟨w,_,hw⟩ := g.root
    apply (pair (u := a 1) (v := w) g.root_ne b0 ?_).1
    intro q h z hz
    rcases hw z (allowed h hz) with he|he|he
    · exact False.elim (((memq h).mp (uses_mem_right hz)) he)
    · exact Or.inl he
    · exact Or.inr he
  let state (i : ℕ) := never i (b i) ∧ never i (b (i+1)) ∧
    forced i (a (i+1)) (b i) ∧ forced i (a (i+1)) (b (i+1)) ∧ forced i (b (i+1)) (a (i+2))
  have sweep : ∀ i, i < N → state i := by
    intro i
    induction i with
    | zero =>
      intro hN
      have hb := pair (u := a 1) (v := a 2) (g.present 0 hN).2 b1 (by
        intro q h z hz
        rcases g.neighbors 0 z (allowed h hz) with he|he|he
        · exact False.elim (((memq h).mp (uses_mem_right hz)) he)
        · exact Or.inl he
        · exact Or.inr he)
      exact ⟨b0,b1,flipF root_edge,flipF hb.1,hb.2⟩
    | succ i ih =>
      intro hn
      have hi : i < N := by omega
      obtain ⟨prev,cur,entry,rung,exit'⟩ := ih hi
      have options {q} (h : seen i q) {y} (hy : Uses q (a (i+1)) y) :
          y = b i ∨ y = b (i+1) := neighbors_of_two (nd h) (g.distinctB i).1 (entry q h) (rung q h) hy
      have next : never (i+1) (b (i+2)) := by
        intro q h hend
        obtain ⟨r,y,hr,hy,he⟩ := pivot_end_neighbor hend ((memq h).mpr (g.present i hi).1)
          (Ne.symm (g.below i)) (g.behind (i+1))
        have hrs : seen i r := by
          obtain ⟨n,nBound,hrot⟩ := h
          exact ⟨n+1,by omega,hrot.trans hr⟩
        rcases options (weak h) he with rfl|rfl
        · exact prev r hrs hy
        · exact cur r hrs hy
      have hb := pair (u := a (i+2)) (v := a (i+3)) (g.present (i+1) hn).2 next (by
        intro q h z hz
        rcases g.neighbors (i+1) z (allowed h hz) with he|he|he
        · subst z
          rcases options (weak h) (uses_symm hz) with bad|bad
          · exact False.elim ((g.distinctB i).2 bad.symm)
          · exact False.elim ((g.distinctB (i+1)).1 bad.symm)
        · exact Or.inl he
        · exact Or.inr he)
      exact ⟨fun q h => cur q (weak h),next,fun q h => flipF exit' q (weak h),flipF hb.1,hb.2⟩
  obtain ⟨h,tail,hp⟩ : ∃ h tail, p = h::tail := by
    cases p with
    | nil => simpa using (support (b 0)).mpr g.root_ne
    | cons x xs => exact ⟨x,xs,rfl⟩
  have hend : IsEnd p h := Or.inl (by simp [hp])
  have hh : h ≠ a 0 := (support h).mp (by simp [hp])
  rcases g.cover h with eq|eq|⟨i,hi,ea|eb⟩
  · exact hh eq
  · exact b0 p ⟨0,by omega,.start⟩ (eq ▸ hend)
  · obtain ⟨_,_,back,side,_⟩ := sweep i hi
    exact forced_end (g.distinctB i).1 back side p ⟨0,by omega,.start⟩ (ea ▸ hend)
  · exact (sweep i hi).2.1 p ⟨0,by omega,.start⟩ (eb ▸ hend)

theorem ladder_escape {α : Type} {e : α → α → Bool} {a b : ℕ → α} {N : ℕ}
    (g : LadderFrame e a b N) (p : List α) (simple : p.Nodup)
    (legal : p.Chain' (fun x y => e x y = true)) (support : ∀ x, x ∈ p ↔ x ≠ a 0) :
    ∃ q z, Reach e p q ∧ IsEnd q z ∧ e (a 0) z = true := by
  obtain ⟨q,z,_,_,r,h₁,h₂⟩ := ladder_escape_counted g p simple legal support
  exact ⟨q,z,r.reach,h₁,h₂⟩

end CubicTrap.Alternating
#print axioms CubicTrap.Alternating.ladder_escape_counted
