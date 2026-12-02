import OrderCycle
import SwitchUnit
import StrandRoutes

namespace CubicTrap.PentagonFactor.MeetingRoutes
open Posa PosaExchange Alternating SharpRepair RootMoves
open StrandRoutes (near)
variable {α : Type}
abbrev Port := Fin 5
structure Layout (β : Type) where
  a : Port
  b : Port
  c : Port
  d : Port
  z : Port
  u : β
  v : β
  w : β
  x : β
  deriving DecidableEq

variable {β : Type}
def Layout.map (s : Layout β) {γ : Type} (f : β → γ) : Layout γ :=
  ⟨s.a,s.b,s.c,s.d,s.z,f s.u,f s.v,f s.w,f s.x⟩
def Layout.flip (s : Layout β) (rev : β → β) : Layout β :=
  ⟨s.z,s.d,s.c,s.b,s.a,rev s.x,rev s.w,rev s.v,rev s.u⟩
def Layout.turn (s : Layout β) (rev : β → β) : Fin 3 → Layout β
  | 0 => ⟨s.a,s.z,s.d,s.c,s.b,s.u,rev s.x,rev s.w,rev s.v⟩
  | 1 => ⟨s.a,s.b,s.z,s.d,s.c,s.u,s.v,rev s.x,rev s.w⟩
  | 2 => ⟨s.a,s.b,s.c,s.z,s.d,s.u,s.v,s.w,rev s.x⟩
def Layout.pivot (s : Layout β) : Fin 4 → Port
  | 0 => s.a | 1 => s.b | 2 => s.c | 3 => s.d
def Layout.gap (s : Layout β) : Fin 4 → β
  | 0 => s.u | 1 => s.v | 2 => s.w | 3 => s.x

abbrev Gaps (α : Type) := Option (List α)
def rv : Gaps α → Gaps α := Option.map List.reverse
def form (f : Port → α) (m : α → α) (i j : Port) : Gaps α → List α
  | none => []
  | some h => [m (f i)] ++ h ++ [m (f j)]
@[simp] theorem form_rev (f : Port → α) (m : α → α) (i j : Port) (h : Gaps α) :
    (form f m i j h).reverse = form f m j i (rv h) := by
  cases h <;> simp [rv,form,List.append_assoc]
@[simp] theorem form_none (f : Port → α) (m : α → α) (a b) : form f m a b none=[] := rfl
@[simp] theorem form_some (f : Port → α) (m : α → α) (a b h) : form f m a b (some h)=[m (f a)]++h++[m (f b)] := rfl
def expr (f : Port → α) (m : α → α) (s : Layout (Gaps α)) : List α :=
  [f s.a] ++ form f m s.a s.b s.u ++ [f s.b] ++ form f m s.b s.c s.v ++ [f s.c] ++
  form f m s.c s.d s.w ++ [f s.d] ++ form f m s.d s.z s.x ++ [f s.z]
@[simp] theorem expr_last (f : Port → α) (m : α → α) (s : Layout (Gaps α)) :
    (expr f m s).getLast?=some (f s.z) := by exact List.getLast?_append_of_ne_nil _ (show [f s.z] ≠ [] by simp)
@[simp] theorem expr_head (f : Port → α) (m : α → α) (s : Layout (Gaps α)) :
    (expr f m s).head?=some (f s.a) := by simp [expr,List.append_assoc]
@[simp] theorem expr_flip (f : Port → α) (m : α → α) (s : Layout (Gaps α)) :
    expr f m (s.flip rv) = (expr f m s).reverse := by
  simp [expr,Layout.flip,List.reverse_append,List.append_assoc]
def mask (s : Layout (Gaps α)) : Layout Bool := s.map Option.isSome
@[simp] theorem mask_flip (s : Layout (Gaps α)) : mask (s.flip rv) = (mask s).flip id := by
  simp [mask,Layout.map,Layout.flip,rv]
@[simp] theorem mask_turn (s : Layout (Gaps α)) (k : Fin 3) :
    mask (s.turn rv k) = (mask s).turn id k := by
  fin_cases k <;> simp [mask,Layout.map,Layout.turn,rv]
def Input (s : Layout Bool) : Prop :=
  [s.a,s.b,s.c,s.d,s.z].Nodup ∧
  (s.u || near s.a s.b) ∧ (s.v || near s.b s.c) ∧
  (s.w || near s.c s.d) ∧ (s.x || near s.d s.z) ∧
  !(s.u && s.v) ∧ !(s.v && s.w) ∧ !(s.w && s.x)
instance (s : Layout Bool) : Decidable (Input s) := inferInstanceAs (Decidable (_ ∧ _))
def crossing (s : Layout Bool) (t : Port) : Bool :=
  (s.u && (t==s.a || t==s.b)) || (s.v && (t==s.b || t==s.c)) ||
  (s.w && (t==s.c || t==s.d)) || (s.x && (t==s.d || t==s.z))
def direct (s : Layout Bool) (t : Port) : Bool :=
  (List.finRange 4).any fun i => t==s.pivot i && s.gap i && near s.z t
def good (s : Layout Bool) (t : Port) : Bool :=
  near s.a s.z || direct s t || direct (s.flip id) t
def chord (s : Layout Bool) (i : Fin 3) : Bool :=
  !s.gap i.castSucc && near s.z (s.pivot i.castSucc)
def neutral (s : Layout Bool) (next : Layout Bool → Bool) : Bool :=
  (List.finRange 3).any fun i => chord s i && next (s.turn id i)
def route : Nat → Layout Bool → Port → Bool
  | 0,s,t => good s t
  | n+1,s,t => good s t || neutral s (fun w=>route n w t) ||
      neutral (s.flip id) (fun w=>route n w t)

def Outcome (_e : α → α → Bool) (f : Port → α) (v : α) (p : List α) : Prop :=
  IsEnd p v ∨ ∃i j, p.head?=some (f i) ∧ p.getLast?=some (f j) ∧ near i j=true
def Solves (e : α → α → Bool) (f : Port → α) (v : α) (p : List α) (n : Nat) : Prop :=
  ∃k≤n, ∃q, Rotations e k p q ∧ Outcome e f v q
private theorem near_sym (i j : Port) : near i j = near j i := by
  revert i j; decide
private theorem solves_rev {e : α → α → Bool} {f v p n} (h : Solves e f v p.reverse n) :
    Solves e f v p n := by
  obtain ⟨k,b,q,run,done⟩ := h
  refine ⟨k,b,q.reverse,by simpa using SwitchGeometry.reverse_run run,?_⟩
  rcases done with (hx|hx)|⟨i,j,hi,hj,haveAdj⟩
  · exact .inl (.inr (by simpa))
  · exact .inl (.inl (by simpa))
  · exact .inr ⟨j,i,by simpa,by simpa,by rwa [near_sym]⟩
private theorem solves_pre {e : α → α → Bool} {f v p q n} (h : q∈rightMoves e p)
    (s : Solves e f v q n) : Solves e f v p (n+1) := by
  obtain ⟨k,b,r,run,done⟩ := s
  exact ⟨1+k,by omega,r,(Rotations.right Rotations.start h).trans run,done⟩
variable {e : α → α → Bool} {f : Port → α} {m : α → α}
variable (rimLive : ∀i j, near i j=true → e (f i) (f j)=true)
include rimLive
private theorem turn_phys (s : Layout (Gaps α)) (k : Fin 3) (h : chord (mask s) k=true) :
    expr f m (s.turn rv k) ∈ rightMoves e (expr f m s) := by
  fin_cases k
  · have h0 : s.u=none ∧ near s.z s.a=true := by
      simpa [chord,mask,Layout.map,Layout.gap,Layout.pivot] using h
    rw [rightMoves,expr_last]
    apply turnsFrom_iff.mpr
    refine ⟨[],f s.a, [f s.b] ++ form f m s.b s.c s.v ++ [f s.c] ++ form f m s.c s.d s.w ++ [f s.d] ++ form f m s.d s.z s.x ++ [f s.z],?_,rimLive _ _ h0.2,?_⟩
    · simp [expr,h0.1,List.append_assoc]
    · simp [expr,Layout.turn,h0.1,List.reverse_append,List.append_assoc]
  · have h0 : s.v=none ∧ near s.z s.b=true := by
      simpa [chord,mask,Layout.map,Layout.gap,Layout.pivot] using h
    rw [rightMoves,expr_last]
    apply turnsFrom_iff.mpr
    refine ⟨[f s.a] ++ form f m s.a s.b s.u,f s.b, [f s.c] ++ form f m s.c s.d s.w ++ [f s.d] ++ form f m s.d s.z s.x ++ [f s.z],?_,rimLive _ _ h0.2,?_⟩
    · simp [expr,h0.1,List.append_assoc]
    · simp [expr,Layout.turn,h0.1,List.reverse_append,List.append_assoc]
  · have h0 : s.w=none ∧ near s.z s.c=true := by
      simpa [chord,mask,Layout.map,Layout.gap,Layout.pivot] using h
    rw [rightMoves,expr_last]
    apply turnsFrom_iff.mpr
    refine ⟨[f s.a] ++ form f m s.a s.b s.u ++ [f s.b] ++ form f m s.b s.c s.v,f s.c, [f s.d] ++ form f m s.d s.z s.x ++ [f s.z],?_,rimLive _ _ h0.2,?_⟩
    · simp [expr,h0.1,List.append_assoc]
    · simp [expr,Layout.turn,h0.1,List.reverse_append,List.append_assoc]
private theorem direct_phys (s : Layout (Gaps α)) (t : Port) (h : direct (mask s) t=true) :
    Solves e f (m (f t)) (expr f m s) 1 := by
  obtain ⟨j,_,hj⟩ := List.any_eq_true.mp h
  fin_cases j
  · have h0 : (t=s.a ∧ s.u.isSome=true) ∧ near s.z t=true := by
      simpa [mask,Layout.map,Layout.gap,Layout.pivot] using hj
    have ht := h0.1.1
    subst t
    obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp h0.1.2
    let pre : List α := []
    let more : List α := l ++ [m (f s.b)] ++ [f s.b] ++ form f m s.b s.c s.v ++ [f s.c] ++ form f m s.c s.d s.w ++ [f s.d] ++ form f m s.d s.z s.x ++ [f s.z]
    let q := pre ++ f s.a :: (m (f s.a) :: more).reverse
    have pv : Pivot e (expr f m s) (f s.z) (f s.a) (m (f s.a)) q := by
      refine ⟨expr_last ..,rimLive _ _ h0.2,pre,more,?_,rfl⟩
      simp [expr,pre,more,hl,List.append_assoc]
    exact ⟨1,by decide,q,.right .start pv.move,.inl (.inr pv.last)⟩
  · have h0 : (t=s.b ∧ s.v.isSome=true) ∧ near s.z t=true := by
      simpa [mask,Layout.map,Layout.gap,Layout.pivot] using hj
    have ht := h0.1.1
    subst t
    obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp h0.1.2
    let pre : List α := [f s.a] ++ form f m s.a s.b s.u
    let more : List α := l ++ [m (f s.c)] ++ [f s.c] ++ form f m s.c s.d s.w ++ [f s.d] ++ form f m s.d s.z s.x ++ [f s.z]
    let q := pre ++ f s.b :: (m (f s.b) :: more).reverse
    have pv : Pivot e (expr f m s) (f s.z) (f s.b) (m (f s.b)) q := by
      refine ⟨expr_last ..,rimLive _ _ h0.2,pre,more,?_,rfl⟩
      simp [expr,pre,more,hl,List.append_assoc]
    exact ⟨1,by decide,q,.right .start pv.move,.inl (.inr pv.last)⟩
  · have h0 : (t=s.c ∧ s.w.isSome=true) ∧ near s.z t=true := by
      simpa [mask,Layout.map,Layout.gap,Layout.pivot] using hj
    have ht := h0.1.1
    subst t
    obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp h0.1.2
    let pre : List α := [f s.a] ++ form f m s.a s.b s.u ++ [f s.b] ++ form f m s.b s.c s.v
    let more : List α := l ++ [m (f s.d)] ++ [f s.d] ++ form f m s.d s.z s.x ++ [f s.z]
    let q := pre ++ f s.c :: (m (f s.c) :: more).reverse
    have pv : Pivot e (expr f m s) (f s.z) (f s.c) (m (f s.c)) q := by
      refine ⟨expr_last ..,rimLive _ _ h0.2,pre,more,?_,rfl⟩
      simp [expr,pre,more,hl,List.append_assoc]
    exact ⟨1,by decide,q,.right .start pv.move,.inl (.inr pv.last)⟩
  · have h0 : (t=s.d ∧ s.x.isSome=true) ∧ near s.z t=true := by
      simpa [mask,Layout.map,Layout.gap,Layout.pivot] using hj
    have ht := h0.1.1
    subst t
    obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp h0.1.2
    let pre : List α := [f s.a] ++ form f m s.a s.b s.u ++ [f s.b] ++ form f m s.b s.c s.v ++ [f s.c] ++ form f m s.c s.d s.w
    let more : List α := l ++ [m (f s.z)] ++ [f s.z]
    let q := pre ++ f s.d :: (m (f s.d) :: more).reverse
    have pv : Pivot e (expr f m s) (f s.z) (f s.d) (m (f s.d)) q := by
      refine ⟨expr_last ..,rimLive _ _ h0.2,pre,more,?_,rfl⟩
      simp [expr,pre,more,hl,List.append_assoc]
    exact ⟨1,by decide,q,.right .start pv.move,.inl (.inr pv.last)⟩
private theorem good_phys (s : Layout (Gaps α)) (t : Port) (h : good (mask s) t=true) :
    Solves e f (m (f t)) (expr f m s) 1 := by
  simp only [good,Bool.or_eq_true] at h
  rcases h with (cl|d)|r
  · exact ⟨0,by decide,_,.start,.inr ⟨_,_,expr_head ..,expr_last ..,cl⟩⟩
  · exact direct_phys rimLive s t d
  · apply solves_rev
    rw [← expr_flip]
    apply direct_phys rimLive
    simpa using r
theorem route_sound (n : Nat) (s : Layout (Gaps α)) (t : Port) (h : route n (mask s) t=true) :
    Solves e f (m (f t)) (expr f m s) (n+1) := by
  induction n generalizing s with
  | zero => exact good_phys rimLive s t h
  | succ n ih =>
    simp only [route,Bool.or_eq_true] at h
    have run (u : Layout (Gaps α)) (ok : neutral (mask u) (fun w=>route n w t)=true) :
        Solves e f (m (f t)) (expr f m u) (n+1+1) := by
      obtain ⟨j,_,hj⟩ := List.any_eq_true.mp ok
      simp only [Bool.and_eq_true] at hj
      obtain ⟨ch,suc⟩ := hj
      apply solves_pre (turn_phys rimLive u j ch)
      apply ih
      simpa only [mask_turn] using suc
    rcases h with (now|r)|l
    · obtain ⟨k,b,q,st,dn⟩ := good_phys rimLive s t now
      exact ⟨k,by omega,q,st,dn⟩
    · exact run s r
    · apply solves_rev
      rw [← expr_flip]
      apply run
      simpa using l
end CubicTrap.PentagonFactor.MeetingRoutes
