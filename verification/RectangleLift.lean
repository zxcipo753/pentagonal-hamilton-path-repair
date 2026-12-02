import PentRootedSharp

namespace CubicTrap.Pentagon.RectangleLift
open RootedWitness
open private CubicTrap.Pentagon.each_fin from FrontPentHost
abbrev I := Fin 5
variable {D : Type} [Group D]

/-- Voltage of a directed base edge. Every rim edge has identity voltage. -/
def weight (W : I → I → D) (u v : V) : D :=
  if u.2.2 = v.2.2 then 1 else if u.2.2 then (W u.1 u.2.1)⁻¹ else W u.1 u.2.1

def LiftAdj (W : I → I → D) (u v : V × D) : Prop :=
  adj u.1 v.1 = true ∧ v.2 = u.2 * weight W u.1 v.1

/-- Lifts of the independent translations of rows and columns. Each map
acts on the common sheet coordinate of an entire lifted pentagon. -/
def TranslationsLift (W : I → I → D) : Prop :=
  ∀ a b : I, ∃ R C : I → Equiv.Perm D,
    ∀ i j t, C j (t*W i j) = R i t * W (i+a) (j+b)

/-- Closure of the unit rectangle based on rows i,i+1 and columns j,j+1. -/
def Flat (W : I → I → D) (i j : I) : Prop :=
  W i (j+1) * (W (i+1) (j+1))⁻¹ * W (i+1) j = W i j

private theorem translates {W : I → I → D} (lifts : TranslationsLift W) {i j}
    (closed : Flat W i j) (a b : I) : Flat W (i+a) (j+b) := by
  obtain ⟨R,C,h⟩ := lifts a b
  let x := W i (j+1) * (W (i+1) (j+1))⁻¹
  have first : R i 1 * W (i+a) (j+1+b) = R (i+1) x * W (i+1+a) (j+1+b) := by
    rw [←h,←h]; simp [x,mul_assoc]
  have last : R i 1 * W (i+a) (j+b) = R (i+1) x * W (i+1+a) (j+b) := by
    rw [←h,←h,one_mul]; exact congrArg (C j) closed.symm
  apply mul_left_cancel (a:=R i 1)
  simp only [show i+a+1=i+1+a by ac_rfl,show j+b+1=j+1+b by ac_rfl]
  rw [←mul_assoc,←mul_assoc,first,last]
  group

private theorem all_flat {W : I → I → D} (lifts : TranslationsLift W) (c : Flat W 3 1) (i j : I) :
    Flat W i j := by
  simpa only [add_sub_cancel] using translates lifts c (i-3) (j-1)

/-- Rank-one factorization with the indicated order of multiplication,
including for nonabelian voltage groups. -/
theorem factor {W : I → I → D} (fl : ∀ i j, Flat W i j) (i j : I) :
    W i j = W i 0 * (W 0 0)⁻¹ * W 0 j := by
  have row (a b : I) : W a b * (W (a+1) b)⁻¹ = W a 0 * (W (a+1) 0)⁻¹ := by
    apply CubicTrap.Pentagon.each_fin (P:=fun j => W a j * (W (a+1) j)⁻¹ = W a 0 * (W (a+1) 0)⁻¹)
      rfl (fun j prev => ?_) b
    have eqv := congrArg (· * (W (a+1) j)⁻¹) (fl a j)
    change (W a (j+1) * (W (a+1) (j+1))⁻¹ * W (a+1) j) * _ = _ at eqv
    simpa only [mul_inv_cancel_right] using eqv.trans prev
  apply CubicTrap.Pentagon.each_fin (P:=fun i => W i j = W i 0 * (W 0 0)⁻¹ * W 0 j)
    (by simp) (fun a prev => ?_) i
  have s := row a j
  have left : W a j = (W a 0 * (W (a+1) 0)⁻¹) * W (a+1) j := by
    rw [←s]; simp [mul_assoc]
  rw [prev] at left
  have eqv := congrArg (fun x => (W (a+1) 0 * (W a 0)⁻¹) * x) left
  simpa [mul_assoc] using eqv.symm

private def sheet (W : I → I → D) (u : V × D) : D :=
  if u.1.2.2 then u.2 * ((W 0 0)⁻¹ * W 0 u.1.2.1)⁻¹ else u.2 * W u.1.1 0

private theorem preserves {W : I → I → D} (f : ∀ i j, Flat W i j) {u v} (h : LiftAdj W u v) :
    sheet W u = sheet W v := by
  obtain ⟨⟨i,j,s⟩,t⟩ := u
  obtain ⟨⟨k,l,b⟩,w⟩ := v
  obtain ⟨edge,eqw⟩ := h
  change w = t * weight W (i,j,s) (k,l,b) at eqw
  subst w
  have mem := List.contains_iff_mem.mp edge
  cases s <;> cases b <;>
    simp [neighbours,mate] at mem <;> rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [sheet,weight]
  all_goals try rw [factor f i j]
  all_goals subst_vars
  all_goals group

/-- The actual state-ten pivot closes the displayed eight-edge walk. -/
def segment := ([32,34,35,45,44,42,43,33] : List ℕ).map decode

theorem certificate_pivot :
    cycleState 10 = (cycleState 10).take 41 ++ segment ∧
    cycleState 11 = (cycleState 10).take 41 ++ [decode 32] ++ (segment.drop 1).reverse ∧
    adj (decode 33) (decode 32) = true := by decide

/-- The voltage accumulated by a specified list of edges. -/
def transfer (W : I → I → D) (s : D) (v : V) : List V → D
  | [] => s
  | u::us => transfer W (s * weight W v u) u us

private theorem segment_voltage (W : I → I → D) (t : D) :
    transfer W t (decode 32) ((segment.drop 1) ++ [decode 32]) =
      t * W 3 2 * (W 4 2)⁻¹ * W 4 1 * (W 3 1)⁻¹ := by
  simp [segment,transfer,weight,decode]

/-- In a connected regular pentagon-preserving voltage lift with both
coordinate translations lifted, the state-ten pivot can survive on some
sheet only when the voltage group is trivial. -/
theorem pivot_forces_trivial (W : I → I → D) (lifts : TranslationsLift W)
    (connected : ∀ u v, Relation.ReflTransGen (LiftAdj W) u v) {t : D}
    (pivot : transfer W t (decode 32) ((segment.drop 1) ++ [decode 32]) = t) :
    Subsingleton D := by
  rw [segment_voltage] at pivot
  have flat : Flat W 3 1 := by
    have eqv := congrArg (fun x => t⁻¹ * x * W 3 1) pivot
    simpa [Flat,mul_assoc] using eqv
  have invariant {u v} (h : Relation.ReflTransGen (LiftAdj W) u v) : sheet W u = sheet W v := by
    induction h with
    | refl => rfl
    | tail _ step ih => exact ih.trans (preserves (all_flat lifts flat) step)
  refine ⟨fun x y => ?_⟩
  have same := invariant (connected (decode 0,x) (decode 0,y))
  exact mul_right_cancel (by simpa [sheet,decode] using same : x * W 0 0 = y * W 0 0)

private theorem trace_sheet (W : I → I → D) (u v : V × D) (rest : List (V × D))
    (legal : (u::rest).Chain' (LiftAdj W)) (last : (u::rest).getLast?=some v) :
    transfer W u.2 u.1 (rest.map Prod.fst) = v.2 := by
  induction rest generalizing u with
  | nil =>
    have eqv : u=v := Option.some.inj last
    exact congrArg Prod.snd eqv
  | cons y ys ih =>
    obtain ⟨edge,next⟩ := List.chain'_cons.mp legal
    simp only [List.map_cons,transfer,←edge.2]
    exact ih y next (by simpa using last)

/-- Test on an actual path lift of the eight vertices: the last edge back
to the initial lifted pivot is the Pósa chord. -/
theorem actual_pivot_forces_trivial (W : I → I → D) (lifts : TranslationsLift W)
    (connected : ∀ u v, Relation.ReflTransGen (LiftAdj W) u v)
    (u : V × D) (rest : List (V × D)) (start : u.1=decode 32)
    (projects : rest.map Prod.fst=segment.drop 1)
    (closed : (u :: (rest ++ [u])).Chain' (LiftAdj W)) : Subsingleton D := by
  apply pivot_forces_trivial W lifts connected (t:=u.2)
  have endSheet := trace_sheet W u u (rest++[u]) closed (by rw [←List.cons_append,List.getLast?_append]; rfl)
  simpa [List.map_append,projects,start] using endSheet

end CubicTrap.Pentagon.RectangleLift
#print axioms CubicTrap.Pentagon.RectangleLift.pivot_forces_trivial
#print axioms CubicTrap.Pentagon.RectangleLift.actual_pivot_forces_trivial
