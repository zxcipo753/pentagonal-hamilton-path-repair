import FourAlternation
import HaarLocal
namespace CubicTrap.HaarPentagon
open Posa PosaExchange Alternating SharpRepair PentagonFactor
open private CubicTrap.Alternating.first_uses from LadderDegree
variable {p : ℕ}

private def opposite (v : Vertex p) : Vertex p := ((!v.1.1,v.1.2),v.2)

private theorem opp_opp (v : Vertex p) : opposite (opposite v)=v := by simp [opposite]
private theorem opp_bit (f : Fin 5) (v : Vertex p) : sideBit f (opposite v)= !(sideBit f v) := by
  rcases v with ⟨⟨b,x⟩,t⟩
  cases b <;> simp [opposite,sideBit]

private theorem signed_alt {α : Type} (w : α → ℤ) {q : List α}
    (alt : q.Chain' (fun x y => w x + w y=0)) :
    2 * (q.map w).sum=(q.head?.map w).getD 0+(q.getLast?.map w).getD 0 := by
  induction q with
  | nil => simp
  | cons a L ih =>
    cases L with
    | nil => simp [two_mul]
    | cons b t =>
      have eqv := (List.chain'_cons.mp alt).1
      have rec := ih (List.chain'_cons.mp alt).2
      change 2 * (List.map w (b::t)).sum=w b + _ at rec
      rw [List.getLast?_cons_cons]
      change 2*(w a+(List.map w (b::t)).sum)=w a+_
      omega

private theorem sum_negate (L : List α) (w : α → ℤ) :
    (L.map (fun v => -(w v))).sum= -(L.map w).sum := by
  induction L with
  | nil => simp
  | cons a l ih => simp [ih,neg_add,add_comm]

/-- Removing every forbidden-colour port from the ordering leaves an alternating
path. Both of its endpoints belong to the class opposite the missing vertex. -/
theorem projected_end_class (r : ZMod p) (f : Fin 5) (h : Vertex p) {P : List (Vertex p)}
    (nd : P.Nodup) (lg : P.Chain' (graph r).Adj) (sup : ∀v,v∈P ↔ v≠h)
    (absent : ∀v : Vertex p,v.2=f → ¬Uses P v (mate r v)) (hf : h.2≠f)
    {v : Vertex p} (tip : IsEnd (dropF f P) v) : sideBit f v≠sideBit f h := by
  classical
  let Q := dropF f P
  let all := h::Q
  let w (v : Vertex p) : ℤ := if sideBit f v=sideBit f h then 1 else -1
  have mem (v : Vertex p) : v∈Q ↔ v.2≠f ∧ v≠h := by
    simp [Q,dropF,sup,and_comm]
  have every (v : Vertex p) : v∈all ↔ v.2≠f := by
    simp only [all,List.mem_cons,mem]
    by_cases eqv : v=h <;> simp_all
  have allnd : all.Nodup := List.nodup_cons.mpr ⟨fun hv => (mem h).mp hv |>.2 rfl,nd.filter _⟩
  have inj : Function.Injective (opposite (p:=p)) := fun u v eqv => by
    simpa only [opp_opp] using congrArg opposite eqv
  have perm : (all.map opposite).Perm all := (List.perm_ext_iff_of_nodup (allnd.map inj) allnd).mpr (by
    intro v
    constructor
    · rintro here
      obtain ⟨a,am,rfl⟩ := List.mem_map.mp here
      exact (every _).mpr ((every a).mp am)
    · intro here
      exact List.mem_map.mpr ⟨opposite v,(every _).mpr ((every v).mp here),opp_opp v⟩)
  have neg (v : Vertex p) : w (opposite v)= -(w v) := by
    simp only [w,opp_bit]
    cases sideBit f v <;> cases sideBit f h <;> decide
  have zero := (perm.map w).sum_eq
  rw [List.map_map,show (w ∘ opposite)=(fun v => -(w v)) from funext neg,sum_negate] at zero
  have wz : (all.map w).sum=0 := by omega
  have wh : w h=1 := by simp [w]
  change w h+(Q.map w).sum=0 at wz
  have alternating := filtered_alternates r f nd lg absent
  have signed := signed_alt w (alternating.imp (by
    intro a b ne
    dsimp [w]
    exact (show ∀ a b c : Bool,a≠b → ((if a=c then (1:ℤ) else -1)+(if b=c then 1 else -1))=0 by decide) _ _ _ ne))
  change 2*(Q.map w).sum=(Q.head?.map w).getD 0+(Q.getLast?.map w).getD 0 at signed
  have lower (x : Option (Vertex p)) : -1≤(x.map w).getD 0 := by
    cases x with
    | none => change (-1:ℤ)≤0; decide
    | some x => change -1≤w x; dsimp [w]; split <;> decide
  intro same
  have wv : w v=1 := by simp [w,same]
  rcases tip with hd|tl
  · change Q.head?=some v at hd
    rw [hd] at signed
    change 2 * (Q.map w).sum=w v+_ at signed
    have lo := lower Q.getLast?
    omega
  · change Q.getLast?=some v at tl
    rw [tl] at signed
    change 2 * (Q.map w).sum=_+w v at signed
    have lo := lower Q.head?
    omega

private theorem filter_front {α : Type} {P : List α} {v : α} (ok : α→Bool)
    (hd : P.head?=some v) (yes : ok v=true) : (P.filter ok).head?=some v := by
  obtain ⟨s,rfl⟩ := List.head?_eq_some_iff.mp hd
  simp [yes]

theorem retained_tip {f : Fin 5} {P : List (Vertex p)} {v : Vertex p}
    (tip : IsEnd P v) (alive : v.2≠f) : IsEnd (dropF f P) v := by
  rcases tip with hd|tl
  · exact .inl (filter_front _ hd (by simpa using alive))
  · right
    simpa [dropF,List.filter_reverse] using filter_front (fun x : Vertex p => decide (x.2≠f))
      (show P.reverse.head?=some v by simpa using tl) (by simpa using alive)

private theorem dropped_front {α : Type} {P : List α} {v y : α} (ok : α→Bool)
    (nd : P.Nodup) (hd : P.head?=some v) (used : Uses P v y)
    (ban : ok v=false) (alive : ok y=true) : (P.filter ok).head?=some y := by
  obtain ⟨s,rfl⟩ := List.head?_eq_some_iff.mp hd
  have hd2 := (CubicTrap.Alternating.first_uses (List.nodup_cons.mp nd).1).mp used
  simpa [ban] using filter_front ok hd2 alive

theorem dropped_tip {f : Fin 5} {P : List (Vertex p)} {v y : Vertex p}
    (nd : P.Nodup) (tip : IsEnd P v) (used : Uses P v y) (dead : v.2=f) (alive : y.2≠f) :
    IsEnd (dropF f P) y := by
  let ok (x : Vertex p) := decide (x.2≠f)
  rcases tip with hd|tl
  · exact .inl (dropped_front ok nd hd used (by simp [ok,dead]) (by simp [ok,alive]))
  · have used' : Uses P.reverse v y := by simpa [Uses,reverse_edges] using used
    have tip' : P.reverse.head?=some v := by simpa using tl
    have endpt := dropped_front ok (List.nodup_reverse.mpr nd) tip' used' (by simp [ok,dead]) (by simp [ok,alive])
    exact .inr (by simpa [dropF,ok,List.filter_reverse] using endpt)

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.projected_end_class
