import PositionalBound

namespace PosaExchange
open CubicTrap.SharpRepair
open private PosaExchange.incidence from PositionalBound
variable {α : Type}

private theorem sum_le_cap (w : α→Int) (M : Nat) (s : Multiset (Sym2 α))
    (cap : ∀a∈s,edgeWeight w a≤(M:Int)) : (s.map (edgeWeight w)).sum≤(s.card:Int)*M := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have h := cap a (by simp)
    have k := ih (fun x hx=>cap x (by simp [hx]))
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    omega

private theorem sum_nonnegative (w : α→Int) (s : Multiset (Sym2 α)) (cap : ∀a∈s,0≤edgeWeight w a) :
    0≤(s.map (edgeWeight w)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simpa only [Multiset.map_cons,Multiset.sum_cons] using add_nonneg (cap a (by simp)) (ih (fun x hx=>cap x (by simp [hx])))

theorem edge_sums_nonnegative (w : α→Int) {e : α→α→Bool}
    (cap : ∀x y,e x y=true→0≤w x+w y) :
    ∀P : List α,P.Chain' (fun x y=>e x y=true) → ∀a∈edges P,0≤edgeWeight w a
  | [],_,a,ha => by simp [edges] at ha
  | [_],_,a,ha => by simp [edges] at ha
  | x::y::T,law,a,ha => by
    change a∈{s(x,y)}+edges (y::T) at ha
    obtain ⟨adj,tail⟩ := List.chain'_cons.mp law
    rcases Multiset.mem_add.mp ha with k|k
    · rw [Multiset.mem_singleton.mp k,edgeWeight_pair]; exact cap _ _ adj
    · exact edge_sums_nonnegative w cap _ tail _ k

/-- A one-sided endpoint-potential certificate for exchanging path edges.
Only edges in the input need the upper bound. -/
theorem one_sided_endpoint_bound {P Q : List α} {k M : Nat} (w : α→Int)
    (same : P.Perm Q) (cost : AtMost k P Q) (upper : ∀a∈edges P,edgeWeight w a≤(M:Int))
    (lower : ∀a∈edges Q,0≤edgeWeight w a) :
    ends w Q≤ends w P+(k:Int)*M := by
  obtain ⟨shared,cut,added,old,new,cc,_⟩ := cost
  have removed := sum_le_cap w M cut (fun a ha=>upper a (old ▸ Multiset.mem_add.mpr (.inr ha)))
  have inserted := sum_nonnegative w added (fun a ha=>lower a (new ▸ Multiset.mem_add.mpr (.inr ha)))
  have a := PosaExchange.incidence w P
  have b := PosaExchange.incidence w Q
  rw [old,Multiset.map_add,Multiset.sum_add,(same.map w).sum_eq] at a
  rw [new,Multiset.map_add,Multiset.sum_add] at b
  have c : (cut.card:Int)*M ≤ (k:Int)*M := mul_le_mul_of_nonneg_right (by exact_mod_cast cc) (by positivity)
  omega

end PosaExchange
#print axioms PosaExchange.one_sided_endpoint_bound
