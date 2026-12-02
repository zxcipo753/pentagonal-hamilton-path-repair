import AlternatingMain
import ExchangeAfter

/-! Compress the entire post-opening protocol into one same-support exchange. -/
namespace CubicTrap.Alternating
open Posa PosaExchange TwoExchange

/-- A direct final exchange at the end of the seven opening rotations costs at
most six edges per corridor period plus fifteen. -/
theorem compressed_upper (t : ℕ) :
    CanRepair (TwoExchange.witness t) (hole t) (6*t+15) := by
  obtain ⟨r,q,f,pre,same,swap,chain,post,first,_⟩ := alternating_completion t
  refine ⟨r,f,pre.reach,same.trans (reach_perm post.reach).symm,
    reach_path (fun _ _ h => adj_symm h) chain post.reach,?_,?_⟩
  · have h := budget_trans swap post.budget
    rwa [show 2+(13+6*t)=6*t+15 by omega] at h
  · exact Or.inl ⟨stripHead t,by simp [first],stripHead_adj t⟩

end CubicTrap.Alternating
#print axioms CubicTrap.Alternating.compressed_upper
