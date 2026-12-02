import ShieldCycle
namespace CubicTrap.PentagonFactor
variable {ι : Type} (H : SimpleGraph ι)
theorem six_cycle_of_nodup {a b c d f g : ι}
    (ab : H.Adj a b) (bc : H.Adj b c) (cd : H.Adj c d) (df : H.Adj d f)
    (fg : H.Adj f g) (ga : H.Adj g a) (nd : [a,b,c,d,f,g].Nodup) :
    (SimpleGraph.Walk.cons ab (.cons bc (.cons cd (.cons df (.cons fg (.cons ga .nil)))))).IsCycle := by
  have na := (List.nodup_cons.mp nd).1
  have nb := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
  have rotate : [b,c,d,f,g,a].Nodup := by
    exact (List.nodup_append.mpr ⟨(List.nodup_cons.mp nd).2,by simp,by simpa [List.disjoint_left] using na⟩ : ([b,c,d,f,g]++[a]).Nodup)
  apply (SimpleGraph.Walk.cons_isCycle_iff ..).mpr
  constructor
  · exact SimpleGraph.Walk.IsPath.mk' rotate
  · simp only [SimpleGraph.Walk.edges_cons,SimpleGraph.Walk.edges_nil,List.mem_cons,List.not_mem_nil,or_false,Sym2.eq_iff]
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at na nb
    rcases na with ⟨ab,ac,ad,af,ag⟩
    rcases nb with ⟨bc,bd,bf,bg⟩
    simp_all [eq_comm]
end CubicTrap.PentagonFactor
