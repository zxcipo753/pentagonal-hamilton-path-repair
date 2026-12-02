import ProtectedMateReturn
import HoleFullProtocol

namespace CubicTrap.PentagonFactor.TerminalPentagon
open Posa PosaExchange Alternating SharpRepair PentEscape
open private PosaExchange.join_edges PosaExchange.joins from DoubleShortcut
open private CubicTrap.HoleSubdivision.map_budget from HoleFullProtocol
open private edges_map from SharpEscape
open private CubicTrap.PentagonFactor.ends_separate from PentSaturation
variable {α ι : Type} {e : α → α → Bool}

/-- Both possible terminal traversals with the matching attachment at 3. -/
def order (b : Bool) : List (Fin 5) :=
  if b then [4,0,1,2,3] else [2,1,0,4,3]

private def reroute (b : Bool) : List (Fin 5) :=
  if b then [0,4,3,2,1] else [2,3,4,0,1]

def traversal (b : Bool) (g : Frame α ι e) (B : Rim e g.mate) :=
  (order b).map B.f

private theorem last_old (b : Bool) (g : Frame α ι e) (B : Rim e g.mate) :
    (traversal b g B).getLast?=some (B.f 3) := by cases b <;> rfl

theorem port_mem (b : Bool) (g : Frame α ι e) (B : Rim e g.mate) (i : Fin 5) :
    B.f i∈traversal b g B := by
  apply List.mem_map.mpr
  exact ⟨i, (by cases b <;> fin_cases i <;> decide),rfl⟩

private theorem port_chain (g : Frame α ι e) (B : Rim e g.mate) {l : List (Fin 5)}
    (c : l.Chain' (fun i j => j=i-1 ∨ j=i+1)) : EdgeChain e (l.map B.f) := by
  rw [EdgeChain,List.chain'_map]
  exact c.imp (fun i j hi => (B.adj i _).mpr (hi.elim (fun h => .inl (congrArg _ h)) (fun h => .inr (.inl (congrArg _ h)))))

/-- Reattach at a neighbour of the missing vertex's matching partner. -/
private theorem near_rejoin (g : Frame α ι e) (B : Rim e g.mate) (b side : Bool)
    {T : List α} {z : α} (head : T.head?=some (g.mate (B.f 3))) (last : T.getLast?=some z)
    (chain : EdgeChain e (traversal b g B++T)) (hit : e z (B.f (if side then 0 else 2))=true) :
    ∃Q, (traversal b g B++T).Perm Q ∧ AtMost 2 (traversal b g B++T) Q ∧ EdgeChain e Q ∧
      IsEnd Q (B.f 1) := by
  let D := (reroute side).map B.f
  have hd : D.head?=some (B.f (if side then 0 else 2)) := by cases side <;> rfl
  have tl : D.getLast?=some (B.f 1) := by cases side <;> rfl
  have pd : (traversal b g B).Perm D := List.Perm.map _ (by cases b <;> cases side <;> decide)
  have one : ∀ b side, AtMost 1 (order b) (reroute side) := by
    intro b side; refine ⟨edges (order b) ⊓ edges (reroute side),edges (order b)-edges (reroute side),
      edges (reroute side)-edges (order b),?_,?_,?_,?_⟩ <;> cases b <;> cases side <;> decide
  have cost := CubicTrap.HoleSubdivision.map_budget B.f (one b side)
  obtain ⟨common,removed,added,oldE,newE,cr,ca⟩ := cost
  change edges (traversal b g B)=_ at oldE
  change edges D=_ at newE
  refine ⟨T++D,(List.perm_append_comm.trans ((List.Perm.refl T).append pd)),?_,?_,.inr
    ((List.getLast?_append_of_ne_nil _ (by rintro h; rw [h] at tl; contradiction)).trans tl)⟩
  · refine ⟨common+edges T,removed+{s(B.f 3,g.mate (B.f 3))},added+{s(z,B.f (if side then 0 else 2))},?_,?_,?_,?_⟩
    · rw [PosaExchange.join_edges (last_old b g B) head,oldE]; abel
    · rw [PosaExchange.join_edges last hd,newE]; abel
    · simp only [Multiset.card_add,Multiset.card_singleton]; omega
    · simp only [Multiset.card_add,Multiset.card_singleton]; omega
  · exact PosaExchange.joins (List.chain'_append.mp chain).2.1
      (port_chain g B (by cases side <;> decide)) last hd hit

/-- The fourth port instead closes a cycle through the entire support.
Opening the cycle at port 1 is a single simultaneous exchange. -/
private theorem far_rejoin (g : Frame α ι e) (B : Rim e g.mate) (b : Bool)
    {T : List α} {z : α} (head : T.head?=some (g.mate (B.f 3))) (last : T.getLast?=some z)
    (chain : EdgeChain e (traversal b g B++T)) (hit : e z (B.f 4)=true) :
    ∃Q, (traversal b g B++T).Perm Q ∧ AtMost 2 (traversal b g B++T) Q ∧ EdgeChain e Q ∧
      IsEnd Q (B.f 1) := by
  let A := ([1,2,3] : List (Fin 5)).map B.f
  let D := ([4,0] : List (Fin 5)).map B.f
  have la : A.getLast?=some (B.f 3) := rfl
  have hd : D.head?=some (B.f 4) := rfl
  have tz : (A++T).getLast?=some z := (List.getLast?_append_of_ne_nil _
    (by rintro rfl; simp at last)).trans last
  have p : (traversal b g B).Perm (A++D) := by
    change ((order b).map B.f).Perm (([1,2,3] : List (Fin 5)).map B.f ++ ([4,0] : List (Fin 5)).map B.f)
    rw [←List.map_append]
    exact List.Perm.map _ (by cases b <;> decide)
  let both := edges ([1,2,3] : List (Fin 5))+edges ([4,0] : List (Fin 5))
  let shared := edges (order b) ⊓ both
  let rm := edges (order b)-both
  let ins := both-edges (order b)
  have h₁ : edges (order b)=shared+rm := by cases b <;> decide
  have h₂ : both=shared+ins := by cases b <;> decide
  have h₃ : rm.card≤2 := by cases b <;> decide
  have h₄ : ins.card≤1 := by cases b <;> decide
  let lift := Sym2.map B.f
  have oldE : edges (traversal b g B)=shared.map lift+rm.map lift := by rw [traversal,edges_map,h₁,Multiset.map_add]
  have newE : edges A+edges D=shared.map lift+ins.map lift := by
    simpa only [A,D,lift,edges_map,Multiset.map_add,both] using congrArg (Multiset.map lift) h₂
  have jo := List.chain'_append.mp chain
  refine ⟨(A++T)++D, (p.append (.refl T)).trans (by
    simpa only [List.append_assoc] using (List.perm_append_comm (l₁:=D) (l₂:=T)).append_left A),?_,?_,
    .inl (by simp [List.append_assoc,List.head?_append,A])⟩
  · refine ⟨shared.map lift+edges T+{s(B.f 3,g.mate (B.f 3))},rm.map lift,ins.map lift+{s(z,B.f 4)},?_,?_,?_,?_⟩
    · rw [PosaExchange.join_edges (last_old b g B) head,oldE]; abel
    · rw [PosaExchange.join_edges tz hd,PosaExchange.join_edges la head]
      have h := congrArg (fun m => m+edges T+{s(B.f 3,g.mate (B.f 3))}+{s(z,B.f 4)}) newE
      dsimp only at h
      convert h using 1 <;> abel
    · simpa using h₃
    · simp only [Multiset.card_add,Multiset.card_map,Multiset.card_singleton]; omega
  · exact PosaExchange.joins (PosaExchange.joins (port_chain g B (by decide)) jo.2.1 la head
      ((B.adj 3 _).mpr (.inr (.inr rfl)))) (port_chain g B (by decide)) tz hd hit

/-- With an entire partner pentagon as the initial segment, every ordinary
rooted growth of the complementary path exposes the hole within one final
exchange. The preliminary rotations preserve the absent far matching edge. -/
theorem growth_repair [DecidableEq α] (g : Frame α ι e) (B : Rim e g.mate) (b : Bool)
    (W : List α) {h : α} (hole : g.mate (B.f 1)=h)
    (root : W.head?=some (g.mate (B.f 3))) (len : 2≤W.length) :
    let C := (order b).map B.f
    (C++W).Nodup → EdgeChain e (C++W) → (∀v, v∈C++W ↔ v≠h) →
    (¬Uses (C++W) (B.f 4) (g.mate (B.f 4))) → CanGrowRight e W →
    ∃U V, HaarPentagon.GuardedTurns e (fun T => ¬Uses T (B.f 4) (g.mate (B.f 4))) (C++W) U ∧
      U.Perm V ∧ AtMost 2 U V ∧ EdgeChain e V ∧ ∃q, IsEnd V q ∧ e q h=true := by
  intro C nd legal sup unused grow
  obtain ⟨T,z,x,run,last,fresh,edge⟩ := grow
  have mem (i : Fin 5) : B.f i∈C := port_mem b g B i
  have away (i : Fin 5) (v : α) (hv : v∈W) : v≠B.f i :=
    fun eqv => (List.nodup_append.mp nd).2.2 (mem i) (eqv ▸ hv)
  have rz := reach_perm run.reach
  have zIn := rz.mem_iff.mp (List.mem_of_getLast? last)
  have protectedRun := run.change_relation (k:=withoutEdge e (B.f 4) (g.mate (B.f 4))) (fun z hz x hx ed =>
    withoutEdge_external e [B.f 4] (by simp) z (by simpa using away 4 z hz)
      x (by simpa using away 4 x hx) ed)
  have trace := shielded_trace unused (rooted_prefix C protectedRun).reach
  have good := reach_path g.symm legal trace.reach
  have hzroot := run.head.trans root
  have touch : e (B.f 1) h=true := (B.adj 1 _).mpr (.inr (.inr hole.symm))
  by_cases hx : x=h
  · exact ⟨_,_,trace,.refl _,⟨edges (C++T),0,0,by simp,by simp,by simp,by simp⟩,good,z,.inr
      ((List.getLast?_append_of_ne_nil _ (by rintro rfl; simp at last)).trans last),hx ▸ edge⟩
  have xm : x∈C := (List.mem_append.mp ((sup x).mpr hx)).resolve_right fresh
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp xm
  have zid : z=g.mate (B.f i) := by
    rcases (B.adj i _).mp (g.symm _ _ edge) with eqv|eqv|eqv
    · exact (away _ _ zIn eqv).elim
    · exact (away _ _ zIn eqv).elim
    · exact eqv
  suffices done : ∃V, (C++T).Perm V ∧ AtMost 2 (C++T) V ∧ EdgeChain e V ∧ IsEnd V (B.f 1) by
    obtain ⟨V,pm,cost,leg,tip⟩ := done
    exact ⟨_,V,trace,pm,cost,leg,B.f 1,tip,touch⟩
  fin_cases i
  · exact near_rejoin g B b true hzroot last good edge
  · exact ((sup z).mp (List.mem_append_right _ zIn) (zid.trans hole)).elim
  · exact near_rejoin g B b false hzroot last good edge
  · have diff := CubicTrap.PentagonFactor.ends_separate
      (rz.nodup_iff.mpr (List.nodup_append.mp nd).2.1) (rz.length_eq.symm ▸ len) hzroot last
    exact (diff zid.symm).elim
  · exact far_rejoin g B b hzroot last good edge

end CubicTrap.PentagonFactor.TerminalPentagon
#print axioms CubicTrap.PentagonFactor.TerminalPentagon.growth_repair
