import MateTwoCycles

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.PentagonFactor.regular_data from OuterArm
variable {α ι : Type} {e : α → α → Bool}

/-- Every reachable stopped sweep which has retained a suffix of the
normal arc, and whose root pentagon is visited by a tip, is repairable. -/
theorem swept_mate_return [Finite ι] (g : Frame α ι e) (simple : g.simplePorts)
    (B : Rim e g.mate) (L R K S : List α) {h : α}
    (hole : g.mate (B.f 1)=h) (root : S.head?=some (B.f 2)) (sz : 2≤S.length)
    (last : K.getLast?=some (B.f 0)) (suffix : K <:+ L++[B.f 4,B.f 0])
    (nd : ((L++[B.f 4,B.f 0,B.f 1])++R).Nodup)
    (leg : EdgeChain e ((L++[B.f 4,B.f 0,B.f 1])++R))
    (sup : ∀v,v∈(L++[B.f 4,B.f 0,B.f 1])++R ↔ v≠h)
    (run : UpToReverse e ((L++[B.f 4,B.f 0,B.f 1])++R) ((K++[B.f 1])++S))
    (stuck : ¬CanGrowRight e S) (vis : g.block (B.f 2)∈g.tipBlocks S) :
    TerminalRepair e ((L++[B.f 4,B.f 0,B.f 1])++R) h := by
  obtain ⟨pm,legal⟩ := CubicTrap.PentagonFactor.regular_data g run leg
  have clean := pm.nodup_iff.mpr nd
  apply run.term g.symm
  rcases mate_two_cycles g simple B (K++[B.f 1]) S (by simp)
    (List.mem_append_left _ (List.mem_of_getLast? last)) root hole sz clean legal
    (fun v => pm.mem_iff.trans (sup v)) stuck vis with ok|⟨m4,_,_,_,_,low,_⟩
  · exact ok
  have two : 2≤K.length := by simp only [List.length_append,List.length_singleton] at low; omega
  have pair : [B.f 4,B.f 0] <:+ L++[B.f 4,B.f 0] := ⟨L,rfl⟩
  have sub := List.suffix_of_suffix_length_le pair suffix (by simpa using two)
  have mem : B.f 4∈K := sub.sublist.subset (List.mem_cons_self ..)
  exact ((List.nodup_append.mp clean).2.2 (List.mem_append_left _ mem) m4).elim

/-- The mate sweep from a normal arc with its protected vertex immediately
before port 0. If it fails, the residual arm transfers a whole prefix and
its moving tip never comes back to the root block. Rotations here are
unrestricted; the result tests the full terminal rule. -/
theorem normal_mate_sweep [Finite ι] (g : Frame α ι e) (simple : g.simplePorts)
    (B : Rim e g.mate) (L R : List α) {h : α}
    (hole : g.mate (B.f 1)=h) (rh : R.head?=some (B.f 2)) (sz : 2≤R.length)
    (nd : ((L++[B.f 4,B.f 0,B.f 1])++R).Nodup)
    (leg : EdgeChain e ((L++[B.f 4,B.f 0,B.f 1])++R))
    (sup : ∀v,v∈(L++[B.f 4,B.f 0,B.f 1])++R ↔ v≠h) :
    TerminalRepair e ((L++[B.f 4,B.f 0,B.f 1])++R) h ∨
    ∃ A K S : List α, L++[B.f 4,B.f 0]=A++K ∧ K.getLast?=some (B.f 0) ∧
      S.head?=some (B.f 2) ∧ (∀w,w∈S ↔ w∈A ∨ w∈R) ∧
      R.length≤S.length ∧ UpToReverse e ((L++[B.f 4,B.f 0,B.f 1])++R) ((K++[B.f 1])++S) ∧
      ¬CanGrowRight e S ∧ g.block (B.f 2)∉g.tipBlocks S := by
  let J := L++[B.f 4,B.f 0]
  have eqP : ((J++[B.f 1])++R)=((L++[B.f 4,B.f 0,B.f 1])++R) := by simp [J,List.append_assoc]
  have deg (z : α) (edge : e z (B.f 1)=true) : z=B.f 0 ∨ z=B.f 2 ∨ z=h := by
    rcases (B.adj 1 z).mp (g.symm _ _ edge) with hz|hz|hz
    · exact .inl hz
    · exact .inr (.inl hz)
    · exact .inr (.inr (hz.trans hole))
  rcases sweep_hole_neighbour J R (by simp [J]) rh sz (eqP ▸ nd) (eqP ▸ sup)
      deg (hole ▸ (B.adj 1 _).mpr (.inr (.inr rfl))) with ex|⟨A,K,S,split,ku,sv,over,long,run,stuck⟩
  · rw [eqP] at ex
    obtain ⟨Q,z,reach,tip,hit⟩ := ex
    exact .inl ((show UpToReverse e _ Q from .inl reach).term g.symm
      (TerminalRepair.exposed (reach_path g.symm leg reach) tip hit))
  · rw [eqP] at run
    by_cases seen : g.block (B.f 2)∈g.tipBlocks S
    · exact .inl (swept_mate_return g simple B L R K S hole sv (sz.trans long) ku
        ⟨A,split.symm⟩ nd leg sup run stuck seen)
    · exact .inr ⟨A,K,S,split,ku,sv,over,long,run,stuck,seen⟩

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.swept_mate_return
#print axioms CubicTrap.PentagonFactor.normal_mate_sweep
