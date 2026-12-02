import ElevenChartCuts

namespace CubicTrap.HaarPentagon.ElevenAtlasCoverage
open Std.Sat

/-- Substitute a bit lookup for a membership search in the decoded vertex set. -/
def packedCutClause (r hh k : Nat) : Clause :=
  let V := (List.range 110).filter k.testBit
  if !k.testBit 0 && V.any (fun x => x<110 && x != hole r hh) then
    V.flatMap fun x =>
      ((nbhd r x).filter (fun y=>¬(y<110 ∧ k.testBit y=true))).map (fun y => yes (y,x))
  else trivialClause

theorem packed_cut (r hh k : Nat) :
    cutClause r hh ((List.range 110).filter k.testBit)=packedCutClause r hh k := by
  simp [cutClause,packedCutClause,List.mem_filter,List.mem_range]

def packedCNF (r hh miss : Nat) (rows : List (Nat×Nat)) :=
  let Cs := (List.range 110).flatMap (localClauses r hh miss) ++ stripClauses r ++
    rows.map rowClause ++ (cutMasks r hh miss).map (packedCutClause r hh)
  Cs.map (fun c=>c.map (fun (e,b)=>(var r e,b)))

theorem chartCNF_packed (r hh miss : Nat) (rows : List (Nat×Nat)) :
    chartCNF r hh miss rows (chartCuts r hh miss) = packedCNF r hh miss rows := by
  simp [chartCNF,chartClauses,packedCNF,chartCuts,List.map_map,Function.comp_def,packed_cut]

end CubicTrap.HaarPentagon.ElevenAtlasCoverage
