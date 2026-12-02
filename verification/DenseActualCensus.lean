import DenseActualBatch0
import DenseActualBatch1
import DenseActualBatch2
import DenseActualBatch3
import DenseActualBatch4
import DenseActualBatch5
import DenseActualBatch6
import DenseActualBatch7
namespace CubicTrap.HaarPentagon.DenseEleven.Listed
open ElevenAtlas ElevenAtlasCoverage
abbrev ChartRecord := Nat × Nat × Nat × (Nat × Nat)
def groups (r : Nat) := casesAt.map fun (hh,e)=>rows r hh e

def entries : List ChartRecord := [3,4,5,9].flatMap fun r=>
  casesAt.flatMap fun (hh,e)=>(rows r hh e).map fun z=>(r,hh,e,z)

private def checked : List (ChartRecord × Nat) := [((3,0,2,entry0),18),
 ((3,0,2,entry1),24),
 ((3,0,2,entry2),0),
 ((3,0,3,entry3),21),
 ((3,0,3,entry4),19),
 ((3,0,4,entry5),16),
 ((3,0,4,entry6),27),
 ((3,4,2,entry7),0),
 ((3,4,3,entry8),12),
 ((3,4,3,entry9),26),
 ((3,4,3,entry10),12),
 ((3,4,4,entry11),16),
 ((4,0,2,entry12),0),
 ((4,0,2,entry13),0),
 ((4,0,2,entry14),30),
 ((4,0,2,entry15),30),
 ((4,0,2,entry16),27),
 ((4,0,3,entry17),4),
 ((4,0,4,entry18),4),
 ((4,0,4,entry19),11),
 ((4,0,4,entry20),22),
 ((4,4,2,entry21),3),
 ((4,4,2,entry22),27),
 ((4,4,3,entry23),30),
 ((4,4,3,entry24),1),
 ((4,4,4,entry25),6),
 ((4,4,4,entry26),15),
 ((5,0,1,entry27),4),
 ((5,0,1,entry28),30),
 ((5,0,1,entry29),24),
 ((5,0,2,entry30),30),
 ((5,0,3,entry31),21),
 ((5,0,3,entry32),30),
 ((5,0,4,entry33),30),
 ((5,0,4,entry34),8),
 ((5,0,4,entry35),30),
 ((5,0,4,entry36),6),
 ((5,4,1,entry37),2),
 ((5,4,3,entry38),30),
 ((5,4,3,entry39),0)]

set_option maxHeartbeats 0
set_option maxRecDepth 40000

private theorem list_exact : entries=checked.map Prod.fst := by decide +kernel

private theorem certified {r hh e n : Nat} {z : Nat × Nat} (mem : ((r,hh,e,z),n)∈checked) :
    Genuine r hh e z ∧ strictRank r z=n := by
  simp only [checked,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩|mem
  · exact ⟨actual0,rank0⟩
  rcases mem with ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩|mem
  · exact ⟨actual1,rank1⟩
  rcases mem with ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩|mem
  · exact ⟨actual2,rank2⟩
  rcases mem with ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩|mem
  · exact ⟨actual3,rank3⟩
  rcases mem with ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩|mem
  · exact ⟨actual4,rank4⟩
  rcases mem with ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩|mem
  · exact ⟨actual5,rank5⟩
  rcases mem with ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩|mem
  · exact ⟨actual6,rank6⟩
  rcases mem with ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩|mem
  · exact ⟨actual7,rank7⟩
  rcases mem with ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩|mem
  · exact ⟨actual8,rank8⟩
  rcases mem with ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩|mem
  · exact ⟨actual9,rank9⟩
  rcases mem with ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩|mem
  · exact ⟨actual10,rank10⟩
  rcases mem with ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩|mem
  · exact ⟨actual11,rank11⟩
  rcases mem with ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩|mem
  · exact ⟨actual12,rank12⟩
  rcases mem with ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩|mem
  · exact ⟨actual13,rank13⟩
  rcases mem with ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩|mem
  · exact ⟨actual14,rank14⟩
  rcases mem with ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩|mem
  · exact ⟨actual15,rank15⟩
  rcases mem with ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩|mem
  · exact ⟨actual16,rank16⟩
  rcases mem with ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩|mem
  · exact ⟨actual17,rank17⟩
  rcases mem with ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩|mem
  · exact ⟨actual18,rank18⟩
  rcases mem with ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩|mem
  · exact ⟨actual19,rank19⟩
  rcases mem with ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩|mem
  · exact ⟨actual20,rank20⟩
  rcases mem with ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩|mem
  · exact ⟨actual21,rank21⟩
  rcases mem with ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩|mem
  · exact ⟨actual22,rank22⟩
  rcases mem with ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩|mem
  · exact ⟨actual23,rank23⟩
  rcases mem with ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩|mem
  · exact ⟨actual24,rank24⟩
  rcases mem with ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩|mem
  · exact ⟨actual25,rank25⟩
  rcases mem with ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩|mem
  · exact ⟨actual26,rank26⟩
  rcases mem with ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩|mem
  · exact ⟨actual27,rank27⟩
  rcases mem with ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩|mem
  · exact ⟨actual28,rank28⟩
  rcases mem with ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩|mem
  · exact ⟨actual29,rank29⟩
  rcases mem with ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩|mem
  · exact ⟨actual30,rank30⟩
  rcases mem with ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩|mem
  · exact ⟨actual31,rank31⟩
  rcases mem with ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩|mem
  · exact ⟨actual32,rank32⟩
  rcases mem with ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩|mem
  · exact ⟨actual33,rank33⟩
  rcases mem with ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩|mem
  · exact ⟨actual34,rank34⟩
  rcases mem with ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩|mem
  · exact ⟨actual35,rank35⟩
  rcases mem with ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩|mem
  · exact ⟨actual36,rank36⟩
  rcases mem with ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩|mem
  · exact ⟨actual37,rank37⟩
  rcases mem with ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩|mem
  · exact ⟨actual38,rank38⟩
  rcases mem with ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩
  exact ⟨actual39,rank39⟩

theorem rows_genuine {r hh e : Nat} (hr : r∈[3,4,5,9]) (hk : hh=0 ∨ hh=4) (he : e<5)
    {z : Nat × Nat} (record : z∈rows r hh e) : Genuine r hh e z := by
  have pair : (hh,e)∈casesAt := by
    apply List.mem_flatMap.mpr
    refine ⟨hh,by simpa using hk,List.mem_map.mpr ⟨e,List.mem_range.mpr he,rfl⟩⟩
  have en : (r,hh,e,z)∈entries := List.mem_flatMap.mpr ⟨r,hr,List.mem_flatMap.mpr
    ⟨(hh,e),pair,List.mem_map.mpr ⟨z,record,rfl⟩⟩⟩
  rw [list_exact] at en
  obtain ⟨⟨tuple,k⟩,ins,h⟩:=List.mem_map.mp en
  change tuple=(r,hh,e,z) at h
  subst tuple
  exact (certified ins).1

theorem chart_counts :
    [3,4,5,9].map (fun r=>(groups r).flatten.length)=[12,15,13,0] ∧
    ([3,4,5,9].flatMap groups).countP (fun l=> !l.isEmpty)=18 ∧ entries.length=40 := by
  decide +kernel

theorem distinct_records : (entries.map fun (r,hh,_,z)=>(r,hh,z.1)).Nodup := by decide +kernel

def rankOf (u : ChartRecord) := strictRank u.1 u.2.2.2

private theorem ranks : entries.map rankOf=checked.map Prod.snd := by
  rw [list_exact,List.map_map]
  apply List.map_congr_left
  rintro ⟨⟨r,hh,e,z⟩,n⟩ hm
  exact (certified hm).2

/-- Of the forty extremal orders, thirty-two have a strict tail of cycle rank at least four. -/
theorem strict_rank_counts :
    (entries.map rankOf).countP (fun n=>decide (4≤n))=32 ∧
    (List.range 4).map (fun n=>(entries.map rankOf).count n)=[5,1,1,1] := by
  rw [ranks]
  decide +kernel

end CubicTrap.HaarPentagon.DenseEleven.Listed
#print axioms CubicTrap.HaarPentagon.DenseEleven.Listed.rows_genuine
#print axioms CubicTrap.HaarPentagon.DenseEleven.Listed.chart_counts
#print axioms CubicTrap.HaarPentagon.DenseEleven.Listed.rank_spec
#print axioms CubicTrap.HaarPentagon.DenseEleven.Listed.strict_rank_counts
