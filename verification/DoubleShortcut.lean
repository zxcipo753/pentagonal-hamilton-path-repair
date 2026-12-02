import PositionalBound

/-! Constructive sufficient conditions for an exchange exposing a prescribed vertex. -/
namespace PosaExchange
open CubicTrap.SharpRepair
variable {α : Type}

private theorem join_edges {a b : List α} {x y : α} (hx : a.getLast? = some x)
    (hy : b.head? = some y) : edges (a ++ b) = edges a + {s(x,y)} + edges b := by
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp hy
  induction a with
  | nil => simp at hx
  | cons z zs ih =>
    cases zs with
    | nil =>
      have h : z = x := Option.some.inj hx
      subst x
      simp [edges]
    | cons u us =>
      change {s(z,u)} + edges ((u::us) ++ y::t) = ({s(z,u)} + edges (u::us)) + _ + _
      rw [ih hx]; simp only [add_assoc]

theorem reverse_edges : ∀ a : List α, edges a.reverse = edges a
  | [] => rfl
  | [x] => rfl
  | x::y::t => by
    rw [List.reverse_cons, join_edges (x := y) (y := x) (by simp) rfl,reverse_edges (y::t)]
    simp [edges,Sym2.eq_swap (a := y) (b := x),add_comm]

private theorem joins {E : α → α → Prop} {a b : List α} {x y : α}
    (ha : a.Chain' E) (hb : b.Chain' E) (hx : a.getLast? = some x)
    (hy : b.head? = some y) (hxy : E x y) : (a ++ b).Chain' E := by
  apply ha.append hb
  intro i hi j hj
  simpa [← Option.some.inj (hx.symm.trans hi),← Option.some.inj (hy.symm.trans hj)] using hxy

/-- Three consecutive nonempty pieces A,B,C admit the repair A,reverse B,reverse C
if the two new joins exist and the old start of C touches the missing vertex. -/
theorem double_shortcut {E : α → α → Prop} (symm : Symmetric E)
    {A B C : List α} {a b₀ b₁ c₀ c₁ v : α}
    (ea : A.getLast? = some a) (hb : B.head? = some b₀) (eb : B.getLast? = some b₁)
    (hc : C.head? = some c₀) (ec : C.getLast? = some c₁)
    (path : (A ++ B ++ C).Chain' E) (fresh : v ∉ A ++ B ++ C) (simple : (A ++ B ++ C).Nodup)
    (first : E a b₁) (second : E b₀ c₁) (finish : E c₀ v) :
    let p := A ++ B ++ C
    let q := A ++ B.reverse ++ C.reverse
    p.Perm q ∧ AtMost 2 p q ∧ (q ++ [v]).Nodup ∧ (q ++ [v]).Chain' E := by
  dsimp only
  have bn : B ≠ [] := by rintro rfl; simp at hb
  have cn : C ≠ [] := by rintro rfl; simp at hc
  have bs : B.reverse ≠ [] := by simpa
  have cs : C.reverse ≠ [] := by simpa
  have perm : (A ++ B ++ C).Perm (A ++ B.reverse ++ C.reverse) :=
    ((B.reverse_perm.symm.append_left A).append C.reverse_perm.symm)
  have mid : (A ++ B).getLast? = some b₁ := (List.getLast?_append_of_ne_nil A bn).trans eb
  have mid' : (A ++ B.reverse).getLast? = some b₀ := by rwa [List.getLast?_append_of_ne_nil A bs,List.getLast?_reverse]
  have hbr : B.reverse.head? = some b₁ := by simpa using eb
  have hcr : C.reverse.head? = some c₁ := by simpa using ec
  have end' : (A ++ B.reverse ++ C.reverse).getLast? = some c₀ := by
    rwa [List.getLast?_append_of_ne_nil _ cs,List.getLast?_reverse]
  refine ⟨perm,?_,?_,?_⟩
  · refine ⟨edges A + edges B + edges C, {s(a,b₀)} + {s(b₁,c₀)}, {s(a,b₁)} + {s(b₀,c₁)},?_,?_,by simp,by simp⟩
    · rw [join_edges mid hc,join_edges ea hb]; simp only [add_assoc,add_left_comm,add_comm]
    · rw [join_edges mid' hcr,join_edges ea hbr,reverse_edges,reverse_edges]; simp only [add_assoc,add_left_comm,add_comm]
  · have hn := perm.nodup_iff.mp simple
    have hn' (h : v ∈ A ++ B.reverse ++ C.reverse) := fresh (perm.mem_iff.mpr h)
    refine List.nodup_append.mpr ⟨hn,by simp,?_⟩
    intro x hx h
    have he := List.mem_singleton.mp h
    exact hn' (he ▸ hx)
  · have hAB := (List.chain'_append.mp path).1
    have hA := (List.chain'_append.mp hAB).1
    have hB := (List.chain'_append.mp hAB).2.1
    have hC := (List.chain'_append.mp path).2.1
    have br : B.reverse.Chain' E := List.chain'_reverse.mpr (hB.imp (fun _ _ h => symm h))
    have cr : C.reverse.Chain' E := List.chain'_reverse.mpr (hC.imp (fun _ _ h => symm h))
    exact joins (joins (joins hA br ea hbr first) cr mid' hcr second) (by simp) end' rfl finish

/-- If the original path closes up, any outside vertex adjacent to its
support is accessible after at most one edge exchange. -/
theorem closed_one_exchange {E : α → α → Prop} {p : List α} {v : α}
    (path : p.Chain' E) (fresh : v ∉ p) (simple : p.Nodup)
    (closes : ∀ a ∈ p.head?, ∀ b ∈ p.getLast?, E b a)
    (boundary : ∃ u ∈ p, E v u) :
    ∃ q, p.Perm q ∧ AtMost 1 p q ∧ (v::q).Nodup ∧ (v::q).Chain' E := by
  obtain ⟨u,hu,hvu⟩ := boundary
  obtain ⟨l,t,rfl⟩ := List.mem_iff_append.mp hu
  cases l with
  | nil =>
    simp only [List.nil_append] at *
    refine ⟨u::t,.refl _,⟨edges (u::t),0,0,by simp,by simp,by simp,by simp⟩,
      List.nodup_cons.mpr ⟨fresh,simple⟩,List.chain'_cons.mpr ⟨hvu,path⟩⟩
  | cons a r =>
    have end_exists (x : α) (t' : List α) : ∃ y, (x::t').getLast? = some y :=
      ⟨(x::t').getLast (by simp),List.getLast?_eq_getLast _⟩
    obtain ⟨b,hb⟩ := end_exists u t
    obtain ⟨z,hz⟩ := end_exists a r
    have last : (a::r ++ u::t).getLast? = some b := by
      rw [List.getLast?_append_of_ne_nil _ (by simp)]; exact hb
    have ba : E b a := closes a rfl b last
    have pleft := (List.chain'_append.mp path).1
    have pright := (List.chain'_append.mp path).2.1
    have perm : (a::r ++ u::t).Perm (u::t ++ a::r) := List.perm_append_comm
    have transported := perm.nodup_iff.mp simple
    refine ⟨(u::t ++ a::r),perm,?_,List.nodup_cons.mpr
      ⟨fun h => fresh (perm.mem_iff.mpr h),transported⟩,?_⟩
    · refine ⟨edges (a::r) + edges (u::t),{s(z,u)},{s(b,a)},?_,?_,by simp,by simp⟩
      · rw [join_edges hz (y := u) rfl]; simp only [add_assoc,add_left_comm,add_comm]
      · rw [join_edges hb (y := a) rfl]; simp only [add_assoc,add_left_comm,add_comm]
    · exact List.chain'_cons.mpr ⟨hvu,joins pright pleft hb rfl ba⟩

end PosaExchange
