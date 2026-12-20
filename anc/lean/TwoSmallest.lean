import InsertCompare

/-! With x and y least, the only asymmetric part of B is the
oriented end indicator. All comparisons in L involve four actors. -/
namespace Br4.Compare
open LV
noncomputable section
variable {I : Type} [DecidableEq I] {o w : List I} {x y a b c d : I} {v : V I}
set_option maxHeartbeats 1050000

def directed (x y : I) (w : List I) : F :=
  if w.head?=some x ∧ w.getLast?=some y then 1 else 0
def direct (x y : I) : Test I := applyTo (directed x y)
@[simp] lemma direct_read (x y : I) (w : List I) : direct x y (wt w)=directed x y w := app_wt ..

lemma directed_ends (x y a d : I) (w : List I) :
    directed x y (a::w++[d]) = if a=x ∧ d=y then 1 else 0 := by
  rw [directed,List.getLast?_append];simp

lemma trim_B (h : TwoNew x y o) (q : w.Perm (x::y::o)) :
    compB (o++[x,y]) w = compB o w + directed x y w := by
  obtain ⟨a,t,d,rfl⟩ := outside (w:=w) (by rw [q.length_eq];simp)
  have ne := ends_ne (q.nodup_iff.mpr h.clean)
  rw [directed_ends]
  by_cases k : a∈o ∨ d∈o
  · have z : ¬(a=x ∧ d=y) := by
      rintro ⟨rfl,rfl⟩;exact k.elim h.fresh.left h.fresh.right
    have m : ∃ i ∈ o, i=a ∨ i=d :=
      k.elim (fun p => ⟨a,p,.inl rfl⟩) (fun p => ⟨d,p,.inr rfl⟩)
    rw [if_neg z,add_zero,ignoreB m]
  push Not at k
  have ax : a=x ∨ a=y := by simpa [k.1] using q.mem_iff.mp (show a ∈ a::t++[d] by simp)
  have dy : d=x ∨ d=y := by simpa [k.2] using q.mem_iff.mp (show d ∈ a::t++[d] by simp)
  have skip (r : List I) : win [a] [d] (o++r)=win [a] [d] r :=
    win_skip (fun i m => by simp [(win_miss k.1 k.2 i m).1,(win_miss k.1 k.2 i m).2])
  have z := skip []
  rw [List.append_nil] at z
  rw [B_eq,B_eq,skip,z,win,zero_add]
  rcases ax with e|e <;> rcases dy with g|g <;> subst a d <;>
    first | contradiction | simp [win,h.pair.ne,h.pair.ne.symm]

lemma trim_L (h : TwoNew x y o) (q : w.Perm (x::y::o)) :
    compL (o++[x,y]) w = compL o w := by
  obtain ⟨a,t,d,rfl⟩ := outside (w:=w) (by rw [q.length_eq];simp)
  apply ignoreL
  intro b c p
  have nd := edge_local (q.nodup_iff.mpr h.clean) p
  have m := edge_sub p
  by_contra! g
  have z : [a,b,c,d] ⊆ [x,y] := by
    intro j hj
    have f : j ∈ a::t++[d] := by
      simp at hj ⊢; rcases hj with rfl|rfl|rfl|rfl <;> simp [m.1,m.2]
    have n := q.mem_iff.mp f
    have off : j ∉ o := by
      intro u
      have := g j u
      simp at hj;tauto
    simpa [off] using n
  have len := (nd.subperm z).length_le
  contradiction

lemma priority_sym (h : TwoNew x y o) (s t : List I) :
    win (s.map (Equiv.swap x y)) (t.map (Equiv.swap x y)) o=win s t o := by
  apply win_congr
  intro i hi
  have eq := h.apart _ hi
  have e : Equiv.swap x y i=i := Equiv.swap_apply_of_ne_of_ne eq.1 eq.2
  have mem (w : List I) : i ∈ w.map (Equiv.swap x y) ↔ i ∈ w := by
    constructor
    · intro m;obtain ⟨j,p,k⟩ := List.mem_map.mp m
      exact (Equiv.swap x y).injective (k.trans e.symm) ▸ p
    exact fun m => List.mem_map.mpr ⟨_,m,e⟩
  exact ⟨mem _,mem _⟩

lemma symmetric (h : TwoNew x y o) (q : w.Perm (x::y::o)) :
    compB o (w.map (Equiv.swap x y))=compB o w ∧
    compL o (w.map (Equiv.swap x y))=compL o w := by
  obtain ⟨a,r,d,rfl⟩ := outside (w:=w) (by rw [q.length_eq];simp)
  rw [List.map_append,List.map_cons,List.map_singleton,B_eq,B_eq,L_eq,L_eq,cuts,cuts,
    edges_map,List.map_map]
  refine ⟨priority_sym h [a] [d],?_⟩
  apply congrArg List.sum;apply List.map_congr_left
  rintro ⟨b,c⟩ _
  exact priority_sym h [a,b] [c,d]

lemma S_zero (h : TwoNew x y o) (m : v ∈ S x y (x::y::o)) :
    B o v=0 ∧ L (o++[x,y]) v=0 := by
  suffices e : S x y (x::y::o) ≤ LinearMap.ker (B o) ⊓ LinearMap.ker (L (o++[x,y])) from
    ⟨(e m).1,(e m).2⟩
  apply S_le
  intro w q
  obtain ⟨p,k⟩ := symmetric h q
  rw [diff_wt,Submodule.mem_inf,LinearMap.mem_ker,LinearMap.mem_ker,map_add,map_add,
    B_word,B_word,L_word,L_word,trim_L h q,trim_L h (h.pair.reorder q),p,k,two,two]
  exact ⟨rfl,rfl⟩

end
end Br4.Compare
