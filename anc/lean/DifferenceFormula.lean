import EnlargedEnd

/-! In the enlarged presentation the interchange difference is a split,
up to one possible end term. We deduce this from the end quotient and
a proper six-term relation, without imposing the full cubic. -/
namespace Br4.LV
open Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {x y z : I} {l w s t : List I} {u : V I}
set_option maxHeartbeats 1100000

lemma row_three (s t : List I) {a b c : I} (h : [a,b,c].Nodup) :
    row s [a,b,c] t = (wt (s++a::b::c::t) + wt (s++b::a::c::t)) +
      (wt (s++a::c::b::t) + wt (s++b::c::a::t)) +
      (wt (s++c::a::b::t) + wt (s++c::b::a::t)) := by
  apply equality
  intro f
  rw [read_row f s t h]
  simp [Scalar.spread,Scalar.onto,Scalar.branch]
  ac_rfl

omit [DecidableEq I] in
lemma pair_apart {a b : List I} (h : (a++x::y::b).Nodup) :
    Block.Apart x y a ∧ Block.Apart x y b := by
  have k := (List.nodup_append.mp h).2
  simp only [List.nodup_cons,List.mem_cons,not_or] at k
  refine ⟨?_,apart_of_not k.1.1.2 k.1.2.1⟩
  exact fun i m => ⟨fun e => k.2 _ m _ (Or.inl rfl) e,
    fun e => k.2 _ m _ (Or.inr (.inl rfl)) e⟩

lemma diff_adj (h : (s++x::y::t).Nodup) :
    diff x y (wt (s++x::y::t)) = wt (s++x::y::t)+wt (s++y::x::t) := by
  obtain ⟨a,b⟩ := pair_apart h
  rw [diff_wt,List.map_append,List.map_cons,List.map_cons,a.fixed,b.fixed,
    Equiv.swap_apply_left,Equiv.swap_apply_right]

lemma diff_mid (h : (s++x::z::y::t).Nodup) :
    diff x y (wt (s++x::z::y::t)) = wt (s++x::z::y::t)+wt (s++y::z::x::t) := by
  have g := ((List.Perm.cons x (.swap z y t)).append_left s).nodup_iff.mpr h
  obtain ⟨a,b⟩ := pair_apart g
  have k := b z List.mem_cons_self
  have r : Block.Apart x y t := fun i m => b i (List.mem_cons_of_mem _ m)
  rw [diff_wt,List.map_append,List.map_cons,List.map_cons,List.map_cons,a.fixed,r.fixed,
    Equiv.swap_apply_left,Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne k.1 k.2]

lemma Pair.gap_delta (p : Pair x y l) (big : 4 ≤ l.length)
    (q : (s++x::z::y::t).Perm l) :
    diff x y (wt (s++x::z::y::t)) ∈ plus l ⊔ splitSpace x y l := by
  have a : (s++x::y::z::t).Perm l := ((List.Perm.cons x (.swap z y t)).append_left s).trans q
  have b : (s++[z]++x::y::t).Perm l := by
    simpa using ((List.Perm.swap x z (y::t)).append_left s).trans q
  have ga : diff x y (wt (s++x::y::z::t)) ∈ splitSpace x y l :=
    mem_map_of_mem (show wt _ ∈ adj x y l from subset_span ⟨_,_,a,rfl⟩)
  have gb : diff x y (wt (s++[z]++x::y::t)) ∈ splitSpace x y l :=
    mem_map_of_mem (show wt _ ∈ adj x y l from subset_span ⟨_,_,b,rfl⟩)
  have g : (s++[x,y,z]++t).Perm l := by simpa using a
  have ne : s ≠ [] ∨ t ≠ [] := by
    have e := q.length_eq
    simp at e
    by_contra! k
    simp [k.1,k.2] at e;omega
  have c := plus_row g ne
  rw [row_three s t (nodup_inner (g.nodup_iff.mpr p.nd))] at c
  rw [diff_adj (a.nodup_iff.mpr p.nd)] at ga
  rw [diff_adj (b.nodup_iff.mpr p.nd),List.append_assoc,List.append_assoc,List.singleton_append,
    List.singleton_append] at gb
  rw [diff_mid (q.nodup_iff.mpr p.nd)]
  let W := plus l ⊔ splitSpace x y l
  exact (W.add_mem_iff_right (mem_sup_right ga)).mp
    ((W.add_mem_iff_left (mem_sup_right gb)).mp (mem_sup_left c))

lemma Pair.K_delta (p : Pair x y l) (big : 4 ≤ l.length) :
    K x y l ≤ (plus l ⊔ splitSpace x y l).comap (diff x y) := by
  rw [K,J,sup_le_iff,sup_le_iff]
  refine ⟨⟨?_,?_⟩,sep_le (fun _ _ _ q => p.gap_delta big q)⟩
  · rintro _ ⟨v,_,rfl⟩;rw [mem_comap,diff_sq];exact zero_mem _
  · intro v hv
    exact mem_sup_right (show diff _ _ v ∈ splitSpace x y l from mem_map_of_mem hv)

theorem Pair.delta (p : Pair x y l) (big : 4 ≤ l.length) (q : (x::y::w).Perm l)
    (m : u ∈ words l) :
    diff x y u + ends x y u • diff x y (wt (x::w++[y])) ∈ plus l ⊔ splitSpace x y l := by
  obtain ⟨a,ha,b,hb,e⟩ := mem_sup.mp (p.end_decomp q m)
  rw [←map_smul,←map_add,←e,map_add]
  exact add_mem (mem_sup_left (p.plus_diff ha)) (p.K_delta big hb)

theorem Pair.delta_zero (p : Pair x y l) (big : 4 ≤ l.length)
    (m : u ∈ words l) (e : ends x y u=0) :
    diff x y u ∈ plus l ⊔ splitSpace x y l := by
  obtain ⟨w,q,_⟩ := p.expose
  simpa only [e,zero_smul,add_zero] using p.delta big q m

end
end Br4.LV
