import SumSplits

/-! Reading a transposition difference by swapping the two
labels in the order. The two smallest labels give BΔ=E and LΔ=0. -/
namespace Br4.Compare
open LV
noncomputable section
variable {I : Type} [DecidableEq I] {o s t w : List I} {x y : I} {v : V I}
set_option maxHeartbeats 900000

lemma win_map (f : I → I) (e : Function.Injective f) (s t o : List I) :
    win (s.map f) (t.map f) (o.map f)=win s t o := by
  induction o with
  | nil => rfl
  | cons i r ih =>
    have g (w : List I) : f i ∈ w.map f ↔ i∈w := by simp [e.eq_iff]
    simp only [List.map_cons,win,g,ih]

lemma map_comparisons (f : I → I) (e : Function.Injective f) (o w : List I) :
    compB (o.map f) (w.map f)=compB o w ∧ compL (o.map f) (w.map f)=compL o w := by
  by_cases big : 2≤w.length
  · obtain ⟨a,r,d,rfl⟩ := outside big
    rw [List.map_append,List.map_cons,List.map_singleton,B_eq,B_eq,L_eq,L_eq,cuts,cuts,edges_map,List.map_map]
    refine ⟨win_map f e [a] [d] o,?_⟩
    apply congrArg List.sum
    apply List.map_congr_left
    rintro ⟨b,c⟩ _
    exact win_map f e [a,b] [c,d] o
  match w with
  | [] | [_] => exact ⟨rfl,rfl⟩
  | _::_::_ => simp at big

lemma tau_order (x y : I) (o : List I) (v : V I) :
    B o (tau x y v)=B (o.map (Equiv.swap x y)) v ∧
    L o (tau x y v)=L (o.map (Equiv.swap x y)) v := by
  induction v using all_ind with
  | z => simp
  | a _ _ h k => simp only [map_add,h.1,h.2,k.1,k.2,and_self]
  | m w =>
    have h := map_comparisons _ (Equiv.swap x y).injective (o.map (Equiv.swap x y)) w
    rw [List.map_map,show (⇑(Equiv.swap x y) ∘ ⇑(Equiv.swap x y))=id from funext
      (Equiv.swap_apply_self _ _),List.map_id] at h
    simp only [tau_wt,B_word,L_word];exact h

theorem diff_order (nd : (s++x::y::t).Nodup) (m : v ∈ words (s++x::y::t)) :
    B (s++x::y::t) (diff x y v) = ends x y v ∧
    L (s++x::y::t) (diff x y v) = Plane.wedge t (fun i j => M x y i j v) := by
  obtain ⟨a,b⟩ := pair_apart nd
  have h := tau_order x y (s++x::y::t) v
  rw [List.map_append,List.map_cons,List.map_cons,a.fixed,b.fixed,
    Equiv.swap_apply_left,Equiv.swap_apply_right] at h
  rw [diff_eq,map_add,map_add,h.1,h.2,B_change nd m,L_change nd m]
  exact ⟨rfl,rfl⟩

lemma low_read (h : TwoNew x y o) (m : v ∈ words (x::y::o)) :
    B (o++[x,y]) (diff x y v)=ends x y v ∧ L (o++[x,y]) (diff x y v)=0 := by
  have p : (o++[x,y]).Perm (x::y::o) := List.perm_append_comm
  exact diff_order (s:=o) (t:=[]) (p.nodup_iff.mpr h.clean) ((words_perm p).ge m)

lemma end_adj (h : TwoNew x y o) (ne : o≠[]) (m : v ∈ adj x y (x::y::o)) :
    ends x y v=0 := by
  suffices k : adj x y (x::y::o) ≤ LinearMap.ker (ends x y) from k m
  apply adj_le
  intro a b q
  have z := h.fresh.adj_end ne (pair_remove q)
  rw [h.score q] at z
  rw [LinearMap.mem_ker,ends_wt,z];rfl

theorem on_split (h : TwoNew x y o) (ne : o≠[]) (m : v ∈ splitSpace x y (x::y::o)) :
    B (o++[x,y]) v=0 ∧ L (o++[x,y]) v=0 := by
  obtain ⟨v,g,rfl⟩ := m
  have k := low_read h (h.pair.J_sub (Submodule.mem_sup_right g))
  rwa [end_adj h ne g] at k

end
end Br4.Compare
