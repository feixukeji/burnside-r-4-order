import InsertExpansion

/-! The adjacent insertion sends ordinary relations to ordinary
relations modulo S, and enlarged ones to enlarged ones modulo S.
The split itself lifts ordinary relations to enlarged relations. -/
namespace Br4.LV
open Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {x y : I} {l w s t : List I} {u : V I}
set_option maxHeartbeats 1100000

def trim (l : List I) (f : Test I) (w : List I) := if w.Perm l then f (wt w) else 0

lemma trimmed (h : u ∈ words l) (f : Test I) : applyTo (trim l f) u = f u := by
  apply eq_on h
  intro w q;rw [app_wt,trim,if_pos q]

lemma Pair.invariant {f : Test I} (p : Pair x y l) (m : S x y l ≤ LinearMap.ker f) :
    invariant x y (trim l f) := by
  intro w
  rw [trim,trim]
  by_cases h : w.Perm l
  · have e := LinearMap.mem_ker.mp (m (S_mem x y (atom h)))
    rw [diff_wt,map_add,add_zero_iff] at e
    rw [if_pos h,if_pos (p.reorder h),e]
  · have ne : ¬(w.map (Equiv.swap x y)).Perm l := by
      intro q
      have e := p.reorder q
      rw [List.map_map,show ((⇑(Equiv.swap x y)) ∘ ⇑(Equiv.swap x y))=id from
        funext (Equiv.swap_apply_self _ _),List.map_id] at e
      exact h e
    rw [if_neg h,if_neg ne]

lemma Insertion.cubic (h : Insertion x y l) (q : w.Perm l) :
    j x y (LV.cubic w) + LV.cubic (expand x y w) ∈ S x y (y::l) := by
  apply separation
  intro f m
  have k := h.order q
  have g := h.target q
  have z := insert_cube k.nd (g.nodup_iff.mpr h.pair.nd) k.fresh (h.pair.invariant m)
  have a : LV.cubic (expand x y w) ∈ words (y::l) :=
    (words_perm g) ▸ cubic_words _
  have b : j x y (LV.cubic w) ∈ words (y::l) :=
    h.pair.J_sub (mem_sup_right (h.j_adj ((words_perm q) ▸ cubic_words _)))
  rw [trimmed a,trimmed b] at z
  rw [map_add,add_zero_iff,z]

lemma j_frame (x y : I) (s t : List I) (v : V I) :
    j x y (frame s t v) = frame (expand x y s) (expand x y t) (j x y v) := by
  have e : (j x y).comp (frame s t) = (frame (expand x y s) (expand x y t)).comp (j x y) := by
    apply lin_ext;intro w;simp only [LinearMap.comp_apply,j_wt,frame_wt,expand_append]
  exact LinearMap.congr_fun e _

lemma j_away (h : x ∉ l) (y : I) (m : u ∈ words l) : j x y u = u := by
  refine eq_on m (g:=LinearMap.id) ?_
  intro w q;rw [j_wt,expand_id y (mt q.mem_iff.mp h)];rfl

lemma frame_S (a : Block.Apart x y s) (b : Block.Apart x y t) (m : u ∈ S x y w) :
    frame s t u ∈ S x y (s++w++t) := by
  suffices k : S x y w ≤ (S x y (s++w++t)).comap (frame s t) from k m
  apply S_le
  intro r q
  have h := S_mem x y (frame_mem s t (atom q))
  rw [mem_comap,diff_wt,map_add,frame_wt,frame_wt]
  simpa only [frame_wt,diff_wt,List.map_append,a.fixed,b.fixed] using h

lemma S_perm (x y : I) (q : w.Perm l) : S x y w = S x y l := by rw [S,S,words_perm q]

lemma Insertion.row (h : Insertion x y l) (q : (s++w++t).Perm l) :
    j x y (LV.row s w t) + LV.row (expand x y s) (expand x y w) (expand x y t) ∈
    S x y (y::l) := by
  rw [LV.row,j_frame,LV.row,←map_add]
  by_cases g : x ∈ w
  · have p := h.order q
    have m := List.nodup_append.mp p.nd
    have v := List.nodup_append.mp m.1
    have s₁ : x ∉ s := fun k => v.2.2 _ k _ g rfl
    have t₁ : x ∉ t := fun k => m.2.2 _ (List.mem_append_right _ g) _ k rfl
    have u := p.fresh
    simp only [List.mem_append,not_or] at u
    have i : Insertion x y w := ⟨v.2.1,g,u.1.2⟩
    have z := h.target q
    rw [expand_append,expand_append,expand_id _ s₁,expand_id _ t₁] at z
    rw [expand_id _ s₁,expand_id _ t₁,←S_perm _ _ z]
    have e := frame_S (apart_of_not s₁ u.1.1) (apart_of_not t₁ u.2) (i.cubic (.refl _))
    rwa [←S_perm _ _ (by simpa using (i.target (.refl _)).append_left s |>.append_right t :
      (s++expand x y w++t).Perm (s++(y::w)++t))] at e
  · rw [j_away g _ (cubic_words w),expand_id _ g,two,map_zero];exact zero_mem _

lemma Insertion.join_rel (h : Insertion x y l) (m : u ∈ rel l) :
    j x y u ∈ rel (y::l) ⊔ S x y (y::l) := by
  suffices k : rel l ≤ (rel (y::l) ⊔ S x y (y::l)).comap (j x y) from k m
  apply rel_le
  intro s w t q
  have z := h.target q
  rw [expand_append,expand_append] at z
  exact (aff_eq le_sup_right (h.row q)).mpr (mem_sup_left (row_mem z))

lemma Insertion.join_plus (h : Insertion x y l) (m : u ∈ plus l) :
    j x y u ∈ plus (y::l) ⊔ S x y (y::l) := by
  let A := plus (y::l) ⊔ S x y (y::l)
  suffices k : plus l ≤ A.comap (j x y) from k m
  apply plus_le
  · intro s w t q ne
    have z := h.target q
    rw [expand_append,expand_append] at z
    have live : expand x y s≠[] ∨ expand x y t≠[] := by
      by_contra! eq
      have a := expand_nil x y s
      have b := expand_nil x y t
      rw [eq.1] at a;rw [eq.2] at b
      simp at a b;tauto
    exact (aff_eq le_sup_right (h.row q)).mpr (mem_sup_left (plus_row z live))
  · intro w q
    rw [mem_comap,map_add]
    have k := (S x y (y::l)).add_mem (h.cubic q) (h.cubic (.refl _))
    rw [add_add_add_comm] at k
    exact (aff_eq le_sup_right k).mpr (mem_sup_left (diff_mem' (h.target q) (h.target (.refl _))))

lemma Insertion.split_rel (h : Insertion x y l) (m : u ∈ rel l) :
    phi x y u ∈ plus (y::l) := by
  obtain ⟨a,ha,b,hb,e⟩ := mem_sup.mp (h.join_rel m)
  obtain ⟨v,_,rfl⟩ := hb
  rw [phi,LinearMap.comp_apply,←e,map_add,diff_sq,add_zero]
  exact h.pair.rel_diff ha

end
end Br4.LV
