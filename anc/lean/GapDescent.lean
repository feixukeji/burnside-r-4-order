import GapFull
import SlideHole

/-! The map into K/J descends from formal words to the ordinary
multilinear space. The argument also handles full-support relations. -/
namespace Br4.LV
open Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {x y z : I} {l s w t : List I} {u : V I}
set_option maxHeartbeats 1050000

omit [DecidableEq I] in
lemma front_wt (x y a : I) (v : List I) : front x y (wt (a::v)) = wt (x::a::y::v) := app_wt ..

omit [DecidableEq I] in
lemma front_mem (x y : I) (ne : l≠[]) (m : u ∈ words l) : front x y u ∈ words (x::y::l) := by
  apply maps_to m
  intro w p
  cases w with
  | nil => exact (ne (List.perm_nil.mp p.symm)).elim
  | cons a v =>
    rw [front_wt]
    exact atom (sep_order (s:=[]) x y p)

lemma sep_frame (x y z : I) (s t : List I) (v : V I) :
    sep x y z (frame s t v) =
    frame (s.flatMap (around x y z)) (t.flatMap (around x y z)) (sep x y z v) := by
  rw [frame_eq,frame_eq,sep,sub_mul,sub_mul,sub_wt,sub_wt]

lemma sep_no (x y : I) (off : z ∉ w) (m : u ∈ words w) : sep x y z u = u := by
  refine eq_on m (g:=LinearMap.id) ?_
  intro v p
  rw [sep_wt,sep_away x y (mt p.mem_iff.mp off)];rfl

lemma sep_context (h : TwoNew x y l) (q : (s++w++t).Perm l) (mz : z ∈ s++t) :
    sep x y z (row s w t) ∈ rel (x::y::l) := by
  have ne : z ∉ w := by
    have e : (w++(s++t)).Perm l := by
      rw [←List.append_assoc]
      exact (List.perm_append_comm.append_right t).trans q
    exact fun m => (List.nodup_append.mp (e.nodup_iff.mpr h.nd)).2.2 _ m _ mz rfl
  have g := sep_perm h.nd (z:=z) (q.mem_iff.mp (by simpa [or_assoc] using
    (show z ∈ s ∨ z ∈ w ∨ z ∈ t from (List.mem_append.mp mz).imp_right Or.inr))) x y q
  rw [List.flatMap_append,List.flatMap_append,sep_away _ _ ne] at g
  rw [row,sep_frame,sep_no x y ne (cubic_words _)]
  exact row_mem g

variable {g : Test I}
lemma TwoNew.move (h : TwoNew x y l) (k : floorJ x y (x::y::l) ≤ LinearMap.ker g)
    (mz : z ∈ l) (m : u ∈ words l) : g (sep x y z u) = g (front x y u) := by
  refine eq_on (f:=g.comp (sep x y z)) (g:=g.comp (front x y)) m ?_
  intro v p
  obtain ⟨r,t,rfl⟩ := List.mem_iff_append.mp (p.mem_iff.mpr mz)
  obtain ⟨a,b⟩ := lone (p.nodup_iff.mpr h.nd)
  have n := h.clean
  have z₁ := sep_mem h.nd mz x y (atom p)
  have z₂ := front_mem x y (by rintro rfl;simp at mz : l≠[]) (atom p)
  have read := h.policy k
  rw [LinearMap.comp_apply,LinearMap.comp_apply,←eval_reader z₁ n (le_trans le_sup_left k),
    ←eval_reader z₂ n (le_trans le_sup_left k),sep_wt,sep_at _ _ a b]
  have eq := read.slide_to_front ((h.order p).apart)
  cases r with
  | nil => simp only [List.nil_append,front_wt]
  | cons i r =>
    rw [List.cons_append,List.cons_append,front_wt]
    exact eq

lemma TwoNew.move_mod (h : TwoNew x y l) (mz : z ∈ l) (m : u ∈ words l) :
    sep x y z u + front x y u ∈ floorJ x y (x::y::l) := by
  apply separation
  intro g k
  rw [map_add,h.move k mz m,two]

lemma TwoNew.descends (h : TwoNew x y l) (m : u ∈ rel l) :
    front x y u ∈ floorJ x y (x::y::l) := by
  apply separation
  intro g k
  suffices u' : rel l ≤ LinearMap.ker (g.comp (front x y)) from u' m
  apply rel_le
  intro s w t q
  have r := rel_words l (row_mem q)
  rw [LinearMap.mem_ker,LinearMap.comp_apply]
  by_cases ctx : s++t=[]
  · obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp ctx
    rw [full_row]
    simp only [List.nil_append,List.append_nil] at q
    induction w using List.reverseRecOn with
    | nil => simp [cubic,Marks.shuffles,Marks.allocated,Marks.subs,Marks.concat]
    | append_singleton a z _ =>
      have v := q.mem_iff.mp (show z ∈ a++[z] by simp)
      rw [←h.move k v (rel_words _ (cubic_mem q))]
      exact h.norm k q
  obtain ⟨z,mz⟩ := List.exists_mem_of_ne_nil _ ctx
  have v : z ∈ l := q.mem_iff.mp (by simp only [List.mem_append] at mz ⊢;tauto)
  rw [←h.move k v r]
  exact k (mem_sup_left (sep_context h q mz))

theorem TwoNew.insert_relation (h : TwoNew x y l) (mz : z ∈ l) (m : u ∈ rel l) :
    sep x y z u ∈ floorJ x y (x::y::l) :=
  (aff_eq le_rfl (h.move_mod mz (rel_words _ m))).mpr (h.descends m)

end
end Br4.LV
