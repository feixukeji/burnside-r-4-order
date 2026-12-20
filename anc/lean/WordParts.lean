import ListProduct

/-! Support calculus for lists and the projection to a specified
multiplicity. Partial supports are allowed in factors such as h−1. -/
namespace Br4.LV
open Submodule
noncomputable section
variable {I D : Type} [AddCommGroup D] [Module F D] {l r s t w : List I} {u v : V I}
set_option maxHeartbeats 950000

def part (p : List I → Prop) := span F {v : V I | ∃ w, p w ∧ v=wt w}
lemma part_atom {p : List I → Prop} (h : p w) : wt w ∈ part p :=
  subset_span ⟨w,h,rfl⟩
lemma part_total {p : List I → Prop} {l : List (List I)} (h : ∀ w ∈ l, p w) :
    total l ∈ part p := by
  apply (part p).toAddSubgroup.list_sum_mem
  intro v m
  obtain ⟨w,k,rfl⟩ := List.mem_map.mp m
  exact part_atom (h w k)

lemma part_le {p : List I → Prop} {A : Submodule F (V I)}
    (h : ∀ w, p w → wt w ∈ A) : part p ≤ A := by
  rw [part,span_le]
  rintro _ ⟨w,m,rfl⟩;exact h w m

lemma part_ind {p : List I → Prop} {d : V I → Prop} (h : u ∈ part p)
    (z : d 0) (a : ∀ w, p w → d (wt w)) (g : ∀ u v, d u → d v → d (u+v)) :
    d u := by
  refine span_ind h z ?_ (fun u v _ _ => g u v)
  rintro _ ⟨w,m,rfl⟩;exact a w m

lemma part_eq {p : List I → Prop} {g k : V I →ₗ[F] D} (h : u ∈ part p)
    (e : ∀ w, p w → g (wt w)=k (wt w)) : g u=k u := by
  refine part_ind (d:=fun u => g u=k u) h (by simp) e ?_
  intro a b u v;rw [map_add,map_add,u,v]

lemma part_zero {p : List I → Prop} {g : V I →ₗ[F] D} (h : u ∈ part p)
    (e : ∀ w, p w → g (wt w)=0) : g u=0 := part_eq h (k:=0) e

lemma part_mul {a b c : List I → Prop} (x : u ∈ part a) (y : v ∈ part b)
    (h : ∀ s t, a s → b t → c (s++t)) : u⊙v ∈ part c := by
  refine part_ind (d:=fun z => z⊙v ∈ part c) x (by simp) ?_ ?_
  · intro s m
    refine part_ind (d:=fun w => wt s⊙w ∈ part c) y (by simp) ?_ ?_
    · intro t n;rw [wt_wt];exact part_atom (h _ _ m n)
    · intro u v p q;rw [mul_add];exact add_mem p q
  · intro u v p q;rw [add_mul];exact add_mem p q

lemma part_inc (w : List I) : inc w ∈ part (fun s => s⊆w) := part_total fun _ h =>
  Marks.subs_subset h

def repeats (a : I) (l : List I) := ∃ s t w, l=s++a::(t++a::w)

lemma framed_repeat {a : I} (h : repeats a l) (s t : List I) : repeats a (s++l++t) := by
  obtain ⟨u,v,w,rfl⟩ := h
  exact ⟨s++u,v,w++t,by simp⟩

lemma part_repeat_mul {a : I} (h : u ∈ part (repeats a)) (v : V I) :
    u⊙v ∈ part (repeats a) ∧ v⊙u ∈ part (repeats a) := by
  induction v using all_ind with
  | z => simp
  | a _ _ m n =>
    rw [mul_add,add_mul]
    exact ⟨add_mem m.1 n.1,add_mem m.2 n.2⟩
  | m w =>
    refine ⟨part_mul (b:=fun v => v=w) h (part_atom rfl) ?_,
      part_mul (a:=fun v => v=w) (part_atom rfl) h ?_⟩
    · rintro _ _ g rfl;exact framed_repeat g [] _
    · intro i j e g;rw [e];simpa using framed_repeat g w []

lemma repeat_two {a : I} (h : u ∈ part (fun w => a ∈ w)) (g : v ∈ part (fun w => a ∈ w)) :
    u⊙v ∈ part (repeats a) := by
  refine part_mul h g ?_
  intro s t m n
  obtain ⟨r,b,rfl⟩ := List.mem_iff_append.mp m
  obtain ⟨c,d,rfl⟩ := List.mem_iff_append.mp n
  exact ⟨r,b++c,d,by simp⟩

variable [DecidableEq I]
def select (l : List I) : End I := applyTo fun w => if w.Perm l then wt w else 0
lemma select_wt (l w : List I) : select l (wt w) = if w.Perm l then wt w else 0 := app_wt ..
lemma select_mem (l : List I) (v : V I) : select l v ∈ words l := by
  induction v using all_ind with
  | z => simp
  | a _ _ p q => rw [map_add];exact add_mem p q
  | m w =>
    rw [select_wt]
    split
    · exact atom ‹_›
    · exact zero_mem _

lemma select_of (h : u ∈ words l) : select l u=u := by
  apply eq_on h (g:=LinearMap.id)
  intro w q;rw [select_wt,if_pos q];rfl

lemma select_perm (q : w.Perm l) : select w=select l := by
  apply lin_ext
  intro v
  rw [select_wt,select_wt]
  have e : v.Perm w ↔ v.Perm l := ⟨fun p => p.trans q,fun p => p.trans q.symm⟩
  simp [e]

lemma select_frame (s t l : List I) (v : V I) :
    select (s++l++t) (frame s t v) = frame s t (select l v) := by
  induction v using all_ind with
  | z => simp
  | a _ _ p q => simp only [map_add,p,q]
  | m w =>
    have e : (s++w++t).Perm (s++l++t) ↔ w.Perm l := by rw [List.perm_append_right_iff,List.perm_append_left_iff]
    rw [frame_wt,select_wt,select_wt]
    simp only [e,apply_ite (frame s t),frame_wt,map_zero]

lemma select_total (l : List I) (t : List (List I)) :
    select l (total t) = total (t.filter (fun w => decide (w.Perm l))) := by
  induction t with
  | nil => simp [total]
  | cons w t ih =>
    rw [show total (w::t)=wt w + total t by rfl,map_add,ih,select_wt,List.filter_cons]
    by_cases h : w.Perm l <;> simp [h,total]

lemma select_cube (w : List I) : select w (inc w⊙inc w⊙inc w) = cubic w := by
  rw [←allocated,select_total];rfl

lemma select_inc (nw : w≠[]) : select w (inc w) = wt w := by
  obtain ⟨r,h,k⟩ := Block.proper w nw
  have e : (r.filter fun v => decide (v.Perm w)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v m
    obtain ⟨hv,q⟩ := List.mem_filter.mp m
    exact (k v hv).ne (of_decide_eq_true q).length_eq
  rw [inc,select_total,h,List.filter_append,e]
  simp [total]

end
end Br4.LV
