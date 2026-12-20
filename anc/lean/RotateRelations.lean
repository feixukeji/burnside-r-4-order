import RotateInside

/-! Change of root preserves the ordinary cubic relations. The three
cases are the prefix, the interior of the cubic and the suffix. -/
namespace Br4.LV
open Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {z : I} {s w t l a b : List I} {u : V I}
set_option maxHeartbeats 950000

lemma select_rel (k : op u = 0) (nd : l.Nodup) : select l u ∈ rel l := by
  apply separation
  intro f h
  rw [←eval_select f nd h,op_zero_iff.mp k,map_zero]

omit [DecidableEq I] in
lemma avoid_power (m : z∉w) : power (inc w) ∈ avoid z :=
  avoid_mul (avoid_mul (avoid_inc m) (avoid_inc m)) (avoid_inc m)
lemma op_power (s : List I) : op (power (inc s))=0 := by
  rw [power,op_mul,op_mul,op_cube]

lemma rot_before (ha : z ∉ a) (hb : z ∉ b) (hw : z ∉ w) (ht : z ∉ t) :
    op (rot z (wt (a++z::b)⊙power (inc w)⊙wt t))=0 := by
  have e : wt (a++z::b) = wt a⊙wt [z]⊙wt b := by simp
  rw [e,LV.mul_assoc (wt a⊙wt [z]) (wt b),LV.mul_assoc (wt a⊙wt [z]),
    rot_mul (avoid_last ha) (avoid_mul (avoid_mul (avoid_last hb) (avoid_power hw)) (avoid_last ht))]
  simp only [op_mul,op_power]
  simp

lemma rot_after (hs : z ∉ s) (hw : z ∉ w) (ha : z ∉ a) (hb : z ∉ b) :
    op (rot z (wt s⊙power (inc w)⊙wt (a++z::b)))=0 := by
  have e : wt (a++z::b) = wt a⊙wt [z]⊙wt b := by simp
  have g := avoid_mul (avoid_mul (avoid_last hs) (avoid_power hw)) (avoid_last ha)
  rw [e,←LV.mul_assoc _ _ (wt b),←LV.mul_assoc _ _ (wt [z]),rot_mul g (avoid_last hb),dyn,
    ad_mul,ad_mul,op_mul,ad_eq_zero _ (ad_cube (dyn_inc z s) (dyn_marked _ _) w)]
  simp

lemma rot_norm (nd : (s++w++t).Nodup) (m : z ∈ s++w++t) :
    op (rot z (wt s⊙power (inc w)⊙wt t))=0 := by
  simp only [List.mem_append] at m
  rcases m with (h|h)|h
  · obtain ⟨p,r,rfl⟩ := List.mem_iff_append.mp h
    simp only [List.append_assoc,List.cons_append] at nd
    obtain ⟨a,b⟩ := lone nd
    simp only [List.mem_append,not_or] at b
    exact rot_before a b.1 b.2.1 b.2.2
  · obtain ⟨p,r,rfl⟩ := List.mem_iff_append.mp h
    have k : ((s++p)++z::(r++t)).Nodup := by simpa using nd
    obtain ⟨a,b⟩ := lone k
    simp only [List.mem_append,not_or] at a b
    exact rotate_inside z a.1 b.2 a.2 b.1
  · obtain ⟨p,r,rfl⟩ := List.mem_iff_append.mp h
    have k : (((s++w)++p)++z::r).Nodup := by simpa using nd
    obtain ⟨a,b⟩ := lone k
    simp only [List.mem_append,not_or] at a
    exact rot_after a.1.1 a.1.2 a.2 b

theorem rot_rel (nd : l.Nodup) (m : z ∈ l) (h : u ∈ rel l) : rot z u ∈ rel l := by
  suffices g : rel l ≤ (rel l).comap (rot z) from g h
  apply rel_le
  intro s w t q
  have d := q.nodup_iff.mpr nd
  have g := select_rel (rot_norm d (q.mem_iff.mpr m)) d
  rw [←rot_select,←frame_eq,select_frame,power,select_cube,rel_perm q] at g
  exact g

end
end Br4.LV
