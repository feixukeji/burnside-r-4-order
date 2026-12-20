import PairRecovery

/-! Swapping two actors acts on all readings by changing coordinates.
All maps below are on the ambient product, including when it is infinite.
Only the span of permutation columns is assumed finite. -/
namespace Br4.Plane
open Subgroup
noncomputable section
variable {I : Type} [DecidableEq I] {x y : I} {l w a b : List I}
set_option maxHeartbeats 900000

structure Fresh (x y : I) (l : List I) : Prop where
  diff : x ≠ y
  left : x ∉ l
  right : y ∉ l
  nd : l.Nodup

omit [DecidableEq I] in
lemma Fresh.full (h : Fresh x y l) : (x::y::l).Nodup := by
  simp [h.diff,h.left,h.right,h.nd]

omit [DecidableEq I] in
lemma Fresh.apart (h : Fresh x y l) (w : List I) (hw : w ⊆ l) :
    ∀ i ∈ w, i ≠ x ∧ i ≠ y :=
  fun _ hi => ⟨fun e => h.left (e ▸ hw hi),fun e => h.right (e ▸ hw hi)⟩

lemma Fresh.swap (h : Fresh x y l) :
    ((x::y::l).map (Equiv.swap x y)).Perm (x::y::l) :=
  EndTest.swap_perm h.full (by simp) (by simp)

def Fresh.flip (h : Fresh x y l) (P : Panel (x::y::l)) : Panel (x::y::l) :=
  ⟨{ P.val with label := P.val.label ∘ Equiv.swap x y },by
    have g := valid_perm P.property h.swap
    simpa only [Probe.valid,List.map_map] using g⟩

lemma Fresh.flip_flip (h : Fresh x y l) (P : Panel (x::y::l)) : h.flip (h.flip P) = P := by
  apply Subtype.ext
  simp [flip,Function.comp_def]

def Fresh.tau (h : Fresh x y l) : Vector (x::y::l) →* Vector (x::y::l) where
  toFun v P := v (h.flip P)
  map_one' := rfl
  map_mul' _ _ := rfl

def Fresh.D (h : Fresh x y l) := (MonoidHom.id (Vector (x::y::l))) * h.tau

lemma Fresh.apply_D (h : Fresh x y l) (v : Vector (x::y::l)) : h.D v = v * h.tau v := rfl

lemma Fresh.tau_col (h : Fresh x y l) (w : List I) :
    h.tau (column _ w) = column _ (w.map (Equiv.swap x y)) := by
  funext P
  simp only [tau,MonoidHom.coe_mk,OneHom.coe_mk,column,flip,measure,List.map_map,
    Function.comp_assoc]

lemma Fresh.tau_mem (h : Fresh x y l) :
    span (x::y::l) ≤ (span (x::y::l)).comap h.tau := by
  apply span_le
  intro w hw
  rw [mem_comap,tau_col]
  exact word_of ((hw.map _).trans h.swap)

lemma Fresh.D_mem (h : Fresh x y l) {v : Vector (x::y::l)} (m : v ∈ span (x::y::l)) :
    h.D v ∈ span (x::y::l) :=
  mul_mem m (h.tau_mem m)

lemma Fresh.D_sq (h : Fresh x y l) (v : Vector (x::y::l)) : h.D (h.D v) = 1 := by
  have a : h.tau (h.tau v) = v := funext fun i => congrArg v (h.flip_flip i)
  rw [apply_D,apply_D,map_mul,a,mul_comm (h.tau v),vector_two]

lemma Fresh.fix_list (h : Fresh x y l) (hw : w ⊆ l) :
    w.map (Equiv.swap x y) = w := by
  refine (List.map_congr_left (g:=id) ?_).trans (List.map_id _)
  intro i hi
  exact Equiv.swap_apply_of_ne_of_ne (h.apart _ hw i hi).1 (h.apart _ hw i hi).2

lemma Fresh.D_pair (h : Fresh x y l) (p : (a++b).Perm l) :
    h.D (column _ (a++x::y::b)) = column _ (a++x::y::b) * column _ (a++y::x::b) := by
  have g : a++b ⊆ l := fun _ m => p.mem_iff.mp m
  rw [apply_D,tau_col,List.map_append,List.map_cons,List.map_cons,
    h.fix_list ((List.subset_append_left _ _).trans g),
    h.fix_list ((List.subset_append_right _ _).trans g),
    Equiv.swap_apply_left,Equiv.swap_apply_right]

omit [DecidableEq I] in
lemma insert_pair (x y : I) (p : (a++b).Perm l) : (a++x::y::b).Perm (x::y::l) :=
  List.perm_middle.trans ((List.perm_middle.trans (p.cons y)).cons x)

end
end Br4.Plane
