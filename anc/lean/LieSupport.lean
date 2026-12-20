import ListLie

/-! The positions in an associative expansion, including the
distinguished mark that gives the sandwich identity. -/
namespace Br4.LV
open Submodule
noncomputable section
variable {I : Type} {s t l w : List I} {u v a b : V I} {i : I}
set_option maxHeartbeats 400000

lemma words_mul (h : u ∈ words s) (k : v ∈ words t) : u⊙v ∈ words (s++t) :=
  part_mul (a:=fun r => r.Perm s) (b:=fun r => r.Perm t) (c:=fun r => r.Perm (s++t))
    h k (fun _ _ p q => p.append q)

lemma words_lie (h : u ∈ words s) (k : v ∈ words t) : lie u v ∈ words (s++t) :=
  add_mem (words_mul h k) ((words_perm (List.perm_append_comm (l₁:=t) (l₂:=s))).le (words_mul k h))

lemma words_act (h : u ∈ words s) (w : List I) : act u w ∈ words (s++w) := by
  induction w using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton w a ih =>
    rw [act_last,←List.append_assoc];exact words_lie ih (word _)

lemma words_ad (h : u ∈ words s) (k : v ∈ words t) : ad u v ∈ words (s++t) := by
  apply maps_to k
  intro w q
  rw [ad_wt,←words_perm (q.append_left s)]
  exact words_act h w

lemma dyn_words (z : I) (k : v ∈ words t) : dyn z v ∈ words (z::t) := by
  have m := words_ad (word [z]) k
  rw [List.singleton_append] at m;exact m

def marked (i : I) := part (fun w => i ∈ w)
def avoid (i : I) := part (fun w => i ∉ w)
lemma has (h : u ∈ words s) (m : i ∈ s) : u ∈ marked i :=
  (words_le (S:=marked i) (fun _ q => part_atom (q.mem_iff.mpr m))) h
lemma lacks (h : u ∈ words s) (m : i ∉ s) : u ∈ avoid i :=
  (words_le (S:=avoid i) (fun _ q => part_atom (mt q.mem_iff.mp m))) h

lemma avoid_mul (h : u ∈ avoid i) (k : v ∈ avoid i) : u⊙v ∈ avoid i :=
  part_mul h k (fun _ _ p q => fun m => (List.mem_append.mp m).elim p q)
lemma avoid_inc (h : i ∉ w) : inc w ∈ avoid i := part_total fun _ m e => h (Marks.subs_subset m e)
lemma avoid_unit (h : i ∉ w) : unit w ∈ avoid i :=
  add_mem (part_atom (p:=fun s => i∉s) (by simp)) (avoid_inc h)

lemma dyn_marked (x : I) (v : V I) : dyn x v ∈ marked x := by
  induction v using all_ind with
  | z => simp
  | a _ _ g k => rw [map_add];exact add_mem g k
  | m w => exact has (dyn_words _ (word _)) List.mem_cons_self

variable [DecidableEq I]
lemma again (h : u ∈ marked i) (k : v ∈ marked i) : Agree (u⊙v) 0 := by
  intro f;rw [map_zero];exact eval_repeat f (repeat_two h k)

lemma again_middle (h : u ∈ marked i) (k : v ∈ marked i) (a : V I) :
    Agree (u⊙a⊙v) 0 := again (mul_has_left h a) k

lemma Agree.lieLeft (h : Agree u v) (w : V I) : Agree (lie w u) (lie w v) :=
  (h.left w).add (h.right w)

lemma Agree.lieRight (h : Agree u v) (w : V I) : Agree (lie u w) (lie v w) :=
  (h.right w).add (h.left w)

lemma Agree.mul (h : Agree u v) (k : Agree a b) : Agree (u⊙a) (v⊙b) :=
  (h.right a).trans (k.left v)

lemma Agree.act (h : Agree u v) (w : List I) : Agree (LV.act u w) (LV.act v w) := by
  induction w using List.reverseRecOn with
  | nil => exact h
  | append_singleton w i ih => rw [act_last,act_last];exact ih.lieRight _

lemma Agree.ad (h : Agree u v) (w : V I) : Agree (LV.ad u w) (LV.ad v w) := by
  induction w using all_ind with
  | z => simp [Agree.refl]
  | a _ _ p q => rw [map_add,map_add];exact p.add q
  | m s => rw [ad_wt,ad_wt];exact h.act _

lemma Agree.ordinary (nd : l.Nodup) (m : u ∈ words l) (h : Agree u 0) : u ∈ rel l := by
  apply separation
  intro f k
  rw [←eval_reader m nd k,h,map_zero]

lemma Agree.row (h : u ∈ rel l) : Agree u 0 := by
  intro f
  rw [map_zero]
  suffices k : rel l ≤ LinearMap.ker (evaluate f) from k h
  apply rel_le
  intro s w t q
  by_cases d : w.Nodup
  · rw [LinearMap.mem_ker,read_row_sum]
    simp only [eval_wt]
    exact congrArg Multiplicative.toAdd (f.property.2.2 s w t d)
  rw [LinearMap.mem_ker,read_row_sum]
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨v,m,rfl⟩ := List.mem_map.mp hz
  exact eval_zero f _ (fun p => d ((Marks.shuffle_perm m).nodup_iff.mp (nodup_inner p)))

end
end Br4.LV
