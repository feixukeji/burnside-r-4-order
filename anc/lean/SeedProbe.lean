import SeedCount
import IncrementSub

/-! Splitting one actor into two independent letters. On the cubic
relations this is substitution of units before homogeneous projection. -/
namespace Br4.Face.Root
open LV
noncomputable section
variable {r : ℕ} [NeZero r] {l w : W r} {i : Fin r}
set_option maxHeartbeats 1200000

def splitAt (i : Fin r) (k : Fin r) := if k=i then [0,i] else [k]
def probe (l : W r) (i : Fin r) := (select (0::l)).comp (insertUnits (splitAt i))

lemma probe_wt (l w : W r) (i : Fin r) :
    probe l i (wt w) = select (0::l) (mon (splitAt i) w) := by
  rw [probe,LinearMap.comp_apply,sub_unit]

omit [NeZero r] in
lemma mon_length {J : Type} (b : J → W r) (w : List J) :
    mon b w ∈ part (fun s => w.length ≤ s.length) := by
  induction w with
  | nil => exact part_atom le_rfl
  | cons a w ih =>
    rw [mon_cons]
    refine part_mul (positive (b a)) ih ?_
    intro s t ne h
    rw [List.length_append,List.length_cons]
    have := List.length_pos_iff.mpr ne
    omega

lemma probe_long (len : l.length+1=r) (hi : r < w.length) (i : Fin r) :
    probe l i (wt w)=0 := by
  rw [probe_wt]
  apply part_zero (mon_length _ _)
  intro s h
  rw [select_wt,if_neg]
  intro p
  have k := p.length_eq
  rw [List.length_cons] at k;omega

lemma probe_miss (nd : (0::l).Nodup) (h : ¬l ⊆ w) (i : Fin r) :
    probe l i (wt w)=0 := by
  by_contra nz;apply h
  intro z m;by_contra out;apply nz
  have ne : z≠0 := fun e => (List.nodup_cons.mp nd).1 (e ▸ m)
  rw [probe_wt]
  apply omit_mark (List.mem_cons_of_mem 0 m)
  apply mon_avoid _ _ out
  intro a ha
  by_cases k : a=i
  · subst a;simpa [splitAt,ne,eq_comm] using ha
  simpa [splitAt,k,eq_comm] using ha

lemma probe_raw (nd : (0::l).Nodup) (s w t : W r) (i : Fin r) :
    probe l i (total (raw s w t)) ∈ rel (0::l) := by
  rw [probe,LinearMap.comp_apply]
  apply select_rel _ nd
  have k : insertUnits (splitAt i) (total (raw s w t)) =
      mon (splitAt i) s ⊙ power (inc (w.flatMap (splitAt i))) ⊙ mon (splitAt i) t := by
    simpa only [total,raw,map_list_sum,List.map_map,Function.comp_def,sub_unit] using
      (sub_norm (splitAt i) s w t)
  rw [k,op_mul,op_mul,power,op_mul,op_mul,op_cube];simp

omit [NeZero r] in
lemma filter_map_zero {C : Type} [AddCommGroup C] [Module F C] (f : V (Fin r) →ₗ[F] C)
    (L : List (W r)) (p : W r → Bool) (h : ∀ w, p w ≠ true → f (wt w)=0) :
    f (total (L.filter p)) = f (total L) := by
  induction L with
  | nil => rfl
  | cons w L ih =>
    rw [List.filter_cons,show total (w::L)=wt w+total L from rfl,map_add]
    split
    · rw [show total (w::L.filter p)=wt w+total (L.filter p) from rfl,map_add,ih]
    · rename_i k;rw [h _ k,zero_add,ih]

lemma probe_cut (nd : (0::l).Nodup) (len : l.length+1=r) (a : Cut l) (i : Fin r) :
    probe l i (total a.lift) ∈ rel (0::l) := by
  rw [Cut.lift,keepRow,filter_map_zero _ _ _ (by
    intro w h;apply probe_long len;simpa using h),
    filter_map_zero _ _ _ (by
      intro w h;apply probe_miss nd;intro k;apply h
      exact List.all_eq_true.mpr (fun a m => by simpa using k m))]
  exact probe_raw nd _ _ _ _

omit [NeZero r] in
lemma total_split (l : W r) (L : List (W r)) :
    total L = select l (total L) + total (L.filter fun w => !decide (w.Perm l)) := by
  rw [select_total]
  induction L with
  | nil => simp [total]
  | cons w L ih =>
    rw [show total (w::L)=wt w+total L from rfl,ih]
    by_cases e : w.Perm l
    · simp [e,total,add_assoc]
    simp [e,total,add_left_comm]

theorem probe_excess (nd : (0::l).Nodup) (len : l.length+1=r) (a : List (Cut l))
    (z : (a.map Cut.first).sum=0) (i : Fin r) :
    probe l i (total (excess a)) ∈ rel (0::l) := by
  have pieces (t : List (Cut l)) :
      select l (total (t.flatMap Cut.lift))=(t.map Cut.first).sum ∧
      probe l i (total (t.flatMap Cut.lift)) ∈ rel (0::l) := by
    induction t with
    | nil => simp [total]
    | cons b t ih =>
      rw [List.flatMap_cons,show ∀ s t : List (W r), total (s++t)=total s+total t by
        intros;simp [total],map_add,first_component len,ih.1,List.map_cons,List.sum_cons,map_add]
      exact ⟨rfl,Submodule.add_mem _ (probe_cut nd len b i) ih.2⟩
  have k := total_split l (a.flatMap Cut.lift)
  rw [(pieces a).1,z,zero_add] at k
  rw [excess,←k]
  exact (pieces a).2

end
end Br4.Face.Root
