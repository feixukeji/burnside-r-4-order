import FormRelations

namespace Br4.Forms
open Burnside Subgroup Graded Marks
variable {A C : Type*} [Group A] [CommGroup C]
variable (e : ExpFour A) (F : Form A C)
set_option maxHeartbeats 900000

/-- Weighted contextual cubic, paired with an arbitrary graded test. -/
lemma cubic {n : ℕ} (p : Fin n → Slot A) (w : List (Fin n)) (r : Fin n)
    (hn : 2 ≤ n) (hw : w.Nodup) (free : ∀ j ∈ w, j ≠ r)
    (cover : ∀ j, j ∈ r::w)
    (mass : n + (∑ j ∈ Finset.range n, (p ⟨j%n,Nat.mod_lt _ (by omega)⟩).idx)
      = (p r).idx + cost (w.map p) + 1) :
    ((shuffles w).map (fun z => F.read e (p r) (z.map p))).prod = 1 := by
  let d (j : ℕ) := (p ⟨j%n,Nat.mod_lt _ (by omega)⟩).idx
  have weights (j : Fin n) : (p j).val ∈ D A (d j.val) := by
    have eq : (⟨j.val%n,Nat.mod_lt _ (by omega)⟩ : Fin n) = j :=
      Fin.ext (Nat.mod_eq_of_lt j.isLt)
    unfold d
    rw [eq];exact (p j).mem
  have h := weighted_cubic_D e (fun j => (p j).val) d weights hn r [] w [] hw
    (fun i hi => ⟨free i hi,by simp⟩) (by simpa using cover)
  unfold d at h
  rw [mass] at h
  simp only [context,List.nil_append,List.append_nil] at h
  let v (z : List (Fin n)) := Marks.act (fun j => (p j).val) (p r).val z
  have eq (z : List (Fin n)) (hz : z ∈ shuffles w) :
      (applyList e (p r) (z.map p)).idx = (p r).idx + cost (w.map p) := by
    rw [app_idx,cost_perm ((shuffle_perm hz).map p)]
  have vals (z : List (Fin n)) : (applyList e (p r) (z.map p)).val = v z := by
    rw [app_value]
    simp [v,act,List.foldl_map]
  have dmem (a) (ha : a ∈ (shuffles w).map v) :
      a ∈ D A ((p r).idx+cost (w.map p)) := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    rw [←vals,←eq z hz]
    exact (applyList _ _ _).mem
  have m := (F.product _ dmem).symm.trans (F.kill (Engel.In.deep h))
  rw [List.map_map] at m
  refine Eq.trans (congrArg List.prod (List.map_congr_left ?_)) m
  intro z hz
  rw [←List.append_nil (z.map p),Form.read_append,Form.read_nil,eq z hz,vals]
  rfl

lemma six (u a b c : Slot A) :
    F.read e u [a,b,c] * (F.read e u [a,c,b] * (F.read e u [b,a,c] *
      (F.read e u [b,c,a] * (F.read e u [c,a,b] * F.read e u [c,b,a])))) = 1 := by
  let p (i : Fin 4) := if i=0 then u else if i=1 then c else if i=2 then b else a
  have h := cubic e F p [1,2,3] 0 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Finset.sum_range_succ,cost,p];simp (config:={decide:=true}) only [if_true,if_false];omega)
  have eq : shuffles ([1,2,3] : List (Fin 4)) =
      [[3,2,1],[3,1,2],[2,3,1],[2,1,3],[1,3,2],[1,2,3]] := by decide +kernel
  rw [eq] at h
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at h
  exact h

def fourList : Slide.Row :=
  [[1,2,3,4],[3,2,1,4],
   [1,4,3,2],[2,4,3,1],[3,4,2,1],
   [2,1,4,3],[3,1,4,2],[3,2,4,1],
   [4,1,3,2],[4,2,1,3],[4,2,3,1],[4,3,1,2]]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
lemma parity4 : Slide.paired 24 (shuffles ([1,2,3,4] : Slide.W) ++ fourList) = true := by
  decide +kernel

lemma fourth (u a b c d : Slot A) :
    let v := F.read e u
    v [a,b,c,d] * v [c,b,a,d] *
    (v [a,d,c,b] * v [b,d,c,a] * v [c,d,b,a]) *
    (v [b,a,d,c] * v [c,a,d,b] * v [c,b,d,a]) *
    (v [d,a,c,b] * v [d,b,a,c] * v [d,b,c,a] * v [d,c,a,b]) = 1 := by
  let p (i : Fin 5) := if i=0 then u else if i=1 then a else if i=2 then b else if i=3 then c else d
  have h := cubic e F p [1,2,3,4] 0 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Finset.sum_range_succ,cost,p];simp (config:={decide:=true}) only [if_true,if_false];omega)
  have q := Slide.zero_of_pair (fun z => F.read e (p 0) (z.map p)) (fun _ => F.read_two _ _ _) _ _ parity4
  rw [List.map_append,List.prod_append,h,one_mul] at q
  simp only [fourList,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at q
  dsimp only
  simp only [mul_assoc]
  exact q

end Br4.Forms
