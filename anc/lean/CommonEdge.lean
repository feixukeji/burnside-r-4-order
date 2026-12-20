import CommonTable
import LawProof
import StarInsertion

namespace Br4.Star
open Burnside Burnside.PC Br4.Laws Subgroup
set_option maxHeartbeats 800000
attribute [local irreducible] PC.input

variable {A : Type*} [Group A]
abbrev Term := Letter × List Letter

def ordinary (f : Letter → A) (z : Term) := append (f z.1) (z.2.map f)

def admissible (z : Term) : Prop :=
  let ls := z.1 :: z.2
  z.2.length = 5 ∧ (∀ i ∈ ls, i.val < 4) ∧ (∀ i : Letter, i.val < 4 → i ∈ ls) ∧
    (2 ≤ ls.count 2 ∨ 2 ≤ ls.count 3)

instance (z : Term) : Decidable (admissible z) := by unfold admissible; infer_instance

theorem correction_shape : ∀ z ∈ correction, admissible z := by
  simp only [correction,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]
  decide

lemma eval_correction (e : ExpFour A) (f : Letter → A) (ls : List Term) :
    lift e f (val (vals input.1) (ls.flatMap (fun z => chain z.1 z.2))) =
      (ls.map (ordinary f)).prod := by
  induction ls with
  | nil => simp
  | cons z ls ih =>
    rw [List.flatMap_cons,val_append,map_mul,ih,chain_ok baseData.letters,map_comb]
    simp only [lift_x,List.map_cons,List.prod_cons,ordinary,append]

lemma commuted (ok : Laws.acceptsFor 150000000 input.1 6 edgeProduct = true) (e : ExpFour A)
    (f : Letter → A) :
    T (f 2) (f 1) (f 0) [f 3] * T (f 3) (f 1) (f 0) [f 2] *
      (correction.map (ordinary f)).prod ∈ L A 6 := by
  have h := map_L (lift e f) (accepts_for_sound baseData ok)
  rw [edgeProduct,val_append,val_append,map_mul,map_mul,
      transfer baseData.letters,transfer baseData.letters,eval_correction] at h
  exact h

lemma edge_mem (a b c d : A) : T a b c [d] ∈ L A 4 := by
  unfold T
  refine (L A 4).mul_mem ((L A 4).mul_mem ?_ ?_) ?_
  · exact append_mem (all_zero b) [a,a,c,d]
  · exact append_mem (all_zero b) [a,c,a,d]
  · exact append_mem (all_zero b) [c,a,a,d]

lemma term_mem (f : Letter → A) (z : Term) (hz : admissible z) : ordinary f z ∈ L A 4 := by
  apply down (append_mem (all_zero (f z.1)) (z.2.map f))
  rw [List.length_map,hz.1]
  decide

lemma tail_product (t ls : List A) (h : ∀ z ∈ ls, z ∈ L A 4) :
    q (6+t.length) (append ls.prod t) = q (6+t.length) ((ls.map (fun z => append z t)).prod) := by
  induction ls with
  | nil =>
    have e : append (1 : A) t = 1 := by
      induction t with
      | nil => rfl
      | cons a t ih =>
        change append (bracket 1 a) t = 1
        rw [show bracket 1 a = 1 by simp [bracket],ih]
    simp [e]
  | cons z l ih =>
    have hm (x : A) (hx : x ∈ l) := h x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons,append_mul (i:=3) (h _ List.mem_cons_self) (Subgroup.list_prod_mem _ hm),
        ih hm,List.map_cons,List.prod_cons,map_mul]

/-- No use of a six-letter continuation of the polarization lemma is needed.
The correction terms below are all of the forbidden repeated-letter type. -/
lemma common_tail (ok : Laws.acceptsFor 150000000 input.1 6 edgeProduct = true) (e : ExpFour A)
    (f : Letter → A) (t : List A) (Y : Subgroup A)
    (deep : L A (6+t.length) ≤ Y)
    (repeated : ∀ z, admissible z → append (ordinary f z) t ∈ Y) :
    append (T (f 2) (f 1) (f 0) [f 3]) t *
      append (T (f 3) (f 1) (f 0) [f 2]) t ∈ Y := by
  let l := correction.map (ordinary f)
  have mem (u : A) (hu : u ∈ l) : u ∈ L A 4 := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hu
    exact term_mem f z (correction_shape z hz)
  have errors : (l.map (fun z => append z t)).prod ∈ Y := by
    apply Subgroup.list_prod_mem
    intro v hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hu
    exact repeated z (correction_shape z hz)
  have total := append_mem (commuted ok e f) t
  rw [← q_kill,append_mul (i:=3) ((L A 4).mul_mem (edge_mem _ _ _ _) (edge_mem _ _ _ _))
      (Subgroup.list_prod_mem (L A 4) mem),append_mul (i:=3) (edge_mem _ _ _ _) (edge_mem _ _ _ _),
      tail_product t l mem,←map_mul,←map_mul,q_kill] at total
  exact (Y.mul_mem_cancel_right errors).mp (deep total)

end Br4.Star
