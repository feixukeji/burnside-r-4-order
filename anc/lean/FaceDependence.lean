import FaceNorm
import OddSeparation

/-! At arity 3 mod 4 an odd dependence exists before evaluating the
lists in a group. The same cuts lift to deleted, truncated group norms. -/
namespace Br4.Face.Root
open Burnside LV
noncomputable section
variable {r : ℕ} [NeZero r]
set_option maxHeartbeats 1400000

structure Cut (l : W r) where
  s : W r
  w : W r
  t : W r
  order : (s++w++t).Perm l

variable {l : W r}

def Cut.first (a : Cut l) := LV.row a.s a.w a.t
def Cut.full (a : Cut l) : F := if a.s=[] ∧ a.t=[] then 1 else 0
def Cut.lift (a : Cut l) := keepRow l (raw a.s a.w a.t)

def balanced (l : W r) : Submodule F (V (Fin r)) where
  carrier := {v | ∃ a : List (Cut l), (a.map Cut.first).sum=v ∧ (a.map Cut.full).sum=0}
  add_mem' := by
    rintro _ _ ⟨a,rfl,h⟩ ⟨b,rfl,k⟩
    exact ⟨a++b,by simp,by simp [h,k]⟩
  zero_mem' := ⟨[],rfl,rfl⟩
  smul_mem' := by
    intro c v m
    rcases cases₂ c with rfl|rfl
    · rw [zero_smul];exact ⟨[],rfl,rfl⟩
    rw [one_smul];exact m

omit [NeZero r] in
lemma contains_plus (l : W r) : plus l ≤ balanced l := by
  apply plus_le
  · intro s w t p ne
    refine ⟨[⟨s,w,t,p⟩],by simp [Cut.first],?_⟩
    have n : ¬(s=[] ∧ t=[]) := by tauto
    simp [Cut.full,n]
  intro w p
  exact ⟨[⟨[],w,[],by simpa⟩,⟨[],l,[],by simp⟩],
    by simp [Cut.first,full_row],by simp only [List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,add_zero,Cut.full,two]⟩

omit [NeZero r] in
theorem odd_cuts (nd : l.Nodup) (len : 4 ≤ l.length) (res : l.length%4=2) :
    ∃ a : List (Cut l), (a.map Cut.first).sum=0 ∧ (a.map Cut.full).sum=1 := by
  obtain ⟨a,h,g⟩ := contains_plus l (cube_zero_three nd len res)
  refine ⟨⟨[],l,[],by simp⟩::a,?_,?_⟩
  · rw [List.map_cons,List.sum_cons,h,Cut.first,full_row,two]
  rw [List.map_cons,List.sum_cons,g,add_zero];rfl

theorem norm_rows (a : List (Cut l)) (avoid : (0 : Fin r) ∉ l) :
    ((a.flatMap Cut.lift).map col).prod = 1 := by
  induction a with
  | nil => rfl
  | cons b a ih =>
    rw [List.flatMap_cons,List.map_append,List.prod_append,ih,mul_one]
    exact projected _ avoid _ _ _

end
end Br4.Face.Root
