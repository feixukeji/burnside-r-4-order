import SeedInvisible

/-! Positive subword expansions of the two mixed commutators, first
with independent letters in the unsquared group. -/
namespace Br4.Cyclic
open Burnside LV Face.Root
noncomputable section
variable {r : ℕ} [NeZero r] {l w : W r} {i b : Fin r}
set_option maxHeartbeats 1400000

def cols (a b c d e : W r) :=
  Marks.concat (Marks.concat (Marks.concat (Marks.concat (Marks.subs a) (Marks.subs b))
    (Marks.subs c)) (Marks.subs d)) (Marks.subs e)

def lists (i b : Fin r) (w : W r) := cols [i] w [b] w w ++ cols w [b] [i] w w

omit [NeZero r] in
lemma cols_poly (a b c d e : W r) :
    LV.total (cols a b c d e) = inc a⊙inc b⊙inc c⊙inc d⊙inc e := by
  simp only [cols,total_concat];rfl

omit [NeZero r] in
lemma lists_poly (i b : Fin r) (w : W r) : LV.total (lists i b w)=poly i b w := by
  rw [lists,show ∀ s t : List (W r), LV.total (s++t)=LV.total s + LV.total t by
    intros;simp [LV.total],cols_poly,cols_poly,inc_one,inc_one]
  rfl

omit [NeZero r] in
lemma cols_support (a b c d e : W r) (m : l∈cols a b c d e) :
    l ⊆ a++b++c++d++e := by
  have p {v t : W r} {L K : List (W r)} (P : ∀ u∈L, u ⊆ v) (Q : ∀ u∈K, u ⊆ t) :
      ∀ z ∈ Marks.concat L K, z ⊆ v++t := by
    intro z h
    obtain ⟨u,k,g⟩ := List.mem_flatMap.mp h
    obtain ⟨y,u',rfl⟩ := List.mem_map.mp g
    intro j h
    exact List.mem_append.mpr ((List.mem_append.mp h).imp (fun e => P _ k e) (fun e => Q _ u' e))
  have q (w : W r) : ∀ u∈Marks.subs w, u ⊆ w := fun _ k => Marks.subs_subset k
  exact p (p (p (p (q _) (q _)) (q _)) (q _)) (q _) l m

omit [NeZero r] in
lemma lists_support (m : l∈lists i b w) : l ⊆ i::b::w := by
  intro j h
  rcases List.mem_append.mp m with k|k
  · have a := cols_support [i] w [b] w w k h
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil] at a ⊢;tauto
  have a := cols_support w [b] [i] w w k h
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil] at a ⊢;tauto

def basic (l b i a : B r) :=
  Marks.act id l [i,a,b,a,a] * Marks.act id l [a,b,i,a,a]

lemma cols_eval (a b c d e : W r) :
    ((cols a b c d e).map col).prod =
      Marks.act id (y (0:Fin r)) [(a.map y).prod,(b.map y).prod,(c.map y).prod,
        (d.map y).prod,(e.map y).prod] := by
  change Marks.combine y (y 0) (cols a b c d e)=_
  have g : y (0:Fin r) ∈ N r := member []
  rw [cols,Marks.join elementary g,Marks.join elementary g,Marks.join elementary g,
    Marks.join elementary g,←Marks.expansion];rfl

lemma basic_eval (i b : Fin r) (w : W r) :
    π (basic Face.Root.root (x b) (x i) (w.map x).prod) = ((lists i b w).map col).prod := by
  rw [lists,List.map_append,List.prod_append,cols_eval,cols_eval]
  simp only [basic,Marks.act,List.foldl_cons,List.foldl_nil,id_eq,map_mul,br_map,
    map_list_prod,List.map_map,List.map_singleton,List.prod_singleton]
  rfl

def remove (l : W r) (g : B r) :=
  l.foldl (fun x i => x*(Br4.erase r i.val x)⁻¹) g

lemma remove_actor (L : List (W r)) {g : B r} (h : π g=(L.map col).prod)
    (s : W r) (avoid : (0:Fin r)∉s) :
    π (remove s g) = ((L.filter fun w => s.all (fun j => w.contains j)).map col).prod := by
  induction s generalizing L g with
  | nil => simpa [remove] using h
  | cons i s ih =>
    have hi : (0:Fin r) ≠ i ∧ (0:Fin r)∉s := by simpa using avoid
    have fixed := (del_at i 0).trans (if_neg hi.1)
    have a := Marks.sieve elementary (delete i) col member
      (fun w => w.contains i) (fun w => by
        simpa [Face.Root.col] using Marks.act_deleted y (delete i) i (y 0) fixed (del_at i) w) L
    have k : π (g*(Br4.erase r i.val g)⁻¹)=((L.filter (fun w => w.contains i)).map col).prod := by
      rw [map_mul,map_inv,show π (Br4.erase r i.val g)=delete i (π g) from rfl,h]
      exact mul_inv_eq_of_eq_mul a
    simpa only [remove,List.foldl_cons,List.filter_filter,List.all_cons,Bool.and_comm] using ih _ k hi.2

end
end Br4.Cyclic
