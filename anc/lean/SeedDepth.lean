import FaceRoot
import OneMore

/-! Count occurrences of a chosen set of letters without assigning
positive weight to the other letters. Work before taking a layer. -/
namespace Br4.Cyclic
open Burnside Finset Subgroup
variable {r k m n : ℕ} {S U : Finset (Fin r)} {a b : B r}
set_option maxHeartbeats 1100000

inductive Tree (r : ℕ)
  | leaf (i : Fin r)
  | node (s t : Tree r)

def Tree.word : Tree r → List (Fin r)
  | .leaf i => [i]
  | .node s t => s.word ++ t.word

def Tree.eval : Tree r → B r
  | .leaf i => x i
  | .node s t => bracket s.eval t.eval

def Tree.cost (S : Finset (Fin r)) (t : Tree r) :=
  (t.word.filter (fun i => decide (i∈S))).length

lemma Tree.node_cost (S : Finset (Fin r)) (t u : Tree r) :
    cost S (.node t u) = cost S t + cost S u := by
  simp [cost,word]

lemma Tree.exact_support (t : Tree r) : Marks.Exact t.word.toFinset t.eval := by
  induction t with
  | leaf i => simpa [word,eval] using Marks.gen i
  | node s t p q =>
    rw [word,List.toFinset_append,eval];exact p.br q

def raw (S U : Finset (Fin r)) (n : ℕ) : Set (B r) :=
  {g | ∃ t : Tree r, n ≤ t.cost S ∧ U ⊆ t.word.toFinset ∧ g=t.eval}
def depth (S U : Finset (Fin r)) (n : ℕ) := closure (raw S U n)
abbrev step (S : Finset (Fin r)) (n : ℕ) := depth S ∅ n

instance normal (S U : Finset (Fin r)) (n : ℕ) : (depth S U n).Normal := by
  apply Face.Root.normal_from_letters
  rintro _ ⟨t,b,h,rfl⟩ j
  refine Subgroup.subset_closure ⟨.node t (.leaf j),?_,?_,rfl⟩
  · rw [Tree.node_cost];omega
  rw [Tree.word,List.toFinset_append]
  exact h.trans subset_union_left

lemma leaf {i : Fin r} (h : i∈S) : x i ∈ step S 1 :=
  subset_closure ⟨.leaf i,by simp [Tree.cost,Tree.word,h],empty_subset _,rfl⟩

lemma descend (h : k ≤ m) : step S m ≤ step S k := by
  apply Subgroup.closure_mono
  rintro _ ⟨t,d,b,rfl⟩
  exact ⟨t,h.trans d,b,rfl⟩

lemma adds (ha : a∈step S m) (hb : b∈step S n) : bracket a b ∈ step S (m+n) := by
  let f := QuotientGroup.mk' (step S (m+n))
  rw [←QuotientGroup.ker_mk' (step S (m+n)),MonoidHom.mem_ker,br_map,br_one]
  change Commute (f a) (f b)
  induction ha using closure_induction with
  | mem a ha =>
    obtain ⟨s,d,_,rfl⟩ := ha
    induction hb using closure_induction with
    | mem b hb =>
      obtain ⟨t,e,_,rfl⟩ := hb
      rw [←br_one,←br_map,←MonoidHom.mem_ker]
      unfold f;rw [QuotientGroup.ker_mk']
      exact subset_closure ⟨.node s t,by rw [Tree.node_cost];omega,empty_subset _,rfl⟩
    | one => simp
    | inv _ _ h => rw [map_inv];exact h.inv_right
    | mul _ _ _ _ h k => rw [map_mul];exact h.mul_right k
  | one => simp
  | inv _ _ h => rw [map_inv];exact h.inv_left
  | mul _ _ _ _ h k => rw [map_mul];exact h.mul_left k

lemma erase_stable (j : ℕ) (h : a ∈ step S k) : Br4.erase r j a ∈ step S k := by
  by_cases lt : j < r
  · have le : step S k ≤ (step S k).comap (Br4.erase r j) := by
      rw [step,depth,closure_le]
      rintro g ⟨t,d,w,rfl⟩
      rw [SetLike.mem_coe,mem_comap,t.exact_support ⟨j,lt⟩]
      split
      · exact one_mem _
      exact subset_closure ⟨_,d,w,rfl⟩
    exact le h
  have e : Br4.erase r j=MonoidHom.id _ := by
    apply by_generators;intro i
    simp [Br4.erase,show i.val ≠ j by omega]
  rw [e];exact h

lemma full_depth (h : a∈step S k) (m : a∈joint r) : a∈depth S univ k := by
  suffices p : ∀ U, a∈depth S U k from p _
  intro U
  induction U using Finset.induction_on with
  | empty => exact h
  | insert i U _ ih =>
    let f := QuotientGroup.mk' (depth S (insert i U) k)
    have u : depth S U k ≤ f.eqLocus (f.comp (Br4.erase r i.val)) := by
      rw [depth,closure_le]
      rintro _ ⟨t,d,b,rfl⟩
      change f t.eval = f (Br4.erase r i.val t.eval)
      rw [t.exact_support]
      split
      · rename_i p
        rw [map_one,←MonoidHom.mem_ker,QuotientGroup.ker_mk']
        exact subset_closure ⟨_,d,insert_subset p b,rfl⟩
      rfl
    have v : f a=f (Br4.erase r i.val a) := u ih
    rw [m _ i.isLt,map_one,←MonoidHom.mem_ker,QuotientGroup.ker_mk'] at v
    exact v

lemma extracted (h : a∈step S k) (n : ℕ) : NextMark.extract r n a∈step S k := by
  induction n with
  | zero => exact h
  | succ i ih => exact mul_mem ih (inv_mem (erase_stable i ih))

def project (S : Finset (Fin r)) := QuotientGroup.mk' (step S 5)

lemma project_mul (ha : a∈step S 3) (hb : b∈step S 3) (n : ℕ) :
    project S (NextMark.extract r n (a*b)) =
      project S (NextMark.extract r n a) * project S (NextMark.extract r n b) := by
  induction n with
  | zero => exact map_mul _ _ _
  | succ n ih =>
    let e := Br4.erase r n
    let E := QuotientGroup.map (step S 5) (step S 5) e (fun _ h => erase_stable n h)
    have eq : project S (e (NextMark.extract r n (a*b))) =
        project S (e (NextMark.extract r n a)) * project S (e (NextMark.extract r n b)) :=
      (congrArg E ih).trans (map_mul E _ _)
    have com (u v : B r) (g : u ∈ step S 3) (d : v ∈ step S 3) :
        Commute (project S u) (project S v) := by
      rw [←br_one,←br_map,←MonoidHom.mem_ker,project,QuotientGroup.ker_mk']
      exact descend (by decide : 5 ≤ 3+3) (adds g d)
    have c := com _ _ (extracted hb n) (erase_stable n (extracted ha n))
    have t := com _ _ (erase_stable n (extracted hb n)) (erase_stable n (extracted ha n))
    rw [NextMark.extract,NextMark.extract,NextMark.extract,map_mul,map_inv,map_mul,
        map_inv,map_mul,map_inv,ih,eq,mul_inv_rev]
    unfold e
    rw [t.inv_left.inv_right.eq]
    simp only [mul_assoc,c.inv_right.left_comm]

end Br4.Cyclic
