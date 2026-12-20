import ListJacobi
import ListLower

namespace Br4.Lists
open Burnside Subgroup
abbrev Free7 := Burnside.B 7
def y (j : Letter) : Free7 := x (label 6 j)
def root : Free7 := x (Fin.last 6)

def inputsList (r : ℕ) : (i : ℕ) → Inputs r i → List (Fin r)
  | 0 => fun a => [a]
  | i+1 => fun t : Inputs r i × Fin r => inputsList r i t.1 ++ [t.2]

lemma inputs_len (r i : ℕ) (z : Inputs r i) : (inputsList r i z).length = i+1 := by
  induction i with
  | zero => rfl
  | succ i ih => simp [inputsList,ih]

lemma inputs_mem (r i : ℕ) (z : Inputs r i) (j : Fin r) :
    j.val ∈ letters r i z ↔ j ∈ inputsList r i z := by
  induction i with
  | zero => simp [letters,inputsList,Fin.ext_iff]
  | succ i ih => simp [letters,inputsList,ih,Fin.ext_iff,or_comm]

def evalList {r : ℕ} : List (Fin r) → B r
  | [] => 1
  | a::l => (l.map x).foldl bracket (x a)

lemma evalList_append {r : ℕ} (l : List (Fin r)) (h : l ≠ []) (j : Fin r) :
    evalList (l++[j]) = bracket (evalList l) (x j) := by
  cases l with
  | nil => contradiction
  | cons a l => simp [evalList,List.foldl_append]

lemma list_spec (r i : ℕ) (z : Inputs r i) : evalList (inputsList r i z) = word r i z := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [inputsList,evalList_append,ih,word]
    intro h
    have g := inputs_len r i z.1
    rw [h,List.length_nil] at g
    omega

def unlabel (j : Fin 7) : Letter := ⟨j.val%6,by omega⟩

lemma unlabel_eq {l : List (Fin 7)} (h : Fin.last 6 ∉ l) :
    (l.map unlabel).map (label 6) = l := by
  rw [List.map_map]
  have eq : (l.map (label 6 ∘ unlabel)) = l.map id := by
    apply List.map_congr_left
    intro j hj
    have ne : j ≠ Fin.last 6 := fun e => h (e ▸ hj)
    have lt : j.val < 6 := by have : (Fin.last 6).val = 6 := rfl; omega
    apply Fin.ext
    change (j.val%6)%7 = j.val
    rw [Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt j.isLt]
  simpa only [List.map_id_fun,id_eq] using eq

lemma shape7 (z : Inputs 7 6) (hz : Finset.range 7 ⊆ letters 7 6 z) :
    ∃ a b : W, (a++b).Perm six ∧
      inputsList 7 6 z = a.map (label 6) ++ (Fin.last 6 :: b.map (label 6)) := by
  have contains (j : Fin 7) : j ∈ inputsList 7 6 z :=
    (inputs_mem _ _ _ _).mp (hz (Finset.mem_range.mpr j.isLt))
  obtain ⟨a,b,e⟩ := List.mem_iff_append.mp (contains (Fin.last 6))
  have base : (Fin.last 6 :: six.map (label 6)).Nodup := by decide
  have p : (inputsList 7 6 z).Perm (Fin.last 6 :: six.map (label 6)) := by
    apply List.Perm.symm
    apply (base.subperm (fun j _ => contains j)).perm_of_length_le
    rw [inputs_len]; decide
  rw [e] at p
  have p' : (a++b).Perm (six.map (label 6)) := (List.perm_middle.symm.trans p).cons_inv
  have avoid : Fin.last 6 ∉ a++b := by
    rw [p'.mem_iff]
    decide
  have h := p'.map unlabel
  rw [List.map_append,List.map_map,show six.map (unlabel ∘ label 6) = six by decide] at h
  refine ⟨_,_,h,?_⟩
  rw [unlabel_eq (l:=a) (fun ha => avoid (List.mem_append_left _ ha)),
      unlabel_eq (l:=b) (fun hb => avoid (List.mem_append_right _ hb)),e]

lemma rooted (S : Subgroup Free7) (deep : L Free7 7 ≤ S)
    (span : ∀ w ∈ six.permutations, combAt 6 w ∈ S)
    (z : Inputs 7 6) (hz : Finset.range 7 ⊆ letters 7 6 z) :
    word 7 6 z ∈ S := by
  obtain ⟨a,b,p,shape⟩ := shape7 z hz
  rw [←list_spec,shape]
  cases a with
  | nil =>
    have t := span b (List.mem_permutations.mpr p)
    simpa only [List.map_nil,List.nil_append,evalList,List.map_map,List.foldl_map,
      combAt,comb,Function.comp_def] using t
  | cons j a =>
    have len : a.length+b.length=5 := by
      have t := p.length_eq
      rw [List.length_append,List.length_cons,show six.length=6 by rfl] at t
      omega
    have ha : comb y (y j) a ∈ L Free7 a.length := by
      simpa using comb_mem y a (all_zero (y j))
    have h : comb y (bracket root (comb y (y j) a)) b ∈ S := by
      apply expand_right (law 7) y j a b (all_zero root)
      · simpa only [zero_add,len] using deep
      · intro w hw
        exact span _ (List.mem_permutations.mpr ((hw.append_right b).trans p))
    have t := comb_congr y b (swap_at (law 7) (all_zero root) ha).symm
    have le : L Free7 (0+a.length+2+b.length) ≤ S := by
      rw [show 0+a.length+2+b.length=7 by omega]
      exact deep
    have goal := transport le t h
    simpa only [List.map_cons,List.cons_append,evalList,List.map_append,List.foldl_append,
      List.foldl_cons,List.map_map,List.foldl_map,comb,y,root,Function.comp_def] using goal

end Br4.Lists
