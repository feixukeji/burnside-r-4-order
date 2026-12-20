import BlockNorm

namespace Br4.Block
open Symbol
variable {I D : Type*} [DecidableEq I] [CommGroup D]
variable (b : Symbol → List I) (f : Marks.E I D)
set_option maxHeartbeats 800000

lemma toggle_prod (g : W → D) (two : ∀ w, g w * g w=1) (l : Row) (w : W) :
    ((toggle l w).map g).prod = (l.map g).prod * g w := by
  rw [toggle]
  split
  · rename_i h
    have a := ((List.perm_cons_erase h).map g).prod_eq
    rw [a,List.map_cons,List.prod_cons,mul_right_comm,two,one_mul]
  · rw [List.map_cons,List.prod_cons,mul_comm]

lemma fold_prod (g : W → D) (two : ∀ w, g w * g w=1) (l v : Row) :
    ((l.foldl toggle v).map g).prod = (v.map g).prod * (l.map g).prod := by
  induction l generalizing v with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons,ih,toggle_prod _ two,List.map_cons,List.prod_cons,mul_assoc]

lemma reduce_prod (g : W → D) (zero : ∀ w, bad w = true → g w = 1)
    (sym : ∀ w, g (w.map flip) = g w) (l : Row) :
    ((l.filterMap reduce).map g).prod = (l.map g).prod := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    rw [List.map_cons,List.prod_cons,List.filterMap_cons]
    by_cases a : bad w = true
    · rw [zero w a,one_mul,show reduce w = none by simp [reduce,a]]
      exact ih
    by_cases h : w.idxOf Y < w.idxOf X
    · simp only [show reduce w = some (w.map flip) by simp [reduce,a,h],
        List.map_cons,List.prod_cons,sym,ih]
    · simp only [show reduce w = some w by simp [reduce,a,h],List.map_cons,List.prod_cons,ih]

lemma seq_zero (seq : List Cut) : ((seq.flatMap terms).map (read b f)).prod = 1 := by
  induction seq with
  | nil => rfl
  | cons p seq ih =>
    rw [List.flatMap_cons,List.map_append,List.prod_append,ih,mul_one]
    unfold terms
    rw [List.map_map]
    exact relation b f _ _ _

theorem checked_zero (zero : ∀ w, bad w = true → read b f w = 1)
    (sym : ∀ w, read b f (w.map flip) = read b f w)
    (seq : List Cut) (w : W) (cert : check seq w = true) : read b f w = 1 := by
  have nil := List.isEmpty_iff.mp cert
  have h := fold_prod (read b f) (read_two b f) ((w::seq.flatMap terms).filterMap reduce) []
  rw [nil,reduce_prod _ zero sym,List.map_cons,List.prod_cons,seq_zero,List.map_nil,
    List.prod_nil,one_mul,mul_one] at h
  exact h.symm

def choices (b : Symbol → List I) : W → List (List I)
  | [] => [[]]
  | i::l => Marks.concat (Marks.subs (b i)) (choices b l)

lemma run_choices (w : W) : run b w f = Marks.multiple (choices b w) f := by
  induction w generalizing f with
  | nil =>
    change f = Marks.shift [] f * 1
    rw [mul_one];rfl
  | cons i l ih =>
    rw [run_cons,ih,choices,←Marks.multiple_concat]
    rfl

lemma read_eq (w : W) : read b f w = ((choices b w).map f.val).prod := by
  rw [read,run_choices]
  change Marks.atWord [] (((choices b w).map (fun l => Marks.shift l f)).prod) = _
  rw [map_list_prod,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro z _
  change f.val (z++[]) = f.val z
  rw [List.append_nil]

omit [DecidableEq I] in
lemma split_choice {a c : W} {z : List I} (h : z ∈ choices b (a++c)) :
    ∃ s ∈ choices b a, ∃ t ∈ choices b c, z=s++t := by
  induction a generalizing z with
  | nil => exact ⟨[],List.mem_singleton_self _,_,h,rfl⟩
  | cons i a ih =>
    rw [List.cons_append,choices,Marks.concat] at h
    obtain ⟨l,hl,hq⟩ := List.mem_flatMap.mp h
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hq
    obtain ⟨s,hs,t,ht,rfl⟩ := ih hu
    exact ⟨l++s,List.mem_flatMap.mpr ⟨l,hl,List.mem_map.mpr ⟨s,hs,rfl⟩⟩,t,ht,
      (List.append_assoc _ _ _).symm⟩

omit [DecidableEq I] in
lemma simple_choice {i : Symbol} {x : I} (h : b i = [x]) {w : W} {z : List I}
    (hz : z ∈ choices b (i::w)) : ∃ t ∈ choices b w, z=x::t := by
  simp only [choices,h,Marks.subs,List.map_nil,List.nil_append,List.append_nil,Marks.concat,
    List.flatMap_cons,List.flatMap_nil,List.singleton_append] at hz
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hz
  exact ⟨l,hl,rfl⟩

end Br4.Block
