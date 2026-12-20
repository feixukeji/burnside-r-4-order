import BlockCertificate
import FourActors

namespace Br4.Block
open Symbol Marks
variable {I D : Type*} [DecidableEq I] [CommGroup D]
variable {x y z : I} {w : List I} {f : Marks.E I D}
set_option maxHeartbeats 800000

def Apart (x y : I) (w : List I) := ∀ i ∈ w, i ≠ x ∧ i ≠ y
def code (x y z : I) (w : List I) : Symbol → List I
  | X => [x]
  | Y => [y]
  | Z => [z]
  | A => w

structure Gate (x y : I) (f : Marks.E I D) : Prop where
  swap : ∀ l, f.val (l.map (Equiv.swap x y)) = f.val l
  zero : ∀ s t, f.val (s++x::y::t) = 1
  one : ∀ s z t, f.val (s++x::z::y::t) = 1

lemma Apart.fixed (h : Apart x y w) : w.map (Equiv.swap x y) = w := by
  refine (List.map_congr_left (g:=id) ?_).trans (List.map_id _)
  intro i hi
  exact Equiv.swap_apply_of_ne_of_ne (h i hi).1 (h i hi).2

omit [DecidableEq I] in
lemma choices_map {b : Symbol → List I} (p : I → I)
    (h : ∀ i, b (flip i) = (b i).map p) (s : W) :
    choices b (s.map flip) = (choices b s).map (List.map p) := by
  induction s with
  | nil => rfl
  | cons i s ih => rw [List.map_cons,choices,choices,ih,h,subs_map,concat_map]

lemma symmetry (g : Gate x y f) (h : Apart x y w) (a : z ≠ x) (b : z ≠ y) (s : W) :
    read (code x y z w) f (s.map flip) = read (code x y z w) f s := by
  have eq (i : Symbol) : code x y z w (flip i) = (code x y z w i).map (Equiv.swap x y) := by
    cases i <;> simp [flip,code,Equiv.swap_apply_of_ne_of_ne a b,h.fixed]
  rw [read_eq,read_eq,choices_map _ eq,List.map_map]
  exact congrArg List.prod (List.map_congr_left (fun v _ => g.swap v))

lemma repeat_zero (b : Symbol → List I) (f : Marks.E I D) {i : Symbol} (hi : b i = [z])
    {s : W} (h : 1 < s.count i) : read b f s = 1 := by
  obtain ⟨p,q,r,rfl⟩ := Forms.extract_two i s h
  rw [read_eq]
  apply List.prod_eq_one
  intro a ha
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ha
  obtain ⟨v,_,u,hu,rfl⟩ := split_choice b hl
  obtain ⟨t,ht,rfl⟩ := simple_choice b hi hu
  obtain ⟨j,_,k,hk,rfl⟩ := split_choice b ht
  obtain ⟨_,_,rfl⟩ := simple_choice b hi hk
  apply f.property.2.1
  intro nd
  exact (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1 (List.mem_append_right _ List.mem_cons_self)

lemma triple_zero (b : Symbol → List I) (f : Marks.E I D) (s t : W) :
    read b f (s++[A,A,A]++t) = 1 := by
  rw [read,run_append,run_append]
  simp only [run_cons]
  change atWord [] (run b t (diff (b A) (diff (b A) (diff (b A) (run b s f))))) = 1
  rw [operator_cube,map_one,map_one]

lemma near_zero (g : Gate x y f) (w : List I) (z : I) (s t : W) :
    read (code x y z w) f (s++[X,Y]++t) = 1 := by
  rw [read_eq]
  apply List.prod_eq_one
  intro a ha
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ha
  rw [List.append_assoc] at hl
  obtain ⟨p,_,q,hq,rfl⟩ := split_choice _ hl
  simp only [List.cons_append,List.nil_append] at hq
  obtain ⟨v,hv,rfl⟩ := simple_choice _ (i:=X) (x:=x) rfl hq
  obtain ⟨_,_,rfl⟩ := simple_choice _ (i:=Y) (x:=y) rfl hv
  exact g.zero _ _

lemma gap_zero (g : Gate x y f) (w : List I) (z : I) (s t : W) :
    read (code x y z w) f (s++[X,Z,Y]++t) = 1 := by
  rw [read_eq]
  apply List.prod_eq_one
  intro a ha
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ha
  rw [List.append_assoc] at hl
  obtain ⟨p,_,q,hq,rfl⟩ := split_choice _ hl
  simp only [List.cons_append,List.nil_append] at hq
  obtain ⟨v,hv,rfl⟩ := simple_choice _ (i:=X) (x:=x) rfl hq
  obtain ⟨u,hu,rfl⟩ := simple_choice _ (i:=Z) (x:=z) rfl hv
  obtain ⟨_,_,rfl⟩ := simple_choice _ (i:=Y) (x:=y) rfl hu
  exact g.one _ _ _

theorem discarded (g : Gate x y f) (h : Apart x y w) (a : z ≠ x) (b : z ≠ y) (s : W)
    (hs : bad s = true) : read (code x y z w) f s = 1 := by
  rcases Bool.or_eq_true_iff.mp hs with p|p
  · obtain ⟨i,hi,k⟩ := List.any_eq_true.mp p
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl
    · exact repeat_zero _ f (z:=x) rfl (of_decide_eq_true k)
    · exact repeat_zero _ f (z:=y) rfl (of_decide_eq_true k)
    · exact repeat_zero _ f (z:=z) rfl (of_decide_eq_true k)
  · obtain ⟨l,hl,m⟩ := List.any_eq_true.mp p
    obtain ⟨v,t,rfl⟩ := (of_decide_eq_true m : l <:+: s)
    simp only [forbidden,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl|rfl|rfl
    · exact triple_zero _ _ _ _
    · exact near_zero g _ _ _ _
    · rw [←symmetry g h a b,List.map_append,List.map_append]
      exact near_zero g _ _ _ _
    · exact gap_zero g _ _ _ _
    · rw [←symmetry g h a b,List.map_append,List.map_append]
      exact gap_zero g _ _ _ _

end Br4.Block
