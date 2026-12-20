import EndTest

namespace Br4.EndTest
open Scalar Block
variable {I D : Type*} [DecidableEq I] [CommGroup D]
variable {x y : I} {s w t l : List I} {f : Marks.E I D}
set_option maxHeartbeats 800000

lemma count_none (a : State) (n : ℕ) : (shape (List.replicate n none)).foldl step a =
    if n=0 then a else step a false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ',shape,List.map_append,List.foldl_append,List.map_singleton,
      List.foldl_cons,List.foldl_nil,if_neg (Nat.succ_ne_zero _)]
    unfold shape at ih
    rw [ih]
    split
    · rfl
    · obtain ⟨k,b,c⟩ := a
      simp only [Option.isSome_none,step];split <;> simp [*]

lemma select_none (a : Apart x y s) : s.map (mark x y) = List.replicate s.length none := by
  rw [←List.map_const']
  apply List.map_congr_left
  intro i hi
  simp [mark,(a _ hi).1,(a _ hi).2]

lemma flags_none (n : ℕ) : flags (List.replicate n none) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [flags]

lemma calculated (i j k : ℕ) :
    score (List.replicate i none ++ some true ::
      (List.replicate j none ++ some true :: List.replicate k none)) =
      if i=0 ∧ k=0 then 1 else 0 := by
  let N := fun n => List.replicate n (none:Color)
  have two : occ (N i ++ some true :: (N j ++ some true :: N k)) = 2 := by
    have g (n) : (N n).filterMap id = [] := flags_none _
    simp [occ,flags,g]
  have app (l r : Scalar.W) (a : State) : (shape (l++r)).foldl step a =
      (shape r).foldl step ((shape l).foldl step a) := by
    simp [shape]
  have cons (l : Scalar.W) (a : State) : (shape (some true::l)).foldl step a =
      (shape l).foldl step (step a true) := rfl
  rw [score,if_pos two,app,cons,app,cons,count_none,count_none,count_none]
  split_ifs <;> first | rfl | tauto

lemma exact_test (nd : (s++x::(w++y::t)).Nodup) :
    test x y (s++x::(w++y::t)) =
    if s=[] ∧ t=[] then Multiplicative.ofAdd (1:F) else 1 := by
  obtain ⟨a,b,c⟩ := avoid nd
  rw [test,List.map_append,List.map_cons,List.map_append,List.map_cons,select_none a,select_none b,
    select_none c,show mark x y x=some true by simp [mark],show mark x y y=some true by simp [mark],
    calculated]
  simp only [List.length_eq_zero_iff]
  split <;> rfl

lemma swap_test (x y : I) (l : List I) : test x y (l.map (Equiv.swap x y)) = test x y l := by
  have same : mark x y ∘ Equiv.swap x y = mark x y := by
    funext i
    by_cases a : i=x
    · subst i;simp [mark]
    by_cases b : i=y
    · subst i;simp [mark]
    rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne a b]
  rw [test,List.map_map,same];rfl

lemma swap_perm (nd : l.Nodup) (hx : x ∈ l) (hy : y ∈ l) :
    (l.map (Equiv.swap x y)).Perm l := by
  have same (i : I) (h : i ∈ l) : Equiv.swap x y i ∈ l := by
    by_cases a : i=x
    · subst i;simpa
    by_cases b : i=y
    · subst i;simpa
    rw [Equiv.swap_apply_of_ne_of_ne a b];exact h
  apply (List.perm_ext_iff_of_nodup (nd.map (Equiv.swap x y).injective) nd).mpr
  intro i
  rw [List.mem_map]
  exact ⟨by rintro ⟨j,h,rfl⟩;exact same _ h,
    fun h => ⟨_,same i h,Equiv.swap_apply_self _ _ _⟩⟩

lemma classify (g : Gate x y f) (nd : l.Nodup) (hx : x ∈ l) (hy : y ∈ l) (ne : x ≠ y)
    (middle : List I) (order : (x::y::middle).Perm l) :
    f.val l = if test x y l = 1 then 1 else f.val (x::middle++[y]) := by
  have main (s w t : List I) (m : (s++x::(w++y::t)).Perm l) :
      f.val (s++x::(w++y::t)) =
        if test x y (s++x::(w++y::t)) = 1 then 1 else f.val (x::middle++[y]) := by
    rw [exact_test (m.nodup_iff.mpr nd)]
    by_cases h : s=[] ∧ t=[]
    · obtain ⟨rfl,rfl⟩ := h
      have p : w.Perm middle :=
        ((((List.perm_append_singleton y w).cons x).symm.trans m).trans order.symm).cons_inv.cons_inv
      rw [if_pos (show ([]:List I)=[] ∧ ([]:List I)=[] from ⟨rfl,rfl⟩),if_neg (show Multiplicative.ofAdd (1:F) ≠ 1 by decide)]
      exact endpoints g p
    · rw [if_neg h,if_pos rfl]
      exact outside g (not_and_or.mp h)
  obtain ⟨s,v,e⟩ := List.mem_iff_append.mp hx
  rw [e,List.mem_append,List.mem_cons] at hy
  rcases hy with h|(h|h)
  · obtain ⟨p,t,rfl⟩ := List.mem_iff_append.mp h
    have eq : l.map (Equiv.swap x y) = p.map (Equiv.swap x y) ++ x::
        (t.map (Equiv.swap x y) ++ y::v.map (Equiv.swap x y)) := by simp [e]
    have mem : y ∈ l := by simp [e]
    have a := swap_perm nd hx mem
    rw [eq] at a
    have z := main _ _ _ a
    rw [←eq,g.swap,swap_test] at z
    exact z
  · exact (ne h.symm).elim
  · obtain ⟨p,t,rfl⟩ := List.mem_iff_append.mp h
    rw [e]
    exact main _ _ _ (by rw [e])

end Br4.EndTest
