import ListPaths

/-! Identifying the two-actor end test with a path reading. -/
namespace Br4.LV
open Submodule Plane
noncomputable section
variable {I : Type} [DecidableEq I] {x y z : I} {l s t w : List I} {u : V I}
set_option maxHeartbeats 1100000

lemma TwoNew.diff_col (h : TwoNew x y l) (m : u ∈ words (x::y::l)) :
    col (x::y::l) (diff x y u) = h.fresh.D (col _ u) := by
  refine induction (p:=fun v => col (x::y::l) (diff x y v) = h.fresh.D (col _ v)) m ?_ ?_ ?_
  · simp
  · intro w _;rw [diff_wt,col_add,col_wt,col_wt,Fresh.apply_D,Fresh.tau_col]
  · intro v z _ _ a b;rw [map_add,col_add,col_add,a,b,map_mul]

lemma TwoNew.score (h : TwoNew x y l) (q : w.Perm (x::y::l)) :
    h.fresh.ends (column (x::y::l) w) = EndTest.test x y w := by
  have run (a b c : List I) (p : (a++x::(b++y::c)).Perm (x::y::l)) :
      h.fresh.ends (column _ (a++x::(b++y::c))) = EndTest.test x y (a++x::(b++y::c)) := by
    have k := p.nodup_iff.mpr h.clean
    have z : (a++(b++c)).Perm l := by
      have v : (x::(a++(b++y::c))).Perm (x::y::l) := List.perm_middle.symm.trans p
      have e := v.cons_inv
      rw [←List.append_assoc] at e
      rw [←List.append_assoc]
      exact (List.perm_middle.symm.trans e).cons_inv
    rw [h.fresh.ends_col,EndTest.exact_test k]
    cases a with
    | cons i a =>
      rw [List.cons_append,h.fresh.fail_first (z.mem_iff.mp (by simp)),ofAdd_zero]
      simp
    | nil =>
      induction c using List.reverseRecOn with
      | nil =>
        simp only [List.nil_append,List.append_nil] at z
        simp only [List.nil_append,and_self,if_true]
        exact congrArg Multiplicative.ofAdd (h.fresh.live z)
      | append_singleton c i _ =>
        have off : i ∈ l := z.mem_iff.mp (by simp)
        have v := h.fresh.fail_last off (x::(b++y::c))
        rw [if_neg (by simp)]
        exact congrArg Multiplicative.ofAdd (by simpa using v)
  have p := h.pair.order q
  obtain ⟨a,b,r⟩ := List.mem_iff_append.mp p.left
  have g := p.right
  rw [r,List.mem_append,List.mem_cons] at g
  rcases g with e|(e|e)
  · obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp e
    have z := h.pair.reorder q
    have same : w.map (Equiv.swap x y) = s.map (Equiv.swap x y) ++ x::
      (t.map (Equiv.swap x y) ++ y::b.map (Equiv.swap x y)) := by simp [r]
    rw [same] at z
    have m := run _ _ _ z
    rw [←same,EndTest.swap_test] at m
    have n := MonoidHom.mem_ker.mp (h.fresh.ends_D (word_of q))
    rw [MonoidHom.comp_apply,Fresh.apply_D,Fresh.tau_col,map_mul] at n
    exact (mul_right_cancel (n.trans ((show ∀ b : Bit, b*b=1 by decide) _).symm)).trans m
  · exact (h.pair.ne e.symm).elim
  · obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp e
    rw [r];exact run _ _ _ (by rw [r] at q;exact q)

lemma TwoNew.end_col (h : TwoNew x y l) (m : u ∈ words (x::y::l)) :
    h.fresh.ends (col _ u) = Multiplicative.ofAdd (ends x y u) := by
  refine induction (p:=fun v => h.fresh.ends (col _ v) = Multiplicative.ofAdd (ends x y v)) m ?_ ?_ ?_
  · simp
  · intro w q;rw [col_wt,h.score q,ends_wt];rfl
  · intro v z _ _ a b;rw [col_add,map_mul,map_add,a,b,ofAdd_add]

theorem Pair.end_zero (p : Pair x y l) (m : u ∈ Q l) : ends x y u = 0 := by
  obtain ⟨w,q,_⟩ := p.expose
  rw [←Q_perm q,mem_col] at m
  have h : TwoNew x y w := ⟨q.nodup_iff.mpr p.nd⟩
  have e := h.end_col m.1
  rw [m.2,map_one] at e
  exact Multiplicative.ofAdd.injective e.symm

theorem Pair.odd_diff (p : Pair x y l) (even : l.length%2=0) (m : u ∈ words l)
    (n : diff x y u ∈ Q l) : ends x y u=0 := by
  obtain ⟨w,q,_⟩ := p.expose
  have h : TwoNew x y w := ⟨q.nodup_iff.mpr p.nd⟩
  have len := q.length_eq
  rw [List.length_cons,List.length_cons] at len
  rw [←words_perm q] at m
  rw [←Q_perm q,mem_col,h.diff_col m] at n
  have a := h.fresh.factor (by omega) (col_mem m)
  rw [n.2,map_one,h.end_col m] at a
  exact Multiplicative.ofAdd.injective a.symm

lemma Pair.invisible_K (p : Pair x y l) (m : u ∈ Q l) : u ∈ plus l ⊔ K x y l := by
  obtain ⟨w,q,_⟩ := p.expose
  have e := p.end_decomp q (Q_sub _ m)
  rwa [p.end_zero m,zero_smul,add_zero] at e

end
end Br4.LV
