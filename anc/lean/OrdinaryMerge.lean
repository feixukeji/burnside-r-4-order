import MappedForms
import EndQuotient

/-! First assertion of Lemma 17. After identification, any sum with
zero end reading belongs to the span of the square-slot insertions.
All slots other than the designated pair may have arbitrary degree. -/
namespace Br4.PairSpaces
open Burnside Subgroup Forms
noncomputable section
variable {A : Type*} {C : Type} [Group A] [CommGroup C] {n : ℕ} {x y : Fin (n+1)}
variable (e : ExpFour A) (F : Form A C) (u : Slot A) (p : Fin (n+1) → Slot A)
set_option maxHeartbeats 900000

def eval : T n →* C := Classical.choose (Cubic.lift_test _ (admissible e F u p))

lemma eval_ok {w : W n} (h : w.Perm (Cubic.letters n)) :
    eval e F u p (atom w) = F.read e u (w.map p) :=
  Classical.choose_spec (Cubic.lift_test _ (admissible e F u p)) w h

def squares (x y : Fin (n+1)) (a : A) : Subgroup C :=
  closure {z | ∃ s t : W n, (s++x::y::t).Perm (Cubic.letters n) ∧
    z=F.read e u (s.map p ++ square a::t.map p)}

lemma change_zero (hx : x ∈ Cubic.letters n) (hy : y ∈ Cubic.letters n) (h : p x=p y)
    (w : W n) : eval e F u p (change x y w) = 1 := by
  rw [change,map_mul,map_inv,mul_inv_eq_one]
  by_cases v : w.Perm (Cubic.letters n)
  · rw [eval_ok _ _ _ _ ((valid_swap hx hy _).mpr v),eval_ok _ _ _ _ v,List.map_map]
    have fix : p ∘ Equiv.swap x y = p := by
      funext i
      by_cases a : i=x
      · subst i;simpa using h.symm
      by_cases b : i=y
      · subst i;simpa using h
      rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne a b]
    rw [fix]
  · rw [atom_zero v,atom_zero (mt (valid_swap hx hy _).mp v)]

lemma adj {a : A} (ha : p x=letter a) (hb : p y=letter a) (s t : W n) :
    eval e F u p (atom (s++x::y::t)) ∈ squares e F u p x y a := by
  by_cases h : (s++x::y::t).Perm (Cubic.letters n)
  · rw [eval_ok _ _ _ _ h,List.map_append,List.map_cons,List.map_cons,ha,hb]
    exact Subgroup.subset_closure ⟨s,t,h,(expand_square F u e a _ _).symm⟩
  · rw [atom_zero h,map_one];exact one_mem _

lemma bracket_prefix (u : Slot A) (l : Forms.W A) (ne : l ≠ []) :
    ∃ j, (applyList e u l).idx=j+1 ∧ (applyList e u l).val ∈ L A (j+1) := by
  obtain ⟨s,b,rfl⟩ := Forms.last_split ne
  rw [applyList,List.foldl_append,List.foldl_cons,List.foldl_nil]
  exact ⟨_,rfl,Graded.br e (applyList e u s).mem b.mem⟩

lemma gap {a : A} (ha : p x=letter a) (hb : p y=letter a) (hn : 4 ≤ n)
    (s : W n) (b : Fin (n+1)) (t : W n) :
    eval e F u p (atom (s++x::b::y::t)) ∈ squares e F u p x y a := by
  by_cases h : (s++x::b::y::t).Perm (Cubic.letters n)
  case neg => rw [atom_zero h,map_one];exact one_mem _
  have left := adj e F u p ha hb s (b::t)
  have right := adj e F u p ha hb (s++[b]) t
  have h1 := ((List.Perm.swap b y t).cons x).append_left s
  have h2 := (List.Perm.swap x b (y::t)).append_left s
  rw [eval_ok _ _ _ _ (h1.trans h)] at left
  rw [List.append_assoc,List.singleton_append,eval_ok _ _ _ _ (h2.trans h)] at right
  rw [eval_ok _ _ _ _ h]
  have active : t.map p ≠ [] ∨ ∃ i, (applyList e u (s.map p)).idx=i+1 ∧
      (applyList e u (s.map p)).val ∈ L A (i+1) := by
    by_cases ht : t=[]
    · have l := h.length_eq.trans (Cubic.len _)
      right
      apply bracket_prefix
      simp [ht] at l ⊢
      intro z;rw [z,List.length_nil] at l;omega
    · exact Or.inl (by simp [ht])
  have z := three_zero e F (applyList e u (s.map p)) (p b) a (t.map p) active
  simp only [List.map_append,List.map_cons,ha,hb,Form.read_append] at left right ⊢
  let R := squares e F u p x y a
  exact (R.mul_mem_cancel_left left).mp ((R.mul_mem_cancel_right right).mp
    (z.symm ▸ R.one_mem))

theorem merge {a : A} (hn : 4 ≤ n) (hx : x ∈ Cubic.letters n) (hy : y ∈ Cubic.letters n)
    (ne : x ≠ y) (ha : p x=letter a) (hb : p y=letter a) :
    (read x y).ker ≤ (squares e F u p x y a).comap (eval e F u p) := by
  rw [kernel_eq hn hx hy ne,K,J,S,sup_le_iff,sup_le_iff,closure_le,closure_le,closure_le]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro _ ⟨w,rfl⟩
    rw [SetLike.mem_coe,mem_comap,change_zero e F u p hx hy (ha.trans hb.symm)]
    exact one_mem _
  · rintro _ ⟨s,t,rfl⟩;exact adj e F u p ha hb _ _
  · rintro _ ⟨s,b,t,rfl⟩;exact gap e F u p ha hb hn _ _ _
end
end Br4.PairSpaces
