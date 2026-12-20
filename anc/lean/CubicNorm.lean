import MarkRetention

/-! The list norm in an exponent-four group. All identities here are
in groups, before any passage to the associated graded object. -/
namespace Br4.Marks
open Burnside Subgroup

variable {A : Type*} [Group A] {I : Type*}

def act (f : I → A) (u : A) (w : List I) := w.foldl (fun v i => bracket v (f i)) u

lemma act_cons (f : I → A) (u : A) (i : I) (w : List I) :
    act f u (i::w) = act f (bracket u (f i)) w := rfl

lemma act_append (f : I → A) (u : A) (l t : List I) :
    act f u (l++t) = act f (act f u l) t := List.foldl_append

lemma act_one (f : I → A) (w : List I) : act f 1 w = 1 := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [act_cons,show bracket 1 (f i) = 1 by simp [bracket],ih]

lemma act_map {D : Type*} [Group D] (g : A →* D) (f : I → A) (u : A) (w : List I) :
    g (act f u w) = act (g ∘ f) (g u) w := by
  induction w generalizing u with
  | nil => rfl
  | cons i w ih => rw [act_cons,ih,br_map];rfl

variable {N : Subgroup A} [N.Normal] {u v : A}

lemma act_mem (hu : u ∈ N) (f : I → A) (w : List I) : act f u w ∈ N := by
  induction w generalizing u with
  | nil => exact hu
  | cons i w ih => exact ih (bracket_left hu _)

lemma act_mem_letter (f : I → A) (u : A) (w : List I) {j : I} (hj : j ∈ w)
    (hx : f j ∈ N) : act f u w ∈ N := by
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp hj
  rw [act_append,act_cons]
  exact act_mem (bracket_right _ hx) _ _

def BinaryNormal (N : Subgroup A) := ∀ x ∈ N, x^2 = 1

omit [N.Normal] in
lemma BinaryNormal.comm (e : BinaryNormal N) (hu : u ∈ N) (hv : v ∈ N) :
    Commute u v :=
  commute_of_squares (e u hu) (e v hv) (e _ (N.mul_mem hu hv))

lemma act_mul (e : BinaryNormal N) (hu : u ∈ N) (hv : v ∈ N)
    (f : I → A) (w : List I) : act f (u*v) w = act f u w * act f v w := by
  induction w generalizing u v with
  | nil => rfl
  | cons j t ih =>
    rw [act_cons,br_mul,(e.comm hv (bracket_left hu _)).inv_mul_cancel,
      ih (bracket_left hu _) (bracket_left hv _)]
    rfl

lemma act_prod {J : Type*} (e : BinaryNormal N) (g : J → A) (h : ∀ j, g j ∈ N)
    (f : I → A) (w : List I) (l : List J) :
    act f (l.map g).prod w = (l.map (fun j => act f (g j) w)).prod := by
  induction l with
  | nil => simp [act_one]
  | cons j l ih =>
    have hl : (l.map g).prod ∈ N := by
      apply N.list_prod_mem
      intro x hx
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
      exact h t
    rw [List.map_cons,List.prod_cons,act_mul e (h j) hl,ih,List.map_cons,List.prod_cons]

/-- The fourth power of g*u gives u*(u^g)*(u^(g²))*(u^(g³))=1 in
the elementary abelian normal subgroup. -/
theorem cubic_norm (lawA : ExpFour A) (e : BinaryNormal N) (hu : u ∈ N) (g : A) :
    bracket (bracket (bracket u g) g) g = 1 := by
  let f := MulAut.conj g⁻¹
  have co (x : A) (hx : x ∈ N) : f x ∈ N := Normal.conj_mem inferInstance _ hx _
  have diff (x : A) (hx : x ∈ N) : bracket x g = x * f x := by
    have z := e x hx
    rw [pow_two] at z
    simp only [bracket,f,MulAut.conj_apply,inv_inv,inv_eq_of_mul_eq_one_left z,mul_assoc]
  have d := bracket_left hu g
  have d2 := bracket_left d g
  have norm : f (f (f u)) * f (f u) * f u * u = 1 := by
    calc
      _ = (g^4)⁻¹ * (g*u)^4 := by simp only [f,MulAut.conj_apply,pow_succ,pow_zero,one_mul]; group
      _ = 1 := by rw [lawA g,lawA (g*u),inv_one,mul_one]
  have mid : bracket (bracket u g) g = u * f (f u) := by
    rw [diff _ d,diff _ hu,map_mul,mul_assoc,←mul_assoc (f u),←pow_two,e _ (co _ hu),one_mul]
  rw [diff _ d2,mid,map_mul]
  have U := co _ hu
  have V := co _ U
  have W := co _ V
  calc
    _ = f (f (f u)) * f (f u) * f u * u := by
      rw [(e.comm hu V).eq,(e.comm U W).eq,←mul_assoc,mul_assoc _ u,
        (e.comm hu W).eq,←mul_assoc,(e.comm V W).eq,mul_assoc _ u,(e.comm hu U).eq,mul_assoc]
      simp only [mul_assoc]
    _ = 1 := norm

/-- Ordered nonempty subsequences, retaining multiplicity of choices. -/
def subs : List I → List (List I)
  | [] => []
  | j::w => subs w ++ [[j]] ++ (subs w).map (j :: ·)

def concat (l r : List (List I)) : List (List I) :=
  l.flatMap fun a => r.map (fun b => a++b)

def allocated (w : List I) := concat (concat (subs w) (subs w)) (subs w)

def combine (f : I → A) (u : A) (l : List (List I)) := (l.map (act f u)).prod

lemma expansion (f : I → A) (u : A) (w : List I) :
    bracket u (w.map f).prod = combine f u (subs w) := by
  induction w generalizing u with
  | nil => simp [subs,bracket,combine]
  | cons j w ih =>
    rw [List.map_cons,List.prod_cons,br_shear,ih,ih,subs]
    simp only [combine,List.map_append,List.map_cons,List.map_nil,List.map_map,
      List.prod_append,List.prod_cons,List.prod_nil,mul_one,Function.comp_def,act_cons,mul_assoc]
    rfl

lemma concat_eq (f : I → A) (u : A) (l r : List (List I)) :
    combine f u (concat l r) = (l.map (fun w => combine f (act f u w) r)).prod := by
  induction l with
  | nil => simp [concat,combine]
  | cons j l ih =>
    unfold combine concat at *
    rw [List.flatMap_cons,List.map_append,List.prod_append,ih,List.map_cons,List.prod_cons]
    simp only [List.map_map,Function.comp_def,act_append]

lemma join (e : BinaryNormal N) (hu : u ∈ N) (f : I → A) (w : List I)
    (l : List (List I)) :
    combine f u (concat l (subs w)) = bracket (combine f u l) (w.map f).prod := by
  rw [concat_eq]
  have h := act_prod e (act f u) (fun j => act_mem hu f j) id [(w.map f).prod] l
  simp only [act,List.foldl_cons,List.foldl_nil,id_eq] at h
  simp only [←expansion]
  exact h.symm

theorem allocated_eq (lawA : ExpFour A) (e : BinaryNormal N) (hu : u ∈ N)
    (f : I → A) (w : List I) : combine f u (allocated w) = 1 := by
  rw [allocated,join e hu,join e hu,←expansion]
  exact cubic_norm lawA e hu _

end Br4.Marks
