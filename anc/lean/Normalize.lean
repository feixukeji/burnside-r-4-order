import CubicRows

/-! Passing from full-support cubic tests to a norm on every product,
including those with repetitions. -/
namespace Br4.Marks
variable {I J A : Type*}

lemma subs_map (f : J → I) (w : List J) :
    subs (w.map f) = (subs w).map (List.map f) := by
  induction w with
  | nil => rfl
  | cons a t ih => simp [subs,ih,Function.comp_def]

lemma concat_map (f : J → I) (s t : List (List J)) :
    concat (s.map (List.map f)) (t.map (List.map f)) =
      (concat s t).map (List.map f) := by
  simp only [concat,List.flatMap_map,List.map_map,List.map_flatMap,Function.comp_def,
    List.map_append]

lemma allocated_map (f : J → I) (w : List J) :
    allocated (w.map f) = (allocated w).map (List.map f) := by
  rw [allocated,subs_map,concat_map,concat_map];rfl

lemma subs_filter (p : I → Bool) (w : List I) :
    subs (w.filter p) = (subs w).filter (fun v => v.all p) := by
  induction w with
  | nil => rfl
  | cons i t ih =>
    by_cases e : p i = true
    · simp [e,subs,ih,List.filter_map,Function.comp_def]
    · simp [e,subs,ih,List.filter_map,Function.comp_def]

lemma concat_filter (p : I → Bool) (s t : List (List I)) :
    concat (s.filter (fun v => v.all p)) (t.filter (fun v => v.all p)) =
      (concat s t).filter (fun v => v.all p) := by
  induction s with
  | nil => rfl
  | cons a l ih =>
    unfold concat at *
    by_cases e : a.all p = true
    · simp [e,List.filter_map,Function.comp_def,ih]
    · simp [e,List.filter_map,Function.comp_def,ih]

lemma allocated_filter (p : I → Bool) (w : List I) :
    allocated (w.filter p) = (allocated w).filter (fun v => v.all p) := by
  rw [allocated,subs_filter,concat_filter,concat_filter];rfl

variable [CommGroup A]

lemma partition_prod (l : List I) (p : I → Bool) (g : I → A) :
    (l.map g).prod = ((l.filter p).map g).prod * ((l.filter (fun i => !p i)).map g).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases e : p a = true
    · simp [e,ih,mul_assoc]
    · simp [e,ih,mul_left_comm]

variable [DecidableEq I]

def required (w t : List I) := (allocated w).filter fun z => t.all (fun i => z.contains i)

lemma split_required (F : List I → A) (w t : List I) (i : I) :
    ((required w t).map F).prod = ((required w (i::t)).map F).prod *
      ((required (w.filter (· != i)) t).map F).prod := by
  rw [partition_prod _ (fun z => z.contains i)]
  unfold required
  rw [allocated_filter,List.filter_filter,List.filter_filter,List.filter_filter]
  congr 3
  apply List.filter_congr
  intro z _
  have e : (!z.contains i) = z.all (fun x => x != i) := by
    rw [Bool.eq_iff_iff,List.all_eq_true]
    simp
    grind
  rw [e,Bool.and_comm]

lemma full_required (F : List I → A) (rep : ∀ z : List I, ¬z.Nodup → F z = 1)
    (w : List I) (h : w.Nodup) :
    ((required w w).map F).prod = ((shuffles w).map F).prod := by
  suffices aux : ∀ l : List (List I), (∀ z ∈ l, z ⊆ w) →
      ((l.filter fun z => w.all (fun i => z.contains i)).map F).prod =
      ((l.filter fun z => decide (z.Perm w)).map F).prod from
    aux _ (fun z hz => allocated_subset hz)
  intro l
  induction l with
  | nil => intro; rfl
  | cons z l ih =>
    intro sub
    have e := ih (fun a ha => sub _ (List.mem_cons_of_mem _ ha))
    rw [List.filter_cons,List.filter_cons]
    by_cases d : z.Nodup
    · have cond : decide (z.Perm w) = w.all (fun i => z.contains i) := by
        rw [Bool.eq_iff_iff]
        simp only [decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem,
          List.perm_ext_iff_of_nodup d h]
        exact ⟨fun q i hi => (q i).mpr hi,
          fun q i => ⟨fun hz => sub z List.mem_cons_self hz,q i⟩⟩
      rw [cond]
      split <;> simp only [List.map_cons,List.prod_cons,e]
    · split_ifs <;> simp only [List.map_cons,List.prod_cons,rep z d,one_mul,e]

lemma norm_distinct (F : List I → A) (rep : ∀ z : List I, ¬z.Nodup → F z = 1)
    (cubic : ∀ w : List I, w.Nodup → ((shuffles w).map F).prod = 1)
    (w : List I) (hw : w.Nodup) : ((allocated w).map F).prod = 1 := by
  suffices aux : ∀ n, ∀ l : List I, l.length=n → l.Nodup →
      ∀ t, ((required l t).map F).prod = 1 by
    simpa [required] using aux w.length w rfl hw []
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro l len nod
    have same (t : List I) (sub : t ⊆ l) :
        ((required l t).map F).prod = ((required l []).map F).prod := by
      induction t with
      | nil => rfl
      | cons a t h =>
        have lt : (l.filter (· != a)).length < n := by
          rw [←len,List.length_filter_lt_length_iff_exists]
          exact ⟨a,sub List.mem_cons_self,by simp⟩
        have z := ih _ lt _ rfl (nod.filter _) t
        have e := split_required F l t a
        rw [z,mul_one] at e
        exact e.symm.trans (h (fun _ hx => sub (List.mem_cons_of_mem _ hx)))
    intro t
    by_cases h : t ⊆ l
    · rw [same _ h,←same l (fun _ i => i),full_required F rep l nod,cubic l nod]
    · have empty : required l t = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro z hz cover
        exact h (fun j hj => allocated_subset hz (by simpa using List.all_eq_true.mp cover j hj))
      rw [empty];rfl

lemma shuffle_map [DecidableEq J] (f : J → I) (w : List J) (hw : (w.map f).Nodup) :
    shuffles (w.map f) = (shuffles w).map (List.map f) := by
  rw [shuffles,allocated_map,List.filter_map,shuffles]
  apply congrArg (List.map _)
  apply List.filter_congr
  intro z hz
  simp only [Function.comp_apply,decide_eq_decide]
  refine ⟨fun hp => ?_,fun hp => hp.map f⟩
  have sub := allocated_subset hz
  have nod : z.Nodup := List.Nodup.of_map f (hp.nodup_iff.mpr hw)
  exact (nod.subperm sub).perm_of_length_le (by simpa using hp.length_eq.ge)

/-- The vanishing of the squarefree cubic sums implies the norm for
arbitrary lists. Number the positions first, then forget their labels. -/
theorem norm_arbitrary (F : List I → A) (rep : ∀ z : List I, ¬z.Nodup → F z = 1)
    (cubic : ∀ w : List I, w.Nodup → ((shuffles w).map F).prod = 1)
    (w : List I) : ((allocated w).map F).prod = 1 := by
  let f := w.get
  have d (z : List (Fin w.length)) (h : ¬z.Nodup) :
      (F ∘ List.map f) z = 1 := rep _ (fun e => h (List.Nodup.of_map _ e))
  have c (z : List (Fin w.length)) (_ : z.Nodup) :
      ((shuffles z).map (F ∘ List.map f)).prod = 1 := by
    rw [←List.map_map]
    by_cases e : (z.map f).Nodup
    · rw [←shuffle_map _ _ e,cubic _ e]
    apply List.prod_eq_one
    intro y hy
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hy
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    exact rep _ (fun p => e (((shuffle_perm hv).map f).nodup p))
  have e := norm_distinct (F ∘ List.map f) d c _ (List.nodup_finRange w.length)
  rwa [←List.map_map,←allocated_map,←List.ofFn_eq_map,show List.ofFn f = w from List.ofFn_get _] at e

end Br4.Marks
