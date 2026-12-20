import CubicSpace

/-! Uniform lower bound. A contextual cubic cancels on any test of
the first actor. In the ordered three-block expansion, interchange the
last two blocks. This argument works at arbitrarily large arities. -/
namespace Br4.Cubic
open Burnside Marks
noncomputable section
variable {I A : Type*} [CommGroup A]

lemma pairs (l : List I) (f : I → I → A) (sym : ∀ x y, f x y = f y x)
    (diag : ∀ x ∈ l, f x x = 1) (sq : ∀ a : A, a * a = 1) :
    (l.map (fun i => (l.map (f i)).prod)).prod = 1 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have d := diag x List.mem_cons_self
    have h := ih (fun y hy => diag y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.prod_cons,d,one_mul]
    rw [List.prod_map_mul,h,mul_one]
    rw [show (fun i => f i x) = f x from funext (fun i => sym i x)]
    exact sq _

lemma filtered (l : List I) (p : I → Bool) (g : I → A) :
    ((l.filter p).map g).prod = (l.map (fun i => if p i then g i else 1)).prod := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases e : p i = true <;> simp [e,ih]

lemma nonempty_sub {l u : List I} (h : u ∈ subs l) : u ≠ [] := by
  induction l generalizing u with
  | nil => simp [subs] at h
  | cons i l ih =>
    rw [subs,List.mem_append,List.mem_append,List.mem_singleton,List.mem_map] at h
    rcases h with (h|rfl)|⟨v,_,rfl⟩
    · exact ih h
    · simp
    · simp

lemma triple (l : List I) (F : List I → A) :
    ((allocated l).map F).prod =
      ((subs l).map (fun u => ((subs l).map (fun v =>
        ((subs l).map (fun w => F (u++v++w))).prod)).prod)).prod := by
  simp only [allocated,concat,List.flatMap_assoc,List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def]
  simp only [List.flatMap_def,List.prod_flatten,List.map_map,Function.comp_def]

variable {n : ℕ}

def first (w : W n) : Coordinates (Fin n) 2 :=
  Fin.cases (motive:=fun _ => Coordinates (Fin n) 2) 1 unitVector (w.headD 0)

lemma first_ok (n : ℕ) : allowed (letters n) first := by
  have sq (x : Coordinates (Fin n) 2) : x*x=1 := by rw [←pow_two,coords_exponent]
  refine ⟨fun _ _ => sq _,?_⟩
  intro a l c hlc
  unfold shuffles
  rw [filtered,triple]
  apply List.prod_eq_one
  intro r hr
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
  apply pairs _ _ _ _ sq
  · intro v w
    have p : (u++v++w).Perm l ↔ (u++w++v).Perm l := by
      rw [List.append_assoc,List.append_assoc]
      have e := (List.perm_append_comm (l₁:=v) (l₂:=w)).append_left u
      exact ⟨e.symm.trans,e.trans⟩
    simp only [decide_eq_true_eq,p]
    cases a with
    | cons => rfl
    | nil =>
      cases u with
      | nil => exact (nonempty_sub hu rfl).elim
      | cons => rfl
  · intro v hv
    have e := nonempty_sub hv
    simp only [decide_eq_true_eq]
    apply if_neg
    intro h
    have hl := (List.nodup_append.mp
      (List.nodup_append.mp (hlc.nodup_iff.mpr
        (List.nodup_cons.mp (nod n)).2)).1).2.1
    have d := List.nodup_append.mp (h.nodup_iff.mpr hl)
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil v e
    exact d.2.2 x (List.mem_append_right u hx) x hx rfl

/-- Factor any binary-valued test through the actual presentation. -/
theorem lift_test {D : Type} [CommGroup D] (F : W n → D) (ok : allowed (letters n) F) :
    ∃ f : Space n →* D, ∀ w : W n, w.Perm (letters n) → f (project n (basis w)) = F w := by
  let g := Burnside.combine (m:=2) (fun i : Name n => F i.val)
    (fun i => (pow_two _).trans (ok.1 _ ((valid _).mp i.property)))
  have on (w : W n) (hw : w.Perm (letters n)) : g (basis w) = F w := by
    rw [basis,dif_pos ((valid _).mpr hw)]
    exact combine_unit _ _ _
  have sub : rows n ≤ g.ker := by
    rw [rows,Subgroup.closure_le]
    rintro _ ⟨a,w,c,h,rfl⟩
    rw [SetLike.mem_coe,MonoidHom.mem_ker,relation,map_list_prod,List.map_map]
    refine Eq.trans (congrArg List.prod (List.map_congr_left ?_)) (ok.2 _ _ _ h)
    intro z hz
    exact on _ ((((shuffle_perm hz).append_left a).append_right c).trans h)
  exact ⟨QuotientGroup.lift _ _ sub,on⟩

lemma onto (n : ℕ) : ∃ f : Space n →* Coordinates (Fin n) 2, Function.Surjective f := by
  obtain ⟨f,hf⟩ := lift_test first (first_ok n)
  have pre (i : Fin n) : ∃ u, f u = unitVector i := by
    have m : i.succ ∈ letters n := List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
    obtain ⟨a,b,e⟩ := List.mem_iff_append.mp m
    have p : (i.succ::(a++b)).Perm (letters n) := by rw [e];exact List.perm_middle.symm
    exact ⟨_,(hf _ p).trans (by simp [first])⟩
  choose u hu using pre
  have two (i : Fin n) : u i ^ 2 = 1 := by
    obtain ⟨v,e⟩ := QuotientGroup.mk'_surjective (rows n) (u i)
    rw [←e,←map_pow,coords_exponent,map_one]
  let g := Burnside.combine u two
  have eq : f.comp g = MonoidHom.id _ := by
    apply units_ext
    intro i
    simp only [MonoidHom.comp_apply,g,combine_unit,hu,MonoidHom.id_apply]
  exact ⟨f,fun v => ⟨g v,DFunLike.congr_fun eq v⟩⟩

theorem first_lower (n : ℕ) (hn : 1 ≤ n) : 2^n ≤ full (n+1) n := by
  obtain ⟨f,h⟩ := onto n
  have z := Nat.card_le_card_of_surjective f h
  rw [coordinates_card,Nat.card_fin] at z
  rw [size _ hn]
  exact z

end
end Br4.Cubic
