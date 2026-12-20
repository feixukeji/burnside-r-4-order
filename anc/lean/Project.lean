import Support
import Census

namespace Br4
open Burnside Subgroup Finset
variable {r m : ℕ}

lemma live_count (m : ℕ) (t : ℕ → ℕ) (d : ℕ) :
    Nat.card {j : Fin m // t j.val ≤ d} = count m t d := by
  unfold count
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _),
      List.toFinset_filter,List.toFinset_range,Nat.card_eq_fintype_card,
      Fintype.card_subtype,card_filter,card_filter,sum_fin_eq_sum_range]
  apply sum_congr rfl
  intro i hi
  simp [mem_range.mp hi]

/-- The retained names form a basis since generation and cardinality agree.
A retraction which fixes or kills each basis element has the counted order. -/
lemma diagonal_card {A D : Type} [CommGroup A] [Group D] [Finite A]
    (p : A →* D) (e : D →* A) (pe : ∀ y, p (e y) = y)
    (v : Fin m → A) (exp : ∀ j, v j ^ 2 = 1)
    (surj : Function.Surjective (combine v exp)) (size : Nat.card A = 2^m)
    (t : ℕ → ℕ) (d : ℕ)
    (h : ∀ j : Fin m, e (p (v j)) = if t j.val ≤ d then v j else 1) :
    Nat.card D = 2^count m t d := by
  let I := {j : Fin m // t j.val ≤ d}
  let C := Coordinates (Fin m) 2
  let U := Coordinates I 2
  let take : C →* U :=
    { toFun := fun c j => c j.val
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let ins : U →* C :=
    { toFun := fun u j => if h : t j.val ≤ d then u ⟨j,h⟩ else 1
      map_one' := by funext j; split <;> rfl
      map_mul' := by
        intro a b
        funext j
        change (if h : t j.val ≤ d then (a * b) ⟨j,h⟩ else 1) =
          (if h : t j.val ≤ d then a ⟨j,h⟩ else 1) * (if h : t j.val ≤ d then b ⟨j,h⟩ else 1)
        split <;> rfl }
  have ti (z : U) : take (ins z) = z := by
    funext j
    change (if h : t j.val.val ≤ d then z ⟨j.val,h⟩ else 1) = z j
    rw [dif_pos j.property]
  have unit (j : Fin m) :
      ins (take (unitVector j)) = if t j.val ≤ d then (unitVector j : C) else 1 := by
    funext k
    by_cases hj : t j.val ≤ d
    · by_cases he : j = k
      · subst k
        simp [take,ins,hj]
      · simp [take,ins,hj,unitVector,he]
    · by_cases he : j = k
      · subst k
        simp [take,ins,hj]
      · simp [take,ins,hj,unitVector,he]
  let w := combine v exp
  letI : Fintype A := Fintype.ofFinite _
  have bij : Function.Bijective w := by
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    refine ⟨surj,?_⟩
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,coordinates_card,Nat.card_fin,size]
  have diag : (e.comp p).comp w = w.comp (ins.comp take) := by
    apply units_ext
    intro j
    change e (p (w (unitVector j))) = w (ins (take (unitVector j)))
    rw [unit]
    simp only [w,combine_unit,h]
    split <;> simp
  have eq (z : C) : e (p (w z)) = w (ins (take z)) := DFunLike.congr_fun diag z
  have iso : Function.Bijective (fun z : U => p (w (ins z))) := by
    constructor
    · intro z y hy
      have g := congrArg e hy
      change e (p (w (ins z))) = e (p (w (ins y))) at g
      rw [eq,eq,ti,ti] at g
      exact Function.LeftInverse.injective ti (bij.1 g)
    · intro y
      obtain ⟨c,hc⟩ := surj (e y)
      refine ⟨take c,?_⟩
      change p (w (ins (take c))) = y
      change w c = e y at hc
      rw [← eq,hc,pe,pe]
  rw [← Nat.card_eq_of_bijective _ iso,coordinates_card,live_count]

def embed (r : ℕ) (h : r ≤ 6) := lift (law 6) (fun j : Fin r => x (j.castLE h))
def restrict (r : ℕ) := lift (law r)
  (fun j : Fin 6 => if hj : j.val < r then x ⟨j.val,hj⟩ else 1)

lemma restrict_embed (hr : r ≤ 6) (j : Fin r) :
    restrict r (embed r hr (x j)) = x j := by
  simp [embed,restrict]

def Works (w : High.Labels) (t : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (hd : d ≤ 6) j,
    embed d hd (restrict d (w j)) = if t j ≤ d then w j else 1

lemma proj_x (hd : r ≤ 6) (j : Letter) :
    embed r hd (restrict r (x j)) = if j.val+1 ≤ r then x j else 1 := by
  simp only [embed,restrict,lift_x]
  split_ifs <;> simp <;> omega

lemma proj_comb (hd : r ≤ 6) (l : List Letter) (u : B 6) (a : ℕ)
    (h : embed r hd (restrict r u) = if a ≤ r then u else 1) :
    embed r hd (restrict r (comb x u l)) =
       if max a (topLetter l) ≤ r then comb x u l else 1 := by
  induction l generalizing u a with
  | nil => simpa [topLetter,comb] using h
  | cons j l ih =>
    have e : embed r hd (restrict r (bracket u (x j))) =
        if max a (j.val+1) ≤ r then bracket u (x j) else 1 := by
      simp only [br_map,h,proj_x,max_le_iff]
      split_ifs <;> simp_all only [bracket,inv_one,one_mul,mul_one,inv_mul_cancel] <;> tauto
    simpa [comb,topLetter,max_assoc] using ih (bracket u (x j)) _ e

open Burnside.High Burnside.PC Burnside.Seed Burnside.Binary

lemma works_window (a : Window) (d : Data) : Works (a.words d) (thresholds a d) := by
  intro r hr i
  simp only [Window.words,thresholds]
  split
  · unfold vals
    cases name d (a.loc i) with
    | trivial => simp [Name.word]
    | square j =>
      simp only [Name.word,bound,map_pow,proj_x]
      split <;> simp
    | chain j l => exact proj_comb hr l (x j) _ (proj_x hr j)
  · simp

lemma works_shift {w t} (h : Works w t) (a : Binary.Reduction) :
    Works (High.select a w) (shift a t) := by
  intro d hd j
  simp only [High.select,shift]
  split
  · simp only [raw,br_map,h d hd,proj_x,max_le_iff]
    split_ifs <;> simp_all only [bracket,inv_one,one_mul,mul_one,inv_mul_cancel] <;> tauto
  · simp

lemma projected {n m : ℕ} {w : Labels} {t : ℕ → ℕ} (h : Works w t)
    (cover : Spans (n+2) (initial w m)) (sz : Nat.card (layer 6 (n+2)) = 2^m)
    (hr : r ≤ 6) : Nat.card (layer r (n+2)) = 2^count m t r := by
  let K := layer 6 (n+2)
  letI : CommGroup K := { K.toGroup with
    mul_comm := by
      rintro ⟨_,u,hu,rfl⟩ ⟨_,v,hv,rfl⟩
      exact Subtype.ext (q_comm (k:=n+3) hu hv (by omega)).eq }
  let v : Fin m → K := fun j => ⟨_,mem_map_of_mem _ (cover.mem j)⟩
  have exp (j) : v j ^ 2 = 1 := by
    apply Subtype.ext
    change q (n+3) (initial w m j) ^ 2 = 1
    rw [←map_pow,q_kill]
    exact down (sq_shift (law 6) (n+1) (cover.mem j)) (by omega)
  have onto : Function.Surjective (combine v exp) := by
    rw [←MonoidHom.range_eq_top,eq_top_iff]
    rintro ⟨_,u,hu,rfl⟩ _
    obtain ⟨a,ha,b,hb,he⟩ := mem_sup_of_normal_right.mp (cover.cover hu)
    have inside : (closure (Set.range (initial w m))).map (q (n+3)) ≤
        (combine v exp).range.map K.subtype := by
      rw [MonoidHom.map_closure,closure_le]
      rintro _ ⟨_, ⟨j,rfl⟩,rfl⟩
      exact ⟨v j,⟨_,combine_unit v exp j⟩,rfl⟩
    obtain ⟨z,hz,hval⟩ := inside (mem_map_of_mem (q (n+3)) ha)
    have eq : z = (⟨q (n+3) u,mem_map_of_mem _ hu⟩ : K) := by
      apply Subtype.ext
      change K.subtype z = q (n+3) u
      rw [hval,← he,map_mul,q_kill.mpr hb,mul_one]
    exact eq ▸ hz
  refine diagonal_card (A:=K) (induce (n+2) (restrict r)) (induce (n+2) (embed r hr))
    (section_maps _ _ _ (restrict_embed hr)) v exp onto sz t r ?_
  intro j
  apply Subtype.ext
  change q (n+3) (embed r hr (restrict r (w j.val))) = _
  rw [h r hr]
  split <;> rfl

end Br4
