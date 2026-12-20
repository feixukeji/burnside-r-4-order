import TopLower

/-! Section 6. Full support in the group before passing to a layer.
In weight n and class n+1 the projection is multiplicative for n≥2.
No abelianity is assumed in the full free group. -/
namespace Br4.NextMark
open Burnside Subgroup Finset
variable {r i k : ℕ} {u v : B r}
set_option maxHeartbeats 1000000

def extract (r : ℕ) : ℕ → B r → B r
  | 0,w => w
  | j+1,w => extract r j w * (Br4.erase r j (extract r j w))⁻¹

lemma del_idem (r j : ℕ) (w : B r) :
    Br4.erase r j (Br4.erase r j w) = Br4.erase r j w := by
  refine DFunLike.congr_fun (by_generators ((Br4.erase r j).comp (Br4.erase r j)) (Br4.erase r j) ?_) w
  intro t
  simp only [MonoidHom.comp_apply,Br4.erase,subst_x]
  split <;> simp [*]

lemma del_comm (r j k : ℕ) (w : B r) :
    Br4.erase r j (Br4.erase r k w) = Br4.erase r k (Br4.erase r j w) := by
  refine DFunLike.congr_fun (by_generators ((Br4.erase r j).comp (Br4.erase r k))
    ((Br4.erase r k).comp (Br4.erase r j)) ?_) w
  intro t
  simp only [MonoidHom.comp_apply,Br4.erase,subst_x]
  split_ifs <;> simp [*]

lemma land (r k : ℕ) (w : B r) (j : ℕ) (hj : j < k) :
    Br4.erase r j (extract r k w) = 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [extract,map_mul,map_inv]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|h
    · rw [del_idem,mul_inv_cancel]
    rw [del_comm,ih h,map_one,inv_one,one_mul]

lemma joint_high (i : ℕ) : joint (i+1) ≤ L (B (i+1)) i := by
  have sub : totalWords (i+1) 0 ≤ L (B (i+1)) i := by
    rw [totalWords,closure_le]
    rintro _ ⟨j,_,z,hz,rfl⟩
    have p := (card_le_card hz).trans (many _ _ z)
    rw [card_range] at p
    exact down ((spans_words _ j).mem z) (by omega)
  rw [←full_word_expansion,show L (B (i+1)) 0 = ⊤ from rfl,inf_top_eq] at sub
  exact sub

lemma preserve (k : ℕ) (h : u ∈ L (B r) i) : extract r k u ∈ L (B r) i := by
  induction k with
  | zero => exact h
  | succ k ih => exact mul_mem ih (inv_mem (map_L _ ih))

lemma clean (r k : ℕ) : extract r k 1 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [extract,ih,map_one,inv_one,one_mul]

lemma extract_mul (hi : 1 ≤ i) (k : ℕ) (hu : u ∈ L (B r) i) (hv : v ∈ L (B r) i) :
    q (i+2) (extract r k (u*v)) = q (i+2) (extract r k u) * q (i+2) (extract r k v) := by
  induction k with
  | zero => exact map_mul _ _ _
  | succ k ih =>
    let e := Br4.erase r k
    let E := QuotientGroup.map (L (B r) (i+2)) (L (B r) (i+2)) e (fun _ h => map_L e h)
    have eq : q (i+2) (e (extract r k (u*v))) =
        q (i+2) (e (extract r k u)) * q (i+2) (e (extract r k v)) :=
      (congrArg E ih).trans (map_mul E _ _)
    have com := q_comm (k:=i+2) (preserve k hv) (map_L e (preserve k hu)) (by omega)
    have c := q_comm (k:=i+2) (map_L e (preserve k hv)) (map_L e (preserve k hu)) (by omega)
    rw [extract,extract,extract,map_mul,map_inv,map_mul,map_mul,map_inv,map_inv,ih,eq,
      mul_inv_rev,c.inv_left.inv_right.eq,mul_assoc,←mul_assoc (q (i+2) (extract r k v)),
      com.inv_right.eq]
    simp only [mul_assoc,e]

def component (i : ℕ) (u : B (i+1)) : Marks.multilinear (i+1) := by
  let v := extract (i+1) (i+1) u
  have h : v ∈ joint (i+1) := land (i+1) (i+1) u
  exact ⟨⟨_,mem_map_of_mem _ (joint_high i h)⟩,fun j hj => Subtype.ext
    (show q (i+1) (Br4.erase _ j v) = 1 by rw [h j hj,map_one])⟩

def extra (i : ℕ) (hi : 1 ≤ i) :
    ↥(L (B (i+2)) i) →* Marks.multilinear (i+2) where
  toFun w := component (i+1) w.val
  map_one' := Subtype.ext (Subtype.ext (show q (i+2) (extract (i+2) (i+2) 1) = 1 by
    rw [clean,map_one]))
  map_mul' u v := Subtype.ext (Subtype.ext (extract_mul hi _ u.property v.property))

end Br4.NextMark
