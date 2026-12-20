import Burnside.BitLinear

namespace Burnside.Model
open Binary

class Correct (a : ModelData) : Prop where
  dims : shape a = true
  laws : basics a = true
  comm : commutes a = true

lemma cap_zero : cap 0 = N := by decide
lemma cap_out {i : ℕ} (h : 18 ≤ i) : cap i = 0 := get_out h
lemma cap_mono : Antitone cap := by
  apply antitone_nat_of_succ_le
  intro k
  by_cases h : k < 18
  · have aux : ∀ i : Fin 18, cap (i.val+1) ≤ cap i.val := by decide
    exact aux ⟨k,h⟩
  · rw [cap_out (i:=k+1) (by omega)]
    omega
lemma cap_le (i) : cap i ≤ N := cap_zero ▸ cap_mono (Nat.zero_le i)

lemma top_lt : topBit < N := by decide

variable {a : ModelData} [Correct a] {i j : Nat}

lemma zero_deg (a : ModelData) [Correct a] : deg a topBit = 0 :=
  beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Correct.dims (a:=a))).1

lemma info (a : ModelData) [Correct a] (i : Nat) (hi : i<N) :
    (deg a i ≤ 17 ∧ i < cap (deg a i) ∧ cap (deg a i+1) ≤ i) ∧
    (i ≠ topBit → (i < parent a i ∧ parent a i < N ∧ deg a i = deg a (parent a i)+1) ∧
      rc a (digit a i) (parent a i) = bit i) ∧
    ∀ x, rc a x i < bit (cap (deg a i+1)) ∧ lc a x i < bit (cap (deg a i+1)) := by
  have h := allBelow_spec (Bool.and_eq_true_iff.mp (Correct.dims (a:=a))).2 i hi
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at h
  exact ⟨h.1.1,fun ne => by simpa [ne] using h.1.2,fun x => h.2 x (letter_mem x)⟩

lemma degree_le (a : ModelData) [Correct a] (h : i < cap j) : j ≤ deg a i := by
  have e := (info a _ (h.trans_le (cap_le _))).1.2.2
  by_contra! w
  exact (Nat.not_le_of_gt h) ((cap_mono w).trans e)

lemma basis_ind (a : ModelData) [Correct a] {P : Nat → Prop}
    (one : P topBit)
    (step : ∀ i, i < N → i ≠ topBit → P (parent a i) → P i)
    (i : Nat) (hi : i < N) : P i := by
  generalize hd : deg a i = d
  induction d generalizing i with
  | zero =>
    by_cases h : i=topBit
    · exact h.symm ▸ one
    have f := ((info a i hi).2.1 h).1
    omega
  | succ d ih =>
    by_cases h : i=topBit
    · exact h.symm ▸ one
    have f := ((info a i hi).2.1 h).1
    exact step i hi h (ih _ f.2.1 (by omega))

def R (a : ModelData) [Correct a] (c : Letter) : V a →+ V a :=
  extend a (rc a c) fun i hi =>
    ((info a i hi).2.2 c).1.trans_le (bit_mono (cap_le _))

def S (a : ModelData) [Correct a] (c : Letter) : V a →+ V a :=
  extend a (lc a c) fun i hi =>
    ((info a i hi).2.2 c).2.trans_le (bit_mono (cap_le _))

@[simp] lemma rc_val (x : Letter) (v : V a) : (R a x v).val = right a x v.val := rfl
@[simp] lemma lc_val (x : Letter) (v : V a) : (S a x v).val = left a x v.val := rfl
@[simp] lemma rc_basis (x : Letter) (hi : i<N) :
    (R a x (basis a i hi)).val = rc a x i := linear_bit _ _
@[simp] lemma lc_basis (x : Letter) (hi : i<N) :
    (S a x (basis a i hi)).val = lc a x i := linear_bit _ _

lemma link (hi : i < N) (ne : i ≠ topBit) :
    R a (digit a i) (basis a (parent a i) ((info a i hi).2.1 ne).1.2.1) = basis a i hi := by
  apply V.ext
  rw [rc_basis]
  exact ((info a i hi).2.1 ne).2

instance (a : ModelData) : One (V a) := ⟨basis a topBit top_lt⟩
@[simp] lemma val_one (a : ModelData) : (1 : V a).val = unit := rfl

def X (a : ModelData) [Correct a] (x : Letter) : V a := R a x 1

lemma letters (a : ModelData) [Correct a] (c : Letter) :
    lc a c topBit = rc a c topBit ∧
    right a c (right a c (rc a c topBit)) = 0 := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Correct.laws (a:=a))).1 c (letter_mem c)
  simpa using h

lemma S_one (a : ModelData) [Correct a] (c : Letter) : S a c 1 = X a c := by
  apply V.ext
  change (S a c (basis a _ top_lt)).val = (R a c (basis a _ top_lt)).val
  rw [rc_basis,lc_basis,(letters a c).1]

lemma actions_commute (b c : Letter) (v : V a) : R a c (S a b v) = S a b (R a c v) := by
  induction v using linear_ind with
  | hz => simp
  | ha x y hx hy => simp [hx,hy]
  | hs i hi =>
    apply V.ext
    rw [rc_val,lc_basis,lc_val,rc_basis]
    have h := parallel_spec (Correct.comm (a:=a)) (b,c)
      (List.mem_product.mpr ⟨letter_mem _,letter_mem _⟩)
    exact beq_iff_eq.mp (allBelow_spec h i hi)

lemma right_raises (c : Letter) {u : V a} (h : u.val < bit (cap i)) :
    (R a c u).val < bit (cap (i+1)) := by
  apply linear_bound (f:=rc a c) _ h
  intro j hj
  exact ((info a j (hj.trans_le (cap_le _))).2.2 c).1.trans_le
    (bit_mono (cap_mono (Nat.succ_le_succ (degree_le a hj))))

lemma right_ind {P : V a → Prop} (u : V a) (hz : P 0) (h1 : P 1)
    (ha : ∀ x y, P x → P y → P (x+y))
    (hr : ∀ x c, P x → P (R a c x)) : P u := by
  apply linear_ind _ hz _ ha
  intro j hj
  refine basis_ind a (P:=fun i => ∀ hi, P (basis a i hi)) ?_ ?_ j hj hj
  · exact fun _ => h1
  intro i hi ne ih _
  rw [← link hi ne]
  exact hr _ _ (ih _)

/-- Commuting left actions also have cyclic vector 1. -/
lemma left_ind {P : V a → Prop} (u : V a) (hz : P 0) (h1 : P 1)
    (ha : ∀ x y, P x → P y → P (x+y))
    (hs : ∀ x c, P x → P (S a c x)) : P u := by
  have generate (v : V a) :
      ∀ F : V a →+ V a, (∀ c z, F (S a c z) = S a c (F z)) → P (F 1) → P (F v) := by
    induction v using right_ind with
    | hz => intro F _ _;simpa using hz
    | h1 => exact fun _ _ e => e
    | ha x y hx hy => intro F hf e;rw [map_add];exact ha _ _ (hx F hf e) (hy F hf e)
    | hr x c ih =>
      intro F hf e
      apply ih (F.comp (R a c))
      · intro b z
        rw [AddMonoidHom.comp_apply,actions_commute,hf];rfl
      · change P (F (X a c))
        rw [← S_one,hf]
        exact hs _ _ e
  exact generate u (AddMonoidHom.id _) (fun _ _ => rfl) h1

end Burnside.Model
