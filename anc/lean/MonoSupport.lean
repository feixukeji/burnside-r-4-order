import AllRanksSeven

/-! Multiplicative support decomposition on the group, independent of
the central-series dimension prediction. Deletions split as sets.
Commutativity of the whole group is not needed. -/
namespace Br4
open Burnside Subgroup Finset

def partialJoint (r k : ℕ) : Subgroup (B r) where
  carrier := {y | ∀ j < k, erase r j y = 1}
  one_mem' := fun j _ => map_one _
  mul_mem' := by
    intro a b ha hb j hj
    rw [map_mul,ha j hj,hb j hj,one_mul]
  inv_mem' := by
    intro a ha j hj
    rw [map_inv,ha j hj,inv_one]

noncomputable def size (r k : ℕ) := Nat.card (partialJoint r k)

lemma size_zero (r : ℕ) : size r 0 = Nat.card (B r) := by
  have e : partialJoint r 0 = ⊤ := top_unique fun _ _ j hj => (Nat.not_lt_zero j hj).elim
  rw [size,e,Nat.card_congr (Subgroup.topEquiv (G:=B r)).toEquiv]

lemma size_step {r : ℕ} (k : ℕ) (hk : k ≤ r) :
    size (r+1) k = size (r+1) (k+1) * size r k := by
  let p := drop r k
  let e := put r k
  have pe (y) : p (e y) = y := DFunLike.congr_fun
    (by_generators (p.comp e) (MonoidHom.id _) (drop_put k)) y
  have ep (y) : e (p y) = erase (r+1) k y :=
    DFunLike.congr_fun (by_generators (e.comp p) _ (put_drop k hk)) y
  have pk (y : partialJoint (r+1) k) : p y ∈ partialJoint r k := by
    intro j hj
    rw [show erase r j (p y) = p (erase (r+1) j y) from
      DFunLike.congr_fun (by_generators ((erase r j).comp p) (p.comp (erase (r+1) j))
        (erase_drop k j hj)) y.val, y.property j hj,map_one]
  have ek (y : partialJoint r k) : e y ∈ partialJoint (r+1) k := by
    intro j hj
    rw [show erase (r+1) j (e y) = e (erase r j y) from
      DFunLike.congr_fun (by_generators ((erase (r+1) j).comp e) (e.comp (erase r j))
        (erase_put k j hj)) y.val,y.property j hj,map_one]
  have rem (y : partialJoint (r+1) k) : y.val * (e (p y))⁻¹ ∈ partialJoint (r+1) (k+1) := by
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
    · exact (partialJoint (r+1) k).mul_mem y.property
        ((partialJoint (r+1) k).inv_mem (ek ⟨p y,pk y⟩)) j lt
    · rw [←ep,map_mul,map_inv,pe,mul_inv_cancel,map_one]
  have smaller (y : partialJoint (r+1) (k+1)) : y.val ∈ partialJoint (r+1) k :=
    fun j hj => y.property j (by omega)
  have zero (y : partialJoint (r+1) (k+1)) : p y = 1 := by
    rw [←pe (p y.val),ep,y.property k (by omega),map_one]
  let E : partialJoint (r+1) k ≃ (partialJoint (r+1) (k+1) × partialJoint r k) :=
    { toFun := fun y => (⟨_,rem y⟩,⟨_,pk y⟩)
      invFun := fun z => ⟨_,(partialJoint (r+1) k).mul_mem (smaller z.1) (ek z.2)⟩
      left_inv := fun y => Subtype.ext (inv_mul_cancel_right _ _)
      right_inv := by
        rintro ⟨a,b⟩
        apply Prod.ext <;> apply Subtype.ext
        · change a.val * e b * (e (p (a.val * e b)))⁻¹ = a.val
          rw [map_mul,zero,pe,one_mul,mul_inv_cancel_right]
        · change p (a.val * e b) = b.val
          rw [map_mul,zero,pe,one_mul] }
  exact (Nat.card_congr E).trans (Nat.card_prod _ _)

lemma partial_diag (r : ℕ) : size r r = Nat.card (joint r) := rfl

theorem group_support (r : ℕ) :
    Nat.card (B r) = ∏ s ∈ range (r+1), Nat.card (joint s) ^ r.choose s := by
  have part (k n : ℕ) :
      size (k+n) k = ∏ i ∈ range (n+1), Nat.card (joint (k+i)) ^ n.choose i := by
    induction n generalizing k with
    | zero => simp [partial_diag]
    | succ n ih =>
      rw [← Nat.add_assoc,size_step k (by omega),add_right_comm k n 1,
          ih (k+1),ih k,prod_range_succ' (n:=n+1)]
      simp only [Nat.choose_succ_succ',pow_add,prod_mul_distrib]
      have aux :
          (∏ i ∈ range (n+1), Nat.card (joint (k+(i+1))) ^ n.choose (i+1)) *
            Nat.card (joint (k+0)) ^ (n+1).choose 0 =
          ∏ i ∈ range (n+1), Nat.card (joint (k+i)) ^ n.choose i := by
        rw [prod_range_succ' (fun i => Nat.card (joint (k+i)) ^ n.choose i) n,
            prod_range_succ (fun i => Nat.card (joint (k+(i+1))) ^ n.choose (i+1)) n]
        simp
      rw [mul_assoc,aux]
      simp only [show (fun j => Nat.card (joint (k+1+j)) ^ n.choose j) =
          (fun j => Nat.card (joint (k+(j+1))) ^ n.choose j) from by
        funext j;rw [show k+1+j=k+(j+1) by omega]]
  have eq := part 0 r
  rw [zero_add,size_zero] at eq
  refine eq.trans (prod_congr rfl ?_)
  intro i _
  exact congrArg (fun n => Nat.card (joint n) ^ r.choose i) (zero_add i)

theorem support_to_order (f : ℕ → ℕ) (r : ℕ) (h : ∀ s ≤ r, Nat.card (joint s) = 2^f s) :
    Nat.card (B r) = 2 ^ binom f r := by
  rw [group_support,binom,Finset.prod_congr rfl
    (show ∀ s ∈ range (r+1), Nat.card (joint s)^r.choose s = 2^(r.choose s * f s) by
      intro s hs
      rw [h s (mem_range_succ_iff.mp hs),←pow_mul,Nat.mul_comm]),Finset.prod_pow_eq_pow_sum]

theorem order_to_support (f : ℕ → ℕ) (r : ℕ)
    (h : ∀ s ≤ r, Nat.card (B s) = 2 ^ binom f s) :
    Nat.card (joint r) = 2^f r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    have c := h r le_rfl
    have p : (∏ i ∈ range r, Nat.card (joint i)^r.choose i) =
        2^(∑ i ∈ range r, r.choose i * f i) := by
      rw [←Finset.prod_pow_eq_pow_sum]
      apply prod_congr rfl
      intro i hi
      rw [mem_range] at hi
      rw [ih _ hi (fun s hs => h _ (by omega)),←pow_mul,Nat.mul_comm]
    rw [group_support,prod_range_succ,p,binom,sum_range_succ,Nat.choose_self,
        one_mul,pow_one,pow_add] at c
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) c

/-- The order problem alone needs just one number per large support,
without the asserted dimensions at individual weights. -/
theorem reduction_by_support (r : ℕ) :
    (∀ s ≤ r, Nat.card (B s) = 2^exponent s) ↔
    (∀ s ≤ r, 7 ≤ s → Nat.card (joint s) = 2^supportTotal s) := by
  constructor
  · intro h s hs _
    exact order_to_support supportTotal s (fun i hi => h i (hi.trans hs))
  · intro h s hs
    apply support_to_order supportTotal
    intro i hi
    by_cases small : i ≤ 6
    · exact order_to_support supportTotal i (fun j hj => (order_le_six j (hj.trans small)).1)
    · exact h i (hi.trans hs) (by omega)

end Br4
