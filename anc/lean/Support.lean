import Burnside.Spanning
import Formulas

/-! Actual lower central factors and the common kernel of generator deletions.
Factor indices start at zero here, so layer r i models gr_(i+1) B_r. -/
namespace Br4
open Burnside Subgroup Finset

abbrev layer (r i : ℕ) := (L (B r) i).map (q (i+1))

variable {r t u : ℕ}

def induce (i : ℕ) (f : B r →* B t) : layer r i →* layer t i :=
  let h := QuotientGroup.map (L (B r) (i+1)) (L (B t) (i+1)) f
    (fun _ hg => map_L f hg)
  (h.comp (layer r i).subtype).codRestrict (layer t i) (by
    rintro ⟨_,a,ha,rfl⟩
    exact ⟨f a,map_L f ha,rfl⟩)

@[simp] lemma induce_mk (i : ℕ) (f : B r →* B t) (g : B r) (hg : g ∈ L (B r) i) :
    induce i f ⟨q (i+1) g, mem_map_of_mem _ hg⟩ =
      ⟨q (i+1) (f g), mem_map_of_mem _ (map_L f hg)⟩ := rfl

lemma by_generators (f g : B r →* B t) (h : ∀ j, f (x j) = g (x j)) : f = g := by
  apply PresentedGroup.ext
  exact h

lemma commute_maps (i : ℕ) (a : B r →* B t) (b : B t →* B u)
    {v : ℕ} (c : B r →* B v) (d : B v →* B u)
    (h : ∀ j, b (a (x j)) = d (c (x j))) (y : layer r i) :
    induce i b (induce i a y) = induce i d (induce i c y) := by
  have e := by_generators (b.comp a) (d.comp c) h
  obtain ⟨_,z,hz,rfl⟩ := y
  apply Subtype.ext
  exact congrArg (q (i+1)) (DFunLike.congr_fun e z)

lemma section_maps (i : ℕ) (a : B r →* B t) (b : B t →* B r)
    (h : ∀ j, b (a (x j)) = x j) (y : layer r i) :
    induce i b (induce i a y) = y := by
  have e := by_generators (b.comp a) (MonoidHom.id _) h
  obtain ⟨_,z,hz,rfl⟩ := y
  exact Subtype.ext (congrArg (q (i+1)) (DFunLike.congr_fun e z))

def erase (r k : ℕ) := subst (d:=r) (fun j => if j.val = k then 1 else x j)

def skip (k : ℕ) (j : Fin r) : Fin (r+1) :=
  if j.val < k then j.castSucc else j.succ

def put (r k : ℕ) := lift (law (r+1)) (fun j : Fin r => x (skip k j))

def dropGen (r k : ℕ) (j : Fin (r+1)) : B r :=
  if h : j.val < k ∧ j.val < r then x ⟨j.val,h.2⟩
  else if h : k < j.val then x ⟨j.val-1,by omega⟩ else 1

def drop (r k : ℕ) := lift (law r) (dropGen r k)

lemma drop_put (k : ℕ) (j : Fin r) :
    drop r k (put r k (x j)) = x j := by
  simp only [put,drop,lift_x,skip]
  split <;> simp only [dropGen,Fin.val_castSucc,Fin.val_succ] <;> split_ifs <;>
    first | rfl | omega

lemma put_drop (k : ℕ) (hk : k ≤ r) (j : Fin (r+1)) :
    put r k (drop r k (x j)) = erase (r+1) k (x j) := by
  simp only [put,drop,erase,lift_x,subst_x,dropGen]
  split_ifs <;> simp only [map_one,lift_x,skip] <;> (try split_ifs) <;>
    first | rfl | omega | congr 1; ext; simp; omega

lemma erase_put (k j : ℕ) (hj : j < k) (a : Fin r) :
    erase (r+1) j (put r k (x a)) = put r k (erase r j (x a)) := by
  simp only [erase,put,lift_x,subst_x]
  by_cases h : a.val = j
  · simp [h,skip,hj]
  · have ne : (skip k a).val ≠ j := by unfold skip; split <;> simp <;> omega
    rw [if_neg h,if_neg ne,lift_x]

lemma erase_drop (k j : ℕ) (hj : j < k) (a : Fin (r+1)) :
    erase r j (drop r k (x a)) = drop r k (erase (r+1) j (x a)) := by
  simp only [erase,drop,lift_x,subst_x,dropGen]
  split_ifs <;> simp only [subst_x,lift_x,map_one,dropGen] <;> split_ifs <;>
    first | rfl | omega

def killed (r i k : ℕ) : Subgroup (layer r i) where
  carrier := {y | ∀ j < k, induce i (erase r j) y = 1}
  one_mem' := fun _ _ => map_one _
  mul_mem' := by
    intro a b ha hb j hj
    rw [map_mul,ha j hj,hb j hj,one_mul]
  inv_mem' := by
    intro a ha j hj
    rw [map_inv,ha j hj,inv_one]

noncomputable def mass (r i k : ℕ) := Nat.card (killed r i k)
noncomputable def full (r i : ℕ) := mass r i r

lemma mass_zero (r i : ℕ) : mass r i 0 = Nat.card (layer r i) := by
  have e : killed r i 0 = ⊤ := top_unique fun _ _ j hj => (Nat.not_lt_zero j hj).elim
  rw [mass,e,Nat.card_congr (Subgroup.topEquiv (G:=layer r i)).toEquiv]

lemma mass_step (i k : ℕ) (hk : k ≤ r) :
    mass (r+1) i k = mass (r+1) i (k+1) * mass r i k := by
  let p := induce i (drop r k)
  let e := induce i (put r k)
  have pe (y) : p (e y) = y := section_maps i _ _ (drop_put k) y
  have ep (y) : e (p y) = induce i (erase (r+1) k) y :=
    by
      obtain ⟨_,z,hz,rfl⟩ := y
      exact Subtype.ext (congrArg (q (i+1))
        (DFunLike.congr_fun (by_generators ((put r k).comp (drop r k)) _ (put_drop k hk)) z))
  have pk (y : killed (r+1) i k) : p y ∈ killed r i k := by
    intro j hj
    rw [show induce i (erase r j) (p y) = p (induce i (erase (r+1) j) y) from
      commute_maps i _ _ _ _ (erase_drop (r:=r) k j hj) y.val, y.property j hj,map_one]
  have ek (y : killed r i k) : e y ∈ killed (r+1) i k := by
    intro j hj
    rw [show induce i (erase (r+1) j) (e y) = e (induce i (erase r j) y) from
      commute_maps i _ _ _ _ (erase_put (r:=r) k j hj) y.val,y.property j hj,map_one]
  have resid (y : killed (r+1) i k) : y.val * (e (p y))⁻¹ ∈ killed (r+1) i (k+1) := by
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
    · exact (killed (r+1) i k).mul_mem y.property
        ((killed (r+1) i k).inv_mem (ek ⟨p y,pk y⟩)) j lt
    · rw [←ep,map_mul,map_inv,pe,mul_inv_cancel,map_one]
  have smaller (y : killed (r+1) i (k+1)) : y.val ∈ killed (r+1) i k :=
    fun j hj => y.property j (by omega)
  have zero (y : killed (r+1) i (k+1)) : p y = 1 := by
    rw [←pe (p y.val),ep,y.property k (by omega),map_one]
  let E : killed (r+1) i k ≃ (killed (r+1) i (k+1) × killed r i k) :=
    { toFun := fun y => (⟨_,resid y⟩,⟨_,pk y⟩)
      invFun := fun z => ⟨_,(killed (r+1) i k).mul_mem (smaller z.1) (ek z.2)⟩
      left_inv := fun y => Subtype.ext (inv_mul_cancel_right _ _)
      right_inv := by
        rintro ⟨a,b⟩
        apply Prod.ext <;> apply Subtype.ext
        · change a.val * e b * (e (p (a.val * e b)))⁻¹ = a.val
          rw [map_mul,zero,pe,one_mul,mul_inv_cancel_right]
        · change p (a.val * e b) = b.val
          rw [map_mul,zero,pe,one_mul] }
  exact (Nat.card_congr E).trans (Nat.card_prod _ _)

end Br4

namespace Br4
open Burnside Subgroup Finset

lemma binom_succ (f : ℕ → ℕ) (r : ℕ) :
    binom f (r+1) = binom (fun j => f (j+1)) r + binom f r := by
  unfold binom
  rw [sum_range_succ' (n:=r+1)]
  simp only [Nat.choose_succ_succ',add_mul,sum_add_distrib]
  have aux :
      (∑ i ∈ range (r+1), r.choose (i+1) * f (i+1)) + (r+1).choose 0 * f 0 =
          ∑ i ∈ range (r+1), r.choose i * f i := by
    rw [sum_range_succ' (fun i => r.choose i * f i) r,
        sum_range_succ (fun i => r.choose (i+1) * f (i+1)) r]
    simp
  rw [add_assoc,aux]

/-- Pascal recursion on the number of generators still free to be deleted. -/
lemma reconstruct (f : ℕ → ℕ) (i k n : ℕ)
    (h : ∀ s ≤ k+n, full s i = 2^f s) :
    mass (k+n) i k = 2 ^ binom (fun j => f (k+j)) n := by
  induction n generalizing k with
  | zero => simpa [binom,full] using h k (by omega)
  | succ n ih =>
    rw [←Nat.add_assoc, add_right_comm k n 1] at h
    rw [←Nat.add_assoc,mass_step i k (by omega),binom_succ,pow_add,
        add_right_comm k n 1,ih (k+1) h,ih k (fun s hs => h s (by omega))]
    simp only [show (fun j => f (k+1+j)) = (fun j => f (k+(j+1))) from
      funext (fun j => congrArg f (by omega))]

lemma reconstruct_layer (i r : ℕ) (f : ℕ → ℕ)
    (h : ∀ s ≤ r, full s i = 2^f s) : Nat.card (layer r i) = 2 ^ binom f r := by
  simpa only [zero_add,mass_zero] using reconstruct f i 0 r (by simpa using h)

/-- Separate the full support from all proper ones without assuming
a value or even a proposed spanning list at the top support. -/
lemma proper_part (f : ℕ → ℕ) (i r : ℕ)
    (h : ∀ s < r, full s i = 2 ^ f s) :
    Nat.card (layer r i) = full r i * 2^binom (fun j => if j = r then 0 else f j) r := by
  let g := fun j => if j = r then 0 else f j
  have unwind (k : ℕ) (hk : k ≤ r) :
      mass r i k = full r i * 2 ^ binom (fun j => g (k+j)) (r-k) := by
    induction hk using Nat.decreasingInduction with
    | self => simp [g,binom,full]
    | of_succ k hk ihk =>
      obtain ⟨m,hm⟩ : ∃ m, r = k+m+1 := ⟨r-k-1,by omega⟩
      have aux := mass_step (r:=k+m) i k (by omega)
      rw [←hm] at aux
      have eq := reconstruct g i k m (by
        intro s hs
        simpa [g,show s ≠ r by omega] using h s (by omega))
      rw [aux,ihk,eq,show r-(k+1)=m by omega,show r-k=m+1 by omega,
          binom_succ, pow_add,mul_assoc]
      simp only [show (fun j => g (k+1+j)) = (fun j => g (k+(j+1))) from
        funext (fun j => congrArg g (by omega))]
  have e := unwind 0 (Nat.zero_le _)
  simpa only [zero_add,Nat.sub_zero,mass_zero] using e

/-- Recover each joint deletion kernel from the orders of the ambient factors.
This is the triangular inverse of the support formula. -/
lemma recover (f : ℕ → ℕ) (i R : ℕ)
    (h : ∀ r ≤ R, Nat.card (layer r i) = 2 ^ binom f r) (r : ℕ) (hr : r ≤ R) :
    full r i = 2 ^ f r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    let g := fun j => if j = r then 0 else f j
    have fg : binom f r = binom g r + f r := by
      unfold binom
      rw [sum_range_succ,sum_range_succ]
      have e : (∑ j ∈ range r, r.choose j * f j) =
          ∑ j ∈ range r, r.choose j * g j := by
        apply sum_congr rfl
        intro j hj
        simp [g,ne_of_lt (mem_range.mp hj)]
      simp [e,g]
    have e := proper_part f i r (fun s hs => ih s hs (by omega))
    change Nat.card (layer r i) = full r i * 2^binom g r at e
    rw [h r hr,fg,pow_add] at e
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 2))
      (e.symm.trans (Nat.mul_comm _ _))

end Br4
