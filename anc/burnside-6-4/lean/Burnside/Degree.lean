import Burnside.Algebra

namespace Burnside.Model
open Binary

variable {a : ModelData} [Correct a] {i j : Nat}

def cut (a : ModelData) (i : ℕ) : AddSubgroup (V a) where
  carrier := {x | x.val < bit (cap i)}
  zero_mem' := bit_pos _
  add_mem' := fun hx hy => Nat.xor_lt_two_pow hx hy
  neg_mem' := fun hx => hx

lemma route_bound {v : V a} (h : v.val < bit (cap i)) (j n : Nat) :
    (route a j n v).val < bit (cap (i+n)) := by
  induction n generalizing j with
  | zero => exact h
  | succ n ih =>
    rw [route,AddMonoidHom.comp_apply]
    exact right_raises _ (ih _)

def filtration (a : ModelData) [Correct a] : Filtration (V a) where
  J := cut a
  base := by
    apply eq_top_iff.mpr
    intro v _
    change v.val < bit (cap 0)
    rw [cap_zero];exact v.bound
  down := by
    intro n m h v hv
    exact lt_of_lt_of_le (show v.val < bit (cap m) from hv) (bit_mono (cap_mono h))
  mul := by
    intro i j u v hu hv
    apply linear_bound (f:=fun k => (path a k u).val) (n:=cap j) _ hv
    intro k hk
    exact (route_bound (v:=u) (i:=i) hu k (deg a k)).trans_le
      (bit_mono (cap_mono (Nat.add_le_add_left (degree_le a hk) i)))
  stop := by
    apply eq_bot_iff.mpr
    intro u hu
    change u.val < bit (cap 18) at hu
    rw [cap_out le_rfl] at hu
    exact V.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hu))

lemma filtered {v : V a} : v ∈ (filtration a).J i ↔ v.val < bit (cap i) := Iff.rfl

lemma X_degree (a : ModelData) [Correct a] (x : Letter) : X a x ∈ (filtration a).J 1 :=
  right_raises (i:=0) (u:=(1:V a)) x ((filtration a).zero _)

def g (a : ModelData) [Correct a] (c : Letter) : (V a)ˣ where
  val := 1+X a c
  inv := 1+X a c+(X a c)^2
  val_inv := by
    rw [mul_add,add_mul,add_mul,one_mul,mul_add,mul_one,one_mul,← pow_two,← pow_succ',basis_cube]
    calc
      _ = 1 + ((X a c + X a c) + ((X a c)^2 + (X a c)^2)) := by abel
      _ = 1 := by simp [CharTwo.add_self_eq_zero]
  inv_val := by
    rw [mul_add,mul_one,add_mul,add_mul,one_mul,← pow_two,← pow_succ,basis_cube,add_zero]
    calc
      _ = 1 + ((X a c + X a c) + ((X a c)^2 + (X a c)^2)) := by abel
      _ = 1 := by simp [CharTwo.add_self_eq_zero]

def H (a : ModelData) [Correct a] := Subgroup.closure (Set.range (g a))
abbrev Actors (a : ModelData) [Correct a] := ↥(H a)
def xs (a : ModelData) [Correct a] (c : Letter) : Actors a :=
  ⟨g a c,Subgroup.subset_closure (Set.mem_range_self _)⟩
def rep (a : ModelData) [Correct a] : Actors a →* V a :=
  (Units.coeHom _).comp (H a).subtype

lemma faithful (a : ModelData) [Correct a] : Function.Injective (rep a) :=
  fun _ _ e => Subtype.ext (Units.ext e)

lemma generates (a : ModelData) [Correct a] : Subgroup.closure (Set.range (xs a)) = ⊤ := by
  have h : (Subgroup.closure (Set.range (xs a))).map (H a).subtype = H a := by
    rw [MonoidHom.map_closure,←Set.range_comp]
    rfl
  apply eq_top_iff.mpr
  intro u _
  obtain ⟨v,hv,he⟩ := (show u.val ∈ (Subgroup.closure (Set.range (xs a))).map (H a).subtype by
    rw [h];exact u.property)
  exact (show v = u from Subtype.ext he) ▸ hv

lemma rep_x (a : ModelData) [Correct a] (i : Letter) : rep a (xs a i) = 1 + X a i := rfl
lemma rep_neg (a : ModelData) [Correct a] (i : Letter) :
    rep a (xs a i)⁻¹ = 1 + X a i + (X a i)^2 := rfl

lemma inc_x (a : ModelData) [Correct a] (i : Letter) :
    Cubic.inc (rep a) (xs a i) = X a i := by
  rw [Cubic.inc,rep_x,add_comm 1,add_assoc,CharTwo.add_self_eq_zero,add_zero]

end Burnside.Model
