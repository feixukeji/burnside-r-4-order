import Burnside.Actions

namespace Burnside.Model
open Binary

variable {a : ModelData} [Correct a] {i : Nat}

def route (a : ModelData) [Correct a] (i k : Nat) : V a →+ V a :=
  match k with
  | 0 => AddMonoidHom.id _
  | k+1 => (R a (digit a i)).comp (route a (parent a i) k)

def path (a : ModelData) [Correct a] (i : Nat) := route a i (deg a i)

lemma path_one (i : Nat) (hi : i<N) : path a i 1 = basis a i hi := by
  refine basis_ind a (P:=fun j => ∀ hj, path a j 1 = basis a j hj) ?_ ?_ i hi hi
  · intro _
    rw [path,zero_deg]
    rfl
  · intro j hj ne ih _
    have prop := ((info a j hj).2.1 ne).1
    rw [path,prop.2.2,route,AddMonoidHom.comp_apply,←path,ih prop.2.1,link hj ne]

lemma route_comm (c : Letter) (u : V a) (i k : Nat) :
    route a i k (S a c u) = S a c (route a i k u) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [route,AddMonoidHom.comp_apply,ih,actions_commute]

def times (u : V a) : V a →+ V a :=
  extend a (fun i => (path a i u).val) (fun _ _ => V.bound _)

instance : Mul (V a) := ⟨fun u v => times u v⟩
lemma mul_basis (u : V a) (i : Nat) (hi : i < N) : u * basis a i hi = path a i u :=
  V.ext (extend_basis _ _ i hi)

lemma vadd (u v w : V a) : u*(v+w) = u*v + u*w := map_add (times u) _ _
lemma vzero (u : V a) : u*0=0 := map_zero (times u)

lemma addv (u v w : V a) : (u+v)*w = u*w + v*w := by
  induction w using linear_ind with
  | hz => simp only [vzero,add_zero]
  | hs i hi => simp only [mul_basis,map_add]
  | ha x y hx hy => rw [vadd,hx,hy,vadd,vadd];abel

lemma left_act (u v : V a) (c : Letter) : S a c u * v = S a c (u*v) := by
  induction v using linear_ind with
  | hz => rw [vzero,vzero,map_zero]
  | hs i hi => rw [mul_basis,mul_basis];exact route_comm _ _ _ _
  | ha x y hx hy => rw [vadd,hx,hy,vadd,map_add]

lemma onev (u : V a) : (1:V a)*u = u := by
  induction u using linear_ind with
  | hz => exact vzero _
  | hs i hi => rw [mul_basis,path_one i hi]
  | ha u v hu hv => rw [vadd,hu,hv]

lemma vone (u : V a) : u*(1:V a) = u := by
  change u * basis a topBit top_lt = _
  rw [mul_basis,path,zero_deg]
  rfl

lemma zerov (u : V a) : (0 : V a)*u = 0 := by
  have h := addv 0 0 u
  rw [zero_add] at h
  exact (add_left_cancel (show (0:V a)*u + ((0:V a)*u) = (0:V a)*u + 0 by rwa [add_zero,eq_comm]))

lemma right_act (u v : V a) (c : Letter) : u * R a c v = R a c (u*v) := by
  induction u using left_ind with
  | hz => rw [zerov,zerov,map_zero]
  | h1 => rw [onev,onev]
  | ha x y hx hy => rw [addv,hx,hy,addv,map_add]
  | hs x b ih => rw [left_act,ih,left_act,actions_commute]

lemma product_assoc (u v w : V a) : u*v*w = u*(v*w) := by
  induction w using right_ind with
  | hz => rw [vzero,vzero,vzero]
  | h1 => rw [vone,vone]
  | ha x y hx hy => rw [vadd,hx,hy,vadd,vadd]
  | hr x c ih => rw [right_act,ih,right_act,right_act]

instance : Ring (V a) where
  mul_assoc := product_assoc
  one_mul := onev
  mul_one := vone
  zero_mul := zerov
  mul_zero := vzero
  left_distrib := vadd
  right_distrib := addv

instance (a : ModelData) [Correct a] : Nontrivial (V a) := by
  refine ⟨1,0,fun h => (bit_pos topBit).ne' ?_⟩
  have e := congrArg V.val h
  rw [val_one,V.zero] at e
  exact e

instance : CharP (V a) 2 := by
  apply (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
  rw [Nat.cast_ofNat, one_add_one_eq_two.symm]
  exact V.ext (Nat.xor_self _)

lemma mul_X (u : V a) (c : Letter) : u * X a c = R a c u := by
  rw [X,right_act,mul_one]

lemma X_mul (u : V a) (c : Letter) : X a c * u = S a c u := by
  rw [← S_one,left_act,one_mul]

lemma basis_cube (a : ModelData) [Correct a] (c : Letter) : (X a c)^3 = 0 := by
  rw [pow_succ,pow_two,mul_X,mul_X]
  exact V.ext (by rw [rc_val,rc_val,show (X a c).val = rc a c topBit from rc_basis _ top_lt];exact (letters a c).2)

lemma balanced (a : ModelData) [Correct a] : Cubic.Balanced (X a 0) := by
  intro u
  have aux : R a 0 (R a 0 (S a 0 u)) = S a 0 (R a 0 (S a 0 u)) := by
    induction u using linear_ind with
    | hz => simp
    | ha x y hx hy => simp only [map_add,hx,hy]
    | hs i hi =>
      apply V.ext
      rw [rc_val,lc_val,rc_val,lc_basis]
      exact (beq_iff_eq.mp (allBelow_spec (Bool.and_eq_true_iff.mp (Correct.laws (a:=a))).2 _ hi)).symm
  rw [pow_two,← mul_assoc,mul_assoc (X a 0) (X a 0) u,X_mul,mul_X,mul_X,mul_X,X_mul,
    actions_commute 0 0 (S a 0 u)]
  exact aux

end Burnside.Model
