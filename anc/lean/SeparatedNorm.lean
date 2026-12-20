import PolyRead

/-! The two local identities for separated insertion. We use
H−1 for a product H of any number of involutory units. -/
namespace Br4.Patch
open LV
noncomputable section
variable {I : Type} [DecidableEq I] {x y z t : I} {w : List I} {f : Reading I}
set_option maxHeartbeats 1100000

abbrev hole (x y z : I) : V I := wt [x,z,y]

lemma Policy.sigma (h : Policy x y true f) (a : z≠x) (b : z≠y)
    (g : Block.Apart x y w) (c : t≠x) (d : t≠y) :
    evaluate f (LV.symm (inc w) (wt [t]+inc w⊙wt [t]) (hole x y z)) = 0 := by
  have k := (h.four a b g t c d).verified sep_ok
  rw [exchange_val] at k
  have e : poly (code x y z [t] w) [X,Z,Y] = hole x y z := by
    rw [poly_cons,poly_cons,poly_cons,poly_nil,mul_nil]
    change inc [x]⊙(inc [z]⊙inc [y]) = _
    rw [inc_one,inc_one,inc_one,wt_wt,wt_wt];rfl
  rw [e,show code x y z [t] w A=w by rfl,show code x y z [t] w T=[t] by rfl,inc_one] at k
  exact k

lemma Policy.bridge (h : Policy x y true f) (a : z≠x) (b : z≠y) (g : Block.Apart x y w) :
    evaluate f (wt [x]⊙(inc w⊙wt [z] + wt [z]⊙inc w)⊙wt [y]) =
    evaluate f (inc w⊙hole x y z + hole x y z⊙inc w + inc w⊙hole x y z⊙inc w) := by
  have k := (h.three a b g).verified cycle_ok
  apply (LV.add_zero_iff _ _).mp
  let r := code x y z [] w
  have rx : r X=[x] := rfl
  have ry : r Y=[y] := rfl
  have rz : r Z=[z] := rfl
  have ra : r A=w := rfl
  change (cyclicTerms.map (val r f)).sum=0 at k
  simp only [cyclicTerms,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    val_poly,poly_cons,poly_nil,mul_nil,rx,ry,rz,ra,inc_one] at k
  have m : hole x y z = wt [x]⊙wt [z]⊙wt [y] := by rw [wt_wt,wt_wt];rfl
  simp only [m,LV.mul_add,LV.add_mul,LV.mul_assoc,map_add (evaluate f),_root_.add_assoc]
  exact k

lemma Policy.derivative (h : Policy x y true f) (a : z≠x) (b : z≠y) (g : Block.Apart x y w) :
    evaluate f (deriv (inc w) (hole x y z))=0 := by
  induction w using List.reverseRecOn with
  | nil => simp [deriv]
  | append_singleton w t ih =>
    have k : Block.Apart x y w := fun i m => g i (List.mem_append_left _ m)
    have v := g t (by simp)
    have m : wt [t]+inc w⊙wt [t] ∈ part (fun r => t ∈ r) :=
      add_mem (part_atom List.mem_cons_self) (mul_has_right (part_atom List.mem_cons_self) _)
    rw [inc_app,inc_one,_root_.add_assoc,deriv_add,map_add,map_add,ih k,eval_deriv f m,
      h.sigma a b k v.1 v.2,add_zero,add_zero]

lemma Policy.left_derivative (h : Policy x y true f) (a : z≠x) (b : z≠y)
    (g : Block.Apart x y w) :
    evaluate f (inc w⊙deriv (inc w) (hole x y z)) = 0 := by
  let v := deriv (inc w) (hole x y z)
  have e : evaluate f (inc w⊙v) = ((evaluate f).comp (after v)) (inc w) := rfl
  rw [show deriv (inc w) (hole x y z) = v from rfl,e]
  apply part_zero (part_inc w)
  intro u hu
  have p : Block.Apart x y u := fun i m => g _ (hu m)
  rw [LinearMap.comp_apply,after_eq,wt_mul,←eval_frame]
  exact (h.context p (by simp [Block.Apart])).derivative a b g

theorem Policy.insert_norm (h : Policy x y true f) (a : z≠x) (b : z≠y)
    (g : Block.Apart x y w) :
    evaluate f (power (inc w + (hole x y z + inc w⊙hole x y z)))=0 := by
  have m : hole x y z ∈ part (fun u => z ∈ u) := part_atom (by simp)
  have r : hole x y z + inc w⊙hole x y z ∈ part (fun u => z ∈ u) :=
    add_mem m (mul_has_right m _)
  rw [eval_power_add f r,eval_power,deriv_right,deriv_times,map_add,h.derivative a b g,
    h.left_derivative a b g,add_zero,add_zero]

end
end Br4.Patch
