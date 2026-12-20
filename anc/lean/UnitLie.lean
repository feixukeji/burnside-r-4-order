import ListAlgebra

/-! Each formal Lie monomial is the increment of a group word
modulo the cubic relations. This permits first variation by a
whole Lie monomial, including those that occur when changing roots. -/
namespace Br4.LV
noncomputable section
variable {I : Type} [DecidableEq I] {x y : I} {u v : V I}
set_option maxHeartbeats 900000

def IsIncrement (u : V I) := ∃ w, op u = op (inc w)

lemma single_inc (i : I) : IsIncrement (wt [i]) := ⟨[i],by rw [inc_one]⟩
lemma IsIncrement.square (h : IsIncrement u) : IsIncrement (u⊙u) := by
  obtain ⟨w,e⟩ := h
  exact ⟨w++w,by rw [inc_app,two,zero_add,op_mul,op_mul,e]⟩
lemma IsIncrement.product (h : IsIncrement u) (k : IsIncrement v) :
    IsIncrement (u + v + u⊙v) := by
  obtain ⟨w,a⟩ := h
  obtain ⟨s,b⟩ := k
  exact ⟨w++s,by simp only [inc_app,op_add,op_mul,a,b]⟩

lemma IsIncrement.br (h : IsIncrement u) (g : u ∈ marked x) (k : IsIncrement v) (m : v ∈ marked y) :
    IsIncrement (lie u v) := by
  obtain ⟨s,q⟩ := (h.product k).square
  refine ⟨s,Eq.trans ?_ q⟩
  have a := mul_has_left g v
  have b := mul_has_right m u
  have z {a b : V I} {i : I} (g : a ∈ marked i) (k : b ∈ marked i) :
      op (a⊙b) = 0 := by rw [op_mul,op_nil g k]
  rw [lie]
  simp only [LV.mul_add,LV.add_mul,op_add,z g g,z m m,z g a,z a g,z b m,z m b,z a a,zero_add,add_zero]
  exact add_comm _ _

lemma IsIncrement.run (h : IsIncrement u) (g : u ∈ marked x) (w : List I) :
    IsIncrement (act u w) ∧ act u w ∈ marked x := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨h,g⟩
  | append_singleton w a ih =>
    rw [act_last]
    exact ⟨ih.1.br ih.2 (single_inc a) (has (word _) List.mem_cons_self),
      add_mem (mul_has_left ih.2 _) (mul_has_right ih.2 _)⟩
lemma dyn_inc (x : I) (w : List I) : IsIncrement (dyn x (wt w)) := by
  rw [dyn,ad_wt]
  exact ((single_inc x).run (has (word _) List.mem_cons_self) w).1

lemma deriv_legal (s : List I) (q : IsIncrement u) (m : u ∈ marked x) :
    op (deriv (inc s) u)=0 := by
  let a := inc s
  have i : IsIncrement a := ⟨s,rfl⟩
  obtain ⟨w,e⟩ := i.product q
  have z : op (power (a + (u+a⊙u)))=0 := by
    rw [←_root_.add_assoc,power,op_mul,op_mul,e,op_cube]
  have n : u+a⊙u ∈ marked x := add_mem m (mul_has_right m _)
  have k : op (unit s ⊙ deriv a u) = 0 := by
    rw [op_zero_iff]
    intro f
    have t := op_zero_iff.mp z f
    rw [eval_power_add f n,show evaluate f (power a)=0 from eval_power f s,
      zero_add,deriv_right,deriv_times] at t
    rw [unit,add_mul,nil_mul];exact t
  rw [op_mul] at k
  have p := congrArg (fun z => op (unit s.reverse) * z) k
  simpa [←_root_.mul_assoc,op_inv] using p

lemma deriv_general (p : IsIncrement v) (q : IsIncrement u) (m : u ∈ marked x) :
    op (deriv v u)=0 := by
  obtain ⟨w,e⟩ := p
  have k := deriv_legal w q m
  simp only [deriv,op_add,op_mul,e] at k ⊢
  exact k

end
end Br4.LV
