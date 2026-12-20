import WitnessAffine

/-! The affine filtration on the group of tests of Theorem 14.
A translation in degree n has no readings on words longer than h+1-n.
The linear increment of a group element in weight n+1 raises degree
by n+1. -/
namespace Br4.Witness
open Burnside Scalar
variable {r n k : ℕ} {u v : E r} {g h : Pair r}

def Small (n : ℕ) (u : E r) := ∀ w : Letters r, r+1 < n + w.length → u.val w = 0
lemma Small.trivial (n : ℕ) : Small n (0:E r) := fun _ _ => rfl
lemma Small.start (u : E r) : Small 0 u := fun w hw => u.property.1 w (by omega)
lemma Small.add (a : Small n u) (b : Small n v) : Small n (u+v) := by
  intro w hw
  change u.val w + v.val w = 0
  rw [a w hw,b w hw,zero_add]
lemma Small.sub (a : Small n u) (b : Small n v) : Small n (u-v) := by
  rw [sub_eq_add_neg,neg_eq_of_add_eq_zero_left (invol v)]
  exact a.add b
lemma Small.down (a : Small n u) (h : k ≤ n) : Small k u := fun w hw => a w (by omega)
lemma Small.vanish (a : Small n u) (h : r+1 < n) : u = 0 :=
  Subtype.ext (funext fun w => a w (by omega))

lemma Small.push (a : Small n u) (w : Letters r) : Small (n+w.length) (shift w u) := by
  intro l h
  exact a (w++l) (by rw [List.length_append];omega)

lemma Small.diff (a : Small n u) (w : Letters r) : Small (n+1) (Witness.diff w u) := by
  suffices aux : ∀ l : List (Letters r), (∀ x ∈ l, x ≠ []) →
      Small (n+1) (multiple l u) from aux _ (fun _ h => Cubic.nonempty_sub h)
  intro l
  induction l with
  | nil => intro;exact Small.trivial _
  | cons s l ih =>
    intro h
    have hl := List.length_pos_iff.mpr (h s List.mem_cons_self)
    exact ((a.push s).down (by omega)).add (ih (fun x hx => h _ (List.mem_cons_of_mem _ hx)))

lemma Small.inc (a : Small n u) (g : Pair r) : Small (n+1) (g.inc u) := by
  obtain ⟨w,e⟩ := g.positive
  rw [Pair.inc_apply,e,show action w u = u + Witness.diff w u from rfl,add_sub_cancel_left]
  exact a.diff w
lemma Small.linear (a : Small n u) (g : Pair r) : Small n (g.lin u) := by
  rw [Pair.linear]
  exact a.add ((a.inc g).down (by omega))

structure Filter (n : ℕ) (g : Pair r) : Prop where
  vector : Small n g.tr
  operator : ∀ k, ∀ u : E r, Small k u → Small (k+n+1) (g.inc u)

lemma Filter.all (g : Pair r) : Filter 0 g := ⟨Small.start _,fun _ _ a => a.inc g⟩

lemma Filter.one (n : ℕ) : Filter n (1 : Pair r) := by
  refine ⟨Small.trivial _,?_⟩
  intro k u _
  rw [Pair.inc_apply,Pair.lin_one,sub_self];exact Small.trivial _

lemma Filter.mul (a : Filter n g) (b : Filter n h) : Filter n (g*h) := by
  refine ⟨(b.vector.linear g).add a.vector,?_⟩
  intro k u hu
  have e : (g*h).inc u = g.lin (h.inc u) + g.inc u := by
    simp only [Pair.inc_apply,Pair.lin_mul,map_sub];abel
  rw [e]
  exact ((b.operator _ _ hu).linear g).add (a.operator _ _ hu)

lemma Filter.inv (a : Filter n g) : Filter n g⁻¹ := by
  change Filter n (g^3)
  rw [pow_succ,pow_two]
  exact (a.mul a).mul a

lemma Filter.next (a : Filter n g) (h : Pair r) : Filter (n+1) (bracket g h) := by
  constructor
  · rw [Pair.br_tr]
    exact ((a.operator 0 _ (Small.start _) |>.down (by omega)).add
      (a.vector.inc h)).linear _
  intro k u hu
  rw [Pair.br_lin]
  exact (((a.operator (k+1) _ (hu.inc h)).down (by omega)).add
    (((a.operator k _ hu).inc h).down (by omega))).linear _

theorem filtered (hg : g ∈ L (Pair r) n) : Filter n g := by
  induction n generalizing g with
  | zero => exact Filter.all _
  | succ n ih =>
    exact lc_induct (p:=Filter (n+1)) g hg (fun _ h b => (ih h).next b)
      (Filter.one _) (fun _ _ _ _ a b => a.mul b) (fun _ _ a => a.inv)

theorem stop (h : g ∈ L (Pair r) (r+2)) : g = 1 := by
  have f := filtered h
  apply Pair.ext
  · apply AddMonoidHom.ext
    intro u
    rw [Pair.linear,Pair.lin_one,(f.operator 0 u (Small.start u)).vanish (by omega),add_zero]
  · exact f.vector.vanish (by omega)

lemma tr_prod (hg : Filter (r+1) g) (hh : Filter (r+1) h) :
    (g*h).tr = h.tr + g.tr := by
  rw [Pair.tr_mul,Pair.linear,(hg.operator _ _ hh.vector).vanish (by omega),add_zero]

end Br4.Witness
