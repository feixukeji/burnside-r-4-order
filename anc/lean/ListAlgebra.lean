import LieSupport

/-! Left multiplication on the universal list algebra. Equality in
this endomorphism ring is precisely agreement on all legal tests.
The kernel on a fixed squarefree support is the ordinary cubic subspace. -/
namespace Br4.LV
open Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {s t : List I} {u v : V I}
set_option maxHeartbeats 600000

def radical (I : Type) [DecidableEq I] : Submodule F (V I) :=
  ⨅ f : Reading I, LinearMap.ker (evaluate f)

lemma mem_rad : u ∈ radical I ↔ Agree u 0 := by
  simp only [radical,mem_iInf,LinearMap.mem_ker,Agree,map_zero]

abbrev Quot (I : Type) [DecidableEq I] := V I ⧸ radical I
abbrev Op (I : Type) [DecidableEq I] := Module.End F (Quot I)
abbrev down (I : Type) [DecidableEq I] := (radical I).mkQ

lemma down_zero : down I u = 0 ↔ Agree u 0 := by
  rw [down,mkQ_apply,Submodule.Quotient.mk_eq_zero,mem_rad]

lemma down_eq : down I u = down I v ↔ Agree u v := by
  rw [←add_zero_iff,←map_add,down_zero]
  simp only [Agree,map_add,map_zero,add_zero_iff]

def op (u : V I) : Op I :=
  (radical I).mapQ (radical I) (times u) (by
    intro v m
    have k := (mem_rad.mp m).left u
    rw [mul_zero] at k
    exact mem_rad.mpr k)

lemma op_apply (u v : V I) : op u (down I v)=down I (u⊙v) := rfl

lemma op_ext {f g : Op I} (h : ∀ v : V I, f (down I v)=g (down I v)) : f=g := by
  apply LinearMap.ext
  intro z
  obtain ⟨v,rfl⟩ := (radical I).mkQ_surjective z
  exact h v

lemma op_eq : op u=op v ↔ Agree u v := by
  constructor
  · intro e
    have k := LinearMap.congr_fun e (down I (wt []))
    rw [op_apply,op_apply,mul_nil,mul_nil] at k
    exact down_eq.mp k
  · intro e
    apply op_ext
    exact fun w => down_eq.mpr (e.right w)

@[simp] lemma op_zero : op (0 : V I)=0 := by
  apply op_ext;intro v;rw [op_apply,zero_mul,map_zero];rfl
@[simp] lemma op_one : op (wt ([] : List I))=1 := by
  apply op_ext;intro v;rw [op_apply,nil_mul];rfl
@[simp] lemma op_add (u v : V I) : op (u+v) = op u + op v := by
  apply op_ext;intro w;rw [LinearMap.add_apply,op_apply,op_apply,op_apply,add_mul,map_add]
@[simp] lemma op_mul (u v : V I) : op (u⊙v) = op u * op v := by
  apply op_ext
  intro w;rw [op_apply,Module.End.mul_apply,op_apply,op_apply,mul_assoc]

lemma op_zero_iff : op u=0 ↔ Agree u 0 := by rw [←op_eq,op_zero]

lemma op_rel (m : u ∈ rel s) : op u=0 := op_zero_iff.mpr (Agree.row m)
lemma rel_op (n : s.Nodup) (m : u ∈ words s) : op u=0 ↔ u ∈ rel s :=
  ⟨fun h => Agree.ordinary n m (op_zero_iff.mp h),op_rel⟩

lemma op_sandwich {x : I} (h : u ∈ marked x) (k : v ∈ marked x) (a : V I) :
    op u * op a * op v = 0 := by
  rw [←op_mul,←op_mul];exact op_zero_iff.mpr (again_middle h k a)
lemma op_nil {x : I} (h : u ∈ marked x) (k : v ∈ marked x) : op u * op v = 0 := by
  rw [←op_mul];exact op_zero_iff.mpr (again h k)

lemma op_cube (s : List I) : op (inc s) * op (inc s) * op (inc s) = 0 := by
  rw [←op_mul,←op_mul,op_zero_iff]
  intro f
  rw [map_zero];exact eval_power f s

lemma op_rev (s : List I) : op (inc s.reverse) = op (inc s) + op (inc s) * op (inc s) := by
  rw [op_eq.mpr (reverse_inc s),op_add,op_mul]

lemma op_unit (s : List I) : op (unit s) = 1+op (inc s) := by rw [unit,op_add,op_one]
lemma op_inv (s : List I) : op (unit s.reverse) * op (unit s) = 1 := by
  rw [←op_mul,op_eq.mpr (unit_inverse s),op_one]

end
end Br4.LV
