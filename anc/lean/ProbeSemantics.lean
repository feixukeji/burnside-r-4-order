import ProbeData
import Rooted

namespace Br4.Probes
open Burnside Burnside.Model Burnside.Cubic Subgroup
variable {a : ModelData} [Correct a] [Stable a] {k r : ℕ}
attribute [local irreducible] Binary.bit topBit data

def assign (a : ModelData) [Correct a] : Tag → Aff (rep a)
  | none => Lists.trans a
  | some (j,b) => ⟨(fun _ => if b then 1 else 0),xs a j⟩

def realize (a : ModelData) [Correct a] [Stable a] (f : Test r) :=
  lift (Model.exponent a) (fun i => assign a (f i))

structure Accurate (a : ModelData) [Correct a] (k : ℕ) (s : ℕ × ℕ)
    (v : Aff (rep a)) : Prop where
  m : Close k s.1 (v.m 0)
  h : Close (k+1) s.2 (inc (rep a) v.g)

omit [Stable a] in
lemma started (a : ModelData) [Correct a] (c : Tag) :
    Accurate a 1 (start a c) (assign a c) := by
  cases c with
  | none =>
    constructor
    · exact Close.refl _ (1 : V a)
    · change Close 2 0 (inc (rep a) 1)
      rw [inc,map_one,CharTwo.add_self_eq_zero]
      exact Close.zero _ _
  | some t =>
    obtain ⟨j,b⟩ := t
    constructor
    · cases b
      · exact Close.zero _ _
      · exact Close.refl _ (1 : V a)
    · change Close 2 (rc a j topBit) (inc (rep a) (xs a j))
      rw [inc_x]
      apply Close.of_eq
      exact (rc_basis (a:=a) j top_lt).symm

omit [Stable a] in
lemma remove_inverse (j : Letter) {m : ℕ} {v : V a} (hv : v ∈ (filtration a).J m) :
    rep a (xs a j)⁻¹ * v - v ∈ (filtration a).J (m+1) := by
  have h : inc (rep a) (xs a j)⁻¹ ∈ (filtration a).J 1 := by
    rw [inv_inc,inc_x]
    exact (filtration a).left (X_degree a j) _
  have u := (filtration a).times h hv (show m+1 ≤ 1+m by omega)
  rwa [inc,add_mul,one_mul,←CharTwo.sub_eq_add] at u

lemma step_ok {v : Aff (rep a)} {s : ℕ × ℕ}
    (h : Accurate a (k+1) s v) (hv : v ∈ L (Aff (rep a)) k) (c : Tag) :
    Accurate a (k+2) (step a (k+1) s c) (bracket v (assign a c)) := by
  have init := (checks a).toConditions.ideal
  have act := Aff.actor_lower init hv
  cases c with
  | none =>
    have g : (bracket v (assign a none)).g = 1 := by simp [assign,Lists.trans,bracket]
    constructor
    · rw [Aff.comm_m,g,show (assign a none).g = 1 from rfl,
        show (assign a none).m 0 = 1 from rfl,show inc (rep a) 1 = 0 by
          rw [inc,map_one,CharTwo.add_self_eq_zero],mul_zero,mul_zero,one_mul,zero_add,add_zero]
      exact h.h
    · rw [g,inc,map_one,CharTwo.add_self_eq_zero]
      exact Close.zero _ _
  | some t =>
    obtain ⟨j,b⟩ := t
    let x := assign a (some (j,b))
    have hx : x.g = xs a j := rfl
    constructor
    · have m := Aff.translation_precision init hv x 0 (by omega) 0
      rw [hx,inc_x] at m
      have v' : inc (rep a) (bracket v x).g ∈ (filtration a).J (k+2) :=
        Aff.actor_lower init (next_mem hv x)
      have g : Close (k+2) 0 (inc (rep a) (bracket v x).g) := by
        apply (Close.zero _ _).change
        rwa [sub_zero]
      have z : Close (k+2) (if b then s.2 else 0)
          (x.m 0 * (inc (rep a) v.g + inc (rep a) (bracket v x).g)) := by
        change Close _ _ ((if b then (1 : V a) else 0) * _)
        split
        · rw [one_mul]
          simpa only [Nat.xor_zero] using h.h.add g
        · rw [zero_mul];exact Close.zero _ _
      exact (((h.m.r j).add z).change m).clipped
    · have g := Aff.actor_precision init hv x 0 (by omega)
      rw [hx,inc_x] at g
      have high := ((filtration a).J (k+2)).add_mem
        ((filtration a).mul (i:=k+1) (j:=1) act (X_degree a j))
        ((filtration a).times (X_degree a j) act (by omega))
      have err := ((filtration a).J (k+3)).add_mem g (remove_inverse j high)
      rw [sub_add_sub_cancel] at err
      exact (((h.h.r j).add (h.h.l j)).change err).clipped

def evalTail (g : Fin r → Aff (rep a)) (v : Aff (rep a)) (w : Candidate r) :=
  w.foldl (fun u i => bracket u (g i)) v

lemma run_ok {v : Aff (rep a)} {s : ℕ × ℕ} (f : Test r) (w : Candidate r)
    (h : Accurate a (k+1) s v) (hv : v ∈ L (Aff (rep a)) k) :
    run a f (k+1) s w =
    ((evalTail (fun i => assign a (f i)) v w).m 0).val >>> cap (k+1+w.length) := by
  induction w generalizing k s v with
  | nil => exact h.m
  | cons i w ih =>
    rw [run,List.length_cons,show k+1+(w.length+1)=k+1+1+w.length by omega]
    exact ih (step_ok h hv _) (next_mem hv _)

lemma image_tail (f : Test r) (w : Candidate r) (u : B r) :
    realize a f ((w.map x).foldl bracket u) =
      evalTail (fun i => assign a (f i)) (realize a f u) w := by
  induction w generalizing u with
  | nil => rfl
  | cons i w ih =>
    rw [List.map_cons,List.foldl_cons,ih,br_map,show realize a f (x i) =
      assign a (f i) by simp [realize]]
    rfl

lemma single_ok (a : ModelData) [Correct a] [Stable a] (f : Test r)
    (w : Candidate r) (hw : w.length = k+1) :
    single a f w = ((realize a f (Lists.evalList w)).m 0).val >>> cap (k+1) := by
  cases w with
  | nil => simp at hw
  | cons i w =>
    rw [single,Lists.evalList,image_tail,show realize a f (x i) = assign a (f i) by simp [realize]]
    have eq := run_ok f w (started a (f i)) (all_zero _)
    rw [List.length_cons] at hw
    rwa [show 0+1+w.length=k+1 by omega] at eq

end Br4.Probes
