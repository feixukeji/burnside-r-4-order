import SlideLaw

/-! Lemma 17, the modified insertion after identifying two slots.
The three-term sum slides through any adjacent actor, even with square
classes present. A whole suffix may be attached after the congruence. -/
namespace Br4.Slide
open Burnside Subgroup Graded Engel Finset
variable {A : Type*} [Group A] {i j k : ℕ} {u v b c : A}
set_option maxHeartbeats 750000

def identityWord (u x b c : A) :=
  (bracket (triple x u b) c)⁻¹ * triple x (bracket u b) c

lemma lift_zero (e : ExpFour A) (u x b c : A) : identityWord u x b c ∈ L A 5 := by
  rw [identityWord,←q_eq]
  exact slide0 e u x b c

def source : B 4 := identityWord (x 0) (x 1) (x 2) (x 3)
lemma full : source ∈ joint 4 := by
  intro m hm
  have a (z : B 4) : bracket 1 z = 1 := by simp [bracket]
  have b (z : B 4) : bracket z 1 = 1 := by simp [bracket]
  simp only [source,identityWord,Graded.triple,Marks.term,Br4.erase,br_map,map_inv,map_mul,subst_x]
  interval_cases m <;> simp (config:={decide:=true}) only [if_true,if_false,a,b,one_mul,inv_one]

theorem slide (e : ExpFour A) (hu : u ∈ D A i) (hb : b ∈ D A j)
    (hc : c ∈ D A k) (x : A) :
    q (i+j+k+5) (bracket (triple x u b) c) =
    q (i+j+k+5) (triple x (bracket u b) c) := by
  let f (l : Fin 4) := if l=0 then u else if l=1 then x else if l=2 then b else c
  let w (n : ℕ) := if n=0 then i else if n=2 then j else if n=3 then k else 0
  have hf : ∀ m : Fin 4, lift e f (Burnside.x m) ∈ D A (w m.val) := by
    rintro ⟨m,hm⟩
    rw [lift_x]
    interval_cases m
    · exact hu
    · exact zero _
    · exact hb
    · exact hc
  have deep : source ∈ L (B 4) 5 := lift_zero (law 4) _ _ _ _
  have h := weighted_D e w (lift e f) hf full deep
  rw [show 5 + ∑ j ∈ range 4, w j = i+j+k+5 by norm_num [sum_range_succ,w];omega] at h
  simp only [source,identityWord,triple,Marks.term,map_mul,map_inv,br_map,lift_x] at h
  rw [q_eq]
  exact toL h (by omega)

lemma ideal_move {u v : A} (a : q (i+1) u = q (i+1) v) (h : In A i u) :
    In A i v := by
  have h' := In.deep (n:=i) (L_le_D _ _ (q_eq.mp a))
  simpa only [mul_inv_cancel_left] using h.mul h'

lemma ordinary (e : ExpFour A) (hu : u ∈ L A i) (b x : A) :
    In A (i+3) (triple x u b) := by
  induction i generalizing u b with
  | zero => exact triple_in e _ _ _
  | succ i ih =>
    refine lc_induct (p:=fun z => In A (i+1+3) (triple x z b)) u hu ?_ ?_ ?_ ?_
    · intro v hv a
      have h := slide e (L_le_D _ _ hv) (zero a) (zero b) x
      exact ideal_move (i:=i+4) h ((ih hv a).adj (zero b))
    · have z (a : A) : bracket 1 a = 1 := by simp [bracket]
      simp only [triple,Marks.term,z,one_mul]
      exact In.deep (one_mem _)
    · intro v w hv hw p q
      have h := triple_initial e (L_le_D _ _ hv) (L_le_D _ _ hw) (zero b) x
      rw [←map_mul] at h
      exact ideal_move h.symm (p.mul q)
    · intro v hv a
      have h := triple_initial e (L_le_D _ _ hv) (L_le_D _ _ ((L _ _).inv_mem hv)) (zero b) x
      have z (a : A) : bracket 1 a = 1 := by simp [bracket]
      rw [mul_inv_cancel] at h
      simp only [triple,Marks.term,z,one_mul,map_one] at h
      have g := inv_eq_of_mul_eq_one_right h.symm
      rw [←map_inv] at g
      exact ideal_move g a.inv

/-- A final insertion vanishes modulo R whenever its prefix lies in an
ordinary homogeneous component of degree ≥ 2. -/
theorem final_pair (e : ExpFour A) (hu : u ∈ L A (i+1)) (hc : c ∈ D A k) (x : A) :
    In A (i+1+k+3) (triple x u c) := by
  refine lc_induct (p:=fun a => In A (i+1+k+3) (triple x a c)) u hu ?_ ?_ ?_ ?_
  · intro v hv b
    have eq := slide e (L_le_D _ _ hv) (zero b) hc x
    rw [show i+1+k+3=i+3+k+1 by omega]
    rw [show i+0+k+5=i+3+k+1+1 by omega] at eq
    exact ideal_move eq ((ordinary e hv b x).adj hc)
  · have z (a : A) : bracket 1 a = 1 := by simp [bracket]
    simp only [triple,Marks.term,z,one_mul]
    exact In.deep (one_mem _)
  · intro v w hv hw p q
    have h := triple_initial e (L_le_D _ _ hv) (L_le_D _ _ hw) hc x
    rw [←map_mul] at h
    exact ideal_move h.symm (p.mul q)
  · intro v hv a
    have h := triple_initial e (L_le_D _ _ hv) (L_le_D _ _ ((L _ _).inv_mem hv)) hc x
    have z (a : A) : bracket 1 a = 1 := by simp [bracket]
    rw [mul_inv_cancel] at h
    simp only [triple,Marks.term,z,one_mul,map_one] at h
    have g := inv_eq_of_mul_eq_one_right h.symm
    rw [←map_inv] at g
    exact ideal_move g a.inv

theorem followed_pair (e : ExpFour A) (hu : u ∈ D A i) (hb : b ∈ D A j)
    (hc : c ∈ D A k) (x : A) :
    In A (i+j+k+4) (bracket (triple x u b) c) := by
  have a := final_pair e (br e hu hb) hc x
  rw [show i+j+1+k+3=i+j+k+4 by omega] at a
  exact ideal_move (slide e hu hb hc x).symm a

end Br4.Slide
