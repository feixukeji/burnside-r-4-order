import IdentifyPair

/-! Homogeneous words and tests on the graded quotient by the
Engel ideal. We use multiplicative notation for binary sums. The
index of a slot is its ordinary degree minus one. -/
namespace Br4.Forms
open Burnside Subgroup Graded
universe u
variable {A : Type u} {C : Type*} [Group A] [CommGroup C] {i j : ℕ} {u v : A}

structure Slot (A : Type*) [Group A] where
  idx : ℕ
  val : A
  mem : val ∈ D A idx

def letter (x : A) : Slot A := ⟨0,x,zero x⟩
def square (x : A) : Slot A := ⟨1,x^2,square_mem x⟩
def join (e : ExpFour A) (a b : Slot A) : Slot A :=
  ⟨a.idx+b.idx+1,bracket a.val b.val,D_br e a.mem b.mem⟩
def applyList (e : ExpFour A) (a : Slot A) (s : List (Slot A)) :=
  s.foldl (join e) a

structure Form (A C : Type*) [Group A] [CommGroup C] where
  run : ℕ → A → C
  mul : ∀ {i a b}, a ∈ D A i → b ∈ D A i → run i (a*b) = run i a * run i b
  kill : ∀ {i a}, Engel.In A i a → run i a = 1

namespace Form
variable (F : Form A C)

lemma congr (hu : u ∈ D A i) (eq : q (i+1) u = q (i+1) v) : F.run i u = F.run i v := by
  have h := L_le_D _ _ (q_eq.mp eq)
  have z := F.mul hu (D_anti _ (Nat.le_succ i) h)
  rw [mul_inv_cancel_left,F.kill (.deep h),mul_one] at z
  exact z.symm

lemma binary (e : ExpFour A) (hu : u ∈ D A i) : F.run i u * F.run i u = 1 := by
  rw [←F.mul hu hu,←pow_two]
  exact F.kill (.deep (D_square e hu))

def pull (e : ExpFour A) (x : Slot A) : Form A C where
  run i u := F.run (i+x.idx+1) (bracket u x.val)
  mul := by
    intro i a b ha hb
    have h := add_left e ha hb x.mem le_rfl
    rw [←map_mul] at h
    exact (F.congr (D_br e ((D _ _).mul_mem ha hb) x.mem) h).trans
      (F.mul (D_br e ha x.mem) (D_br e hb x.mem))
  kill := fun h => F.kill (.adj h x.mem)

def follow (e : ExpFour A) (s : List (Slot A)) : Form A C := s.foldr (fun x t => t.pull e x) F
def read (e : ExpFour A) (u : Slot A) (s : List (Slot A)) :=
  (F.follow e s).run u.idx u.val

lemma read_cons (e : ExpFour A) (u x : Slot A) (s : List (Slot A)) :
    F.read e u (x::s) = F.read e (join e u x) s := rfl
lemma read_nil (e : ExpFour A) (u : Slot A) : F.read e u [] = F.run u.idx u.val := rfl
lemma read_append (e : ExpFour A) (u : Slot A) (s t : List (Slot A)) :
    F.read e u (s++t) = F.read e (applyList e u s) t := by
  induction s generalizing u with
  | nil => rfl
  | cons x l ih =>
    rw [List.cons_append,read_cons,ih];rfl
lemma read_suffix (e : ExpFour A) (u : Slot A) (s t : List (Slot A)) :
    F.read e u (s++t) = (F.follow e t).read e u s := by
  simp only [read,follow,List.foldr_append]

lemma read_two (e : ExpFour A) (u : Slot A) (s : List (Slot A)) :
    F.read e u s * F.read e u s = 1 :=
  (F.follow e s).binary e u.mem

lemma product (s : List A) (h : ∀ u ∈ s, u ∈ D A i) :
    F.run i s.prod = (s.map (F.run i)).prod := by
  induction s with
  | nil => exact F.kill (.deep (one_mem _))
  | cons a s ih =>
    have g (v) (hv : v ∈ s) := h _ (List.mem_cons_of_mem a hv)
    rw [List.prod_cons,F.mul (h _ List.mem_cons_self) ((D _ _).list_prod_mem g),
      ih g,List.map_cons,List.prod_cons]

end Form

/-- Detection in the actual homogeneous quotient. -/
theorem separate (e : ExpFour A) (hu : u ∈ D A i)
    (h : ∀ (T : Type u) [CommGroup T] (f : Form A T), f.run i u = 1) :
    Engel.In A i u := by
  let H := Engel.ideal A i
  haveI : H.Normal := by
    constructor
    intro a ha b
    have p : bracket a b⁻¹ ∈ H :=
      Engel.In.deep (D_br e (Engel.inside e (show Engel.In A i a from ha)) (zero _))
    rw [show b*a*b⁻¹ = a*bracket a b⁻¹ by unfold bracket; group]
    exact H.mul_mem ha p
  let π := QuotientGroup.mk' H
  let S := (D A i).map π
  letI : CommGroup S := { S.toGroup with
    mul_comm := by
      rintro ⟨_,a,ha,rfl⟩ ⟨_,b,hb,rfl⟩
      apply Subtype.ext
      change Commute (π a) (π b)
      rw [←br_one,←br_map,←MonoidHom.mem_ker,QuotientGroup.ker_mk']
      exact Engel.In.deep (D_anti _ (by omega : i+1 ≤ i+i+1) (D_br e ha hb)) }
  let get (j : ℕ) (x : A) : S := by
    classical
    exact if p : j=i ∧ x ∈ D A i then ⟨π x,mem_map_of_mem _ p.2⟩ else 1
  have hit (x : A) (hx : x ∈ D A i) : (get i x).val = π x := by
    unfold get
    rw [dif_pos ⟨rfl,hx⟩]
  let f : Form A S := {
    run := get
    mul := by
      intro j a b ha hb
      by_cases eq : j=i
      · subst j;apply Subtype.ext
        rw [coe_mul,hit a ha,hit b hb,hit _ ((D _ _).mul_mem ha hb),map_mul]
      · simp [get,eq]
    kill := by
      intro j x hx
      by_cases eq : j=i
      · subst j;apply Subtype.ext;rw [hit x (Engel.inside e hx)]
        exact (QuotientGroup.eq_one_iff _).mpr hx
      · simp [get,eq] }
  have g : get i u = 1 := h S f
  have z := hit u hu
  rw [g,coe_one] at z
  exact (QuotientGroup.eq_one_iff _).mp z.symm
end Br4.Forms
