import WordTests

/-! A group of affine permutations of the test space. Each marked letter
acts by a unipotent operator or a translation. -/
namespace Br4.Marks
open Burnside Subgroup
variable {I A : Type*} [DecidableEq I] [CommGroup A]

abbrev P (I A : Type*) [DecidableEq I] [CommGroup A] := Equiv.Perm (E I A)

def translate (b : E I A) : P I A :=
  Function.Involutive.toPerm (fun f => f*b) (by intro f; dsimp only; rw [mul_assoc,invol,mul_one])

def turn (i : I) : P I A := Function.Involutive.toPerm (action [i]) (action_twice i)
def generators (I A : Type*) [DecidableEq I] [CommGroup A] : Set (P I A) :=
  Set.range translate ∪ Set.range turn

abbrev H (I A : Type*) [DecidableEq I] [CommGroup A] := closure (generators I A)

lemma involutive_gen {g : P I A} (hg : g ∈ generators I A) : g⁻¹=g := by
  rcases hg with ⟨b,rfl⟩|⟨i,rfl⟩ <;> rfl

def affine (g : P I A) := ∃ (w : List I) (b : E I A), ∀ f, g f = action w f * b

lemma affine_mul {g t : P I A} (h : affine g) (ht : t ∈ generators I A) :
    affine (g*t) := by
  obtain ⟨w,b,e⟩ := h
  rcases ht with ⟨c,rfl⟩|⟨i,rfl⟩
  · refine ⟨w,action w c * b,fun f => ?_⟩
    change g (f*c) = _
    rw [e,map_mul,mul_assoc]
  · refine ⟨i::w,b,fun f => ?_⟩
    change g (action [i] f) = _
    rw [e,action_cons i w f]

lemma is_affine (g : H I A) : affine g.val := by
  obtain ⟨g,hg⟩ := g
  change affine g
  induction hg using Subgroup.closure_induction_right with
  | one => exact ⟨[],1,fun f => by rw [action_nil,mul_one];rfl⟩
  | mul_right _ _ _ ht h => exact affine_mul h ht
  | mul_inv_cancel _ _ _ ht h => rw [involutive_gen ht];exact affine_mul h ht

theorem four (I A : Type*) [DecidableEq I] [CommGroup A] : ExpFour (H I A) := by
  intro g
  obtain ⟨w,b,h⟩ := is_affine g
  apply Subtype.ext
  apply Equiv.Perm.ext
  intro f
  simp only [Subgroup.coe_mul,pow_succ,pow_zero,Subgroup.coe_one,
    Equiv.Perm.mul_apply,Equiv.Perm.one_apply,h]
  exact four_iter w b f

def slide (b : E I A) : H I A :=
  ⟨translate b,subset_closure (Or.inl ⟨b,rfl⟩)⟩
def key (i : I) : H I A :=
  ⟨turn i,subset_closure (Or.inr ⟨i,rfl⟩)⟩

def sliding : E I A →* H I A where
  toFun := slide
  map_one' := by
    apply Subtype.ext; apply Equiv.Perm.ext
    intro f; change f * 1 = f; exact mul_one f
  map_mul' b c := by
    apply Subtype.ext;apply Equiv.Perm.ext
    intro f; change f*(b*c) = f*c*b
    rw [mul_assoc,mul_comm b]

lemma slide_inj : Function.Injective (sliding (I:=I) (A:=A)) := by
  intro b c h
  have t := congrArg (fun g : H I A => g.val 1) h
  change 1*b = 1*c at t
  simpa using t

lemma slide_br (b : E I A) (i : I) :
    bracket (slide b) (key i) = slide (shift [i] b) := by
  apply Subtype.ext
  apply Equiv.Perm.ext
  intro f
  change action [i] (action [i] f * b) * b = f * shift [i] b
  rw [map_mul,action_twice,action_one i b,mul_assoc,
    mul_comm b (shift [i] b),mul_assoc (shift [i] b),invol,mul_one]

/-- The directions forgotten by a letter. For translations all
directions are allowed. -/
def directions (i : Option I) : Subgroup (E I A) where
  carrier := {a | ∀ j ∈ i, ∀ w : List I, j ∈ w → a.val w = 1}
  one_mem' := by intros j _ w _;rfl
  mul_mem' := by
    intro a b ha hb j hj w hw
    change a.val w * b.val w = 1
    rw [ha j hj w hw,hb j hj w hw,one_mul]
  inv_mem' := by
    intro a ha j hj w hw
    change (a.val w)⁻¹ = 1
    rw [ha j hj w hw,inv_one]

lemma shift_dir {a : E I A} {i : Option I} (h : a ∈ directions i) (s : List I) :
    shift s a ∈ directions i :=
  fun j hj w hw => h j hj (s++w) (List.mem_append_right _ hw)

lemma direction_stable {a : E I A} {i : Option I} (ha : a ∈ directions i)
    (g : H I A) : ∃ d ∈ directions i, ∀ v : E I A, g.val (v*a) = g.val v*d := by
  obtain ⟨w,b,h⟩ := is_affine g
  have hh : action w a ∈ directions i := by
    apply (directions i).mul_mem ha
    apply Subgroup.list_prod_mem
    intro y hy
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hy
    exact shift_dir ha s
  refine ⟨_,hh,fun v => ?_⟩
  rw [h,h,map_mul,mul_right_comm]

/-- Permutations translating each coset of directions i by an element
of that coset's direction subgroup. -/
def flat (i : Option I) (g : H I A) :=
  ∀ v : E I A, ∃ d ∈ directions i, ∀ a ∈ directions i, g.val (v*a) = v*a*d

lemma flat_at {i : Option I} {g : H I A} (h : flat i g) (v : E I A) :
    ∃ d ∈ directions i, g.val v = v*d := by
  obtain ⟨d,hd,e⟩ := h v
  exact ⟨_,hd,by simpa using e 1 (one_mem _)⟩

lemma flat_mul {i : Option I} {g h : H I A} (a : flat i g) (b : flat i h) : flat i (g*h) := by
  intro v
  obtain ⟨d,hd,e⟩ := a v
  obtain ⟨f,hf,t⟩ := b v
  refine ⟨f*d,(directions i).mul_mem hf hd,fun p hp => ?_⟩
  change g.val (h.val (v*p)) = _
  rw [t p hp,mul_assoc,e _ ((directions i).mul_mem hp hf),mul_assoc,mul_assoc,mul_assoc]

lemma flat_sq {i : Option I} {g : H I A} (h : flat i g) : g^2 = 1 := by
  rw [pow_two]
  apply Subtype.ext;apply Equiv.Perm.ext
  intro v
  obtain ⟨d,hd,e⟩ := h v
  have a : g.val v = v*d := by simpa using e 1 (one_mem _)
  change g.val (g.val v) = v
  rw [a,e _ hd,mul_assoc,invol,mul_one]

lemma flat_conj {i : Option I} {g : H I A} (h : flat i g) (z : H I A) :
    flat i (z*g*z⁻¹) := by
  intro v
  obtain ⟨d,hd,e⟩ := h (z.val⁻¹ v)
  obtain ⟨w,hw,t⟩ := direction_stable hd z
  refine ⟨w,hw,fun p hp => ?_⟩
  obtain ⟨b,hb,k⟩ := direction_stable hp z⁻¹
  change z.val (g.val (z.val⁻¹ (v*p))) = _
  have m : z.val⁻¹ (v*p) = z.val⁻¹ v * b := k v
  rw [m,e _ hb,t,←m,show z.val (z.val⁻¹ (v*p)) = v*p from z.val.apply_symm_apply _]

def flats (i : Option I) : Subgroup (H I A) where
  carrier := {g | flat i g}
  one_mem' := fun v => ⟨1,one_mem _,fun p _ => (mul_one _).symm⟩
  mul_mem' := flat_mul
  inv_mem' := by
    intro a h
    have e := flat_sq h
    rw [pow_two] at e
    rw [inv_eq_of_mul_eq_one_left e];exact h

instance flats_normal (i : Option I) : (flats (A:=A) i).Normal :=
  ⟨fun _ h g => flat_conj h g⟩

lemma slide_flat (b : E I A) : slide b ∈ flats none :=
  fun _ => ⟨b,by simp [directions],fun _ _ => rfl⟩

lemma key_flat (i : I) : key (A:=A) i ∈ flats (some i) := by
  intro v
  have hd : shift [i] v ∈ directions (some i) := by
    intro j hj w hw
    have eq : j = i := by symm; simpa using hj
    subst j
    exact v.property.2.1 (i::w) (by simp [hw])
  refine ⟨_,hd,fun a ha => ?_⟩
  have t : shift [i] a = 1 := by
    apply Subtype.ext
    funext w
    exact ha i (by simp) (i::w) List.mem_cons_self
  change action [i] (v*a) = _
  rw [action_one,map_mul,t,mul_one]

end Br4.Marks
