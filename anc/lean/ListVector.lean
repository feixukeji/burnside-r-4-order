import SpreadShuffles
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Linear combinations of words. The alphabet need not come with a
numbering. All the subspaces used below carry a specified list of actors. -/
namespace Br4.LV
noncomputable section
abbrev F := Scalar.F
abbrev V (I : Type) := List I →₀ F
abbrev End (I : Type) := V I →ₗ[F] V I

variable {I J D : Type} [AddCommGroup D] [Module F D]
variable {l w r : List I} {u v : V I}

def wt (w : List I) : V I := Finsupp.single w 1
def applyTo (f : List I → D) : V I →ₗ[F] D := Finsupp.linearCombination F f
def words (l : List I) := Submodule.span F {v : V I | ∃ w, w.Perm l ∧ v=wt w}

@[simp] lemma app_wt (f : List I → D) (w : List I) : applyTo f (wt w) = f w := by
  simp [applyTo,wt,Finsupp.linearCombination_single]

lemma two (a : D) : a+a=0 := by
  simpa only [add_smul,one_smul,zero_smul] using
    congrArg (fun t : F => t • a) (CharTwo.add_self_eq_zero 1)

lemma add_zero_iff (a b : D) : a+b=0 ↔ a=b :=
  ⟨fun e => add_right_cancel (e.trans (two b).symm),fun e => by rw [e,two]⟩

lemma eq_neg (a : D) : -a=a := neg_eq_of_add_eq_zero_left (two a)

lemma cases₂ (a : F) : a=0 ∨ a=1 := (show ∀ z : F, z=0 ∨ z=1 by decide) a

lemma span_ind {A : Set D} {d : D} (h : d ∈ Submodule.span F A) {p : D → Prop}
    (z : p 0) (m : ∀ v ∈ A, p v)
    (a : ∀ u v, u ∈ Submodule.span F A → v ∈ Submodule.span F A → p u → p v → p (u+v)) :
    p d := by
  induction h using Submodule.span_induction with
  | mem v hv => exact m v hv
  | zero => exact z
  | add u v g k t r => exact a u v g k t r
  | smul c v _ ih =>
    rcases cases₂ c with rfl|rfl
    · rwa [zero_smul]
    · rwa [one_smul]

lemma atom (q : w.Perm l) : wt w ∈ words l := Submodule.subset_span ⟨w,q,rfl⟩
lemma word (w : List I) : wt w ∈ words w := atom (.refl _)

lemma induction {p : V I → Prop} (h : u ∈ words l) (z : p 0)
    (a : ∀ w, w.Perm l → p (wt w))
    (g : ∀ u v, u ∈ words l → v ∈ words l → p u → p v → p (u+v)) :
    p u := by
  apply span_ind h z _ g
  rintro _ ⟨w,q,rfl⟩;exact a w q

lemma words_le {S : Submodule F (V I)} (h : ∀ w, w.Perm l → wt w ∈ S) :
    words l ≤ S := by
  rw [words,Submodule.span_le]
  rintro _ ⟨w,g,rfl⟩;exact h w g

lemma words_perm (q : w.Perm l) : words w = words l :=
  le_antisymm (words_le (fun _ g => atom (g.trans q))) (words_le (fun _ g => atom (g.trans q.symm)))

lemma eq_on (h : u ∈ words l) {f g : V I →ₗ[F] D}
    (e : ∀ w, w.Perm l → f (wt w) = g (wt w)) : f u = g u := by
  refine induction (p:=fun v => f v=g v) h (by simp) e ?_
  intro a b _ _ ha hb;rw [map_add,map_add,ha,hb]

lemma zero_on (h : u ∈ words l) {f : V I →ₗ[F] D}
    (e : ∀ w, w.Perm l → f (wt w) = 0) : f u = 0 :=
  eq_on h (g:=0) e

lemma maps_to (h : u ∈ words l) {g : V I →ₗ[F] D} {W : Submodule F D}
    (a : ∀ w, w.Perm l → g (wt w) ∈ W) : g u ∈ W :=
  (words_le (S:=W.comap g) a) h

lemma lin_ext {f g : V I →ₗ[F] D} (h : ∀ w, f (wt w) = g (wt w)) : f = g := by
  apply Finsupp.lhom_ext
  intro w c
  rcases cases₂ c with rfl|rfl
  · simp
  · exact h w

def sub (f : I → List J) : V I →ₗ[F] V J := applyTo fun w => wt (w.flatMap f)
def rename (f : I → J) : V I →ₗ[F] V J := applyTo fun w => wt (w.map f)
def rev : End I := applyTo fun w => wt w.reverse
def frame (a b : List I) : End I := applyTo fun w => wt (a++w++b)

@[simp] lemma sub_wt (f : I → List J) (w : List I) : sub f (wt w) = wt (w.flatMap f) := app_wt ..
@[simp] lemma rename_wt (f : I → J) (w : List I) : rename f (wt w) = wt (w.map f) := app_wt ..
@[simp] lemma rev_wt (w : List I) : rev (wt w) = wt w.reverse := app_wt ..
@[simp] lemma frame_wt (a b w : List I) : frame a b (wt w) = wt (a++w++b) := app_wt ..

lemma sub_mem (f : I → List J) (h : u ∈ words l) : sub f u ∈ words (l.flatMap f) :=
  maps_to h fun _ q => by rw [sub_wt];exact atom (q.flatMap_right _)

lemma rename_mem (f : I → J) (h : u ∈ words l) : rename f u ∈ words (l.map f) :=
  maps_to h fun _ q => by rw [rename_wt];exact atom (q.map _)

lemma frame_mem (a b : List I) (h : u ∈ words l) : frame a b u ∈ words (a++l++b) :=
  maps_to h fun _ q => by rw [frame_wt];exact atom ((q.append_left _).append_right _)

lemma rev_mem (h : u ∈ words l) : rev u ∈ words l :=
  maps_to h fun _ q => by rw [rev_wt];exact atom ((List.reverse_perm _).trans q)

lemma rename_comp {K : Type} (f : I → J) (g : J → K) (v : V I) :
    rename g (rename f v) = rename (g ∘ f) v := by
  have e : (rename g).comp (rename f) = rename (g ∘ f) := by
    apply lin_ext; intro w;simp
  exact LinearMap.congr_fun e _

@[simp] lemma rename_id (v : V I) : rename id v = v := by
  have e : rename (id : I → I) = LinearMap.id := by apply lin_ext;intro w;simp
  exact LinearMap.congr_fun e _
end
end Br4.LV
