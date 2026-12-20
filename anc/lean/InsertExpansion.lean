import PairInsert

/-! In a cubic sum, putting the new pair into different columns
gives two equal terms under a reading invariant by interchange.
The terms in the same column are exactly consecutive insertions. -/
namespace Br4.LV
open Scalar
variable {I : Type} [DecidableEq I] {x y : I} {l w : List I}
set_option maxHeartbeats 1050000

def Sym (x y : I) (f : Scalar.Test I) :=
  ∀ a b c, f (a.map (Equiv.swap x y)) (b.map (Equiv.swap x y)) (c.map (Equiv.swap x y)) = f a b c

lemma Sym.prepend {f : Scalar.Test I} (h : Sym x y f) {z : I} (a : z ≠ x) (b : z ≠ y) :
    Sym x y (branch z f) := by
  intro r s t
  have g (l : List I) : (z::l).map (Equiv.swap x y) = z::l.map (Equiv.swap x y) := by
    rw [List.map_cons,Equiv.swap_apply_of_ne_of_ne a b]
  have p := h (z::r) s t
  have q := h r (z::s) t
  have k := h r s (z::t)
  rw [g] at p q k
  rw [branch,p,q,k];rfl

lemma Sym.adjacent {f : Scalar.Test I} (h : Sym x y f) (a b c : List I)
    (u : Block.Apart x y a) (v : Block.Apart x y b) (r : Block.Apart x y c) :
    branch y (branch x f) a b c =
      f (x::y::a) b c + f a (x::y::b) c + f a b (x::y::c) := by
  have h₁ := h (x::a) (y::b) c
  have h₂ := h (x::a) b (y::c)
  have h₃ := h a (x::b) (y::c)
  simp only [List.map_cons,Equiv.swap_apply_left,Equiv.swap_apply_right,
    u.fixed,v.fixed,r.fixed] at h₁ h₂ h₃
  simp only [branch,h₁,h₂,h₃]
  have e (a b c d e f : F) : a+b+c+(b+d+e)+(c+e+f)=a+d+f := by
    calc
      _ = a+d+f+(b+b)+(c+c)+(e+e) := by ac_rfl
      _ = _ := by simp [two]
  exact e _ _ _ _ _ _

omit [DecidableEq I] in
lemma apart_of_not (m : x ∉ w) (n : y ∉ w) : Block.Apart x y w :=
  fun _ hi => ⟨fun e => m (e ▸ hi),fun e => n (e ▸ hi)⟩

theorem spread_insert (nd : w.Nodup) (fresh : y ∉ w) {f : Scalar.Test I} (h : Sym x y f) :
    spread (expand x y w) f =
      spread w (fun a b c => f (expand x y a) (expand x y b) (expand x y c)) := by
  induction w generalizing f with
  | nil => rfl
  | cons i w ih =>
    obtain ⟨off,u⟩ := List.nodup_cons.mp nd
    simp only [List.mem_cons,not_or] at fresh
    by_cases e : i=x
    · subst i
      rw [expand_cons,expand_id _ off,spread,spread,spread]
      apply spread_congr
      intro a b c q
      have xoff := mt q.mem_iff.mp off
      have yoff := mt q.mem_iff.mp fresh.2
      simp only [List.mem_append,not_or] at xoff yoff
      rw [h.adjacent a b c (apart_of_not xoff.1.1 yoff.1.1)
        (apart_of_not xoff.1.2 yoff.1.2) (apart_of_not xoff.2 yoff.2)]
      simp only [branch,expand_cons,expand_id _ xoff.1.1,expand_id _ xoff.1.2,expand_id _ xoff.2]
    · rw [expand_other _ _ e,spread,spread,ih u fresh.2 (h.prepend e (Ne.symm fresh.1))]
      apply congrArg (spread w);funext a b c
      simp only [branch,expand_other _ _ e]

noncomputable def invariant (x y : I) (f : List I → F) := ∀ w, f (w.map (Equiv.swap x y))=f w

lemma insert_cube (nd : w.Nodup) (d : (expand x y w).Nodup) (fresh : y ∉ w)
    {f : List I → F} (h : invariant x y f) :
    applyTo f (cubic (expand x y w)) = applyTo f (j x y (cubic w)) := by
  have symm : Sym x y (onto f) := by
    intro a b c
    have e := h (a++b++c)
    simp only [List.map_append] at e
    simp only [onto,List.isEmpty_map,e]
  have e := read_cubic ((applyTo f).comp (j x y)) nd
  rw [LinearMap.comp_apply] at e
  rw [read_cubic _ d,e]
  simp only [app_wt,LinearMap.comp_apply,j_wt]
  rw [spread_insert nd fresh symm]
  apply congrArg (spread w)
  funext a b c
  simp only [onto,expand_append,expand_nil]

end Br4.LV
