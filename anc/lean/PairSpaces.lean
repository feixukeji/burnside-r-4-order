import EndCriterion

/-! The S, J and K subspaces of Section 3 in the binary list
presentation. The integer n is the number of actors, so the
multilinear component has arity n+1. -/
namespace Br4.PairSpaces
open Subgroup EndTest
noncomputable section
variable {n : ℕ} {x y : Fin (n+1)}
abbrev W (n : ℕ) := Cubic.W n
abbrev T (n : ℕ) := Cubic.Space n
abbrev B := Multiplicative Scalar.F
def atom (w : W n) := Cubic.project n (Cubic.basis w)
def change (x y : Fin (n+1)) (l : W n) := atom (l.map (Equiv.swap x y)) * (atom l)⁻¹
def S (x y : Fin (n+1)) := closure (Set.range (change x y))
def J (x y : Fin (n+1)) := S x y ⊔
  closure {v : T n | ∃ s t, v=atom (s++x::y::t)}
def K (x y : Fin (n+1)) := J x y ⊔
  closure {v : T n | ∃ s z t, v=atom (s++x::z::y::t)}

lemma atom_zero {l : W n} (h : ¬l.Perm (Cubic.letters n)) : atom l = 1 := by
  rw [atom,Cubic.basis,dif_neg (fun k => h ((Cubic.valid _).mp k)),map_one]

lemma atom_two (l : W n) : atom l * atom l = 1 := by
  rw [atom,←map_mul,←pow_two,Burnside.coords_exponent,map_one]

lemma onto_words (v : T n) :
    ∃ l : List (W n), (∀ w ∈ l, w.Perm (Cubic.letters n)) ∧ (l.map atom).prod = v := by
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (Cubic.rows n) v
  obtain ⟨l,h,rfl⟩ := Cubic.words_for u
  refine ⟨l,h,?_⟩
  rw [map_list_prod,List.map_map];rfl

lemma liftable (x y : Fin (n+1)) :
    ∃ f : T n →* B, ∀ w : W n, w.Perm (Cubic.letters n) → f (atom w) = test x y w :=
  Cubic.lift_test _ (EndTest.allowed x y)

def read (x y : Fin (n+1)) : T n →* B := Classical.choose (liftable x y)

lemma read_atom (x y : Fin (n+1)) {w : W n} (h : w.Perm (Cubic.letters n)) :
    read x y (atom w) = test x y w := Classical.choose_spec (liftable x y) _ h

lemma valid_swap (hx : x ∈ Cubic.letters n) (hy : y ∈ Cubic.letters n) (w : W n) :
    (w.map (Equiv.swap x y)).Perm (Cubic.letters n) ↔ w.Perm (Cubic.letters n) := by
  have m := swap_perm (List.nodup_cons.mp (Cubic.nod n)).2 hx hy
  have h (v : W n) (p : v.Perm (Cubic.letters n)) :
      (v.map (Equiv.swap x y)).Perm (Cubic.letters n) := (p.map _).trans m
  refine ⟨fun p => ?_,h _⟩
  have z := h _ p
  rw [List.map_map,show (⇑(Equiv.swap x y) ∘ ⇑(Equiv.swap x y)) = id from
    funext (Equiv.swap_apply_self x y),List.map_id] at z
  exact z

lemma le_ker (hn : 4 ≤ n) (hx : x ∈ Cubic.letters n) (hy : y ∈ Cubic.letters n) :
    K x y ≤ (read x y).ker := by
  have zero (s w t : W n) (l : w.length ≤ 1) : read x y (atom (s++x::(w++y::t))) = 1 := by
    by_cases h : (s++x::(w++y::t)).Perm (Cubic.letters n)
    · have z := h.length_eq.trans (Cubic.len _)
      rw [read_atom x y h,exact_test (h.nodup_iff.mpr (List.nodup_cons.mp (Cubic.nod n)).2)]
      apply if_neg
      rintro ⟨rfl,rfl⟩
      simp only [List.length_append,List.length_nil,List.length_cons] at z
      omega
    · rw [atom_zero h,map_one]
  rw [K,J,S,sup_le_iff,sup_le_iff,closure_le,closure_le,closure_le]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro _ ⟨v,rfl⟩
    rw [SetLike.mem_coe,MonoidHom.mem_ker,change,map_mul,map_inv,mul_inv_eq_one]
    by_cases h : v.Perm (Cubic.letters n)
    · rw [read_atom _ _ ((valid_swap hx hy v).mpr h),read_atom _ _ h,swap_test]
    · rw [atom_zero h,atom_zero (mt (valid_swap hx hy v).mp h)]
  · rintro _ ⟨s,t,rfl⟩; exact MonoidHom.mem_ker.mpr (zero s [] t (by simp))
  · rintro _ ⟨s,z,t,rfl⟩; exact MonoidHom.mem_ker.mpr (zero s [z] t le_rfl)

lemma ordered (hx : x ∈ Cubic.letters n) (hy : y ∈ Cubic.letters n) (ne : x ≠ y) :
    ∃ m, (x::y::m).Perm (Cubic.letters n) :=
  ⟨((Cubic.letters n).erase x).erase y,List.cons_perm_iff_perm_erase.mpr
    ⟨hx,List.cons_perm_iff_perm_erase.mpr ⟨(List.mem_erase_of_ne ne.symm).mpr hy,List.Perm.refl _⟩⟩⟩

lemma onto (hx : x ∈ Cubic.letters n) (hy : y ∈ Cubic.letters n) (ne : x ≠ y) :
    Function.Surjective (read x y) := by
  obtain ⟨m,h⟩ := ordered hx hy ne
  have p := ((List.perm_append_singleton y m).cons x).trans h
  intro v
  have cases' : ∀ t : B, t = 1 ∨ t = Multiplicative.ofAdd 1 := by decide
  rcases cases' v with rfl|rfl
  · exact ⟨1,map_one _⟩
  · refine ⟨_,(read_atom x y p).trans ?_⟩
    have d := p.nodup_iff.mpr (List.nodup_cons.mp (Cubic.nod n)).2
    exact (exact_test (s:=[]) (t:=[]) (w:=m) (x:=x) (y:=y) d).trans (if_pos ⟨rfl,rfl⟩)
end
end Br4.PairSpaces
