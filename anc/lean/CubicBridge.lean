import ListDimension

/-! Transport the dimension calculation to the binary cubic
presentation of the group, with no hypothesis on the diagonal. -/
namespace Br4.LV
open Submodule Module
noncomputable section
variable {n : ℕ}
set_option maxHeartbeats 1250000

instance module_lists (n : ℕ) : Module F (Additive (Cubic.Space n)) :=
  AddCommGroup.zmodModule (n:=2) (by
    intro v
    rw [two_smul]
    apply Additive.toMul.injective
    rw [toMul_add,←pow_two,toMul_zero]
    obtain ⟨a,e⟩ := QuotientGroup.mk'_surjective (Cubic.rows n) v.toMul
    rw [←e,←map_pow,Burnside.coords_exponent,map_one])

def realize (n : ℕ) : V (Fin (n+1)) →ₗ[F] Additive (Cubic.Space n) :=
  applyTo (fun w => Additive.ofMul (PairSpaces.atom w))

lemma realize_wt (w : Cubic.W n) : realize n (wt w) = Additive.ofMul (PairSpaces.atom w) :=
  app_wt ..

lemma realize_rel (n : ℕ) : rel (Cubic.letters n) ≤ LinearMap.ker (realize n) := by
  apply rel_le
  intro s w t h
  rw [LinearMap.mem_ker,LV.row,cubic,map_list_sum,map_list_sum,List.map_map,List.map_map]
  simp only [Function.comp_def,frame_wt,realize_wt]
  exact congrArg Additive.ofMul (Cubic.test.2 s w t h)

lemma read_lift (f : Test (Fin (n+1))) (m : rel (Cubic.letters n) ≤ LinearMap.ker f) :
    ∃ g : Cubic.Space n →* Bit, ∀ v ∈ words (Cubic.letters n),
      (g (realize n v).toMul).toAdd = f v := by
  have ok : Marks.allowed (Cubic.letters n) (fun w => Multiplicative.ofAdd (f (wt w))) := by
    refine ⟨fun _ _ => by rw [←ofAdd_add,two,ofAdd_zero],?_⟩
    intro s w t h
    have z := LinearMap.mem_ker.mp (m (row_mem h))
    rw [read_row_sum] at z
    exact congrArg Multiplicative.ofAdd z
  obtain ⟨g,e⟩ := Cubic.lift_test _ ok
  refine ⟨g,?_⟩
  intro u p
  refine induction (p:=fun v => (g (realize n v).toMul).toAdd=f v) p ?_ ?_ ?_
  · simp
  · intro w h
    rw [realize_wt,toMul_ofMul]
    exact congrArg Multiplicative.toAdd (e w h)
  · intro a b _ _ ha hb;rw [map_add (realize n),map_add f,toMul_add,map_mul,toAdd_mul,ha,hb]

theorem realize_kernel (n : ℕ) :
    words (Cubic.letters n) ⊓ LinearMap.ker (realize n) = rel (Cubic.letters n) := by
  refine le_antisymm ?_ (le_inf (rel_words _) (realize_rel n))
  intro v mv
  apply separation
  intro f h
  obtain ⟨g,e⟩ := read_lift f h
  rw [←e v mv.1,LinearMap.mem_ker.mp mv.2,toMul_zero,map_one,toAdd_one]

theorem realize_onto (n : ℕ) :
    (words (Cubic.letters n)).map (realize n) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  obtain ⟨w,k,e⟩ := PairSpaces.onto_words v.toMul
  have g : total w ∈ words (Cubic.letters n) := part_total (p:=fun s => s.Perm _) k
  refine ⟨_,g,?_⟩
  rw [total,map_list_sum,List.map_map]
  simp only [Function.comp_def,realize_wt]
  exact congrArg Additive.ofMul e

theorem cubic_rank (n : ℕ) : finrank F (Additive (Cubic.Space n)) = dim (Cubic.letters n) := by
  have g := rank_null (words (Cubic.letters n)) (realize n)
  rw [realize_kernel,realize_onto,finrank_top] at g
  unfold dim;omega

theorem cubic_order (n : ℕ) (h : 1≤n) :
    Nat.card (Cubic.Space n) = 2^(b (n+1)+defect (n+1)) := by
  have nd := (List.nodup_cons.mp (Cubic.nod n)).2
  have e := card_pow (Additive (Cubic.Space n))
  rw [cubic_rank,exact_dim nd (by rw [Cubic.len];exact h),Cubic.len] at e
  exact e

end
end Br4.LV
