import Consecutive

/-! If neither prescribed actor lies at one end, the two free
terminals there make all contributions to the cut sum cancel. -/
namespace Br4.Plane
open Tone Port
variable {J I : Type} [DecidableEq J] [DecidableEq I] {x y z : I}
  {l w : List I} {a b : Port I}
set_option maxHeartbeats 1000000

structure Twins (a b : Port I) (w : List I) : Prop where
  swap : ∀ f, event w (f ∘ Equiv.swap a b) = event w f
  vanish : ∀ f, f a = f b → event w f = 0

lemma head_twins (z : I) (w : List I) (m : z ∉ w) : Twins basePoint (actor z) (z::w) := by
  have e (f : Port I → Tone) :
      w.map ((f ∘ Equiv.swap basePoint (actor z)) ∘ actor) = w.map (f ∘ actor) := by
    apply List.map_congr_left
    intro i hi
    have ne : i ≠ z := fun h => m (h ▸ hi)
    simp [Equiv.swap_apply_of_ne_of_ne (show actor i ≠ basePoint by simp)
      (show actor i ≠ actor z by simp [ne])]
  constructor
  · intro f
    simp only [event,List.map_cons,e,Function.comp_apply,Equiv.swap_apply_left,
      Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne (show (tip : Port I) ≠ basePoint by simp)
      (show (tip : Port I) ≠ actor z by simp),comb,List.foldl_cons]
    rw [comm (f basePoint)]
  · intro f g
    have z0 (u : Tone) : bracket u u = zero := by cases u <;> rfl
    rw [event,List.map_cons,Function.comp_apply,g,comb,List.foldl_cons,z0]
    exact comb_zero zero _ _

lemma tail_twins (z : I) (w : List I) (m : z ∉ w) : Twins tip (actor z) (w++[z]) := by
  have e (f : Port I → Tone) :
      w.map ((f ∘ Equiv.swap tip (actor z)) ∘ actor) = w.map (f ∘ actor) := by
    apply List.map_congr_left
    intro i hi
    have ne : i ≠ z := fun h => m (h ▸ hi)
    simp [Equiv.swap_apply_of_ne_of_ne (show actor i ≠ tip by simp)
      (show actor i ≠ actor z by simp [ne])]
  constructor
  · intro f
    simp only [event,List.map_append,List.map_singleton,e,Function.comp_apply,Equiv.swap_apply_left,
      Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne (show (basePoint : Port I) ≠ tip by simp)
      (show (basePoint : Port I) ≠ actor z by simp),comb_append]
    rw [comm (f tip)]
  · intro f g
    have z0 (u : Tone) : bracket u u = zero := by cases u <;> rfl
    have d (u : Tone) : dot u zero = 0 := by cases u <;> rfl
    rw [event,List.map_append,List.map_singleton,Function.comp_apply,g,comb_append,z0,comb,d]

lemma transport (a b i j : J) (u v : Tone) (f : J → Tone) :
    put i j u v f ∘ Equiv.swap a b =
    put (Equiv.swap a b i) (Equiv.swap a b j) u v (f ∘ Equiv.swap a b) := by
  funext k
  have eq (r : J) : Equiv.swap a b k = r ↔ k = Equiv.swap a b r :=
    ⟨fun e => by rw [←e,Equiv.swap_apply_self],fun e => by rw [e,Equiv.swap_apply_self]⟩
  simp only [put,Function.comp_apply,eq]

theorem Fresh.cancel_free (h : Fresh x y l) (m : Twins a b w) (ha : a ∈ ports l)
    (hb : b ∈ ports l) (ne : a ≠ b) : both (ports l) (term x y w) = 0 := by
  obtain ⟨s,q⟩ : ∃ s, (a::b::s).Perm (ports l) :=
    ⟨_,List.cons_perm_iff_perm_erase.mpr ⟨ha,List.cons_perm_iff_perm_erase.mpr
      ⟨(List.mem_erase_of_ne ne.symm).mpr hb,List.Perm.refl _⟩⟩⟩
  have nd := q.nodup_iff.mpr (ports_nd h.nd)
  simp only [List.nodup_cons,List.mem_cons,not_or] at nd
  obtain ⟨ax,ay⟩ := h.on_ports.apart _ (List.Subset.refl _) _ ha
  obtain ⟨bx,by'⟩ := h.on_ports.apart _ (List.Subset.refl _) _ hb
  let σ := Equiv.swap a b
  have e (i j) : term x y w i j = term x y w (σ i) (σ j) := by
    rw [term,←m.swap,polar,transport,Equiv.swap_apply_of_ne_of_ne ax.symm bx.symm,
      Equiv.swap_apply_of_ne_of_ne ay.symm by'.symm,extra,transport]
    rfl
  have off (i) (hi : i ∈ s) : a ≠ i ∧ b ≠ i :=
    ⟨fun t => nd.1.2 (t.symm ▸ hi),fun t => nd.2.1 (t.symm ▸ hi)⟩
  rw [←both_perm q]
  apply both_cancel nd.2.2
  · simpa [σ] using e a b
  · intro i hi
    have k : σ i = i := Equiv.swap_apply_of_ne_of_ne (off i hi).1.symm (off i hi).2.symm
    rw [sym,sym,e a i,e i a,k,show σ a=b from Equiv.swap_apply_left _ _]
  · intro i hi j hj _
    apply m.vanish
    simp [polar,extra,put,ax,ay,bx,by',(off i hi).1,(off i hi).2,(off j hj).1,(off j hj).2]

end Br4.Plane
