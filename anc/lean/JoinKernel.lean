import KernelLine

/-! The hidden part of a consecutive insertion is represented by
a modified insertion into a shorter full cubic. The latter vanishes
modulo interchange when the shorter common cubic is zero. -/
namespace Br4.LV
open Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {l w : List I} {x y z t : I} {u v : V I}
set_option maxHeartbeats 1100000

lemma TwoNew.join_special (h : TwoNew x y l) (big : 3≤l.length) (s : Special (x::l) v)
    (mz : z ∈ l) (p : w.Perm l) :
    modify x y z (cubic w)+j x y v ∈ baseS x y (x::y::l) := by
  obtain ⟨w,a,b,e,rfl⟩ := last_two (l:=w) (by rw [p.length_eq];exact big)
  have r := h.order p
  have k := witness_special (x:=x) r.insert.nd e
  have t := k.perm r.insert.nd (p.cons x).symm
  have m := special_eq h.insert.nd (by simp;omega) t s
  have z₁ := h.map_bS (plus_rel _ m)
  have z₂ := r.obstruction
  rw [baseS_perm _ _ ((p.cons y).cons x)] at z₂
  rw [map_add] at z₁
  have g := add_mem z₂ z₁
  rw [bridge] at g
  have eq := h.mod_move mz (p.mem_iff.mp (by simp : b ∈ w++[a,b])) (rel_words _ (cubic_mem p))
  have t := add_mem eq g
  rwa [bridge] at t

theorem TwoNew.mod_rel (h : TwoNew x y l) (big : 3≤l.length)
    (mz : z∈l) (m : u ∈ plus l) : modify x y z u ∈ baseS x y (x::y::l) := by
  suffices k : plus l ≤ (baseS x y (x::y::l)).comap (modify x y z) from k m
  apply plus_le
  · intro s w t q n
    exact h.mod_proper mz (proper_mem q n)
  intro w q
  obtain ⟨v,s⟩ := exists_special h.insert.nd (by simp;omega)
  have t := h.join_special big s mz q
  have r := h.join_special big s mz (.refl _)
  rw [mem_comap,map_add]
  have g := add_mem t r
  rwa [add_add_add_comm,two,add_zero] at g

theorem TwoNew.join_Q (h : TwoNew x y l) (big : 3≤l.length)
    (mz : z∈l) (m : u ∈ Q (x::l)) :
    j x y u ∈ baseS x y (x::y::l) ∨
    j x y u + modify x y z (cubic l) ∈ baseS x y (x::y::l) := by
  obtain ⟨v,s⟩ := exists_special h.insert.nd (by simp;omega)
  rcases ordinary_cases h.insert.nd (by simp;omega) m s with e|e
  · exact .inl (h.map_bS e)
  have a := h.map_bS e
  rw [map_add] at a
  have b := h.join_special big s mz (.refl _)
  rw [add_comm] at b
  have g := add_mem a b
  rw [bridge] at g
  exact .inr g

theorem TwoNew.mod_zero (h : TwoNew x y l) (big : 4≤l.length) (res : l.length%4=2)
    (m : u ∈ Q (x::l)) : j x y u ∈ baseS x y (x::y::l) := by
  obtain ⟨z,mz⟩ := List.exists_mem_of_ne_nil l (by rintro rfl;simp at big)
  rcases h.join_Q (by omega) mz m with k|k
  · exact k
  exact (Submodule.add_mem_iff_left _ (h.mod_rel (by omega) mz
    (cube_zero_three h.nd big res))).mp k

end
end Br4.LV
