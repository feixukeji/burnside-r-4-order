import NamedLine

/-! Correcting one pair with another preserves the product of the two differences modulo paths. -/
namespace Br4.Fold
open LV Forms
noncomputable section
variable {I A C : Type} [Group A] [AddCommGroup C] [Module F C]
variable {l w s t : List I} {x y z : I} {v : V I} {a : A} {f : I → Slot A} {u : Slot A}
variable (e : Burnside.ExpFour A) (G : Reading A C)
set_option maxHeartbeats 1100000

variable [DecidableEq I] {i j' : I} {b : A}

lemma both_merge (u : Slot A) (t : TwoNew x y (i::j'::l)) (h : l≠[])
    (p : f x=letter a) (q : f y=letter a) (r : f i=letter b) (s : f j'=letter b)
    (m : v ∈ words (y::x::i::j'::l)) :
    ∃ w ∈ words (x::i::j'::l), read e G u f v=read e G u (assign f x (square a)) w ∧
      diff x y (diff i j' v) + phi x y (diff i j' w) ∈ Q (y::x::i::j'::l) := by
  cases l with
  | nil => contradiction
  | cons z l =>
    let L := i::j'::z::l
    obtain ⟨d,n,h₁,h₂,h₃⟩ := extra_strong e G u t r s
    let c := ends x y v
    have g := (words _).add_mem m ((words _).smul_mem c n)
    have z₁ : ends x y (v+c • d)=0 := by
      rw [map_add,map_smul,h₁,smul_eq_mul,mul_one];exact LV.two _
    obtain ⟨w,mw,read₀,rem⟩ := merge e G (u:=u) t.insert p q (by simp) g z₁
    rw [map_add,map_smul,h₂,smul_zero,add_zero,join_read e G u t.insert p q mw] at read₀
    refine ⟨w,mw,read₀,?_⟩
    have a₁ : i∈L := by simp [L]
    have b₁ : j'∈L := by simp [L]
    have remote : Remote x y i j' :=
      ⟨(t.apart i a₁).1.symm,(t.apart _ b₁).1.symm,(t.apart i a₁).2.symm,(t.apart _ b₁).2.symm⟩
    have ij : Pair i j' (y::x::L) :=
      ⟨t.insert.pair.nd,by simp [L],by simp [L],(show TwoNew i j' (z::l) from ⟨t.nd⟩).pair.ne⟩
    have d₁ := ij.diff_Q (rel_Q ij.nd rem)
    rw [map_add,remote.swap,remote.split,map_add,map_smul,map_add,map_smul,
      add_right_comm] at d₁
    exact (Submodule.add_mem_iff_left _ (Submodule.smul_mem _ c
      (t.insert.pair.diff_Q (rel_Q t.insert.pair.nd h₃)))).mp d₁

end
end Br4.Fold
