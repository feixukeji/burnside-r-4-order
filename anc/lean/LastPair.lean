import ReadMerge
import EndCorrection

/-! Uniqueness of the odd representative and the dimension bound with one unmerged pair. -/
namespace Br4.Fold
open LV Forms
noncomputable section
variable {I A C : Type} [Group A] [AddCommGroup C] [Module F C]
variable {l w s t : List I} {x y z : I} {v : V I} {a : A} {f : I → Slot A} {u : Slot A}
variable (e : Burnside.ExpFour A) (G : Reading A C)
set_option maxHeartbeats 1100000

open Submodule Module
variable [DecidableEq I] {r : V I}

lemma last_choice (p : Pair x y l) (a₁ : f x=letter a) (a₂ : f y=letter a)
    (big : 5≤l.length) (m : v ∈ words l) (n : r ∈ words l) (z : ends x y v=ends x y r)
    (g : diff x y v ∈ Q l) (h : diff x y r ∈ Q l) :
    read e G u f v=read e G u f r := by
  rw [←LV.add_zero_iff,←map_add]
  refine merge_zero e G p.previous a₁ a₂ (by have := p.prev_length;omega) ?_ ?_ ?_
  · rw [words_perm (List.perm_cons_erase p.right).symm]
    exact add_mem m n
  · rw [map_add,z,LV.two]
  rw [Q_perm (List.perm_cons_erase p.right).symm,map_add]
  exact add_mem g h

lemma shift (p : Insertion x y l) (a₁ : f x=letter a) (a₂ : f y=letter a)
    (big : 3≤l.length) (m : v ∈ words (y::l)) (n : r ∈ words (y::l)) (z : ends x y r=1) :
    ∃ w ∈ words l, read e G u f v=ends x y v • read e G u f r + read e G u f (j x y w) := by
  have g := (words _).add_mem m ((words _).smul_mem (ends x y v) n)
  obtain ⟨w,mw,h,_⟩ := merge e G (u:=u) p a₁ a₂ big g (by rw [map_add,map_smul,z,smul_eq_mul,mul_one,LV.two])
  rw [map_add,map_smul] at h
  exact ⟨w,mw,by rw [←h,add_comm (read e G u f v),←_root_.add_assoc,LV.two,zero_add]⟩

theorem last_rank (p : Insertion x y l) (a₁ : f x=letter a) (a₂ : f y=letter a)
    (big : 4≤l.length) (u : Slot A) (n : r ∈ words (y::l)) (z : ends x y r=1) :
    finrank F ↥((words (y::l)).map (read e G u f)) ≤ b (l.length+1)+1 := by
  let D := span F {read e G u f r}
  have t : finrank F D ≤ 1 := by
    have t := one_dim_bound (⊥ : Submodule F C) (read e G u f r)
    rw [bot_sup_eq,finrank_bot,zero_add] at t
    exact t
  have h := represented D ((words (y::l)).map (read e G u f)) (words l) (Q l)
    ((read e G u f).comp (j x y)) (by
      rintro _ ⟨v,m,rfl⟩
      obtain ⟨w,mw,k⟩ := shift e G (u:=u) p a₁ a₂ (by omega) m n z
      exact mem_sup.mpr ⟨_,D.smul_mem _ (subset_span (Set.mem_singleton _)),_,
        mem_map_of_mem mw,k.symm⟩) (Q_sub _) (by
      intro v m
      rw [mem_comap,LinearMap.comp_apply,join_hidden e G u p a₁ a₂ big m]
      exact zero_mem _)
  rw [rank_sub,exact_image p.nd (by omega)] at h
  omega

lemma correction_merge (p : TwoNew x y l) (a₁ : f x=letter a) (a₂ : f y=letter a)
    (big : 2≤l.length) (c : Correction e G u f x y (y::x::l)) :
    family e G (u::letter a::letter a::l.map f) ≤ family e G (u::square a::l.map f) := by
  obtain ⟨r,n,z,h⟩ := c
  have q : (y::x::l).map f = letter a::letter a::l.map f := by simp [a₁,a₂]
  have k : (x::l).map (assign f x (square a)) = square a::l.map f := by
    rw [List.map_cons,assign_self,assign_off _ _ _ p.fresh.left]
  rw [←q,family_image]
  rintro _ ⟨v,m,rfl⟩
  obtain ⟨w,mw,g⟩ := shift e G (u:=u) p.insert a₁ a₂ (by simp;omega) m n z
  rw [g,h,smul_zero,zero_add,join_read e G u p.insert a₁ a₂ mw,←k]
  exact read_mem e G _ _ mw

end
end Br4.Fold
