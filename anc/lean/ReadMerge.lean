import ReadFamily

/-! An identified pair of opposite-end coefficient zero reduces to a square. The error maps to zero both under evaluation and under the difference modulo relations. -/
namespace Br4.Fold
open LV Forms
noncomputable section
variable {I A C : Type} [Group A] [AddCommGroup C] [Module F C]
variable {l w s t : List I} {x y z : I} {v : V I} {a : A} {f : I → Slot A} {u : Slot A}
variable (e : Burnside.ExpFour A) (G : Reading A C)
set_option maxHeartbeats 750000

variable [DecidableEq I]
open Submodule

def discarded (u : Slot A) (f : I → Slot A) (x y : I) (l : List I) :=
  LinearMap.ker (read e G u f) ⊓ (rel l).comap (diff x y)

theorem merge_space (p : Pair x y l) (a₁ : f x=letter a) (a₂ : f y=letter a)
    (big : 4≤l.length) :
    plus l ⊔ K x y l ≤ discarded e G u f x y l ⊔ adj x y l := by
  unfold discarded
  refine sup_le (le_trans ?_ le_sup_left) (sup_le (sup_le (le_trans ?_ le_sup_left)
    le_sup_right) (sep_le ?_))
  · exact le_inf ((plus_rel _).trans (kills_rel e G u f p.nd))
      (fun _ m => plus_rel _ (p.plus_diff m))
  · refine le_inf (kills_S e G (a₁.trans a₂.symm) _) ?_
    rintro _ ⟨r,_,rfl⟩
    rw [mem_comap,diff_sq];exact zero_mem _
  intro s z t q
  have b : (x::y::(s++z::t)).Perm l := (sep_order x y (List.Perm.refl (s++z::t))).symm.trans q
  have d : TwoNew x y (s++z::t) := ⟨b.nodup_iff.mpr p.nd⟩
  have len : 2≤(s++z::t).length := by
    have k := b.length_eq;simp at k ⊢;omega
  have m : z∈s++z::t := by simp
  have g := d.modified_adj m (LV.word _)
  have r := d.modified_zero m (LV.word _)
  obtain ⟨left,right⟩ := lone d.nd
  rw [sep_wt,sep_at _ _ left right,adj_perm _ _ b] at g
  rw [rel_perm b] at r
  refine mem_sup.mpr ⟨LV.modify x y z (wt (s++z::t)),?_,_,g,
    by rw [←_root_.add_assoc,LV.two,zero_add]⟩
  rw [mem_inf,LinearMap.mem_ker,mem_comap]
  exact ⟨modified_at e G u (s:=s) (z:=z) (t:=t) a₁ a₂ len d.nd (.refl _),r⟩

lemma merge (p : Insertion x y l) (a₁ : f x=letter a) (a₂ : f y=letter a)
    (big : 3≤l.length) (m : v ∈ words (y::l)) (z : ends x y v=0) :
    ∃ w ∈ words l, read e G u f v=read e G u f (j x y w) ∧
      diff x y v + phi x y w ∈ rel (y::l) := by
  obtain ⟨r,b,_⟩ := p.pair.expose
  have g := p.pair.end_decomp b m
  rw [z,zero_smul,add_zero] at g
  have h := merge_space e G (u:=u) p.pair a₁ a₂ (by simp;omega) g
  rw [← p.j_range] at h
  obtain ⟨d,⟨(hd : read e G u f d=0),(rd : diff x y d ∈ rel (y::l))⟩,_,⟨w,mw,rfl⟩,rfl⟩ := mem_sup.mp h
  exact ⟨w,mw,by rw [map_add,hd,zero_add],by
    rw [phi,LinearMap.comp_apply,map_add,_root_.add_assoc,LV.two,add_zero];exact rd⟩

theorem merge_zero (p : Insertion x y l) (a₁ : f x=letter a) (a₂ : f y=letter a)
    (big : 4≤l.length) (m : v ∈ words (y::l)) (z : ends x y v=0)
    (h : diff x y v ∈ Q (y::l)) : read e G u f v=0 := by
  obtain ⟨r,b,k,t⟩ := merge e G (u:=u) p a₁ a₂ (by omega) m z
  have g := (Q _).add_mem h (rel_Q p.pair.nd t)
  rw [←_root_.add_assoc,LV.two,zero_add] at g
  exact k.trans (join_hidden e G u p a₁ a₂ big (p.detect b g))

end
end Br4.Fold
