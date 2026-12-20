import AssignedBlocks

/-! Evaluating any lifted combination after identifying the three indices is the same as evaluating the narrow word with a square and an ordinary input. -/
namespace Br4.Fold
open LV Forms
noncomputable section
variable {I A C : Type} [Group A] [AddCommGroup C] [Module F C]
variable {l w s t : List I} {x y z : I} {v : V I} {a : A} {f : I → Slot A} {u : Slot A}
variable (e : Burnside.ExpFour A) (G : Reading A C)
set_option maxHeartbeats 1100000

variable {p : Blocks I} {i j k : I} [DecidableEq I]

lemma Same.rest (h : Same f ((i,j,k)::p)) (d : (wide ((i,j,k)::p) l).Nodup) (u : Slot A) :
    Same (assign f i u) p ∧ names (assign f i u) p=names f p := by
  have eq {a b c} (m : (a,b,c) ∈ p) :
      assign f i u a=f a ∧ assign f i u b=f b ∧ assign f i u c=f c := by
    have t := (wide_third d).ins
    have nd : i ∉ wide p l := fun z => (List.nodup_cons.mp t.nd).1 (by simp [z])
    have fa (v : I) (r : v∈[a,b,c]) : assign f i u v=f v := by
      have n : v∈wide p l := List.mem_append_left _ (List.mem_flatMap.mpr ⟨(a,b,c),m,r⟩)
      exact if_neg (fun e : v=i => nd (e ▸ n))
    exact ⟨fa _ (by simp),fa _ (by simp),fa _ (by simp)⟩
  constructor
  · intro a b c m
    obtain ⟨v,b₁,b₂,b₃⟩ := h.tail _ _ _ m
    rw [(eq m).1,(eq m).2.1,(eq m).2.2]
    exact ⟨v,b₁,b₂,b₃⟩
  apply List.map_congr_left
  rintro ⟨a,b,c⟩ m
  simp [(eq m).1]

theorem read_all (u : Slot A) (d : (wide p l).Nodup) (h : Same f p) :
    ∃ g : I → Slot A, (narrow p l).map g = twins (names f p) ++ l.map f ∧
      ∀ v ∈ words (narrow p l), read e G u f (unfoldAll p v) = read e G u g v := by
  induction p generalizing l f with
  | nil => exact ⟨f,rfl,fun _ _ => rfl⟩
  | cons r p ih =>
    rcases r with ⟨i,j,k⟩
    obtain ⟨a,q,s,b⟩ := h.first
    obtain ⟨g₁,g₂⟩ := h.rest d (square a)
    obtain ⟨g,x,r⟩ := ih (wide_omit d) g₁
    have u₁ := wide_third d
    have t : TwoNew i k (wide p l) := ⟨u₁.ins.nd⟩
    have l₁ : i∉l := fun m => t.fresh.left (List.mem_append_right _ m)
    rw [g₂,List.map_cons,List.map_cons,assign_self,assign_off _ _ _ l₁,
      show assign f i (square a) k=letter a from (if_neg u₁.both.ne.symm).trans b] at x
    refine ⟨g,?_,?_⟩
    · rw [narrow_cons,narrow_layout]
      rw [narrow_layout] at x
      rw [List.map_cons,List.map_cons,LV.smallList,List.map_append]
      rw [LV.smallList,List.map_append,List.map_cons,List.map_cons] at x
      obtain ⟨r₁,r₂⟩ := List.append_inj x (by
        have z := narrow_len p []
        rw [narrow_layout,LV.smallList,List.append_nil,List.length_nil] at z
        rw [List.length_map,twins_length,names_len,z];omega)
      rw [List.cons.injEq,List.cons.injEq] at r₂
      rw [r₁,r₂.1,r₂.2.1,r₂.2.2,show names f ((i,j,k)::p)=a::names f p from
        by simp [names,q,letter],twins,List.cons_append,List.cons_append]
    intro v m
    have b₁ := (words_perm (narrow_two i k p l)).ge m
    have w := (words_perm (wide_two i k p l)).le (chain_mem (wide_omit d) b₁).1
    rw [unfoldAll,LinearMap.comp_apply,lifted,LinearMap.comp_apply,
      fan_same e G (q.trans s.symm) (s.trans b.symm),join_read e G u u₁.ins q s w]
    exact r v b₁

end
end Br4.Fold
