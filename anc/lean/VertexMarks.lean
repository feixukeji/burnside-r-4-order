import EdgeMarks

/-! The next-mark test kills a vertex word either by insufficient marks at the selected singleton or by a cubic in the marked layer. -/
namespace Br4.NextMark
open Burnside Forms
noncomputable section
variable {i s : ℕ}
set_option maxHeartbeats 1100000

open Marks
def lettersAt (w : List (Fin s)) := w.map (letter ∘ Burnside.x)

lemma letters_cost (w : List (Fin s)) : cost (lettersAt w)=w.length := by
  simp [lettersAt,cost,List.map_map,Function.comp_def,letter]

lemma vertex_word (j z : Fin s) (w : List (Fin s)) :
    Engel.item j j z w=feed (x j) (lettersAt (z::j::j::w)) := by
  have e : Engel.basic j j z=term (x j) (x z) (x j) (x j) := by
    simp [Engel.basic,Graded.triple,term,bracket]
  rw [Engel.item,e,feed,lettersAt,act,act,List.foldl_map,List.foldl_cons,
    List.foldl_cons,List.foldl_cons]
  rfl

lemma short_vertex {μ : Mark (i+1) → Fin s} (hi : 3≤ i) (P : Chart (i+1))
    (j z : Fin s) (w : List (Fin s)) (n : (Polar.fiber μ j).length≤2) :
    capture hi μ P (Engel.item j j z w)=0 := by
  apply capture_trivial
  have k : markedMap μ (x j)=((Polar.fiber μ j).map (Marks.b _)).prod := marked_eval μ j
  let T := (Polar.fiber μ j).toFinset
  have g : ∀ i∈Polar.fiber μ j, i∈T := fun _ m => List.mem_toFinset.mpr m
  have b₁ := bracket_left (usage_first _ g) (markedMap μ (x z))
  rw [vertex_word,feed,act_map,lettersAt,List.map_cons,List.map_cons,List.map_cons,
    act_cons,act_cons,act_cons]
  simp only [Function.comp_apply,letter,k]
  rw [usage_high (usage_product (usage_product b₁ _ g) _ g)
    (by have e : T.card≤(Polar.fiber μ j).length := List.toFinset_card_le _;omega),act_one]

lemma other_vertex {μ : Mark (i+1) → Fin s} (hi : 3≤ i) (P : Chart (i+1))
    {c j z : Fin s} {a b : Mark (i+1)} (n : Polar.fiber μ c=[a,b])
    (e : j≠c) (h : z≠c) (w : List (Fin s)) (d : w.length+3=i) (m : c∈w) (nd : w.Nodup) :
    capture hi μ P (Engel.item j j z w)=0 := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp m
  have k := LV.lone nd
  let u := letter (x j)
  let V := z::j::j::l
  have off : ∀ v∈u::(lettersAt V++lettersAt r), other c v := by
    intro v m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨j,e,Or.inl rfl⟩
    rw [lettersAt,lettersAt,←List.map_append] at m
    obtain ⟨t,p,rfl⟩ := List.mem_map.mp m
    exact ⟨t,fun g => (show c∉V++r from by simp [V,e.symm,h.symm,k.1,k.2]) (g ▸ p),Or.inl rfl⟩
  have deg : u.idx+cost (lettersAt V++letter (x c)::lettersAt r)=i := by
    rw [cost_append,letters_cost,cost_cons,letters_cost]
    simp [V,letter,u] at d ⊢;omega
  have w₀ : lettersAt (z::j::j::(l++c::r))=lettersAt V++letter (x c)::lettersAt r := by
    simp [lettersAt,V]
  erw [vertex_word,w₀,capture_at hi μ P n off deg]
  simp only [V,lettersAt,List.map_cons,List.cons_append,Function.comp_apply,u,Fold.raised_letter]
  rw [Fold.swap,Fold.value,cube_zero,toAdd_one]

end
end Br4.NextMark
