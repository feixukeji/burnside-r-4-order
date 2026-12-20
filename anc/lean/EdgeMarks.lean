import PassNames

/-! At weight s+1 use an equivalent edge lift with its repeated index outside the two active labels. Every summand then repeats a single mark. -/
namespace Br4.NextMark
open Burnside Forms
noncomputable section
variable {i s : ℕ}
set_option maxHeartbeats 1100000

open Marks Finset Subgroup
variable {r : ℕ} {π : Fin r → Fin s}
def markedMap (π : Fin r → Fin s) := (mark r).comp (Polar.expand π)

lemma one_item {a : Fin s} (h : (Polar.fiber π a).length=1)
    (b c : Fin s) (w : List (Fin s)) :
    markedMap π (Engel.item a b c w)=1 := by
  obtain ⟨j,k⟩ := List.length_eq_one_iff.mp h
  have g : markedMap π (x a)=Marks.b r j := by
    rw [markedMap,MonoidHom.comp_apply,marked_eval,k,List.map_singleton,List.prod_singleton]
  have z (u : M r) (hu : u∈plane j) : bracket u (Marks.b r j)=1 :=
    (br_one _ _).mpr ((elementary j).comm hu (plane_mem _))
  have p (d : M r) : bracket d (Marks.b r j) ∈ plane j := bracket_right _ (plane_mem _)
  simp only [Engel.item,act_map,Engel.basic,Graded.triple,map_mul,term,br_map,g,
    z _ (p _),z _ (bracket_left (p _) _)]
  simp [bracket,act_one]

lemma capture_trivial {a : B s} {μ : Mark (i+1) → Fin s} (hi : 3≤ i) (P : Chart (i+1))
    (g : markedMap μ a=1) : capture hi μ P a=0 := by
  rw [capture,component_zero (by omega) (show mark (i+2) (Polar.expand μ a)=1 from g),
    map_one (read _ P),toAdd_one]

lemma edge_pass (hs : 5≤s) {μ : Mark (s+1) → Fin s} {P : Chart (s+1)}
    (t : Paired μ P) (a b : Fin s)
    (g : ∀ j, j≠a → j≠b → (Polar.fiber μ j).length=1) :
    Polar.Pass (by omega) t := by
  refine pass_names hs _ t a ?_
  intro j
  have k : j.val≠a := by simpa [Engel.indices] using j.property
  obtain ⟨y,m⟩ := choose_free [a,b,j.val] (by simp;omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at m
  obtain ⟨w,p⟩ := exposure (l:=List.finRange s) [a,j.val,y]
    (by simp [k.symm,Ne.symm m.1,Ne.symm m.2.2]) (fun _ _ => List.mem_finRange _) (List.nodup_finRange _)
  have n := Engel.len p
  simp only [List.length_append,List.length_cons,List.length_nil] at n
  exact ⟨Engel.item y a j.val w,down (Engel.item_mem _ _ _ _) (by omega),
    .inl ⟨rfl,k,y,w,p,rfl⟩,capture_trivial _ P (one_item (g y m.1 m.2.1) _ _ _)⟩

end
end Br4.NextMark
