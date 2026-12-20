import SquareKill

/-! The span of a multiset of homogeneous inputs, with free choice of root and distinct indices for occurrences. -/
namespace Br4.Fold
open LV Forms
noncomputable section
variable {I A C : Type} [Group A] [AddCommGroup C] [Module F C]
variable {l w s t : List I} {x y z : I} {v : V I} {a : A} {f : I → Slot A} {u : Slot A}
variable (e : Burnside.ExpFour A) (G : Reading A C)
set_option maxHeartbeats 1100000

def family (L : List (Slot A)) : Submodule F C :=
  Submodule.span F {c | ∃ u w, (u::w).Perm L ∧ c=value e G u w}

variable {L T R : List (Slot A)}

lemma family_mem (q : (u::R).Perm L) : value e G u R ∈ family e G L :=
  Submodule.subset_span ⟨u,R,q,rfl⟩

lemma family_le {D : Submodule F C} (h : ∀ u w, (u::w).Perm L → value e G u w ∈ D) :
    family e G L ≤ D := by
  rw [family,Submodule.span_le]
  rintro _ ⟨i,r,p,rfl⟩;exact h i r p

lemma family_perm (h : L.Perm T) : family e G L=family e G T :=
  le_antisymm (family_le e G fun _ _ q => family_mem e G (q.trans h))
    (family_le e G fun _ _ q => family_mem e G (q.trans h.symm))

lemma read_mem (u : Slot A) (f : I → Slot A) (m : v ∈ words l) :
    read e G u f v ∈ family e G (u::l.map f) := by
  refine maps_to m ?_
  intro w q
  rw [read_wt]
  exact family_mem e G ((q.map _).cons _)

lemma value_lift {D : Submodule F C} (h : ∀ w, w.Perm L → value e G u w ∈ D)
    (i : Slot A) (q : (i::T).Perm (u::L)) : value e G i T ∈ D := by
  obtain ⟨s,t,p⟩ := List.mem_iff_append.mp (q.mem_iff.mpr List.mem_cons_self)
  rw [p] at q
  have g := (List.perm_middle.symm.trans q).cons_inv
  cases s with
  | nil =>
    simp at p
    obtain ⟨rfl,rfl⟩ := p
    exact h _ g
  | cons a s =>
    simp only [List.cons_append,List.cons.injEq] at p
    obtain ⟨rfl,rfl⟩ := p
    have m : dyn i (wt s)⊙wt t ∈ words L :=
      (words_perm g).le (words_mul (dyn_words i (LV.word s)) (LV.word t))
    have b : read e G u id (dyn i (wt s)⊙wt t) ∈ D :=
      maps_to m fun w r => by rw [read_wt,List.map_id];exact h w r
    rw [read_dyn,List.map_id,List.map_id] at b
    rw [appendValue,swap]
    exact b

theorem family_image (u : Slot A) (f : I → Slot A) (l : List I) :
    family e G (u::l.map f) = (words l).map (read e G u f) := by
  refine le_antisymm (family_le e G ?_) ?_
  · intro i t q
    refine value_lift e G ?_ i q
    intro w h
    have b := List.mem_permutations.mpr h
    rw [← List.map_permutations] at b
    obtain ⟨r,m,rfl⟩ := List.mem_map.mp b
    exact ⟨wt r,atom (List.mem_permutations.mp m),read_wt ..⟩
  rintro _ ⟨v,m,rfl⟩
  exact read_mem e G _ _ m

end
end Br4.Fold
