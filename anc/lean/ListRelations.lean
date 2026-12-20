import ListVector

/-! Ordinary and enlarged relations for the multilinear list presentation.
The latter impose all proper rows and differences of full rows. -/
namespace Br4.LV
open Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {s t l w : List I} {u : V I}
set_option maxHeartbeats 1100000

def cubic (w : List I) : V I := ((Marks.shuffles w).map wt).sum
def row (s w t : List I) := frame s t (cubic w)

def rel (l : List I) : Submodule F (V I) :=
  span F {v | ∃ s w t, (s++w++t).Perm l ∧ v=row s w t}

def proper (l : List I) : Submodule F (V I) :=
  span F {v | ∃ s w t, (s++w++t).Perm l ∧ (s ≠ [] ∨ t ≠ []) ∧ v=row s w t}

def plus (l : List I) : Submodule F (V I) :=
  proper l ⊔ span F {v | ∃ w, w.Perm l ∧ v=cubic w+cubic l}

lemma full_row (l : List I) : row [] l [] = cubic l := by
  have g : frame ([] : List I) [] = LinearMap.id := by
    apply lin_ext;intro w;simp
  rw [row,g,LinearMap.id_apply]

lemma row_mem (q : (s++w++t).Perm l) : row s w t ∈ rel l :=
  subset_span ⟨s,w,t,q,rfl⟩

lemma cubic_mem (q : w.Perm l) : cubic w ∈ rel l := by
  rw [←full_row]
  exact row_mem (by simpa using q)

lemma proper_mem (q : (s++w++t).Perm l) (h : s≠[] ∨ t≠[]) : row s w t ∈ proper l :=
  subset_span ⟨s,w,t,q,h,rfl⟩

lemma prop_plus (l : List I) : proper l ≤ plus l := le_sup_left
lemma plus_row (q : (s++w++t).Perm l) (h : s≠[] ∨ t≠[]) : row s w t ∈ plus l :=
  prop_plus _ (proper_mem q h)

lemma diff_mem (q : w.Perm l) : cubic w+cubic l ∈ plus l :=
  (le_sup_right : _ ≤ plus l) (subset_span ⟨w,q,rfl⟩)

lemma diff_mem' {r : List I} (p : w.Perm l) (q : r.Perm l) : cubic w+cubic r ∈ plus l := by
  have z := (plus l).add_mem (diff_mem p) (diff_mem q)
  rwa [add_add_add_comm,two,add_zero] at z

lemma rel_le {S : Submodule F (V I)}
    (h : ∀ s w t, (s++w++t).Perm l → row s w t ∈ S) : rel l ≤ S := by
  rw [rel,span_le]
  rintro _ ⟨s,w,t,q,rfl⟩;exact h s w t q

lemma plus_le {S : Submodule F (V I)}
    (h : ∀ s w t, (s++w++t).Perm l → (s≠[] ∨ t≠[]) → row s w t ∈ S)
    (k : ∀ w, w.Perm l → cubic w + cubic l ∈ S) : plus l ≤ S := by
  rw [plus,proper,sup_le_iff,span_le,span_le]
  constructor
  · rintro _ ⟨s,w,t,q,n,rfl⟩;exact h s w t q n
  · rintro _ ⟨w,q,rfl⟩;exact k w q

lemma plus_rel (l : List I) : plus l ≤ rel l :=
  plus_le (fun _ _ _ q _ => row_mem q) (fun _ q =>
    (rel l).add_mem (cubic_mem q) (cubic_mem (.refl _)))

lemma rel_of_plus {S : Submodule F (V I)}
    (h : plus l ≤ S) (k : cubic l ∈ S) : rel l ≤ S := by
  apply rel_le
  intro s w t q
  by_cases g : s≠[] ∨ t≠[]
  · exact h (plus_row q g)
  push Not at g
  obtain ⟨rfl,rfl⟩ := g
  rw [full_row]
  exact (S.add_mem_iff_left k).mp (h (diff_mem (by simpa using q : w.Perm l)))

lemma rel_perm (q : w.Perm l) : rel w = rel l := by
  exact le_antisymm (rel_le fun _ _ _ g => row_mem (g.trans q))
    (rel_le fun _ _ _ g => row_mem (g.trans q.symm))

lemma plus_perm (q : w.Perm l) : plus w = plus l := by
  have f {s t : List I} (p : s.Perm t) : plus s ≤ plus t :=
    plus_le (fun _ _ _ g => plus_row (g.trans p)) (fun _ g => diff_mem' (g.trans p) p)
  exact le_antisymm (f q) (f q.symm)

lemma cubic_words (w : List I) : cubic w ∈ words w := by
  apply (words w).toAddSubgroup.list_sum_mem
  intro v h
  obtain ⟨t,g,rfl⟩ := List.mem_map.mp h
  exact atom (Marks.shuffle_perm g)

lemma rel_words (l : List I) : rel l ≤ words l := by
  apply rel_le
  intro s w t q
  rw [←words_perm q]
  exact frame_mem _ _ (cubic_words w)

lemma plus_words (l : List I) : plus l ≤ words l := (plus_rel l).trans (rel_words l)

lemma frame_row (a b s w t : List I) : frame a b (row s w t) = row (a++s) w (t++b) := by
  have e : (frame a b).comp (frame s t) = frame (a++s) (t++b) := by
    apply lin_ext; intro w;simp
  exact LinearMap.congr_fun e _

lemma frame_rel (h : u ∈ rel l) (a b : List I) (ne : a≠[] ∨ b≠[]) :
    frame a b u ∈ proper (a++l++b) := by
  suffices m : rel l ≤ (proper (a++l++b)).comap (frame a b) from m h
  apply rel_le
  intro s w t p
  rw [mem_comap,frame_row]
  apply proper_mem
  · simpa using (p.append_left a).append_right b
  · simp;tauto

lemma read_cubic (f : V I →ₗ[F] F) (nd : w.Nodup) :
    f (cubic w) = Scalar.spread w (Scalar.onto (fun r => f (wt r))) := by
  rw [cubic,map_list_sum,List.map_map]
  exact Scalar.shuffle_sum w nd _

lemma read_row (f : V I →ₗ[F] F) (s t : List I) (nd : w.Nodup) :
    f (row s w t) = Scalar.spread w (Scalar.onto (fun r => f (wt (s++r++t)))) := by
  have h := read_cubic (f.comp (frame s t)) nd
  simpa only [row,LinearMap.comp_apply,frame_wt] using h

end
end Br4.LV
