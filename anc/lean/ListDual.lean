import ListRelations
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod

/-! Separation by scalar readings and invariance under renaming. -/
namespace Br4.LV
open Submodule
noncomputable section
variable {I J D : Type} [AddCommGroup D] [Module F D]
variable {l w : List I} {v : V I} {A B : Submodule F (V I)}
set_option maxHeartbeats 1100000

abbrev Test (I : Type) := V I →ₗ[F] F

lemma separation (H : ∀ f : Test I, A ≤ LinearMap.ker f → f v=0) : v ∈ A := by
  by_contra ne
  obtain ⟨f,hf,h⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ne (by infer_instance)
  refine hf (H f ?_)
  intro u hu
  exact (Submodule.mem_bot F).mp (h ▸ (show f u ∈ A.map f from mem_map_of_mem hu))

lemma equality (v u : V I) (h : ∀ f : Test I, f v=f u) : v=u := by
  apply (add_zero_iff _ _).mp
  apply (Submodule.mem_bot F).mp
  apply separation
  intro f _
  rw [map_add,h,two]

lemma compare_mod {u : V I} (m : v+u ∈ A) {f : V I →ₗ[F] D}
    (k : A ≤ LinearMap.ker f) : f v=f u :=
  (add_zero_iff _ _).mp ((map_add f v u).symm.trans (k m))

lemma aff_eq {u : V I} (a : A ≤ B) (h : v+u ∈ A) : v ∈ B ↔ u ∈ B := by
  exact ⟨fun g => (B.add_mem_iff_right g).mp (a h),fun g => (B.add_mem_iff_left g).mp (a h)⟩

lemma congr₀ {f g : End I} (h : v ∈ words l) (a : ∀ w, w.Perm l → f (wt w)+g (wt w) ∈ A) :
    f v + g v ∈ A :=
  maps_to (g:=f+g) h a

lemma congr_test {f g : List I → D} (h : v ∈ words l) (e : ∀ w, w.Perm l → f w=g w) :
    applyTo f v = applyTo g v := eq_on h (fun w p => by simp only [app_wt,e w p])

lemma apply_ext (f : V I →ₗ[F] D) : applyTo (fun w => f (wt w)) = f :=
  lin_ext fun _ => app_wt _ _

lemma rename_cubic [DecidableEq I] [DecidableEq J] (f : I → J) (h : w.Nodup)
    (g : (w.map f).Nodup) : rename f (cubic w) = cubic (w.map f) := by
  apply equality
  intro t
  have e := read_cubic (t.comp (rename f)) h
  rw [LinearMap.comp_apply] at e
  rw [e,read_cubic t g,Scalar.spread_map]
  apply congrArg (Scalar.spread w)
  funext a b c; simp [Scalar.onto]

lemma rename_frame (f : I → J) (s t : List I) (v : V I) :
    rename f (frame s t v) = frame (s.map f) (t.map f) (rename f v) := by
  have e : (rename f).comp (frame s t) = (frame (s.map f) (t.map f)).comp (rename f) := by
    apply lin_ext;intro w;simp
  exact LinearMap.congr_fun e _

lemma nodup_inner {s t : List I} (nd : (s++w++t).Nodup) : w.Nodup :=
  (List.nodup_append.mp (List.nodup_append.mp nd).1).2.1

lemma rename_row [DecidableEq I] [DecidableEq J] (f : I → J)
    {s t : List I} (h : (s++w++t).Nodup) (g : ((s++w++t).map f).Nodup) :
    rename f (row s w t) = row (s.map f) (w.map f) (t.map f) := by
  rw [List.map_append,List.map_append] at g
  rw [row,rename_frame,rename_cubic _ (nodup_inner h) (nodup_inner g),row]

lemma rename_rel [DecidableEq I] [DecidableEq J] (h : l.Nodup)
    {f : I → J} (g : (l.map f).Nodup) (m : v ∈ rel l) : rename f v ∈ rel (l.map f) := by
  suffices p : rel l ≤ (rel (l.map f)).comap (rename f) from p m
  apply rel_le
  intro s w t q
  have k := q.map f
  rw [mem_comap,rename_row _ (q.nodup_iff.mpr h) (k.nodup_iff.mpr g)]
  rw [List.map_append,List.map_append] at k
  exact row_mem k

lemma rename_plus [DecidableEq I] [DecidableEq J] (h : l.Nodup)
    {f : I → J} (g : (l.map f).Nodup) (m : v ∈ plus l) : rename f v ∈ plus (l.map f) := by
  suffices p : plus l ≤ (plus (l.map f)).comap (rename f) from p m
  apply plus_le
  · intro s w t q n
    have k := q.map f
    rw [mem_comap,rename_row _ (q.nodup_iff.mpr h) (k.nodup_iff.mpr g)]
    rw [List.map_append,List.map_append] at k
    exact plus_row k (by simpa using n)
  · intro w q
    have k := q.map f
    rw [mem_comap,map_add,rename_cubic _ (q.nodup_iff.mpr h) (k.nodup_iff.mpr g),
      rename_cubic _ h g]
    exact diff_mem k

end
end Br4.LV
