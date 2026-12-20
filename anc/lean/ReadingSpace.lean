import AllDiagonal
import OrdinaryMerge

/-! Evaluating list vectors with arbitrary homogeneous slots modulo
the Engel ideal. A fixed initial slot is kept outside the list. -/
namespace Br4.Fold
open LV Forms
noncomputable section
variable {I J A C : Type} [Group A] [AddCommGroup C] [Module F C]
variable {l s w t : List I} {v : V I} {f g : I → Slot A}
set_option maxHeartbeats 950000

abbrev Reading (A C : Type) [Group A] [AddCommGroup C] := Form A (Multiplicative C)
variable (e : Burnside.ExpFour A) (G : Reading A C)

def value (u : Slot A) (w : List (Slot A)) : C := (G.read e u w).toAdd
def read (u : Slot A) (f : I → Slot A) : V I →ₗ[F] C := applyTo fun w => value e G u (w.map f)
variable {u : Slot A}

lemma read_wt (u : Slot A) (f : I → Slot A) (w : List I) :
    read e G u f (wt w) = value e G u (w.map f) := app_wt ..

omit [Module F C] in
lemma appendValue (u : Slot A) (s t : List (Slot A)) :
    value e G u (s++t) = value e G (applyList e u s) t :=
  congrArg Multiplicative.toAdd (G.read_append e u s t)

omit [Module F C] in
lemma appendShift (u : Slot A) (s t : List (Slot A)) :
    value e G u (s++t) = value e (G.follow e t) u s :=
  congrArg Multiplicative.toAdd (G.read_suffix e u s t)

lemma read_frame (u : Slot A) (f : I → Slot A) (s t : List I) (v : V I) :
    read e G u f (frame s t v) = read e (G.follow e (t.map f)) (applyList e u (s.map f)) f v := by
  induction v using all_ind with
  | z => simp
  | a _ _ h k => rw [map_add,map_add,map_add,h,k]
  | m w =>
    rw [frame_wt,read_wt,read_wt,List.map_append,List.map_append,appendShift,appendValue]

lemma read_rename (u : Slot A) (r : J → Slot A) (f : I → J) (v : V I) :
    read e G u r (rename f v) = read e G u (r ∘ f) v := by
  induction v using all_ind with
  | z => simp
  | a _ _ h k => rw [map_add,map_add,map_add,h,k]
  | m w => rw [rename_wt,read_wt,List.map_map,read_wt]

lemma read_eq (m : v ∈ words l) (h : ∀ i∈l, f i=g i) :
    read e G u f v=read e G u g v :=
  eq_on m (fun _ q => by
    rw [read_wt,read_wt,List.map_congr_left (f:=f) (g:=g) (fun i hi => h i (q.mem_iff.mp hi))])

variable [DecidableEq I] {x y : I}

theorem kills_rel (u : Slot A) (f : I → Slot A) (nd : l.Nodup) :
    rel l ≤ LinearMap.ker (read e G u f) := by
  apply rel_le
  intro s w t q
  have g := all_context e G u f s w t (nodup_inner (q.nodup_iff.mpr nd))
  rw [LinearMap.mem_ker,LV.row,LV.cubic,map_list_sum,map_list_sum,List.map_map,List.map_map]
  simp only [Function.comp_def,frame_wt,read_wt,value]
  exact congrArg Multiplicative.toAdd g

lemma fold_swap (same : f x=f y) (v : V I) : read e G u f (tau x y v) = read e G u f v := by
  have a : f ∘ Equiv.swap x y = f := by
    funext i
    by_cases h : i=x
    · subst i;simpa using same.symm
    by_cases k : i=y
    · subst i;simpa using same
    rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne h k]
  rw [tau,read_rename,a]

lemma kills_S (same : f x=f y) (l : List I) : S x y l ≤ LinearMap.ker (read e G u f) := by
  rintro _ ⟨v,_,rfl⟩
  rw [LinearMap.mem_ker,diff_eq,map_add,fold_swap e G same,LV.two]

lemma kills_baseS (same : f x=f y) (nd : l.Nodup) :
    baseS x y l ≤ LinearMap.ker (read e G u f) :=
  sup_le (kills_rel e G u f nd) (kills_S e G same _)

end
end Br4.Fold
