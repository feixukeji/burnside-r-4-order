import FormMoves
import EndCriterion

namespace Br4.Forms
open Burnside Finset
variable {A C I : Type*} [Group A] [CommGroup C] [DecidableEq I]
variable (e : ExpFour A) (F : Form A C)
set_option maxHeartbeats 800000

lemma mass {n : ℕ} (p : Fin (n+1) → Slot A) :
    n+1 + (∑ j ∈ Finset.range (n+1), (p ⟨j%(n+1),Nat.mod_lt _ (by omega)⟩).idx) =
      (p 0).idx + cost ((Cubic.letters n).map p) + 1 := by
  have e : (∑ j ∈ Finset.range (n+1), (p ⟨j%(n+1),Nat.mod_lt _ (by omega)⟩).idx) =
      ∑ j, (p j).idx := by
    rw [Finset.sum_fin_eq_sum_range]
    apply sum_congr rfl
    intro j h
    have lt := mem_range.mp h
    rw [dif_pos lt,show (⟨j%(n+1),Nat.mod_lt _ (by omega)⟩ : Fin (n+1)) =
      ⟨j,lt⟩ from Fin.ext (Nat.mod_eq_of_lt lt)]
  have sum : cost ((Cubic.letters n).map p) = (∑ j : Fin n, (p j.succ).idx) + n := by
    unfold cost Cubic.letters
    rw [List.map_map,List.map_map,←List.ofFn_eq_map,List.sum_ofFn]
    simp only [Function.comp_def,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  rw [e,Fin.sum_univ_succ,sum];omega

lemma all_cubic (u : Slot A) (g : I → Slot A) (l : List I) (nd : l.Nodup) :
    ((Marks.shuffles l).map (fun v => F.read e u (v.map g))).prod = 1 := by
  by_cases z : l=[]
  · simp [z,Marks.shuffles,Marks.allocated,Marks.subs,Marks.concat]
  let n := l.length
  let f : Fin (n+1) → I := Fin.cases (motive:=fun _ => I) (l.head z) l.get
  let p : Fin (n+1) → Slot A := Fin.cases (motive:=fun _ => Slot A) u (g ∘ l.get)
  have eq : (Cubic.letters n).map f = l := by
    have h : f ∘ Fin.succ = l.get := funext (fun i => Fin.cases_succ i)
    rw [Cubic.letters,List.map_map,h,←List.ofFn_eq_map,List.ofFn_get]
  have h := cubic e F p (Cubic.letters n) 0
    (by have := List.length_pos_iff.mpr z;unfold n;omega)
    (List.nodup_cons.mp (Cubic.nod n)).2
    (fun i hi h => (List.nodup_cons.mp (Cubic.nod n)).1 (h ▸ hi)) (Cubic.cover n) (mass p)
  have k := Marks.shuffle_map f (Cubic.letters n) (eq.symm ▸ nd)
  rw [eq] at k
  rw [k,List.map_map]
  refine Eq.trans (congrArg List.prod (List.map_congr_left ?_)) h
  intro w hw
  simp only [Function.comp_apply,List.map_map]
  have b : w.map (g ∘ f) = w.map p := by
    apply List.map_congr_left
    intro i hi
    have m := (Marks.shuffle_perm hw).mem_iff.mp hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
    simp [f,p]
  rw [b];rfl

lemma all_context (u : Slot A) (g : I → Slot A) (s w t : List I) (nd : w.Nodup) :
    ((Marks.shuffles w).map (fun z => F.read e u ((s++z++t).map g))).prod = 1 := by
  simp only [List.map_append]
  refine Eq.trans (congrArg List.prod (List.map_congr_left ?_))
    (all_cubic e (F.follow e (t.map g)) (applyList e u (s.map g)) g w nd)
  intro z _
  rw [Form.read_suffix,Form.read_append]

theorem admissible {n : ℕ} (u : Slot A) (g : Fin (n+1) → Slot A) :
    Marks.allowed (Cubic.letters n) (fun w => F.read e u (w.map g)) := by
  refine ⟨fun w _ => F.read_two _ _ _,?_⟩
  intro s w t h
  exact all_context e F u g s w t (List.nodup_append.mp (List.nodup_append.mp
    (h.nodup_iff.mpr (List.nodup_cons.mp (Cubic.nod n)).2)).1).2.1
end Br4.Forms
