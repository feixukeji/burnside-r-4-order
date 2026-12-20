import EightSymmetry
import EightRun
import RootSpan

namespace Br4.Eight
open Burnside Burnside.Binary Burnside.Model Subgroup Marks
attribute [local irreducible] words hashIndex number seeds echelon
set_option maxHeartbeats 1200000

lemma decode {w : W} (h : w.Perm alpha) : wordAt (idx w) = w ∧ idx w < number := by
  have e := List.all_eq_true.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp passed).1).1 w (List.mem_permutations.mpr h)
  simpa only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] using e

lemma num_pos : 0 < number := by
  have h := (decode (List.Perm.refl alpha)).2
  exact lt_of_le_of_lt (Nat.zero_le _) h

def col (i : ℕ) := Marks.act (Marks.b 8) (Marks.b 8 7) (wordAt i)
lemma col_mem (i : ℕ) : col i ∈ plane (7 : Fin 8) := act_mem (plane_mem _) _ _

lemma binary : BinaryFamily col := by
  constructor
  · intro i;rw [←pow_two];exact elementary _ _ (col_mem _)
  · intro i j;exact (elementary _).comm (col_mem _) (col_mem _)

lemma eval_row (l : Row) (h : ∀ w ∈ l, w.Perm alpha) :
    eval col (sum mask l) = Marks.combine (Marks.b 8) (Marks.b 8 7) l := by
  induction l with
  | nil => simp [sum,Marks.combine]
  | cons w l ih =>
    change eval col (bit (idx w) ^^^ sum mask l) = _
    rw [eval_xor binary,eval_bit,col,(decode (h _ List.mem_cons_self)).1,
        ih (fun v hv => h _ (List.mem_cons_of_mem w hv))]
    rfl

lemma eval_seed (l : Row) (h : l ∈ seeds) : eval col (sum mask l) = 1 := by
  obtain ⟨s,w,t,e,rfl⟩ := seed_spec h
  have n := nd
  rw [←e] at n
  have d := List.nodup_append.mp (List.nodup_append.mp n).1
  have fresh (i : Fin 8) (hi : i ∈ w) : i ≠ 7 ∧ i ∉ s := by
    have mem : i ∈ alpha := e ▸ List.mem_append_left t (List.mem_append_right s hi)
    exact ⟨fun h => (List.nodup_cons.mp nod).1 (h ▸ mem),fun h => d.2.2 i h i hi rfl⟩
  rw [eval_row _ (fun _ hv => e ▸ row_perm hv)]
  simpa only [Marks.combine,contextRow,List.map_map,Function.comp_def,context] using
    marked_cubic (7:Fin 8) s w t d.2.1 fresh

lemma init_ok : Sound col init := by
  suffices aux : ∀ rs : List Row, (∀ l ∈ rs, l ∈ seeds) → ∀ s, Sound col s →
      Sound col (rs.foldl (fun z r => addRow z (sum mask r)) s) from
    aux seeds (fun _ h => h) _ (empty_sound _ _)
  intro rs
  induction rs with
  | nil => exact fun _ _ h => h
  | cons r rs ih =>
    intro h s hs
    apply ih (fun t ht => h _ (by simp [ht]))
    exact add_sound binary hs (eval_seed _ (h _ (by simp)))

lemma change_ok (p : Fin 8 → Fin 8) (i : ℕ) :
    change (table p) i = moved p i := by
  unfold change table
  split
  · exact High.get_tab _ (by assumption)
  · rename_i h
    rw [High.get_tab _ num_pos,moved,moved,word_fallback i (by omega)]

lemma preserve (p : Fin 8 → Fin 8) (root : p 7 = 7) (hp : (alpha.map p).Perm alpha)
    (x : ℕ) (hx : eval col x = 1) : eval col (Binary.act (change (table p)) x) = 1 := by
  obtain ⟨g,hg⟩ := universal (lawM 8) (Marks.b 8 ∘ p) (fun i _ h => marked (p i) h)
  have eg : (⇑g ∘ Marks.b 8) = Marks.b 8 ∘ p := funext hg
  have maps (i : ℕ) : eval col (change (table p) i) = g (col i) := by
    have h := ((word_mem i).map p).trans hp
    rw [change_ok,moved,mask,eval_bit,col,(decode h).1,col,act_map,eg,
        show g (Marks.b 8 7) = Marks.b 8 7 by rw [show g (Marks.b 8 7) = Marks.b 8 (p 7) from hg 7,root]]
    simp only [Marks.act,List.foldl_map,Function.comp_def]
  rw [eval_act binary,funext maps]
  have e := congrArg g hx
  simp only [eval,map_list_prod,List.map_map,map_one,Function.comp_def] at e
  exact e

theorem justified : Sound col echelon := by
  unfold echelon
  apply run_inv _ _ _ _ init_ok
  intro i _ s hs
  have r := hs.2 i
  have a := preserve rot (by decide) (by decide) _ r
  have d := preserve flip (by decide) (by decide) _ r
  exact add_sound binary (add_sound binary hs a) d

end Br4.Eight
