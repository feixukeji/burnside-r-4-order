import OddLift
import StrongBound

namespace Br4.Odd
open Burnside Subgroup Burnside.Binary
attribute [local irreducible] proposals kept short long Eight.words Eight.hashIndex
set_option maxHeartbeats 1000000
variable {S : Subgroup Eight.K}

lemma central (u : Eight.K) (v : Eight.Q8) : Commute v (Eight.emb u) := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ v
  obtain ⟨t,ht,e⟩ := u.val.property
  change Commute (q 8 g) u.val.val
  rw [←e]
  exact q_comm (all_zero _) ht le_rfl

local instance normal_image (S : Subgroup Eight.K) : (S.map Eight.emb).Normal where
  conj_mem _ h a := by
    obtain ⟨u,hu,rfl⟩ := h
    rw [(central u a).eq,mul_assoc,mul_inv_cancel,mul_one]
    exact ⟨u,hu,rfl⟩

abbrev reduce (S : Subgroup Eight.K) := QuotientGroup.mk' (S.map Eight.emb)

lemma prior_mem (prev : Eight.earlier S 6) (w : W) (h : prior w = true) :
    q 8 (comb w) ∈ S.map Eight.emb := by
  obtain ⟨z,_,ok⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  have a := Eight.other_word prev ok.1 ok.2
  rw [Lists.evalList,List.foldl_map] at a
  exact a

lemma split_read (w : W) (h : (split false w).map (Eight.identify 6) = w) :
    Eight.readWord 6 (split false w) = q 8 (comb w) := by
  have z : Eight.v 6 7 = root := by
    unfold Eight.v root
    exact congrArg x (show Eight.identify 6 7 = 0 by decide)
  rw [Eight.readWord,z]
  unfold comb
  conv_rhs => rw [←h]
  simp only [Marks.act,List.foldl_map,Eight.v]

lemma one_row (prev : Eight.earlier S 6) (w : W) (h : good w = true) :
    reduce S (Eight.emb (eval (Eight.V 6) (use w))) = reduce S (q 8 (comb w)) := by
  unfold use
  split
  · rename_i p
    rw [eval_zero,map_one,map_one]
    exact ((QuotientGroup.eq_one_iff _).mpr (prior_mem prev w p)).symm
  · rename_i p
    have e := (Bool.or_eq_true_iff.mp h).resolve_left p
    obtain ⟨m,k⟩ := Bool.and_eq_true_iff.mp e
    rw [Eight.mask,eval_bit,Eight.embedded _ _ (of_decide_eq_true m),split_read _ (beq_iff_eq.mp k)]

lemma all_rows (prev : Eight.earlier S 6) (l : Row) (h : ∀ w ∈ l, good w = true) :
    reduce S (Eight.emb (eval (Eight.V 6) (newMask l))) =
      reduce S (q 8 (l.map comb).prod) := by
  induction l with
  | nil => simp [newMask]
  | cons w l ih =>
    change reduce S (Eight.emb (eval (Eight.V 6) (use w ^^^ newMask l))) = _
    rw [eval_xor (Eight.binaryV 6),map_mul,map_mul,one_row prev _ (h _ List.mem_cons_self),
      ih (fun _ hw => h _ (List.mem_cons_of_mem w hw)),List.map_cons,List.prod_cons,map_mul,map_mul]

theorem last_mem (prev : Eight.earlier S 6) : eval (Eight.V 6) (newMask long) ∈ S := by
  have e := all_rows prev long (List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2)
  have z : reduce S (q 8 (long.map comb).prod) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (lifted_mem prev)
  have h : Eight.emb (eval (Eight.V 6) (newMask long)) ∈ S.map Eight.emb :=
    (QuotientGroup.eq_one_iff _).mp (e.trans z)
  obtain ⟨u,hu,h⟩ := h
  exact Eight.emb_inj h ▸ hu

end Br4.Odd
