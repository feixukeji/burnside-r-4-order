import BracketRows

namespace Br4.Eight
open Burnside Subgroup Burnside.Binary
attribute [local irreducible] number words hashIndex echelon folded
set_option maxHeartbeats 1000000
noncomputable section

def emb : K →* Q8 := (layer 7 7).subtype.comp K.subtype
lemma emb_inj : Function.Injective emb := fun _ _ h => Subtype.ext (Subtype.ext h)

lemma embedded (j : Fin 7) (w : W) (h : w.Perm alpha) :
    emb (V j (idx w)) = readWord j w := by
  have e := word_image j (idx w)
  rw [(decode h).1, List.map_cons,Lists.evalList,List.map_map,List.foldl_map] at e
  exact e

lemma compute (j : Fin 7) (l : Row) (h : ∀ w ∈ l, w.Perm alpha) :
    emb (eval (V j) (sum mask l)) = product j l := by
  induction l with
  | nil => simp [sum,product]
  | cons w l ih =>
    change emb (eval (V j) (bit (idx w) ^^^ sum mask l)) = _
    rw [eval_xor (binaryV j),eval_bit,map_mul,embedded _ _ (h _ List.mem_cons_self),
      ih (fun u hu => h _ (List.mem_cons_of_mem w hu))]
    rfl

variable {S : Subgroup K} {j : Fin 7}
def earlier (S : Subgroup K) (j : Fin 7) := ∀ z < j, ∀ u, foldHom z u ∈ S

lemma other_word (prev : earlier S j) {z : Fin 7} (lt : z < j) {w : List (Fin 7)}
    (p : w.Perm (z::List.finRange 7)) :
    q 8 (Lists.evalList w) ∈ S.map emb := by
  have m := List.mem_permutations.mpr (p.trans (perm_id z).symm)
  rw [←List.map_permutations] at m
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp m
  have a := List.mem_permutations.mp hl
  have mem : Lists.evalList l ∈ L (B 8) 7 :=
    Probes.eval_mem (a.length_eq.trans List.length_finRange)
  have all := Probes.eval_full (w:=l) (fun i => a.mem_iff.mpr (List.mem_finRange _))
  let u : Marks.multilinear 8 := Lists.onFull _ mem all
  refine ⟨_,prev z lt (back.symm u),?_⟩
  change (induce 7 (merge z) (back (back.symm u)).val).val = _
  rw [MulEquiv.apply_symm_apply]
  exact congrArg (q 8) (merge_word z l)

lemma shift_mem (prev : earlier S j) (a b c d e : Fin 8)
    (ok : permitted j [7,a,b,c,d] e = true) :
    product j (shiftRow a b c d e) ∈ S.map emb := by
  simp only [permitted,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨lt,h1⟩,h2⟩,h3⟩ := ok
  let R := S.map emb
  let A := bracket (bracket (v j 7) (v j a)) (v j b)
  let P := bracket (bracket A (v j c)) (v j d)
  have hA : A ∈ L G7 2 := next_mem (br_base _ _) _
  have k := Link.exchange (law 7) hA (v j c) (v j d) (v j 0) (v j e)
  have rel : q 8 (Link.shift P (v j e) (v j 0)) ∈ R := by
    rw [Link.shift,map_mul,map_mul]
    exact R.mul_mem (other_word prev lt h1)
      (R.mul_mem (other_word prev lt h2) (other_word prev lt h3))
  have goal : q 8 (Link.shift P (v j 0) (v j e)) ∈ R := by
    rw [eq_inv_of_mul_eq_one_left k]
    exact R.inv_mem rel
  rw [Link.shift,map_mul,map_mul] at goal
  simp only [product,shiftRow,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,readWord,Marks.act_cons,companion]
  exact goal

lemma extra_mem (prev : earlier S j) (l : W) (r : Row) (h : r ∈ extrasFor j l) :
    product j r ∈ S.map emb := by
  unfold extrasFor at h
  split at h
  · rename_i a b c d e
    rw [List.mem_append] at h
    rcases h with h|h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl
      · rw [tail_zero];exact one_mem _
      · rw [end_zero];exact one_mem _
    · split at h
      · obtain rfl := List.mem_singleton.mp h
        exact shift_mem prev _ _ _ _ _ (by assumption)
      · contradiction
  · contradiction

lemma checked_mem (prev : earlier S j) (r : Row)
    (h : r ∈ order5.permutations.flatMap (extrasFor j)) :
    eval (V j) (checkedMask r) ∈ S := by
  obtain ⟨l,_,hr⟩ := List.mem_flatMap.mp h
  unfold checkedMask
  split
  · rename_i ok
    have v := extra_mem prev _ _ hr
    rw [←compute j r (by simpa only [List.all_eq_true,decide_eq_true_eq] using ok)] at v
    obtain ⟨x,hx,e⟩ := v
    exact emb_inj e ▸ hx
  · rw [eval_zero];exact S.one_mem

end
end Br4.Eight
