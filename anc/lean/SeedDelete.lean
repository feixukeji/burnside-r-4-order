import SeedOrdinary
import SeedRelabel

/-! The unsquared computation is made with the same deletion order
as the desired star, pulled back along a permutation. -/
namespace Br4.Cyclic
open Burnside Face Face.Root Finset
noncomputable section
variable {r : ℕ} [NeZero r] {l w : W r} {i b : Fin r}
set_option maxHeartbeats 1400000

def order (σ : Equiv.Perm (Fin r)) (n : ℕ) :=
  (List.range n).map (fun j => σ.symm ⟨j%r,Nat.mod_lt _ (NeZero.pos _)⟩)

lemma order_all (σ : Equiv.Perm (Fin r)) : (order σ r).Perm (List.finRange r) := by
  have k (i : Fin r) : i∈order σ r :=
    List.mem_map.mpr ⟨(σ i).val,List.mem_range.mpr (σ i).isLt,by
      rw [show (⟨(σ i).val%r,Nat.mod_lt _ (NeZero.pos _)⟩ : Fin r)=σ i from
        Fin.ext (Nat.mod_eq_of_lt (σ i).isLt),σ.symm_apply_apply]⟩
  exact (((List.nodup_finRange _).subperm (fun j _ => k j)).perm_of_length_le (by simp [order])).symm

omit [NeZero r] in
lemma erase_promote (σ : Equiv.Perm (Fin r)) (i a : Fin r) (v : B r) :
    promote σ i (Br4.erase r a.val v) = Br4.erase r (σ a).val (promote σ i v) := by
  refine DFunLike.congr_fun (by_generators ((promote σ i).comp (Br4.erase r a.val))
    ((Br4.erase r (σ a).val).comp (promote σ i)) ?_) v
  intro j
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,promote_x]
  by_cases d : j=a
  · subst j
    split <;> simp [Br4.erase]
  have k : (σ j).val ≠ (σ a).val := fun e => d (σ.injective (Fin.ext e))
  rw [show Br4.erase r a.val (x j)=x j by simp [Br4.erase,Fin.ext_iff.mpr.mt d],promote_x]
  split <;> simp [Br4.erase,k]

lemma remove_promote (σ : Equiv.Perm (Fin r)) (i : Fin r) (g : B r) (n : ℕ) (le : n≤r) :
    promote σ i (remove (order σ n) g) = NextMark.extract r n (promote σ i g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let j : Fin r := ⟨n,le⟩
    have p : order σ (n+1) = order σ n ++ [σ.symm j] := by
      rw [order,List.range_succ,List.map_append,List.map_singleton,
        show (⟨n%r,Nat.mod_lt _ (NeZero.pos _)⟩ : Fin r) = j from Fin.ext (Nat.mod_eq_of_lt le)]
      rfl
    rw [p,show ∀ l j, remove (l++[j]) g=remove l g*(Br4.erase r j.val (remove l g))⁻¹ by
      intros;rw [remove,List.foldl_append,List.foldl_cons];rfl,
      map_mul,map_inv,erase_promote,σ.apply_symm_apply,ih (by omega),NextMark.extract]

lemma front_promote (σ : Equiv.Perm (Fin r)) (nd : (0::i::b::w).Nodup) :
    promote σ i (front i b w) =
    mixed (x (σ 0)) (x (σ b)) (x (σ i)) ((w.map (x ∘ σ)).prod) := by
  simp only [List.nodup_cons,List.mem_cons,not_or] at nd
  have eq : promote σ i (w.map x).prod=(w.map (x ∘ σ)).prod := by
    rw [map_list_prod,List.map_map]
    refine congrArg List.prod (List.map_congr_left ?_)
    intro j m
    rw [Function.comp_apply,promote_x,if_neg (show j≠i from fun d => nd.2.1.2 (d ▸ m))];rfl
  rw [front,basic,Face.Root.root]
  simp only [mixed,Marks.act,List.foldl_cons,List.foldl_nil,id_eq,map_mul,br_map,eq,
    promote_x,if_true,if_neg nd.1.1,if_neg (Ne.symm nd.2.1.1)]

end
end Br4.Cyclic
