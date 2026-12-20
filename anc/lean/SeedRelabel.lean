import SeedSpecialize

/-! The sum of all singletons maps to the star. The entire permitted
error subspace maps into the three-letter wall. -/
namespace Br4.Cyclic
open Burnside Face Polar Finset
noncomputable section
variable {r : ℕ} {C : SetOf r}
set_option maxHeartbeats 1400000

def promote (σ : Equiv.Perm (Fin r)) (i : Fin r) := Face.sub (law r) (placed σ i)

lemma promote_x (σ : Equiv.Perm (Fin r)) (i j : Fin r) :
    promote σ i (x j) = if j=i then (x (σ j))^2 else x (σ j) := by
  rw [promote,sub_x]
  by_cases e : j=i
  · subst j;rw [placed_at,if_pos rfl];rfl
  rw [placed_off _ e,if_neg e];rfl

lemma spoke_sum (hr : 7 ≤ r) (odd : r%2=1) (h : 4 ≤ r+1) (i : Fin r) :
    atSet (law r) (Polar.evaluate r (i:=r+1) (by omega)) x {i} = Additive.ofMul (spoke h i) := by
  rw [spoke,ofMul_prod]
  unfold atSet Face.star Face.rest
  apply sum_congr rfl
  intro j m
  have t := vertex_face h (subset_univ ({i} : Finset (Fin r))) hr
    (by rw [card_univ,Fintype.card_fin];exact odd) j m
  simpa [Face.rest] using t

lemma move_sum (hr : 7≤r) (odd : r%2=1) (h : 4≤r) (σ : Equiv.Perm (Fin r)) (i : Fin r) :
    carried h σ i (∑ j, single h j) (Additive.ofMul (spoke (by omega) (σ i))) := by
  let G := Polar.evaluate r (i:=r+1) (by omega)
  have d : Match σ {i} {σ i} := by
    refine ⟨by simp,fun _ _ _ _ m => σ.injective m,?_⟩
    intro j m
    rw [mem_singleton] at m;exact ⟨i,mem_singleton_self _,m.symm⟩
  have s : Match σ (Face.rest {i}) (Face.rest {σ i}) := by
    refine ⟨fun j m => by simpa [Face.rest] using m,fun _ _ _ _ m => σ.injective m,?_⟩
    intro j m
    refine ⟨σ.symm j,?_,σ.apply_symm_apply j⟩
    simpa [Face.rest,Equiv.symm_apply_eq] using m
  have len : ({σ i} : Finset (Fin r)).card + (Face.rest {σ i}).card = r := by
    rw [rest_card,card_singleton];omega
  rw [←spoke_sum hr odd,atSet,←reindex_star (law r) G x d s (by omega) (by omega)]
  have a := Along.sum (Face.rest (∅:SetOf r)) _ _ (fun j m =>
    along_vertex (law r) G (x ∘ σ) (by omega) odd (empty_subset ({i} : SetOf r)) j m
      (by simp;omega))
  have t : (Face.rest (∅:SetOf r)).filter (· ∈ Face.rest {i}) = Face.rest {i} := by
    ext j;simp [Face.rest]
  rw [←sum_filter,t] at a
  simpa only [carried,placed,Face.star,atSet,single,show Face.rest (∅ : SetOf r)=univ by
    simp [Face.rest],toList_empty,List.map_nil,card_empty,Nat.add_zero] using a

lemma transfer_read (hr : 7≤r) (odd : r%2=1) (h : 4≤r) (σ : Equiv.Perm (Fin r))
    (i : Fin r) (g : B r) (gm : g∈joint r) (gk : g∈L (B r) r)
    (ok : ((Polar.evaluate r (i:=r) (by omega)).run r g).toAdd + (∑ j, single h j)
      ∈ allowedSpace h σ i C) :
    ∃ m : promote σ i g ∈ L (B r) (r+1),
      evalLayer r (r+1) ⟨promote σ i g,m⟩ * spoke (by omega) (σ i) ∈ wall C := by
  have ex := extra_one σ i
  have m : promote σ i g ∈ L (B r) (r+1) := by
    have t := Face.weight (law r) (placed σ i) gm gk
    rw [ex] at t
    exact Graded.toL t (by omega)
  refine ⟨m,?_⟩
  have u : carried h σ i ((Polar.evaluate r (i:=r) (by omega)).run r g).toAdd
      (Additive.ofMul (evalLayer r (r+1) ⟨_,m⟩)) := by
    refine ⟨g,gm,L_le_D _ _ gk,rfl,?_⟩
    rw [ex]
    change Additive.ofMul (if r+1=r+1 then output r (r+1) (promote σ i g) else 1)=_
    rw [if_pos rfl,output_at m]
  obtain ⟨v,l,k⟩ := ok
  have t := Along.add u (move_sum hr odd h σ i)
  have b := (Along.add t k).zero_of_zero (by omega) (LV.two _)
  rw [LV.add_zero_iff,←ofMul_mul] at b
  rw [←b] at l;exact l

end
end Br4.Cyclic
