import FaceSingleton
import FirstRepeated

/-! In arity seven the already certified order of the eighth layer,
together with symmetry and the separating tests, gives the full relation.
The argument also works whenever the joint kernel has size less than 2^r. -/
namespace Br4.Face
open Burnside Forms Polar LV Fold Finset
noncomputable section
variable {r i : ℕ}
set_option maxHeartbeats 1800000

lemma single_sep (hr : 5 ≤ r) (odd : r%2=1) (h : 4 ≤ r)
    (sep : separatePoints r h) (a : Fin r) (d : a ∉ omitOne univ) (S : SetOf r) (out : a ∉ S)
    (z : ∑ j ∈ S, single h j = 0) : ¬S.Nonempty := by
  have v : (univ : SetOf r).Nonempty := ⟨a,mem_univ _⟩
  have eq : a = (univ : SetOf r).min' v := by
    rw [omitOne,dif_pos v] at d
    simpa using d
  have atS (j : Fin r) (m : j ∈ S) :
      ∃ p : Chosen r r, doubles p.val={j} ∧ pointAt (by omega) p.val=single h j := by
    obtain ⟨p,b,k,f,t⟩ := single_profile h j
    have u : p ∈ chosen r r := by
      apply (chosen_iff _).mpr
      refine ⟨b,by rw [k,card_univ,Fintype.card_fin];exact odd,Or.inr ?_⟩
      rw [k,f,omitOne,dif_pos v,←eq,singleton_subset_iff]
      exact mem_erase.mpr ⟨fun e => out (e ▸ m),mem_univ _⟩
    exact ⟨⟨p,u⟩,f,t⟩
  rintro ⟨j,m⟩
  choose p dp tp using atS
  obtain ⟨ψ,g⟩ := sep (p j m)
  have read (k : Fin r) (mk : k ∈ S) : scalar ψ (single h k) = if k=j then 1 else 0 := by
    have iff : p k mk=p j m ↔ k=j := by
      constructor
      · intro w
        exact singleton_inj.mp ((dp k mk).symm.trans ((congrArg (fun q : Chosen r r =>
          doubles q.val) w).trans (dp j m)))
      intro w;subst k;rfl
    rw [←tp k mk,←if_congr iff rfl rfl]
    exact g (p k mk)
  have b := congrArg (scalar ψ) z
  rw [map_sum,map_zero,(sum_congr rfl read),sum_ite_eq' S j (fun _ => (1:F)),if_pos m] at b
  exact one_ne_zero b

theorem seed_of_small (hr : 7 ≤ r) (o : r%4=3) (h : 4 ≤ r)
    (sep : separatePoints r h) (small : Nat.card (collective r h) < 2^r) : Seed r := by
  have odd : r%2=1 := by omega
  have v : (univ : SetOf r).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
  let a := (univ : SetOf r).min' v
  have d : a ∉ omitOne univ := by rw [omitOne,dif_pos v];exact notMem_erase _ _
  have k := one_orbit (single h) a (collective r h) (single_kernel (by omega) odd h)
    small (single_move (by omega) odd h) (single_sep (by omega) odd h sep a d)
  refine ⟨∅,by simp [o],?_⟩
  intro h'
  simpa only [atSet,star,rest,sdiff_empty,toList_empty,List.map_nil,single] using k

theorem seven_small : Nat.card (collective 7 (i:=7) (by decide)) < 2^7 := by
  rw [kernel_card (by decide) (by decide) (by decide) _ (full_through_eight 7 7 (.inr (by decide)))]
  decide

end
end Br4.Face
