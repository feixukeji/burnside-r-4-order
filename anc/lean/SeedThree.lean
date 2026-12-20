import SeedEvaluate
import SeedCorrection
import FaceReduction

/-! The empty fixed-set equation for every arity congruent to three
modulo four. The initial-letter correction is kept in the group. -/
namespace Br4.Face
open Burnside Forms Polar Finset
noncomputable section
variable {r : ℕ}
set_option maxHeartbeats 1600000

lemma single_killed (hr : 5≤r) (odd : r%2=1) (h : 4≤r)
    (p : Profile r r) (j : Fin r) : (single h j).toMul ∈ (inspect h p).ker := by
  obtain ⟨a,m,b,_,e⟩ := single_profile h j
  have k : (ordinary a).card%2=1 := by rw [b,card_univ,Fintype.card_fin];exact odd
  rw [←e]
  by_cases t : p=a
  · subst p;exact (point_in_kernel hr h m k).2
  exact cross_zero h (paths h) p a t (point_mem hr _ m k)

lemma from_root (hr : 7≤r) (o : r%4=3) (h : 4≤r) [NeZero r]
    (p : Profile r r) (m : admissible p) (a : ordinary p=univ)
    (e : pointAt (by omega) p = single h 0)
    (mem : (∑ i ∈ univ.erase (0:Fin r), single h i).toMul ∈ profile p) :
    Seed r := by
  have odd : r%2=1 := by omega
  let S := univ.erase (0:Fin r)
  have k : (∑ i ∈ S, single h i).toMul ∈ remainder h p := by
    refine ⟨mem,?_⟩
    rw [toMul_sum]
    exact Subgroup.prod_mem _ (fun j _ => single_killed (by omega) odd h p j)
  have z := (point_generates (by omega) (by omega) (by omega) h m
    (by rw [a,card_univ,Fintype.card_fin];exact odd)).mp k
  rcases z with z|z
  · have d : (0:Fin r) ∉ omitOne univ := by
      have pos : (univ : SetOf r).Nonempty := ⟨0,mem_univ _⟩
      have g : (univ : SetOf r).min' pos = 0 :=
        le_antisymm (min'_le _ _ (mem_univ _)) (Fin.zero_le _)
      rw [omitOne,dif_pos pos,g];exact notMem_erase _ _
    have t := single_sep (by omega) odd h (NextMark.all_signals (by omega) (by omega) h)
      _ d S (notMem_erase _ _) (congrArg Additive.ofMul z)
    exact (t (card_pos.mp (by rw [show S=univ.erase (0:Fin r) from rfl,
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin];omega))).elim
  rw [e] at z
  have eq : ∑ j, single h j = 0 := by
    rw [←add_sum_erase _ _ (mem_univ (0:Fin r)),show ∑ i ∈ S, single h i=single h 0 from
      congrArg Additive.ofMul z,LV.two]
  refine ⟨∅,by simp [o],?_⟩
  intro h'
  simpa only [atSet,star,rest,sdiff_empty,toList_empty,List.map_nil,single] using eq

open Root

theorem seed_three (hr : 7 ≤ r) (o : r%4=3) : Seed r := by
  letI : NeZero r := ⟨by omega⟩
  have h : 4≤r := by omega
  let l := (univ.erase (0:Fin r)).toList
  have nd : ((0:Fin r)::l).Nodup :=
    List.nodup_cons.mpr ⟨by simp [l],nodup_toList _⟩
  have len : l.length+1=r := by
    simp only [l,length_toList,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin];omega
  have all (j : Fin r) : j=0 ∨ j∈l := by by_cases e : j=0 <;> simp [l,e]
  obtain ⟨a,g,b,t,u,m,k⟩ := odd_lift (List.nodup_cons.mp nd).2 len hr o (List.nodup_cons.mp nd).1 all
  obtain ⟨p,adm,ord,d,e⟩ := single_profile h 0
  apply from_root hr o h p adm ord e
  have v : ((excess a).map Root.comb).prod ∈ L (B r) r := by
    apply Subgroup.list_prod_mem
    intro x' hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    have c := Marks.act_weight x w (all_zero (Root.root : B r))
    rw [zero_add,(t _ hw).2] at c
    exact c
  have R := fold_profile h (fold_marks adm ord d) m v k
  rw [←eval_excess h (by omega) nd len all a g b]
  change (if r=r then output r r ((excess a).map Root.comb).prod else 1) ∈ profile p
  rw [if_pos rfl,output_at v]
  exact R

theorem remaining_iff :
    (∀ r, FaceEquations r) ↔ ∀ q, 9 ≤ q → q%4=1 → Seed q := by
  rw [equivalence]
  refine ⟨fun k q h o => k q h (by omega),?_⟩
  intro k q h o
  by_cases e : q%4=1
  · exact k _ h e
  exact seed_three (by omega) (by omega)

end
end Br4.Face
