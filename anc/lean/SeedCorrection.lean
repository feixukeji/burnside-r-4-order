import FaceRoot
import FaceSingleton

/-! A fold of the full-support subgroup in rank r+1 has precisely
the profile with the original root doubled, modulo the next layer. -/
namespace Br4.Face.Root
open Burnside Subgroup Finset Polar
noncomputable section
variable {r : ℕ} [NeZero r] {p : Profile r r}
set_option maxHeartbeats 1200000

def foldLabel : Fin (r+1) → Fin r := Fin.cases 0 id

lemma dbl_eval (w : List (Fin (r+1))) :
    dbl (Lists.evalList w) = Lists.evalList (w.map foldLabel) := by
  have eq : ⇑(dbl (r:=r)) ∘ x = x ∘ foldLabel := by
    funext i;cases i using Fin.cases with
    | zero => exact dbl_zero
    | succ j => exact dbl_succ j
  cases w with
  | nil => exact map_one _
  | cons a w =>
    have e := Marks.act_map (dbl (r:=r)) x (x a) w
    rw [eq,show dbl (x a)=x (foldLabel a) from congrFun eq a] at e
    simpa only [Lists.evalList,List.map_cons,List.map_map,List.foldl_map,Marks.act,Function.comp_def]
      using e

lemma fold_marks (adm : admissible p) (a : ordinary p=univ) (d : doubles p={0}) :
    marks (i:=r) foldLabel=p.val := by
  have u : (List.finRange r).Perm (univ : SetOf r).toList := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_finRange _) (nodup_toList _)).mpr;intro i;simp
  have eq : (List.finRange (r+1)).map foldLabel = 0 :: List.finRange r := by
    rw [List.finRange_succ,List.map_cons,List.map_map,show (foldLabel (r:=r) ∘ Fin.succ) = id
      from funext (fun i => rfl),List.map_id]
    rfl
  rw [marks,eq,←recover_profile adm,a,d,multiplicities]
  have b : (↑(List.finRange r) : Multiset (Fin r)) = univ.val :=
    (Multiset.coe_eq_coe.mpr u).trans (coe_toList _)
  change 0 ::ₘ (↑(List.finRange r) : Multiset (Fin r)) = _
  rw [b]
  simp
  rw [add_comm];rfl

lemma fold_word (e : marks (i:=r) foldLabel=p.val)
    (z : Inputs (r+1) r) (cover : range (r+1) ⊆ letters (r+1) r z) :
    ∃ t : FullInput r r, label t=p ∧ dbl (word (r+1) r z)=word r r t.val := by
  have hit (j : Fin (r+1)) : j ∈ Lists.inputsList _ _ z :=
    (Lists.inputs_mem _ _ _ _).mp (cover (mem_range.mpr j.isLt))
  have q : (Lists.inputsList _ _ z).Perm (List.finRange (r+1)) := by
    apply List.Perm.symm
    apply ((List.nodup_finRange _).subperm (fun i _ => hit i)).perm_of_length_le
    rw [Lists.inputs_len,List.length_finRange]
  obtain ⟨t,a,b⟩ := as_full p _ ((Multiset.coe_eq_coe.mpr (q.map foldLabel)).trans e)
  exact ⟨t,a,by rw [←Lists.list_spec,←Lists.list_spec r r,dbl_eval,b]⟩

lemma fold_profile (_hr : 4 ≤ r) (e : marks (i:=r) foldLabel=p.val)
    {u : B (r+1)} (m : u∈joint (r+1)) {v : B r} (mv : v∈L (B r) r)
    (eq : q (r+1) (dbl u) = q (r+1) v) : evalLayer r r ⟨v,mv⟩ ∈ profile p := by
  let R := ((profile p).comap (evalLayer r r)).map ((q (r+1)).comp (L (B r) r).subtype)
  have sub : joint (r+1) ≤ R.comap ((q (r+1)).comp dbl) := by
    rw [←inf_top_eq (a:=joint (r+1)),show (⊤ : Subgroup (B (r+1)))=L (B (r+1)) 0 from rfl,
      full_word_expansion,totalWords,closure_le]
    rintro _ ⟨k,_,z,hz,rfl⟩
    change q (r+1) (dbl (word (r+1) k z)) ∈ R
    have lo := (card_le_card hz).trans (many _ _ z)
    rw [card_range] at lo
    by_cases high : r+1 ≤ k
    · rw [q_kill.mpr (map_L dbl (Burnside.down ((spans_words _ _).mem z) high))]
      exact one_mem _
    have eqk : k=r := by omega
    subst k
    obtain ⟨t,lab,h⟩ := fold_word e z hz
    rw [h]
    refine ⟨⟨_,(spans_words r r).mem t.val⟩,?_,rfl⟩
    rw [SetLike.mem_coe,mem_comap,eval_generator]
    exact subset_closure ⟨t,lab,rfl⟩
  have z : q (r+1) (dbl u) ∈ R := sub m
  rw [eq] at z
  obtain ⟨t,ht,et⟩ := z
  have a : q (r+1) t.val = q (r+1) v := et
  have b : evalLayer r r t = evalLayer r r ⟨v,mv⟩ := by
    apply congrArg ((project r r).comp (supportMap r r))
    exact Subtype.ext a
  rw [←b]
  exact ht

end
end Br4.Face.Root
