import FaceSeeds
import FaceLaws

/-! Identify a single with each additional double. Terms adding another
double on one of these singles vanish in the actual Engel quotient. -/
namespace Br4.Face
open Burnside Forms Polar LV Fold Finset
noncomputable section
variable {A C : Type} [Group A] [AddCommGroup C] [Module F C] {s i : ℕ}
set_option maxHeartbeats 1500000

lemma four_family (e : ExpFour A) (G : Reading A C) {J : Type} [DecidableEq J]
    (f : J → A) (j : J) (l : List J) (k : 4 ≤ l.count j) :
    family e G (l.map (letter ∘ f)) ≤ ⊥ := by
  apply family_le
  intro u w t
  have m := List.mem_permutations.mpr t
  rw [←List.map_permutations] at m
  obtain ⟨L,p,h⟩ := List.mem_map.mp m
  have z : 4 ≤ L.count j := by rw [(List.mem_permutations.mp p).count_eq];exact k
  cases L with
  | nil => contradiction
  | cons a L =>
    rw [List.map_cons,List.cons.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    rw [Submodule.mem_bot,value,Function.comp_apply,←List.map_map,read_letters,
      List.length_map,show (letter (f a)).idx=0 from rfl,zero_add]
    have b := four_comb e f a j L z
    change (G.run L.length (Marks.act id (f a) (L.map f))).toAdd = 0
    simpa only [Marks.act,List.foldl_map,id_eq,toAdd_one] using congrArg Multiplicative.toAdd (G.kill b)

lemma vertex_zero (e : ExpFour A) (G : Reading A C) {J : Type} [DecidableEq J]
    (f : J → A) (D R : Finset J) (j : J) (d : j ∈ D) (m : j ∈ R)
    (big : 5 ≤ D.card + R.card) (odd : (D.card+R.card)%2=1) :
    vertex e G f (D.toList.map f) R j = 0 := by
  have k := card_pos.mpr (show R.Nonempty from ⟨j,m⟩)
  have v := Fold.point_mem e G (f j::D.toList.map f) ((R.erase j).toList.map f)
    (by simp only [List.length_cons,List.length_map,length_toList,card_erase_of_mem m];omega)
    (by simp only [List.length_cons,List.length_map,length_toList,card_erase_of_mem m];omega)
  let l := rawList [] (j::D.toList) (R.erase j).toList
  have c : 4 ≤ l.count j := by
    unfold l; rw [←Multiset.coe_count,rawList_count]
    have p := List.count_pos_iff.mpr (mem_toList.mpr d)
    simp only [Multiset.count_add,Multiset.coe_count,List.count_cons_self];omega
  have h := four_family e G f j l c
  rw [show l=rawList [] (j::D.toList) (R.erase j).toList from rfl,rawList_map,
    List.map_nil,List.map_cons] at h
  exact h v

lemma vertex_face (hi : 4 ≤ i) {M T : SetOf s} (sub : T ⊆ M)
    (hs : 7 ≤ s) (o : M.card%2=1) (j : Fin s) (hj : j ∈ M \ T) :
    vertex (law s) (evaluate s (i:=i) (by omega)) x
      (((univ \ M) ∪ T).toList.map x) ((univ \ M) ∪ (M \ T)) j =
      Additive.ofMul (faceValue hi M (insert j T)) := by
  let K := univ \ M
  let D := K ∪ T
  let R := K ∪ (M \ T)
  obtain ⟨m,out⟩ := mem_sdiff.mp hj
  have z : j ∉ K := fun h => (mem_sdiff.mp h).2 m
  have a : Disjoint K T := disjoint_left.mpr (fun b h t => (mem_sdiff.mp h).2 (sub t))
  have b : Disjoint K (M \ T) := disjoint_left.mpr
    (fun j h w => (mem_sdiff.mp h).2 (mem_sdiff.mp w).1)
  have u : j ∈ R := mem_union_right _ hj
  have q : (j::D.toList).Perm (K.toList ++ (insert j T).toList) := by
    have ins : (j::T.toList).Perm (insert j T).toList := by
      apply Multiset.coe_eq_coe.mp
      change j ::ₘ (↑T.toList : Multiset (Fin s)) = _
      rw [coe_toList,coe_toList,insert_val_of_notMem out]
    exact (((concat_perm a rfl).symm.cons _).trans List.perm_middle.symm).trans (ins.append_left _)
  have w : (R.erase j).toList.Perm (K.toList ++ (M \ insert j T).toList) := by
    apply List.Perm.symm
    apply concat_perm
    · rw [sdiff_insert];exact b.mono_right (erase_subset _ _)
    rw [sdiff_insert,show R=K ∪ (M \ T) from rfl,erase_union_distrib,erase_eq_of_notMem z]
  have cardK : K.card = s-M.card := rest_card M
  have cardD : D.card = K.card+T.card := card_union_of_disjoint a
  have cardR : R.card = K.card+(M.card-T.card) := by rw [←card_sdiff_of_subset sub];exact card_union_of_disjoint b
  have g := card_le_card sub
  have g' := size_le M
  have g'' := card_pos.mpr (show R.Nonempty from ⟨j,u⟩)
  change point (law s) (evaluate s _) (x j::D.toList.map x) ((R.erase j).toList.map x) =
    point (law s) (evaluate s _) (source K ++ source (insert j T)) (source K ++ source (M \ insert j T))
  simp only [source,←List.map_append,←List.map_cons]
  exact point_order _ _ (q.map x) (w.map x)
    (by simp only [List.length_map,List.length_cons,length_toList,card_erase_of_mem u];omega)
    (by simp only [List.length_map,List.length_cons,length_toList,card_erase_of_mem u];omega)

/-- This covers the singleton ordinary set and the fully doubled boundary. -/
theorem collapse (hi : 4 ≤ i) {M T : SetOf s} (sub : T ⊆ M)
    (hs : 7 ≤ s) (o : M.card%2=1) (ne : ¬exception M.card (T.card+1) (s-M.card))
    (seed : Seed (s+(s-M.card))) :
    ∏ j ∈ M \ T, faceValue hi M (insert j T) = 1 := by
  let K := univ \ M
  let D := K ∪ T
  let R := K ∪ (M \ T)
  have a : Disjoint K T := disjoint_left.mpr (fun b h t => (mem_sdiff.mp h).2 (sub t))
  have b : Disjoint K (M \ T) := disjoint_left.mpr
    (fun j h w => (mem_sdiff.mp h).2 (mem_sdiff.mp w).1)
  have cardK : K.card = s-M.card := rest_card M
  have cardD : D.card = K.card+T.card := card_union_of_disjoint a
  have cardR : R.card = K.card+(M.card-T.card) := by rw [←card_sdiff_of_subset sub];exact card_union_of_disjoint b
  have g := card_le_card sub
  have g' := size_le M
  have len : D.card+R.card=s+(s-M.card) := by omega
  have odd : (D.card+R.card)%2=1 := by omega
  have hi' : 2 ≤ i := by omega
  have k := Seed.specialize (law s) (evaluate s hi') x seed (by omega) (by omega) len
    (by unfold exception at ne;omega)
  unfold star at k
  rw [show R=K ∪ (M \ T) from rfl,sum_union b,sum_eq_zero (s:=K) (fun j m =>
    vertex_zero (law s) (evaluate s hi') x D R j (mem_union_left _ m) (mem_union_left _ m)
      (by omega) odd),zero_add] at k
  have u : (∑ j ∈ M \ T, Additive.ofMul (faceValue hi M (insert j T))) = 0 :=
    (sum_congr rfl (fun j m => (vertex_face hi sub hs o j m).symm)).trans k
  simpa only [toMul_sum,toMul_ofMul,toMul_zero] using congrArg Additive.toMul u

end
end Br4.Face
