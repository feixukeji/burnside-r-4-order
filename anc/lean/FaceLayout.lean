import FaceSlots

/-! Layout of the simultaneous square substitutions on one face.
U is fixed before specialization and H is fixed afterwards. -/
namespace Br4.Face
open Burnside Forms Finset
noncomputable section
variable {A : Type} [Group A] {r : ℕ}
set_option maxHeartbeats 1200000

abbrev SetOf (r : ℕ) := Finset (Fin r)
def rest (U : SetOf r) := univ \ U

lemma rest_card (U : SetOf r) : (rest U).card = r - U.card := by
  simp [rest,card_sdiff_of_subset]

lemma concat_perm {J : Type} [DecidableEq J] {S T Q : Finset J}
    (d : Disjoint S T) (h : S ∪ T = Q) :
    (S.toList ++ T.toList).Perm Q.toList := by
  apply Multiset.coe_eq_coe.mp
  rw [←Multiset.coe_add,coe_toList,coe_toList,coe_toList,←h,
    ←Finset.disjUnion_eq_union S T d]
  rfl

variable (f : Fin r → A) (U H : SetOf r)

def slots (j : Fin r) : Slot A :=
  if j ∈ H \ U then square (f j) else letter (f j)

lemma slots_extra (le : U ⊆ H) : extra (slots f U H) = H.card-U.card := by
  have e (j : Fin r) : (slots f U H j).idx = if j ∈ H \ U then 1 else 0 := by
    unfold slots;split <;> rfl
  unfold extra
  simp only [e,sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id,card_sdiff_of_subset le]

def paired (j : Fin r) : Duo r A := (letter (x j),slots f U H j)
def fixed (j : Fin r) : Duo r A := (square (x j),square (f j))

def tail (j : Fin r) :=
  U.toList.map (fixed f) ++ ((rest U).erase j).toList.map (paired f U H)

lemma tail_left (j : Fin r) :
    (tail f U H j).map Prod.fst =
      (U.toList.map x).map square ++ (((rest U).erase j).toList.map x).map letter := by
  simp only [tail,List.map_append,List.map_map];rfl

lemma size_le (V : SetOf r) : V.card ≤ r := by simpa using card_le_univ V

lemma tail_len (j : Fin r) (m : j ∈ rest U) :
    (tail f U H j).length + 1 = r := by
  have p := card_pos.mpr (show (rest U).Nonempty from ⟨j,m⟩)
  have h := size_le U
  rw [rest_card] at p
  simp only [tail,List.length_append,List.length_map,length_toList,card_erase_of_mem m,rest_card]
  omega

lemma tail_right (le : U ⊆ H) (j : Fin r) :
    ((tail f U H j).map Prod.snd).Perm
      ((((H.erase j ∪ U).toList.map f).map square) ++
        ((((rest H).erase j).toList.map f).map letter)) := by
  have a : (((H \ U).erase j).toList ++ ((rest H).erase j).toList).Perm
      ((rest U).erase j).toList := by
    apply concat_perm
    · rw [disjoint_left];simp only [rest,mem_erase,mem_sdiff];grind
    ext z
    simp only [rest,mem_union,mem_erase,mem_sdiff,mem_univ,true_and]
    have := @le z
    tauto
  have b : (U.toList ++ ((H \ U).erase j).toList).Perm (H.erase j ∪ U).toList := by
    apply concat_perm
    · rw [disjoint_left];simp only [mem_erase,mem_sdiff];grind
    ext z;simp only [mem_union,mem_erase,mem_sdiff];tauto
  have g := a.symm.map (slots f U H)
  rw [List.map_append,
    List.map_congr_left (l:=((H \ U).erase j).toList) (f:=slots f U H) (g:=square ∘ f)
      (fun z hz => if_pos (mem_erase.mp (mem_toList.mp hz)).2),
    List.map_congr_left (l:=((rest H).erase j).toList) (f:=slots f U H) (g:=letter ∘ f)
      (fun z hz => if_neg (fun h => (mem_sdiff.mp (mem_erase.mp (mem_toList.mp hz)).2).2
        (mem_sdiff.mp h).1))] at g
  simp only [tail,List.map_append,List.map_map]
  refine (g.append_left (U.toList.map (square ∘ f))).trans ?_
  rw [←List.append_assoc,←List.map_append]
  exact (b.map _).append_right _

lemma fits_tail (e : ExpFour A) (le : U ⊆ H) (j : Fin r) (m : j ∈ rest U) :
    Fits (sub e (slots f U H)) (r+U.card)
      (r+H.card+(if j ∈ H then 1 else 0))
      (paired f U H j :: paired f U H j :: tail f U H j) := by
  have out := (mem_sdiff.mp m).2
  have k := card_le_card le
  have h := size_le H
  have c := tail_len f U H j m
  simp only [tail,List.length_append,List.length_map,length_toList] at c
  constructor
  · rw [List.map_cons,List.map_cons,cost_cons,cost_cons,tail_left,cost_add,
      cost_squares,cost_letters]
    simp only [paired,letter,List.length_map,length_toList]
    omega
  · rw [List.map_cons,List.map_cons,cost_cons,cost_cons,cost_perm (tail_right f U H le j),
      cost_add,cost_squares,cost_letters]
    simp only [paired,slots,mem_sdiff,out,not_false_eq_true,and_true,List.length_map,length_toList]
    by_cases inside : j ∈ H
    · have sub' : U ⊆ H.erase j := subset_erase.mpr ⟨le,out⟩
      have v : j ∉ rest H := fun hz => (mem_sdiff.mp hz).2 inside
      have z := card_pos.mpr (show H.Nonempty from ⟨j,inside⟩)
      rw [if_pos inside,if_pos inside,union_eq_left.mpr sub',card_erase_of_mem inside,
        erase_eq_of_notMem v,rest_card]
      simp only [square];omega
    · have v : j ∈ rest H := mem_sdiff.mpr ⟨mem_univ _,inside⟩
      have z := card_pos.mpr (show (rest H).Nonempty from ⟨j,v⟩)
      rw [rest_card] at z
      rw [if_neg inside,if_neg inside,erase_eq_of_notMem inside,union_eq_left.mpr le,
        card_erase_of_mem v,rest_card]
      simp only [letter];omega
  · intro a
    have eraseX : Br4.erase r a.val (x a) = 1 := by simp [Br4.erase]
    by_cases ha : a ∈ U
    · refine ⟨fixed f a,by simp [tail,List.mem_map_of_mem (mem_toList.mpr ha)],?_⟩
      simp only [fixed,square,map_pow,eraseX,one_pow]
    refine ⟨paired f U H a,?_,eraseX⟩
    by_cases aj : a=j
    · subst a;exact List.mem_cons_self
    have u : a ∈ (rest U).erase j := mem_erase.mpr ⟨aj,mem_sdiff.mpr ⟨mem_univ _,ha⟩⟩
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_map_of_mem (mem_toList.mpr u))))
  · intro z hz
    simp only [tail,List.mem_cons,List.mem_append,List.mem_map,mem_toList] at hz
    rcases hz with rfl|rfl|⟨a,ha,rfl⟩|⟨a,_,rfl⟩
    · exact sub_x .. 
    · exact sub_x ..
    · simp [fixed,square,sub_x,slots,ha,letter]
    exact sub_x ..

end
end Br4.Face
