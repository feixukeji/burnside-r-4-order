import SeedMixed

/-! Transport a one-double correction through a permutation and the
substitution at the square slot. If the doubled letter is also the
square slot it misses the target degree. -/
namespace Br4.Cyclic
open Burnside Forms Face Polar Finset LV
noncomputable section
variable {r : ℕ} {C : SetOf r} {i j : Fin r} {σ : Equiv.Perm (Fin r)}
set_option maxHeartbeats 1700000

def placed (σ : Equiv.Perm (Fin r)) (i : Fin r) := slots (x ∘ σ) ∅ {i}

lemma placed_at (σ : Equiv.Perm (Fin r)) (i : Fin r) :
    placed σ i i = square (x (σ i)) := by simp [placed,slots]

lemma placed_off (σ : Equiv.Perm (Fin r)) (e : j≠i) :
    placed σ i j = letter (x (σ j)) := by simp [placed,slots,e]

lemma extra_one (σ : Equiv.Perm (Fin r)) (i : Fin r) : Face.extra (placed σ i)=1 := by
  rw [placed,slots_extra _ _ _ (empty_subset _)];simp

def carried (h : 4 ≤ r) (σ : Equiv.Perm (Fin r)) (i : Fin r)
    (v : Result r r) (u : Result r (r+1)) :=
  Along (law r) (Polar.evaluate r (i:=r+1) (by omega)) (placed σ i) (by omega) v u

def allowedSpace (h : 4 ≤ r) (σ : Equiv.Perm (Fin r)) (i : Fin r) (C : SetOf r) :
    Submodule F (Result r r) where
  carrier := {v | ∃ u∈lin (wall C), carried h σ i v u}
  zero_mem' := ⟨0,Submodule.zero_mem _,Along.zero⟩
  add_mem' := by
    rintro _ _ ⟨a,b,t⟩ ⟨c,d,u⟩
    exact ⟨_,Submodule.add_mem _ b d,Along.add t u⟩
  smul_mem' := by
    intro c v m
    rcases cases₂ c with rfl|rfl
    · rw [zero_smul];exact ⟨0,Submodule.zero_mem _,Along.zero⟩
    rw [one_smul];exact m

lemma wall_family (h : 4 ≤ r) (c : C.card=3) (a : i∈C) (b : j∈C) :
    Fold.family (law r) (Polar.evaluate r (i:=r+1) (by omega))
      ((i::j::univ.toList).map (letter ∘ x)) ≤ lin (wall C) := by
  obtain ⟨z,k⟩ := as_input (i:=r+1) (i::j::univ.toList) (by simp)
  have full : Finset.range r ⊆ letters r (r+1) z := by
    intro t ht
    let d : Fin r := ⟨t,mem_range.mp ht⟩
    apply (Lists.inputs_mem _ _ _ d).mpr
    rw [k];simp
  let p := label (⟨z,full⟩ : FullInput r (r+1))
  have m : (↑(i::j::univ.toList) : Multiset (Fin r))=p.val := congrArg _ k.symm
  have e : inside C p := by
    have g (v : Fin r) : univ.toList.count v=1 :=
      List.count_eq_one_of_mem (nodup_toList _) (by simp)
    rw [inside,←m]
    simp only [Multiset.coe_count,List.count_cons,g,beq_iff_eq,sum_add_distrib]
    simp [a,b,c]
  rw [←linear_family _ p _ m]
  exact fun v t => show v.toMul∈wall C from Subgroup.mem_iSup_of_mem
    (⟨p,e⟩ : {p : Profile r (r+1) // inside C p}) (show v.toMul ∈ profile p from t)

lemma map_rest (σ : Equiv.Perm (Fin r)) (i : Fin r) :
    ((univ.erase i).toList.map (placed σ i)) =
      ((univ.erase i).toList.map σ).map (letter ∘ x) := by
  rw [List.map_map]
  exact List.map_congr_left (fun j m => placed_off σ (mem_erase.mp (mem_toList.mp m)).1)

lemma map_all (σ : Equiv.Perm (Fin r)) : (univ.toList.map σ).Perm univ.toList := by
  apply (List.perm_ext_iff_of_nodup ((nodup_toList _).map σ.injective) (nodup_toList _)).mpr
  intro a;simp [σ.surjective a]

lemma placed_layout (σ : Equiv.Perm (Fin r)) (i j : Fin r) :
    ((j::univ.toList).map (placed σ i)).Perm
      (placed σ i j :: square (x (σ i)) :: (((univ.erase i).toList.map σ).map (letter ∘ x))) := by
  have p : (univ : SetOf r).toList.Perm (i::(univ.erase i).toList) := by
    apply (List.perm_ext_iff_of_nodup (nodup_toList _)
      (List.nodup_cons.mpr ⟨by simp,nodup_toList _⟩)).mpr
    intro j;by_cases e : j=i <;> simp [e]
  have q := (p.cons j).map (placed σ i)
  rw [List.map_cons,List.map_cons,List.map_cons,placed_at,map_rest] at q
  exact q

lemma placed_family (h : 4 ≤ r) (c : C.card=3) (a : σ i∈C) (b : σ j∈C) (ne : j≠i) :
    Fold.family (law r) (Polar.evaluate r (i:=r+1) (by omega))
      ((j::univ.toList).map (placed σ i)) ≤ lin (wall C) := by
  rw [Fold.family_perm _ _ (placed_layout σ i j),placed_off σ ne]
  apply (Fold.expand_square _ _ _ _ _).trans
  have k : (σ i :: (univ.erase i).toList.map σ).Perm univ.toList := by
    refine (List.Perm.trans ?_ (map_all σ))
    rw [←List.map_cons]
    apply List.Perm.map
    apply (List.perm_ext_iff_of_nodup (List.nodup_cons.mpr ⟨by simp,nodup_toList _⟩)
      (nodup_toList _)).mpr
    intro j;by_cases e : j=i <;> simp [e]
  have P := ((k.map (letter ∘ x)).cons (letter (x (σ i)))).cons (letter (x (σ j)))
  rw [List.map_cons,Function.comp_apply] at P
  rw [Fold.family_perm _ _ P]
  exact wall_family h c b a

lemma double_fit (σ : Equiv.Perm (Fin r)) (i j : Fin r) :
    Fits (sub (law r) (placed σ i)) r (r+1+(if j=i then 1 else 0))
       ((j::univ.toList).map (paired (x ∘ σ) ∅ {i})) := by
  constructor
  · change cost (((j::univ.toList).map (paired (x ∘ σ) ∅ {i})).map Prod.fst)=_
    rw [List.map_map,show Prod.fst ∘ paired (x ∘ σ) ∅ {i}=letter ∘ x from rfl,
      ←List.map_map,cost_letters];simp
  · rw [List.map_map,show Prod.snd ∘ paired (x ∘ σ) ∅ {i}=placed σ i from rfl,
      cost_perm (placed_layout σ i j),cost_cons,cost_cons,←List.map_map,cost_letters]
    have g := i.isLt
    by_cases e : j=i
    · subst j;rw [placed_at];simp [square];omega
    rw [placed_off σ e];simp [letter,square,e];omega
  · intro k
    exact ⟨paired (x ∘ σ) ∅ {i} k,List.mem_map_of_mem (by simp),
      show Br4.erase r k.val (x k)=1 by simp [Br4.erase]⟩
  intro z m
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp m
  exact sub_x ..

lemma double_allowed (h : 4 ≤ r) (c : C.card=3) (a : σ i∈C) (b : σ j∈C) :
    Fold.family (law r) (Polar.evaluate r (i:=r) (by omega))
      ((j::univ.toList).map (letter ∘ x)) ≤ allowedSpace h σ i C := by
  apply Fold.family_le
  intro u w t
  have m := List.mem_permutations.mpr t
  rw [←List.map_permutations] at m
  obtain ⟨l,p,e⟩ := List.mem_map.mp m
  cases l with
  | nil => contradiction
  | cons k l =>
    rw [List.map_cons,List.cons.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    have q := List.mem_permutations.mp p
    let f := paired (x ∘ σ) ∅ {i}
    have fit := (double_fit σ i j).perm (q.map f)
    rw [List.map_cons] at fit
    have v := along_value (law r) (Polar.evaluate r (i:=r+1) (by omega)) (placed σ i)
      (by omega) fit (by rw [extra_one];omega)
    rw [List.map_map,List.map_map,extra_one] at v
    by_cases e : j=i
    · rw [if_pos e,if_neg (by omega : ¬r+1=r+1+1)] at v
      exact ⟨0,Submodule.zero_mem _,v⟩
    rw [if_neg e,if_pos (by omega : r+1=r+1+0)] at v
    have z := Fold.family_mem (law r) (Polar.evaluate r (i:=r+1) (by omega))
      (show (placed σ i k::l.map (placed σ i)).Perm ((j::univ.toList).map (placed σ i)) from
        q.map (placed σ i))
    exact ⟨_,placed_family h c a b e z,v⟩

lemma correct_allowed (h : 4≤r) (c : C.card=3) (a : σ i∈C) (b : σ j∈C)
    {p : Profile r r} (m : Polar.admissible p) (n : ordinary p=univ) (d : doubles p={j}) :
    lin (profile p) ≤ allowedSpace h σ i C := by
  have t : (↑(j::univ.toList) : Multiset (Fin r)) = p.val := by
    rw [←recover_profile m,n,d,multiplicities]
    change j ::ₘ (↑(univ : Finset (Fin r)).toList : Multiset (Fin r)) = _
    rw [coe_toList];simp;rw [add_comm];rfl
  rw [linear_family (by omega) _ _ t]
  exact double_allowed h c a b

end
end Br4.Cyclic
