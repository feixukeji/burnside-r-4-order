import RootSpan

/-! An explicit finite binary presentation. The quotient below is defined
using only permutation lists, finite coordinates and the contextual sums.
It is isomorphic to the actual full-support layer, for every n+1 ≥ 2. -/
namespace Br4.Cubic
open Burnside Subgroup Marks
noncomputable section

abbrev W (n : ℕ) := Actors (n+1)
def letters (n : ℕ) : W n := (List.finRange n).map Fin.succ
lemma root (n : ℕ) : (0:Fin (n+1))::letters n = List.finRange (n+1) :=
  List.finRange_succ.symm
lemma nod (n : ℕ) : ((0:Fin (n+1))::letters n).Nodup := by
  rw [root];exact List.nodup_finRange _
lemma cover (n : ℕ) (i : Fin (n+1)) : i ∈ (0:Fin (n+1))::letters n := by
  rw [root];exact List.mem_finRange _
lemma len (n : ℕ) : (letters n).length = n := by simp [letters]

abbrev names (n : ℕ) := (letters n).permutations.toFinset
abbrev Name (n : ℕ) := ↥(names n)
abbrev V (n : ℕ) := Coordinates (Name n) 2

lemma count (n : ℕ) : Nat.card (Name n) = n.factorial := by
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,names,
    List.toFinset_card_of_nodup (List.nodup_permutations _ (List.nodup_cons.mp (nod n)).2),
    List.length_permutations,len]

variable {n : ℕ}
lemma valid (w : W n) : w ∈ names n ↔ w.Perm (letters n) := by
  rw [names,List.mem_toFinset,List.mem_permutations]

def basis (w : W n) : V n := if h : w ∈ names n then unitVector ⟨w,h⟩ else 1
def relation (a w c : W n) := ((shuffles w).map (fun z => basis (a++z++c))).prod
def rows (n : ℕ) : Subgroup (V n) :=
  Subgroup.closure {u | ∃ a w c : W n, (a++w++c).Perm (letters n) ∧ u = relation a w c}
abbrev Space (n : ℕ) := V n ⧸ rows n
abbrev project (n : ℕ) := QuotientGroup.mk' (rows n)

lemma test : allowed (letters n) (fun w => project n (basis w)) := by
  constructor
  · intro w _
    rw [←map_mul,←pow_two,coords_exponent,map_one]
  · intro a w c h
    have e : project n (relation a w c) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (subset_closure ⟨a,w,c,h,rfl⟩)
    rw [relation,map_list_prod,List.map_map] at e
    exact e

lemma words_for (v : V n) :
    ∃ l : List (W n), (∀ w ∈ l, w.Perm (letters n)) ∧ (l.map basis).prod = v := by
  let P (u : V n) := ∃ l : List (W n), (∀ w ∈ l, w.Perm (letters n)) ∧ (l.map basis).prod = u
  have one : P 1 := ⟨[],by simp⟩
  have mul (u t : V n) (hu : P u) (ht : P t) : P (u*t) := by
    obtain ⟨l,hl,rfl⟩ := hu
    obtain ⟨m,hm,rfl⟩ := ht
    refine ⟨l++m,fun w h => (List.mem_append.mp h).elim (hl w) (hm w),?_⟩
    rw [List.map_append,List.prod_append]
  let S : Subgroup (V n) := {
    carrier := {u | P u}
    one_mem' := one
    mul_mem' := fun hu ht => mul _ _ hu ht
    inv_mem' := fun {u} hu => by
      have e : u⁻¹ = u := inv_eq_of_mul_eq_one_left (by rw [←pow_two,coords_exponent])
      rw [e];exact hu }
  let g := Burnside.combine (unitVector (m:=2) (ι:=Name n)) (fun _ => coords_exponent _)
  have e : g = MonoidHom.id _ := by
    apply units_ext;intro i;exact combine_unit _ _ _
  suffices g v ∈ S by rw [e] at this;exact this
  change (∏ i, (unitVector (m:=2) i) ^ (Multiplicative.toAdd (v i)).val) ∈ S
  apply S.prod_mem
  intro i _
  apply S.pow_mem
  show P (unitVector i)
  exact ⟨[i.val],by simpa using (valid _).mp i.property,by simp [basis,i.property]⟩

local instance planeAbelian (i : Fin (n+1)) : CommGroup ↥(plane i) :=
  { (plane i).toGroup with
    mul_comm := fun u v => Subtype.ext ((elementary i).comm u.property v.property).eq }

def realization (n : ℕ) : V n →* Marks.M (n+1) :=
  (plane (0:Fin (n+1))).subtype.comp (Burnside.combine
    (fun i : Name n => wrapped (0:Fin (n+1)) i.val)
    (m:=2) (fun i => Subtype.ext (elementary _ _ (wrapped _ i.val).property)))

lemma on_basis {w : W n} (h : w.Perm (letters n)) :
    realization n (basis w) = act (Marks.b _) (Marks.b _ 0) w := by
  rw [realization,MonoidHom.comp_apply,basis,dif_pos ((valid w).mpr h),combine_unit]
  rfl

theorem relations (n : ℕ) : (realization n).ker = rows n := by
  apply le_antisymm
  · intro v hv
    obtain ⟨l,p,rfl⟩ := words_for v
    have z := MonoidHom.mem_ker.mp hv
    rw [map_list_prod,List.map_map] at z
    have eq : Marks.combine (Marks.b _) (Marks.b _ 0) l = 1 := by
      exact (congrArg List.prod (List.map_congr_left
        (fun w hw => (on_basis (p w hw)).symm))).trans z
    have no (w) (hw : w ∈ l) : (0:Fin (n+1)) ∉ w :=
      fun h => (List.nodup_cons.mp (nod n)).1 ((p _ hw).mem_iff.mp h)
    let F : E (Fin (n+1)) (Space n) :=
      ⟨_,complete_test (List.nodup_cons.mp (nod n)).2 test⟩
    have result := read_relation 0 l no eq F
    have target : project n (l.map basis).prod = 1 := by
      rw [map_list_prod,List.map_map]
      refine Eq.trans (congrArg List.prod (List.map_congr_left ?_)) result
      intro w hw
      exact (if_pos (p w hw)).symm
    exact (QuotientGroup.eq_one_iff _).mp target
  · rw [rows,closure_le]
    rintro _ ⟨a,w,c,h,rfl⟩
    rw [SetLike.mem_coe,MonoidHom.mem_ker,relation,map_list_prod,List.map_map]
    have d := h.nodup_iff.mpr (List.nodup_cons.mp (nod n)).2
    refine Eq.trans (congrArg List.prod (List.map_congr_left ?_))
      (context_general (0:Fin (n+1)) a w c (List.nodup_append.mp (List.nodup_append.mp d).1).2.1)
    intro z hz
    exact on_basis ((((shuffle_perm hz).append_left a).append_right c).trans h)

theorem range_eq (n : ℕ) : (realization n).range = (evaluate n).range := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    obtain ⟨l,p,rfl⟩ := words_for v
    rw [map_list_prod,List.map_map]
    apply Subgroup.list_prod_mem
    intro u hu
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hu
    have h := p _ hw
    rw [Function.comp_apply,on_basis h]
    exact in_range _ _ (h.length_eq.trans (len n))
      (fun j => (h.cons 0).mem_iff.mpr (cover _ j))
  · apply span_marked 0 (letters n) (nod n) (len n)
    intro w hw
    exact ⟨_,on_basis hw⟩

def equivalence (n : ℕ) (hn : 1 ≤ n) : Space n ≃* multilinear (n+1) :=
  (QuotientGroup.quotientMulEquivOfEq (relations n).symm).trans
    ((QuotientGroup.quotientKerEquivRange (realization n)).trans
      ((MulEquiv.subgroupCongr (range_eq n)).trans
        (MonoidHom.ofInjective (Marks.injective n hn)).symm))

theorem size (n : ℕ) (hn : 1 ≤ n) : full (n+1) n = Nat.card (Space n) :=
  (Nat.card_congr (equivalence n hn).toEquiv).symm

theorem rank_identity (n : ℕ) (hn : 1 ≤ n) :
    full (n+1) n * Nat.card (rows n) = 2^n.factorial := by
  rw [size n hn,←Subgroup.index_eq_card,Subgroup.index_mul_card,coordinates_card,count]

end
end Br4.Cubic
