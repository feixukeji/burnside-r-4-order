import EightSound

namespace Br4.Eight
open Burnside Burnside.Binary Burnside.Model Subgroup
attribute [local irreducible] words hashIndex number seeds echelon
set_option maxHeartbeats 1200000

abbrev group8 := (Marks.evaluate 7).range

lemma size8 : full 8 7 = Nat.card group8 :=
  Nat.card_congr (MonoidHom.ofInjective (Marks.injective 7 (by decide))).toEquiv

lemma member (i : ℕ) : col i ∈ group8 := by
  apply Marks.in_range (n:=7) (7:Fin 8) (wordAt i)
  · exact (word_mem i).length_eq
  · intro j
    exact ((word_mem i).cons 7).mem_iff.mpr (all8 j)

def C (i : ℕ) : group8 := ⟨_,member i⟩

lemma span (S : Subgroup group8) (h : ∀ i < number, C i ∈ S) : S = ⊤ := by
  have sub : group8 ≤ S.map group8.subtype := by
    apply Marks.span_marked (n:=7) 7 alpha nod rfl
    intro w hw
    obtain ⟨d,k⟩ := decode hw
    refine ⟨_,h _ k,?_⟩
    change col (idx w) = _
    rw [col,d]
  rw [eq_top_iff]
  intro y _
  obtain ⟨v,hv,e⟩ := sub y.property
  exact (show v = y from Subtype.ext e) ▸ hv

lemma outer : group8 ≤ Marks.plane (7:Fin 8) := by
  apply Marks.span_marked (n:=7) 7 alpha nod rfl
  intro w _
  exact Marks.act_mem (Marks.plane_mem _) _ _

lemma free204 : Lists.free echelon.piv number = 204 :=
  beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp passed).1).2

lemma sound : Sound C echelon := by
  have each (v : ℕ) (h : eval col v = 1) : eval C v = 1 := by
    apply Subtype.ext
    change group8.subtype (eval C v) = 1
    rw [eval,map_list_prod,List.map_map]
    exact h
  exact ⟨fun _ => each _ (justified.1 _),fun _ => each _ (justified.2 _)⟩

theorem upper : full 8 7 ≤ 2^204 := by
  rw [size8]
  letI : CommGroup group8 := {group8.toGroup with
    mul_comm := fun a b => Subtype.ext ((Marks.elementary _).comm
      (outer a.property) (outer b.property)).eq }
  let I := {i : Fin number // leading echelon.piv i.val = false}
  let f : I → group8 := fun i => C i.val.val
  have exp (i : I) : f i ^ 2 = 1 := by
    rw [pow_two];exact Subtype.ext (binary.two _)
  have gen : closure (Set.range f) = ⊤ := by
    apply span
    apply Lists.span_free sound
    intro j hj hj'
    exact subset_closure ⟨⟨⟨j,hj⟩,hj'⟩,rfl⟩
  have sz : Nat.card I = 204 := (Lists.free_count echelon.piv number).trans free204
  have h := comm_card_bound f exp gen
  rw [sz] at h
  exact h

lemma recover (v : ℕ) : eval (fun j => XorRow.mk (bit j)) v = XorRow.mk v := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    by_cases e : v=0
    · rw [e,eval_zero]; rfl
    rw [eval_strip _ e,ih _ (strip_decrease e)]
    exact XorRow.ext (split_bit v).symm

theorem detected {t : Reduction} (ok : checkLow t = true) :
    2^204 ≤ Nat.card group8 := by
  let F : Marks.E (Fin 8) XorRow :=
    ⟨_, Marks.complete_test nd (allowed ok)⟩
  obtain ⟨φ,h⟩ := Marks.universal (Marks.four _ _) (Marks.assign 7 F) (Marks.assign_mark 7 F)
  let words' := fun j => C (get t.names j)
  let read := fun j => Marks.shift (freeWord t j) F
  let g := φ.comp group8.subtype
  have perm (j : ℕ) : (freeWord t j).Perm alpha := word_mem _
  have det (v : ℕ) : g (eval words' v) = Marks.sliding (eval read v) := by
    rw [eval,eval,map_list_prod,map_list_prod,List.map_map,List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro j _
    apply Marks.read_word 7 F φ h (freeWord t j)
    rw [(perm j).mem_iff]
    exact (List.nodup_cons.mp nod).1
  have project (v : ℕ) (hv : v < bit 204) :
      Marks.atWord [] (eval read v) = XorRow.mk v := by
    rw [←recover v,eval,eval,map_list_prod,List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro j hj
    have chk := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
    have e : val t (freeWord t j) = bit j := beq_iff_eq.mp
      (allBelow_spec chk j (bit_bound hj hv))
    change Marks.pad alpha (fun w => XorRow.mk (val t w)) (freeWord t j ++ []) = _
    rw [List.append_nil,Marks.pad,if_pos (perm j),e]
  let u : Fin (bit 204) → group8 := fun i => eval words' i.val
  have inj : Function.Injective u := by
    intro i j he
    have eq := congrArg g he
    unfold u at eq
    rw [det,det] at eq
    have w := congrArg (Marks.atWord []) (Marks.slide_inj eq)
    rw [project _ i.isLt,project _ j.isLt] at w
    exact Fin.ext (congrArg XorRow.val w)
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective u inj

theorem lower : 2^204 ≤ full 8 7 := by
  rw [size8]
  exact detected (t:=finish echelon) (Bool.and_eq_true_iff.mp passed).2

theorem exact_eight : full 8 7 = 2^204 := le_antisymm upper lower
end Br4.Eight
