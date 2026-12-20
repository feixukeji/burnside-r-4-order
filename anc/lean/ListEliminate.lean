import ListTransport

namespace Br4.Lists
open Burnside Burnside.Binary Burnside.Model Subgroup
attribute [local irreducible] proposals6 six

/-- A finite row certificate in a genuine group. No equality between
the rank of the computed rows and the full relation rank is required. -/
lemma system_sound {A : Type*} [Group A] {f : ℕ → A} (binary : BinaryFamily f)
    {l : SumW} {rs : List SumW} (h : ∀ r ∈ rs, eval f (row l r) = 1) :
    Sound f (system l rs) := by
  suffices aux : ∀ s, Sound f s →
      Sound f (rs.foldl (fun z r => addRow z (row l r)) s) from
    aux _ (empty_sound _ _)
  induction rs with
  | nil => exact fun _ hs => hs
  | cons r rs ih =>
    intro s hs
    apply ih (fun t ht => h t (by simp [ht]))
    exact add_sound binary hs (h _ (by simp))

lemma span_free {A : Type*} [Group A] {f : ℕ → A} {s : System}
    (h : Sound f s) (S : Subgroup A) (m : ℕ)
    (free_mem : ∀ j < m, leading s.piv j = false → f j ∈ S)
    (i : ℕ) (hi : i < m) : f i ∈ S := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hp : leading s.piv i = true
    · simp only [leading,Bool.and_eq_true_iff,bne_iff_ne,beq_iff_eq] at hp
      have e := h.1 i
      rw [eval_strip _ hp.1,hp.2] at e
      rw [←inv_eq_of_mul_eq_one_left e]
      apply S.inv_mem
      apply Subgroup.list_prod_mem
      intro v hv
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      have b := strip_lt hp.1
      rw [hp.2] at b
      have lt := bit_bound hj b
      exact ih _ lt (lt.trans hi)
    · exact free_mem i hi (by simpa using hp)

lemma free_count (p : Vec) (n : ℕ) :
    Nat.card {i : Fin n // leading p i.val = false} = free p n := by
  unfold free
  rw [←List.toFinset_card_of_nodup (List.nodup_range.filter _),
    List.toFinset_filter,List.toFinset_range,Nat.card_eq_fintype_card,Fintype.card_subtype,
    Finset.card_filter,Finset.card_filter,Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Finset.mem_range.mp hi]

abbrev K := killed 7 6 7

def embed : K →* Free7 ⧸ L Free7 7 := (layer 7 6).subtype.comp K.subtype
lemma embed_inj : Function.Injective embed :=
  fun _ _ e => Subtype.ext (Subtype.ext e)

def col (i : ℕ) : K :=
  if h : i < six.permutations.length then
    let hw := six_covers.reorder (List.mem_permutations.mp (List.getElem_mem h))
    onFull (combAt 6 six.permutations[i]) (combAt_mem _ _ hw.1) (combAt_full hw)
  else 1

lemma col_at (w : W) (hw : w ∈ six.permutations) :
    embed (col (six.permutations.idxOf w)) = q 7 (combAt 6 w) := by
  have lt := List.idxOf_lt_length_iff.mpr hw
  have e := List.getElem?_idxOf hw
  rw [List.getElem?_eq_getElem lt, Option.some.injEq] at e
  rw [col,dif_pos lt]
  change q 7 (combAt 6 six.permutations[six.permutations.idxOf w]) = _
  rw [e]

lemma col_binary : BinaryFamily col := by
  constructor
  · intro i
    obtain ⟨u,hu,h⟩ := (col i).val.property
    apply embed_inj
    rw [map_mul,map_one]
    change (col i).val.val * (col i).val.val = 1
    rw [←h,←map_mul,q_kill,←pow_two]
    exact down (sq_shift (law 7) 5 hu) (by decide)
  · intro i j
    change col i * col j = col j * col i
    exact Subtype.ext (layer_comm _ _ (col i).val (col j).val)

lemma code_sound (r : SumW) (h : ∀ w ∈ r, w ∈ six.permutations) :
    embed (eval col (xorList (atom six.permutations) r)) = q 7 (wordSum 6 r) := by
  induction r with
  | nil => simp [wordSum,xorList]
  | cons w r ih =>
    have hw := h w List.mem_cons_self
    rw [show xorList (atom six.permutations) (w::r) =
        atom six.permutations w ^^^ xorList (atom six.permutations) r from rfl,
        eval_xor col_binary,map_mul,ih (fun t ht => h _ (List.mem_cons_of_mem w ht)),
        atom,if_pos hw,eval_bit,col_at w hw,
        show wordSum 6 (w::r) = combAt 6 w * wordSum 6 r from rfl,map_mul]

lemma cert_sound : Sound col (system six.permutations (combinations proposals6)) := by
  apply system_sound col_binary
  intro r hr
  unfold row
  split
  · rename_i h
    apply embed_inj
    rw [map_one,code_sound _ (by simpa only [List.all_eq_true,List.contains_iff_mem] using h)]
    exact transported r hr
  · exact eval_zero _

lemma cover (S : Subgroup K) (h : ∀ i < six.permutations.length, col i ∈ S) : S = ⊤ := by
  let T := S.map embed
  have images : K ≤ T.comap (layer 7 6).subtype := by
    unfold K
    rw [kernel_eq_span,closure_le]
    rintro _ ⟨z,hz,rfl⟩
    have deep : L Free7 7 ≤ T.comap (q 7) := by
      intro u hu
      rw [mem_comap,q_kill.mpr hu];exact T.one_mem
    apply rooted _ deep _ z hz
    intro w hw
    exact ⟨_,h _ (List.idxOf_lt_length_iff.mpr hw),col_at w hw⟩
  rw [eq_top_iff]
  intro y _
  obtain ⟨v,hv,eq⟩ := images y.property
  exact (show v = y from embed_inj eq) ▸ hv

theorem seventh_upper : full 7 6 ≤ 2^85 := by
  letI : CommGroup K := { K.toGroup with
    mul_comm := fun a b => Subtype.ext (layer_comm 7 6 a.val b.val) }
  let s := system six.permutations (combinations proposals6)
  let I := {i : Fin six.permutations.length // leading s.piv i.val = false}
  let f : I → K := fun i => col i.val.val
  have exp (i : I) : f i ^ 2 = 1 := by rw [pow_two];exact col_binary.two _
  have gen : closure (Set.range f) = ⊤ := by
    apply cover
    apply span_free cert_sound
    intro j hj hj'
    exact subset_closure ⟨⟨⟨j,hj⟩,hj'⟩,rfl⟩
  have sz : Nat.card I = 85 := (free_count s.piv six.permutations.length).trans upper_check
  have h := comm_card_bound f exp gen
  rw [sz] at h
  exact h

theorem seventh_exact : full 7 6 = 2^85 := le_antisymm seventh_upper seventh_lower

end Br4.Lists
