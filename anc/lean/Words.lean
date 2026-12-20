import Support

namespace Br4
open Burnside Subgroup Finset

/-- All left-normed words of weight i+1, including repeated indices. -/
def Inputs (r : ℕ) : ℕ → Type
  | 0 => Fin r
  | i+1 => Inputs r i × Fin r

def word (r : ℕ) : (i : ℕ) → Inputs r i → B r
  | 0 => x
  | i+1 => fun z : Inputs r i × Fin r => bracket (word r i z.1) (x z.2)

def letters (r : ℕ) : (i : ℕ) → Inputs r i → Finset ℕ
  | 0 => fun z : Fin r => {z.val}
  | i+1 => fun z : Inputs r i × Fin r => insert z.2.val (letters r i z.1)

lemma many (r i : ℕ) (z : Inputs r i) : (letters r i z).card ≤ i+1 := by
  induction i with
  | zero => simp [letters]
  | succ i ih =>
    rw [letters]
    exact le_trans (card_insert_le _ _) (Nat.succ_le_succ (ih _))

lemma spans_words (r i : ℕ) : Spans i (word r i) := by
  induction i with
  | zero =>
    refine ⟨fun _ => mem_top _,?_⟩
    rw [word,generated,top_sup_eq]
    exact le_top
  | succ i ih => exact ih.step (law r) (generated r)

lemma erase_word (r i j : ℕ) (z : Inputs r i) :
    erase r j (word r i z) = if j ∈ letters r i z then 1 else word r i z := by
  induction i with
  | zero =>
    change Fin r at z
    simp [word,erase,letters,eq_comm]
  | succ i ih =>
    change Inputs r i × Fin r at z
    simp only [word,letters,br_map,ih,mem_insert]
    rw [show erase r j (x z.2) = if z.2.val = j then 1 else x z.2 by simp [erase]]
    by_cases e : z.2.val = j
    · by_cases hh : j ∈ letters r i z.1 <;> simp [bracket,e,hh]
    · simp [e,Ne.symm e]; split <;> simp [bracket]

def entry (r i : ℕ) (z : Inputs r i) : layer r i :=
  ⟨_,mem_map_of_mem _ ((spans_words r i).mem z)⟩

lemma generates (r i : ℕ) : closure (Set.range (entry r i)) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨_,u,hu,rfl⟩ _
  obtain ⟨a,ha,b,hb,he⟩ := mem_sup_of_normal_right.mp ((spans_words r i).cover hu)
  have inside : (closure (Set.range (word r i))).map (q (i+1)) ≤
      (closure (Set.range (entry r i))).map (layer r i).subtype := by
    rw [MonoidHom.map_closure,closure_le]
    rintro _ ⟨_, ⟨z,rfl⟩,rfl⟩
    exact ⟨entry r i z,subset_closure (Set.mem_range_self z),rfl⟩
  obtain ⟨z,hz,hval⟩ := inside (mem_map_of_mem (q (i+1)) ha)
  have eq : z = (⟨q (i+1) u,mem_map_of_mem _ hu⟩ : layer r i) := by
    apply Subtype.ext
    change (layer r i).subtype z = q (i+1) u
    rw [hval,← he,map_mul,q_kill.mpr hb,mul_one]
  exact eq ▸ hz

lemma erase_entry (r i j : ℕ) (z : Inputs r i) :
    induce i (erase r j) (entry r i z) =
      if j ∈ letters r i z then 1 else entry r i z := by
  apply Subtype.ext
  change q (i+1) (erase r j (word r i z)) = _
  rw [erase_word]
  split <;> rfl

lemma layer_comm (r i : ℕ) (a b : layer r i) : a*b = b*a := by
  obtain ⟨_,u,hu,rfl⟩ := a
  obtain ⟨_,v,hv,rfl⟩ := b
  exact Subtype.ext (q_comm (k:=i+1) hu hv (by omega)).eq

def difference (r i j : ℕ) : layer r i →* layer r i where
  toFun y := y * (induce i (erase r j) y)⁻¹
  map_one' := by simp
  map_mul' a b := by
    letI : CommGroup (layer r i) := { (layer r i).toGroup with mul_comm := layer_comm r i }
    rw [map_mul,mul_inv_rev]
    ac_rfl

def keep (r i : ℕ) : ℕ → (layer r i →* layer r i)
  | 0 => MonoidHom.id _
  | j+1 => (difference r i j).comp (keep r i j)

lemma keep_entry (r i k : ℕ) (z : Inputs r i) :
    keep r i k (entry r i z) = if range k ⊆ letters r i z then entry r i z else 1 := by
  induction k with
  | zero => simp [keep]
  | succ k ih =>
    simp only [keep,MonoidHom.comp_apply,ih,range_add_one,insert_subset_iff]
    by_cases h : range k ⊆ letters r i z
    · simp only [h,if_true,and_true,difference,MonoidHom.coe_mk,OneHom.coe_mk,erase_entry]
      split <;> simp
    · simp [h]

lemma keep_fixed (r i k : ℕ) (y : layer r i) (h : y ∈ killed r i k) :
    keep r i k y = y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [keep,MonoidHom.comp_apply,ih (fun j hj => h j (by omega))]
    simp [difference,h k (Nat.lt_succ_self k)]

/-- The common deletion kernel is exactly the subgroup spanned by the
full-support commutators. This also handles the non-elementary first layer. -/
theorem kernel_eq_span (r i : ℕ) : killed r i r =
    closure {y | ∃ z, range r ⊆ letters r i z ∧ y = entry r i z} := by
  apply le_antisymm
  · intro y hy
    rw [←keep_fixed r i r y hy]
    have h : y ∈ closure (Set.range (entry r i)) := by rw [generates]; exact mem_top _
    have b : (closure (Set.range (entry r i))).map (keep r i r) ≤
        closure {y | ∃ z, range r ⊆ letters r i z ∧ y = entry r i z} := by
      rw [MonoidHom.map_closure,closure_le]
      rintro _ ⟨_,⟨z,rfl⟩,rfl⟩
      rw [keep_entry]
      split
      · exact subset_closure ⟨z,by assumption,rfl⟩
      · exact one_mem _
    exact b (mem_map_of_mem _ h)
  · rw [closure_le]
    rintro _ ⟨z,hz,rfl⟩ j hj
    rw [erase_entry,if_pos (hz (mem_range.mpr hj))]

theorem full_too_short (r i : ℕ) (h : i+1 < r) : full r i = 1 := by
  have e : killed r i r = ⊥ := by
    rw [kernel_eq_span,eq_bot_iff,closure_le]
    rintro _ ⟨z,hz,rfl⟩
    have p := (card_le_card hz).trans (many _ _ z)
    rw [card_range] at p
    omega
  rw [full,mass,e]
  exact Nat.card_unique

end Br4
