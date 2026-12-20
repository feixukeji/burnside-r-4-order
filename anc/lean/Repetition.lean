import ProbeBound
import EightExact
import FoldData

/-! Every full word of length eight on seven letters lifts to a
permutation of eight distinct letters. The map identifying the repeated
pair factors through the quotient by their interchange differences. -/
namespace Br4.Eight
open Burnside Subgroup Burnside.Binary
attribute [local irreducible] number words hashIndex echelon folded
set_option maxHeartbeats 1100000
noncomputable section

def identify (j : Fin 7) : Fin 8 → Fin 7 :=
  Fin.cases (motive:=fun _ => Fin 7) j (Equiv.swap 0 j)

lemma perm_id : ∀ j, ((List.finRange 8).map (identify j)).Perm (j::List.finRange 7) :=
  by decide

lemma symmetric : ∀ j i, identify j (flip i) = identify j i := by decide

lemma repeat_one {I : Type} {s v : List I} (nd : s.Nodup) (h : s ⊆ v)
    (e : v.length=s.length+1) : ∃ j, v.Perm (j::s) := by
  obtain ⟨t,ht,sub⟩ := List.subperm_iff.mp (nd.subperm h)
  obtain ⟨u,hu⟩ := sub.exists_perm_append
  have x := (ht.symm.trans hu).length_eq
  rw [e,List.length_append] at x
  obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp (Nat.add_left_cancel x.symm)
  exact ⟨j,(ht.symm.trans hu).trans (List.perm_append_singleton _ _)⟩

lemma duplicate (z : Inputs 7 7) (hz : Finset.range 7 ⊆ letters 7 7 z) :
    ∃ (j : Fin 7) (w : W), w.Perm (List.finRange 8) ∧ w.map (identify j) = Lists.inputsList 7 7 z := by
  have sub : List.finRange 7 ⊆ Lists.inputsList 7 7 z :=
    fun i _ => (Lists.inputs_mem _ _ _ _).mp (hz (Finset.mem_range.mpr i.isLt))
  obtain ⟨j,h⟩ := repeat_one (List.nodup_finRange 7) sub (by rw [Lists.inputs_len];simp)
  have m := List.mem_permutations.mpr (h.trans (perm_id j).symm)
  rw [←List.map_permutations] at m
  obtain ⟨w,hw,e⟩ := List.mem_map.mp m
  exact ⟨j,w,List.mem_permutations.mp hw,e⟩

def merge (j : Fin 7) := lift (law 7) (x ∘ identify j)
def back := (MonoidHom.ofInjective (Marks.injective 7 (by decide))).symm
def image (j : Fin 7) : group8 →* layer 7 7 :=
  (induce 7 (merge j)).comp ((Marks.multilinear 8).subtype.comp back.toMonoidHom)

lemma merge_word (j : Fin 7) (w : W) :
    merge j (Lists.evalList w) = Lists.evalList (w.map (identify j)) := by
  cases w with
  | nil => exact map_one _
  | cons a w =>
    have e : (⇑(merge j) ∘ x) = x ∘ identify j := funext (fun i => lift_x _ _ i)
    simp only [Lists.evalList,List.map_cons,List.foldl_map]
    change merge j (Marks.act x (x a) w) = Marks.act (x ∘ identify j) (x (identify j a)) w
    rw [Marks.act_map,e]
    rfl

lemma cover_word (z : Inputs 7 7) (hz : Finset.range 7 ⊆ letters 7 7 z) :
    ∃ j u, image j u = entry 7 7 z := by
  obtain ⟨j,w,h,e⟩ := duplicate z hz
  have mem : Lists.evalList w ∈ L (B 8) 7 :=
    Probes.eval_mem (h.length_eq.trans List.length_finRange)
  have all := Probes.eval_full (w:=w) (fun i => h.mem_iff.mpr (List.mem_finRange _))
  let a : Marks.multilinear 8 := Lists.onFull _ mem all
  refine ⟨j,back.symm a,?_⟩
  change induce 7 (merge j) (back (back.symm a)).val = _
  rw [MulEquiv.apply_symm_apply]
  apply Subtype.ext
  change q 8 (merge j (Lists.evalList w)) = q 8 (word 7 7 z)
  rw [merge_word,e,Lists.list_spec]

lemma word_image (j : Fin 7) (i : ℕ) :
    (image j (C i)).val = q 8 (Lists.evalList ((7::wordAt i).map (identify j))) := by
  let w := (7:Fin 8)::wordAt i
  have mem : Lists.evalList w ∈ L (B 8) 7 := by
    apply Probes.eval_mem
    unfold w
    rw [List.length_cons,(word_mem i).length_eq]
    rfl
  have all := Probes.eval_full (w:=w) (fun k => ((word_mem i).cons 7).mem_iff.mpr (all8 k))
  let a : Marks.multilinear 8 := Lists.onFull _ mem all
  have ea : C i = back.symm a := by
    apply Subtype.ext
    change col i = Marks.mark 8 (Lists.evalList w)
    unfold w
    rw [Lists.evalList,List.foldl_map]
    exact (Marks.act_map (Marks.mark 8) x (x 7) (wordAt i)).symm
  rw [ea]
  change (induce 7 (merge j) (back (back.symm a)).val).val = _
  rw [MulEquiv.apply_symm_apply]
  exact congrArg (q 8) (merge_word j w)

abbrev K := killed 7 7 7
lemma in_K (j : Fin 7) (i : ℕ) : image j (C i) ∈ K := by
  let w := ((7:Fin 8)::wordAt i).map (identify j)
  have all (t : Fin 7) : t ∈ w := by
    have p : ((7:Fin 8)::alpha).Perm (List.finRange 8) := by decide
    have e := ((((word_mem i).cons 7).trans p).map (identify j)).trans (perm_id j)
    exact e.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_finRange _))
  have m : Lists.evalList w ∈ L (B 7) 7 := by
    apply Probes.eval_mem
    unfold w
    rw [List.length_map,List.length_cons,(word_mem i).length_eq];rfl
  have e : image j (C i) = Lists.projectLayer 7 7 ⟨_,m⟩ := Subtype.ext (word_image _ _)
  rw [e]
  intro k hk
  apply Subtype.ext
  change q 8 (Br4.erase 7 k (Lists.evalList w)) = 1
  rw [Probes.eval_full all k hk,map_one]

lemma image_in_K (j : Fin 7) : (image j).range ≤ K := by
  rw [MonoidHom.range_eq_map,Subgroup.map_le_iff_le_comap]
  exact (span _ (fun i _ => in_K j i)).ge

def foldHom (j : Fin 7) : group8 →* K :=
  (image j).codRestrict K (fun u => image_in_K j ⟨u,rfl⟩)
def V (j : Fin 7) (i : ℕ) := foldHom j (C i)

lemma binaryV (j : Fin 7) : BinaryFamily (V j) := by
  constructor
  · intro i
    unfold V
    rw [←map_mul,show C i * C i = 1 from Subtype.ext (binary.two _),map_one]
  · intro i k
    exact (show Commute (C i) (C k) from Subtype.ext (binary.commute _ _).eq).map (foldHom j)

lemma soundV (j : Fin 7) : Sound (V j) echelon := by
  have single (x : ℕ) (h : eval C x = 1) : eval (V j) x = 1 := by
    have e := congrArg (foldHom j) h
    rw [eval,map_list_prod,List.map_map,map_one] at e
    exact e
  exact ⟨fun _ => single _ (sound.1 _),fun _ => single _ (sound.2 _)⟩

lemma kernelV (j : Fin 7) (i : ℕ) : eval (V j) (bit i ^^^ moved flip i) = 1 := by
  have p := ((word_mem i).map flip).trans (show (alpha.map flip).Perm alpha by decide)
  rw [eval_xor (binaryV j),eval_bit,moved,mask,eval_bit]
  suffices eq : V j (idx ((wordAt i).map flip)) = V j i by rw [eq];exact (binaryV j).two _
  apply Subtype.ext;apply Subtype.ext
  change (image j (C _)).val = (image j (C i)).val
  rw [word_image,word_image,(decode p).1,List.map_cons,List.map_cons,List.map_map,
    show identify j ∘ flip = identify j from funext (symmetric j)]

theorem fold_sound (j : Fin 7) : Sound (V j) folded := by
  unfold folded
  apply run_inv _ _ _ _ (soundV j)
  intro i _ s hs
  exact add_sound (binaryV j) hs (kernelV j i)

end
end Br4.Eight
