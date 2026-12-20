import TransferRows
import StrongRun
import FoldBound

namespace Br4.Eight
open Burnside Subgroup Burnside.Binary
attribute [local irreducible] number words hashIndex echelon folded improved
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 14000
noncomputable section

local instance abK : CommGroup K := {K.toGroup with
  mul_comm := fun a b => Subtype.ext (layer_comm _ _ a.val b.val)}

variable {S : Subgroup K} {j : Fin 7}
def modV (S : Subgroup K) (j : Fin 7) (i : ℕ) := QuotientGroup.mk' S (V j i)

lemma mod_eval (S : Subgroup K) (j : Fin 7) (x : ℕ) :
    eval (modV S j) x = 1 ↔ eval (V j) x ∈ S := by
  have e : eval (modV S j) x = QuotientGroup.mk' S (eval (V j) x) := by
    rw [eval,eval,map_list_prod,List.map_map]; rfl
  rw [e];exact QuotientGroup.eq_one_iff _

lemma mod_binary (S : Subgroup K) (j : Fin 7) : BinaryFamily (modV S j) := by
  constructor
  · intro i
    unfold modV
    rw [←map_mul,(binaryV j).two i,map_one]
  · exact fun i k => ((binaryV j).commute i k).map _

lemma improved_ok (prev : earlier S j) : Sound (modV S j) (improved j) := by
  have lin := mod_binary S j
  have ok (x : ℕ) (h : eval (V j) x = 1) : eval (modV S j) x = 1 :=
    (mod_eval _ _ _).mpr (h.symm ▸ S.one_mem)
  have init : Sound (modV S j) folded :=
    ⟨fun i => ok _ ((fold_sound j).1 i),fun i => ok _ ((fold_sound j).2 i)⟩
  let ls := order5.permutations.flatMap (extrasFor j)
  unfold improved improve
  suffices aux : ∀ l : List Row, l ⊆ ls → ∀ s, Sound (modV S j) s →
      Sound (modV S j) (l.foldl (fun z r => addRow z (checkedMask r)) s) from
    aux ls (fun _ h => h) folded init
  intro l
  induction l with
  | nil => exact fun _ _ h => h
  | cons r l ih =>
    intro sub s hs
    apply ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    exact add_sound lin hs ((mod_eval _ _ _).mpr (checked_mem prev r (sub List.mem_cons_self)))

variable (sys : Fin 7 → System)
abbrev survivor (j : Fin 7) :=
  {i : Fin number // Model.leading (sys j).piv i.val = false}
abbrev Index := Σ j, survivor sys j
def chosen (i : Index sys) : K := V i.1 i.2.val.val

lemma index_size : Nat.card (Index sys) = ∑ j, Lists.free (sys j).piv number := by
  rw [Nat.card_sigma]
  exact Finset.sum_congr rfl (fun _ _ => Lists.free_count _ _)

variable (ok : ∀ (T : Subgroup K) (d : Fin 7), earlier T d → Sound (modV T d) (sys d))
include ok

lemma profile (prev : earlier S j) (sub : ∀ i, chosen sys i ∈ S) :
    ∀ u, foldHom j u ∈ S := by
  have h : ∀ i < number, modV S j i ∈ (⊥ : Subgroup (K ⧸ S)) := by
    apply Lists.span_free (ok S j prev)
    intro i hi e
    rw [mem_bot]
    exact (QuotientGroup.eq_one_iff _).mpr (sub ⟨j,⟨⟨i,hi⟩,e⟩⟩)
  have eq : S.comap (foldHom j) = ⊤ := by
    apply span
    intro i hi
    change V j i ∈ S
    exact (QuotientGroup.eq_one_iff _).mp (mem_bot.mp (h i hi))
  intro u
  exact (show u ∈ S.comap (foldHom j) by rw [eq];exact mem_top _)

lemma all_profiles (sub : ∀ i, chosen sys i ∈ S) : S = ⊤ := by
  have each (k : ℕ) (j : Fin 7) (hj : j.val = k) : ∀ u, foldHom j u ∈ S := by
    induction k using Nat.strong_induction_on generalizing j with
    | h k ih =>
      apply profile sys ok _ sub
      intro z lt
      exact ih z.val (by omega) z rfl
  apply coverK
  intro j i _
  exact each j.val j rfl (C i)

theorem from_systems : full 7 7 ≤ 2^(∑ j, Lists.free (sys j).piv number) := by
  have exp (i : Index sys) : chosen sys i ^ 2 = 1 := by
    rw [pow_two];exact (binaryV _).two _
  have gen : closure (Set.range (chosen sys)) = ⊤ :=
    all_profiles sys ok (fun i => subset_closure (Set.mem_range_self _))
  have h := comm_card_bound (chosen sys) exp gen
  rw [index_size] at h
  exact h

omit ok

/-- Before the odd dependence the seven budgets sum to 601. -/
theorem upper601 : full 7 7 ≤ 2^601 := by
  have h := from_systems improved (fun _ _ => improved_ok)
  simp only [certified] at h
  rwa [show (∑ j, budget j) = 601 by decide] at h

theorem sharp_interval : 2^11891 ≤ Seven.factor 7 ∧ Seven.factor 7 ≤ 2^11892 := by
  rw [Seven.split,show Seven.proper 7 = 11291 by decide,
      show 11891 = 600+11291 by decide,show 11892 = 601+11291 by decide,pow_add,pow_add]
  exact ⟨Nat.mul_le_mul_right _ eighth_lower_seven,Nat.mul_le_mul_right _ upper601⟩

end
end Br4.Eight
