import BlockShortage

/-! One extra mark suffices to separate the multiplicity sets, including different triple sets at the same weight. The parity argument uses the number of ordinary labels. -/
namespace Br4.Polar
open Burnside Lists Forms LV Finset
noncomputable section
variable {s i : ℕ}
set_option maxHeartbeats 1100000

variable {p q : Profile s i} {c : Fin s}

structure Anchor (p : Profile s i) (c : Fin s) : Prop where
  once : p.val.count c=1
  fixed : c∉omitOne (ordinary p)

lemma has_anchor (m : p∈chosen s i) (n : ¬exceptional p) : ∃ c, Anchor p c := by
  obtain ⟨_,h,k⟩ := (chosen_iff _).mp m
  have e := k.resolve_left n
  have t : (ordinary p).Nonempty := card_pos.mp (by omega)
  let c := (ordinary p).min' t
  have r : c∉omitOne (ordinary p) := by
    rw [omitOne,dif_pos t];exact notMem_erase _ _
  have g := (ordinary_iff _ _).mp (min'_mem _ t)
  have u : p.val.count c≠2 := fun b => r (e ((doubles_iff _ _).mpr b))
  have a := supported p c
  change p.val.count c<3 at g
  exact ⟨c,⟨by omega,r⟩⟩

lemma one_missing (h : ∀ j, q.val.count j ≤ p.val.count j + if j=c then 1 else 0) :
    ∃ z, ∀ j, q.val.count j + (if j=z then 1 else 0) =
      p.val.count j + (if j=c then 1 else 0) := by
  have k : q.val ≤ c ::ₘ p.val := Multiset.le_iff_count.mpr
    (fun j => by rw [Multiset.count_cons];exact h j)
  have card : (c ::ₘ p.val - q.val).card=1 := by
    rw [Multiset.card_sub k,Multiset.card_cons,card_profile,card_profile];omega
  obtain ⟨z,e⟩ := Multiset.card_eq_one.mp card
  have eq := Multiset.sub_add_cancel k
  rw [e,Multiset.singleton_add] at eq
  exact ⟨z,fun j => by rw [←Multiset.count_cons,←Multiset.count_cons,eq]⟩

lemma same_ordinary (m : p∈chosen s i) (n : q∈chosen s i) (a : Anchor p c)
    {z : Fin s} (h : ∀ j, q.val.count j + (if j=z then 1 else 0) =
      p.val.count j + (if j=c then 1 else 0)) : ordinary p=ordinary q := by
  have d := ((chosen_iff _).mp m).2.1
  have e := ((chosen_iff _).mp n).2.1
  have k : ordinary p ⊆ ordinary q := by
    intro j hj
    have g := h j
    rw [ordinary_iff] at hj ⊢
    by_cases b : j=c
    · subst j;rw [a.once,if_pos rfl] at g;omega
    rw [if_neg b] at g;omega
  have r : ordinary q ⊆ insert z (ordinary p) := by
    intro j hj
    have g := h j
    rw [ordinary_iff] at hj
    rw [mem_insert,ordinary_iff]
    by_cases b : j=z
    · exact .inl b
    rw [if_neg b] at g;right;omega
  have bound := (card_le_card r).trans (card_insert_le _ _)
  exact eq_of_subset_of_card_le k (by omega)

theorem mismatch (m : p∈chosen s i) (n : q∈chosen s i) (a : Anchor p c)
    (ne : ¬exceptional p) (k : p≠q) :
    ∃ j, p.val.count j + (if j=c then 1 else 0) < q.val.count j := by
  by_contra! r
  obtain ⟨z,e⟩ := one_missing (p:=p) (q:=q) (c:=c) r
  have b := same_ordinary m n a e
  have h := (chosen_iff _).mp m
  have t := (chosen_iff _).mp n
  have eq : (doubles p).card=(doubles q).card := by
    have u := profile_degree h.1
    rw [b] at u
    have v := profile_degree t.1;omega
  have no : ¬exceptional q := by unfold exceptional;rw [←b,←eq];exact ne
  have c₁ : c∉doubles q := by
    have g := t.2.2.resolve_left no
    rw [←b] at g
    exact fun u => a.fixed (g u)
  have z₁ := e c
  rw [a.once,if_pos rfl] at z₁
  have g := mt (doubles_iff q c).mpr c₁
  have d : c=z := by split at z₁ <;> omega
  subst z
  apply k
  exact Subtype.ext (Multiset.ext.mpr fun j => (Nat.add_right_cancel (e j)).symm)

end
end Br4.Polar
