import CircuitNumbers

/-! Index all blocks with at least two marks. Their first two positions supply the active pair, with the selected singleton's block last. -/
namespace Br4.NextMark
open Plane Finset
noncomputable section
variable {i s n : ℕ} {μ : Mark i → Fin s} {c : Fin s}
set_option maxHeartbeats 1100000

structure Active (μ : Mark i → Fin s) (c : Fin s) (n : ℕ) where
  label : Fin (n+1) → Fin s
  unique : Function.Injective label
  final : label (Fin.last n)=c
  start : Endpoints n → Mark i
  order : ∀ j, ∃ t, Polar.fiber μ (label j)=start (j,false)::start (j,true)::t
  covers : ∀ b, 2≤(Polar.fiber μ b).length → ∃ j, label j=b

lemma active_exists (h : 2≤(Polar.fiber μ c).length) :
    ∃ n, Nonempty (Active μ c n) := by
  let S := univ.filter fun a => 2≤(Polar.fiber μ a).length
  have hit : c∈S := mem_filter.mpr ⟨mem_univ _,h⟩
  have pos := card_pos.mpr (show S.Nonempty from ⟨_,hit⟩)
  let n := S.card-1
  let E : ↥S ≃ Fin (n+1) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe];unfold n;omega)
  let f := (Equiv.swap (Fin.last n) (E ⟨c,hit⟩)).trans E.symm
  let label (j : Fin (n+1)) := (f j).val
  have p (j : Fin (n+1)) : ∃ a b t, Polar.fiber μ (label j)=a::b::t := by
    have m := (mem_filter.mp (f j).property).2
    change 2≤(Polar.fiber μ (label j)).length at m
    generalize Polar.fiber μ (label j)=L at m ⊢
    match L with
    | [] | [_] => contradiction
    | a::b::t => exact ⟨a,b,t,rfl⟩
  choose a b t k using p
  refine ⟨n,⟨⟨label,fun _ _ z => f.injective (Subtype.ext z),?_,
    fun x => if x.2 then b x.1 else a x.1,fun j => ⟨_,k j⟩,?_⟩⟩⟩
  · simp [label,f]
  · intro b h
    let v : ↥S := ⟨b,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    exact ⟨f.symm v,congrArg Subtype.val (f.apply_symm_apply v)⟩

variable (u : Active μ c n)

lemma Active.block (x : Endpoints n) : μ (u.start x)=u.label x.1 := by
  rcases x with ⟨j,b⟩
  obtain ⟨t,h⟩ := u.order j
  apply (Polar.fiber_iff _ _ _).mp
  change _ ∈ Polar.fiber μ (u.label j)
  rw [h];cases b <;> simp

lemma Active.different (j : Fin (n+1)) : u.start (j,false)≠u.start (j,true) := by
  have d : (Polar.fiber μ (u.label j)).Nodup := (List.nodup_finRange _).filter _
  obtain ⟨t,h⟩ := u.order j
  rw [h] at d
  exact fun k => (List.nodup_cons.mp d).1 (by simp [k])

lemma Active.injective : Function.Injective u.start := by
  rintro ⟨j,b⟩ ⟨k,d⟩ e
  have q := u.unique (show u.label j=u.label k from
    (u.block _).symm.trans ((congrArg μ e).trans (u.block _)))
  subst k
  cases b <;> cases d
  · rfl
  · exact (u.different j e).elim
  · exact (u.different j e.symm).elim
  rfl

end
end Br4.NextMark
