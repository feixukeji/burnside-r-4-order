import FreeEnds

/-! The sum over unordered pairs of all two-terminal tests vanishes
on every ordinary comb with at least two actors. -/
namespace Br4.Plane
open Tone Port Finset Subgroup
noncomputable section
variable {I J : Type} [DecidableEq I] [DecidableEq J] {l w : List I} {f : J → J → F}
set_option maxHeartbeats 1000000

omit [DecidableEq J] in
lemma wedge_perm {u v : List J} (q : u.Perm v) (g : ∀ i j, f i j=f j i) :
    wedge u f = wedge v f := by
  induction q with
  | nil => rfl
  | cons a q ih => rw [wedge,wedge,ih,(q.map _).sum_eq]
  | swap a b l =>
    simp only [wedge,List.map_cons,List.sum_cons,g b a];ac_rfl
  | trans _ _ h k => exact h.trans k

lemma reversed (a b : J) (ne : a ≠ b) : extra a b p t = switch ∘ extra b a p t := by
  funext i
  simp only [extra,put,Function.comp_apply]
  split_ifs <;> first | rfl | grind

def endsAt (w : List I) (a b : Port I) := event w (extra a b p t)

lemma ends_swap (w : List I) (a b : Port I) : endsAt w a b = endsAt w b a := by
  by_cases ne : a=b
  · rw [ne]
  rw [endsAt,endsAt,reversed a b ne,event_switch]

lemma unmarked {a b : J} {s : List J} (ha : a ∉ s) (hb : b ∉ s) :
    s.map (extra a b p t) = List.replicate s.length axis := by
  rw [←List.map_const']
  apply List.map_congr_left
  intro i hi
  simp [extra,put,(show i≠a from fun h => ha (h ▸ hi)),(show i≠b from fun h => hb (h ▸ hi))]

lemma axis_dead (m : ℕ) : comb axis axis (List.replicate (m+1) axis) = 0 := by
  rw [List.replicate_succ]
  exact comb_zero zero _ _

lemma sum_ends_word (nd : w.Nodup) (len : 2 ≤ w.length) :
    wedge (ports w) (endsAt w) = 0 := by
  cases w with
  | nil => simp at len
  | cons a w =>
    let S := (tip : Port I)::w.map actor
    let A : Port I := basePoint
    let B : Port I := actor a
    have ma : A ∉ S := by simp [A,S]
    have mb : B ∉ S := by simp [B,S,(List.nodup_cons.mp nd).1]
    have u := head_twins a w (List.nodup_cons.mp nd).1
    have e : endsAt (a::w) A B = 0 := by
      have eq : w.map (extra A B p t ∘ actor) = List.replicate w.length axis := by
        rw [←List.map_map,unmarked (by simp [A]) (by simp [B,(List.nodup_cons.mp nd).1]),List.length_map]
      rw [endsAt,event,List.map_cons,eq]
      have v : extra A B p t A = p := by simp [extra,put]
      have b : extra A B p t B = t := by simp [A,B,extra,put]
      change comb (extra A B p t A) axis (extra A B p t B :: _) = 0
      rw [v,b]
      cases w with
      | nil => simp at len
      | cons i r => exact axis_dead r.length
    have k : S.map (endsAt (a::w) A) = S.map (endsAt (a::w) B) := by
      apply List.map_congr_left
      intro i hi
      have n : i≠A := fun h => ma (h ▸ hi)
      have r : i≠B := fun h => mb (h ▸ hi)
      rw [endsAt,←u.swap,extra,transport,Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne n r]
      rfl
    have p : (A::B::S).Perm (ports (a::w)) := (List.Perm.swap _ _ _).cons _
    have z : wedge S (endsAt (a::w)) = 0 := by
      refine (wedge_eq (List.nodup_cons.mp (List.nodup_cons.mp
        (p.nodup_iff.mpr (ports_nd nd))).2).2 ?_).trans (wedge_zero _)
      intro i hi j hj _
      apply u.vanish
      have e₁ : A≠i := fun h => ma (h.symm ▸ hi)
      have e₂ : A≠j := fun h => ma (h.symm ▸ hj)
      have e₃ : B≠i := fun h => mb (h.symm ▸ hi)
      have e₄ : B≠j := fun h => mb (h.symm ▸ hj)
      change extra i j _ _ A = extra i j _ _ B
      simp [extra,put,e₁,e₂,e₃,e₄]
    rw [←wedge_perm p (ends_swap _),wedge,wedge,List.map_cons,List.sum_cons,e,k,z,zero_add,
      add_zero,CharTwo.add_self_eq_zero]

lemma selected_ok (nd : l.Nodup) {a b : Port I} (ha : a ∈ ports l) (hb : b ∈ ports l)
    (ne : a ≠ b) : Good ∅ ((ports l).map (fixed a b)) := by
  obtain ⟨s,q⟩ : ∃ s, (a::b::s).Perm (ports l) :=
    ⟨_,List.cons_perm_iff_perm_erase.mpr ⟨ha,List.cons_perm_iff_perm_erase.mpr
      ⟨(List.mem_erase_of_ne ne.symm).mpr hb,List.Perm.refl _⟩⟩⟩
  have n := q.nodup_iff.mpr (ports_nd nd)
  simp only [List.nodup_cons,List.mem_cons,not_or] at n
  have g : Fresh a b s := ⟨ne,n.1.2,n.2.1,n.2.2⟩
  exact g.two.perm (q.symm.map _)

def atPair (nd : l.Nodup) (a b : Port I) : Vector l →* Bit :=
  if h : a ∈ ports l ∧ b ∈ ports l ∧ a≠b then coord (selected_ok nd h.1 h.2.1 h.2.2)
  else 1

def allEnds (nd : l.Nodup) : Vector l →* Bit where
  toFun v := Multiplicative.ofAdd (wedge (ports l) (fun a b => (atPair nd a b v).toAdd))
  map_one' := by simp [wedge_zero]
  map_mul' _ _ := by simp only [map_mul,toAdd_mul,wedge_add,ofAdd_add]

lemma color_fixed (a b : J) : color ∅ ∘ fixed a b = extra a b p t := by
  funext i;simp only [extra,fixed,put,Function.comp_apply];split_ifs <;> rfl

theorem allEnds_zero (nd : l.Nodup) (len : 2 ≤ l.length) :
    span l ≤ (allEnds nd).ker := by
  apply span_le
  intro w q
  rw [MonoidHom.mem_ker]
  apply Multiplicative.toAdd.injective
  change wedge (ports l) (fun a b => (atPair nd a b (column l w)).toAdd) = 0
  rw [←sum_ends_word (q.nodup_iff.mpr nd) (by rw [q.length_eq];exact len),
    wedge_perm (ports_perm q) (ends_swap w)]
  apply wedge_eq (ports_nd nd)
  intro a ha b hb ne
  rw [atPair,dif_pos (And.intro ha (And.intro hb ne)),coord_col,toAdd_ofAdd]
  simp [total,color_fixed,endsAt]

end
end Br4.Plane
