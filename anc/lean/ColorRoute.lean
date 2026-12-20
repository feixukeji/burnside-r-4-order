import ColorPairs

/-! Contract two different active pairs. Exactly one orientation of
the eliminated pair survives. Its free end takes the place of the
removed end of the other pair, which may be distinguished. -/
namespace Br4.Plane
open Tone Finset
variable {s u : Env} {l : Seq} {a b c : Mark}
set_option maxHeartbeats 700000

lemma same_id (h : a.1=b.1) : a=b ∨ a=mate b := by
  obtain ⟨i,x⟩ := a
  obtain ⟨j,y⟩ := b
  change i=j at h
  subst j
  cases x <;> cases y <;> simp [mate]

def link (a b : Mark) : Mark ≃ Mark := Equiv.swap (mate a) b
def route (a b : Mark) : Token → Token := Option.map (link a b)

lemma in_tail (h : Good s (some a::some b::l)) (ne : a.1 ≠ b.1) :
    some (mate a) ∈ l ∧ some (mate b) ∈ l := by
  have k := h.both a List.mem_cons_self
  have m := h.both b (by simp)
  have x : mate a ≠ b := fun e => ne (by simpa only [mate] using congrArg Prod.fst e)
  have y : mate b ≠ a := fun e => ne (by simpa only [mate] using congrArg Prod.fst e.symm)
  exact ⟨by simpa [x] using k,by simpa [y] using m⟩

lemma link_fix (h : c ≠ mate a) (h' : c ≠ b) : link a b c = c :=
  Equiv.swap_apply_of_ne_of_ne h h'

lemma link_of_mem (h : Good s (some a::some b::l)) (hc : some c ∈ l) :
    link a b c = if c.1=a.1 then b else c := by
  split
  · rename_i e
    rcases same_id e with rfl|e
    · exact (h.fresh (List.mem_cons_of_mem _ hc)).elim
    · rw [e,link,Equiv.swap_apply_left]
  · rename_i e
    exact link_fix (fun g => e (by simpa only [mate] using congrArg Prod.fst g)) (fun g => h.fresh₂ (g ▸ hc))

lemma selected_route (a b : Mark) (l : Seq) :
    selected (l.map (route a b)) = (selected l).map (link a b) := by
  rw [selected,selected,List.filterMap_map,List.map_filterMap]
  rfl

lemma Good.routed (h : Good s (some a::some b::l)) (ne : a.1 ≠ b.1) :
    Good (s.erase a.1) (l.map (route a b)) := by
  have ht := in_tail h ne
  have comp (j : Mark) : some j ∈ l.map (route a b) ↔ ∃ z, some z ∈ l ∧ link a b z = j := by
    rw [←selected_iff,selected_route,List.mem_map]
    simp only [selected_iff]
  constructor
  · rw [selected_route]
    exact (List.nodup_cons.mp (List.nodup_cons.mp h.distinct).2).2.map (link a b).injective
  · intro z hz
    obtain ⟨c,hc,rfl⟩ := (comp _).mp hz
    rw [link_of_mem h hc]
    apply (comp _).mpr
    by_cases q : c.1=a.1
    · rw [if_pos q]
      exact ⟨_,ht.2,by rw [link_of_mem h ht.2,if_neg (show (mate b).1 ≠ a.1 from ne.symm)]⟩
    rw [if_neg q]
    have m := h.both c (by simp [hc])
    rcases List.mem_cons.mp m with e|k
    · exact (q (by simpa only [mate] using congrArg Prod.fst (Option.some.inj e))).elim
    rcases List.mem_cons.mp k with e|k
    · exact ⟨_,ht.1,by rw [link,Equiv.swap_apply_left,Option.some.inj e]⟩
    exact ⟨_,k,by rw [link_of_mem h k,if_neg (show (mate c).1 ≠ a.1 from q)]⟩
  · intro z hz
    obtain ⟨c,hc,rfl⟩ := (comp _).mp hz
    rw [link_of_mem h hc]
    split
    · exact fun k => mem_erase.mpr ⟨ne.symm,h.active _ (by simp) k⟩
    · rename_i u
      exact fun k => mem_erase.mpr ⟨u,h.active _ (by simp [hc]) k⟩
  · exact fun a => h.fixed (mem_erase.mp a).2

lemma different (u : Env) (a b : Mark) :
    bracket (color u (some a)) (color u (some b)) =
      if shade u a = shade u b then zero else axis := by
  rw [color_mark,color_mark]
  cases shade u a <;> cases shade u b <;> rfl

lemma shade_change (ne : b.1 ≠ a.1) (u : Env) :
    shade (insert a.1 u) b = shade u b := by simp [shade,ne]

lemma replace (h : Good s (some a::some b::l)) (ne : a.1 ≠ b.1)
    (u v : Env) (same : ∀ i, i ≠ a.1 → (i ∈ u ↔ i ∈ v))
    (opp : shade u a ≠ shade u b) (i : Token) (hi : i ∈ l) :
    color u i = color v (route a b i) := by
  cases i with
  | none => rfl
  | some c =>
    change plane (shade u c) = plane (shade v (link a b c))
    rw [link_of_mem h hi]
    split
    · rename_i e
      rcases same_id e with rfl|e
      · exact (h.fresh (List.mem_cons_of_mem _ hi)).elim
      · have eq : shade v b = shade u b := by simp only [shade,same _ ne.symm]
        rw [e,shade_mate,eq]
        cases r : shade u a <;> cases t : shade u b <;> simp [r,t] at opp ⊢
    · rename_i e
      simp only [shade,same _ e]

end Br4.Plane
