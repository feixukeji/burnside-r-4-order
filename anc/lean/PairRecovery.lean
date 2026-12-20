import PlaneSpan

/-! Recover a smaller test after replacing a slot by a bracket.
For an axis slot, reroute one distinguished end through a fresh pair.
This also covers tests with no distinguished occurrences. -/
namespace Br4.Plane
open Tone Finset
variable {s : Env} {l : Seq} {a b : Mark} {x : Token}
set_option maxHeartbeats 850000

lemma fresh_index (s : Env) : ∃ j : ℕ, j ≠ 0 ∧ j ∉ s := by
  obtain ⟨j,h⟩ := Infinite.exists_notMem_finset (insert 0 s)
  simpa using (show ∃ j, j ∉ insert 0 s from ⟨j,h⟩)

lemma Good.add_pair (h : Good s l) (a : Mark) (ha : ∀ m : Mark, m.1=a.1 → some m ∉ l)
    {S : Env} (hs : s ⊆ S) (mem : a.1 ≠ 0 → a.1 ∈ S) (fixed : 0 ∉ S) :
    Good S (some a::some (mate a)::l) := by
  constructor
  · change (a :: mate a :: selected l).Nodup
    simp only [List.nodup_cons,List.mem_cons,not_or]
    exact ⟨⟨(mate_ne _).symm,mt selected_iff.mp (ha a rfl)⟩,mt selected_iff.mp (ha _ rfl),h.distinct⟩
  · intro c hc
    simp only [List.mem_cons,Option.some.injEq] at hc
    rcases hc with rfl|rfl|hc
    · simp
    · simp
    · simp [h.both c hc]
  · intro c hc ne
    simp only [List.mem_cons,Option.some.injEq] at hc
    rcases hc with rfl|rfl|hc
    · exact mem ne
    · exact mem ne
    · exact hs (h.active _ hc ne)
  · exact fixed

lemma Good.augment (h : Good s l) (j : ℕ) (ne : j ≠ 0) (out : j ∉ s) :
    Good (insert j s) (some (j,false)::some (j,true)::l) := by
  apply h.add_pair (j,false) _ (subset_insert _ _) (fun _ => mem_insert_self _ _)
    (by simp [ne.symm,h.fixed])
  intro m e hm
  have g := h.active m hm (by rw [e];exact ne)
  rw [e] at g;exact out g

lemma route_inv (a b : Mark) (x : Token) : route a b (route a b x) = x := by
  cases x <;> simp [route,link]

lemma Good.promote (h : Good s l) (hb : some b ∈ l) (j : ℕ) (ne : j ≠ 0)
    (out : j ∉ s) : Good (insert j s) (some (j,false)::some b::l.map (route (j,false) b)) := by
  let a : Mark := (j,false)
  have add := h.augment j ne out
  have absent : some (mate a) ∉ l := add.fresh₂
  obtain ⟨p,t,e⟩ := List.mem_iff_append.mp hb
  have fix (w : Seq) (le : w ⊆ l) (off : some b ∉ w) :
      w.map (route a b) = w := by
    refine (List.map_congr_left (g:=id) ?_).trans (List.map_id _)
    intro v hv
    cases v with
    | none => rfl
    | some c =>
      exact congrArg some (link_fix (fun e => absent (le (e ▸ hv))) (fun e => off (e ▸ hv)))
  have split := h.distinct
  rw [e] at split
  have nd : (selected p ++ b::selected t).Nodup := by simpa [selected] using split
  have f1 := fix p (by rw [e];exact List.subset_append_left _ _)
    (fun k => (List.nodup_append.mp nd).2.2 _ (selected_iff.mpr k) _ List.mem_cons_self rfl)
  have f2 := fix t (by rw [e];intro z hz;simp [hz])
    (mt selected_iff.mpr (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1)
  apply add.perm
  change (some a::some b::l.map (route a b)).Perm (some a::some (mate a)::l)
  have k : route a b (some b) = some (mate a) := congrArg some (Equiv.swap_apply_right _ _)
  rw [e,List.map_append,List.map_cons,f1,f2,k]
  apply List.Perm.cons
  exact ((List.perm_middle.cons _).trans (List.Perm.swap _ _ _)).trans (List.perm_middle.symm.cons _)

structure Split (s : Env) (x : Token) (l : Seq) where
  vars : Env
  first : Token
  second : Token
  relabel : Token → Token
  valid : Good vars (first :: second :: l.map relabel)
  recovery : ∀ G : Tone → Paint → F, Depends l (G axis) → (∀ r, G zero r = 0) →
    total vars (fun r => G (bracket (r first) (r second)) (r ∘ relabel)) =
    total s (fun r => G (r x) r)

lemma split_active (a : Mark) (h : Good s (some a::l)) : Nonempty (Split s (some a) l) := by
  refine ⟨⟨s,none,some a,id,by simpa using none_ok.mpr h,?_⟩⟩
  intro G _ _
  apply sum_congr rfl
  intro v _
  dsimp only [Function.comp_id]
  rw [color_axis,color_mark]
  cases shade v a <;> rfl

lemma split_axis (h : Good s l) : Nonempty (Split s none l) := by
  let b : Mark := (0,true)
  by_cases hb : some b ∈ l
  · obtain ⟨j,ne,out⟩ := fresh_index s
    let a : Mark := (j,false)
    let ρ := route a b
    have g := h.promote hb j ne out
    refine ⟨⟨insert j s,some a,some b,ρ,g,?_⟩⟩
    intro G dep dead
    let f := fun c : Paint => G axis (c ∘ ρ)
    have depends : Depends (l.map ρ) f := by
      intro c d eq
      exact dep _ _ (fun x hx => eq _ (List.mem_map_of_mem hx))
    have q := both_sides depends g (show a.1≠b.1 from ne) ne
    refine Eq.trans ?_ (q.trans ?_)
    · apply sum_congr rfl
      intro v _
      dsimp only
      rw [different]
      have inj (x y : Bool) : plane x=plane y ↔ x=y := by cases x <;> cases y <;> decide
      simp only [color_mark,inj,f]
      split <;> simp [dead]
    · change total ((insert j s).erase j) _ = _
      rw [erase_insert out]
      have d (v : Paint) : (v ∘ ρ) ∘ ρ = v := funext fun i => congrArg v (route_inv _ _ _)
      apply sum_congr rfl
      intro v _
      change G axis ((color v ∘ ρ) ∘ ρ) = G (color v none) (color v)
      rw [d,color_axis]
  · have add : Good s (some b::some (mate b)::l) := by
      apply h.add_pair b _ (Finset.Subset.refl _) (fun ne => (ne rfl).elim) h.fixed
      intro c hc hit
      rcases same_id hc with rfl|e
      · exact hb hit
      · exact hb (by simpa [e] using h.both c hit)
    refine ⟨⟨s,some b,some (mate b),id,by simpa using add,?_⟩⟩
    intro G _ _
    apply sum_congr rfl
    intro v _
    dsimp only [Function.comp_id]
    rw [different,shade_mate,if_neg (by cases shade v b <;> decide),color_axis]

theorem split_any (h : Good s (x::l)) : Nonempty (Split s x l) := by
  cases x with
  | none => exact split_axis (none_ok.mp h)
  | some a => exact split_active a h

end Br4.Plane
