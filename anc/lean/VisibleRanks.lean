import ExtraDimension

/-! Sharp lower bound for every individual path image in Section 5,
including the even case with triples and all doubled initial labels. -/
namespace Br4.Polar
open Burnside Finset Subgroup
noncomputable section
variable {s i : ℕ}
set_option maxHeartbeats 1200000

def extra (p : Profile s i) :=
  extraVisible (ordinary p).card (doubles p).card (s-(ordinary p).card)

lemma repeat_exists {p : Profile s i} (h : extra p) :
    ¬ (initial p::actors p).Nodup := by
  intro nd
  have bound (j) : p.val.count j ≤ 1 := by rw [←counts];exact List.nodup_iff_count_le_one.mp nd j
  have eq₁ : ordinary p = univ := by
    ext j;rw [ordinary_iff,iff_true_intro (mem_univ j)]
    simp [show p.val.count j < 3 by have := bound j;omega]
  have eq₂ : doubles p = ∅ := by
    ext j;simp only [doubles_iff,notMem_empty,iff_false];have := bound j;omega
  exact h.1 (by rw [eq₁,eq₂,card_empty,card_univ,Fintype.card_fin];omega)

lemma single_extra (hi : 4 ≤ i) {p : Profile s i} (h : admissible p)
    (one : p.val.count (initial p) = 1) (m : extra p) :
    2^(b (ordinary p).card+1) ≤ viewSize hi p := by
  have eq : (ordinary p).card = (Plane.light (actors p)).card+1 := by
    rw [←classes];exact light_size (no_other one)
  have rep : ¬(actors p).Nodup := fun e => repeat_exists m (List.nodup_cons.mpr ⟨no_other one,e⟩)
  obtain ⟨big,even⟩ := m.2
  rw [eq] at big even ⊢
  have k := Plane.bundles_extra _ (plan p) (List.nodup_cons.mp (Cubic.nod i)).2
    (Plane.bounded_tail (under_three h)) big even rep
  haveI : Finite ((profile p).map (inspect hi p)) :=
    Finite.of_surjective _ ((inspect hi p).subgroupMap_surjective (profile p))
  exact k.trans (card_le_of_le (single_in hi one))

lemma double_extra (hi : 4 ≤ i) {p : Profile s i} (h : admissible p)
    (two : p.val.count (initial p) = 2) (m : extra p) :
    2^(b (ordinary p).card+1) ≤ viewSize hi p := by
  have one := counts p (initial p)
  rw [List.count_cons_self,two] at one
  obtain ⟨y,l,q,e,n⟩ := Plane.pick (l:=Cubic.letters i) (f:=plan p) (a:=initial p)
    (by change 0 < (actors p).count (initial p);omega)
  change _ + 1 = (actors p).count (initial p) at n
  have miss : initial p ∉ l.map (plan p) := List.count_eq_zero.mp (by omega)
  have nd := (q.cons 0).nodup_iff.mpr (Cubic.nod i)
  simp only [List.nodup_cons,List.mem_cons,not_or] at nd
  have pair : Plane.Double 0 y l (plan p) := ⟨⟨nd.1.1,nd.1.2,nd.2.1,nd.2.2⟩,e,miss⟩
  have g : (initial p :: initial p :: l.map (plan p)).Perm (initial p::actors p) := by
    have a := q.map (plan p)
    rw [List.map_cons,e] at a
    exact a.cons _
  have size : (ordinary p).card = (Plane.light (l.map (plan p))).card + 1 := by
    rw [←classes,←Plane.light_perm g,Plane.shorten_two miss,light_size miss]
  obtain ⟨big,even⟩ := m.2
  rw [size] at big even ⊢
  have rep : ¬(l.map (plan p)).Nodup := by
    intro un
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (Plane.light (l.map (plan p))).card by omega)
    have mem := List.count_pos_iff.mp ((Plane.light_mem _ _).mp hj).1
    have ne : initial p ≠ j := fun e => miss (e.symm ▸ mem)
    have z := least_root p j
    change p.val.count (initial p) ≤ _ at z
    rw [two,←counts,←g.count_eq,List.count_cons_of_ne ne,List.count_cons_of_ne ne] at z
    have := List.nodup_iff_count_le_one.mp un j
    omega
  have bd := Plane.bounded_tail (Plane.bounded_tail (Plane.bounded_perm (under_three h) g))
  have k := Plane.bundles_extra _ _ nd.2.2 bd big even rep
  haveI : Finite ((profile p).map (inspect hi p)) :=
    Finite.of_surjective _ ((inspect hi p).subgroupMap_surjective (profile p))
  exact k.trans (Plane.compare (double_in hi q pair))

theorem detected_lower (hi : 4 ≤ i) (p : Profile s i) (h : admissible p) :
    2^atProfile detected p ≤ viewSize hi p := by
  rw [atProfile,detected]
  split
  · rename_i e
    rcases first_two (p:=p) (by have := e.2.1;omega) with one|two
    · exact single_extra hi h one e
    · exact double_extra hi h two e
  · rw [add_zero];exact profile_lower hi p h

def visibleRow (s i : ℕ) := Engel.count s i + aggregate s (i+1) (timesChoices detected)

theorem visible_lower (hs : 5 ≤ s) (hi : 4 ≤ i) : 2^visibleRow s i ≤ full s i :=
  path_lower hs hi detected (detected_lower hi)

theorem remaining_bits (hs : 4 ≤ s) (i : ℕ) :
    row s (i+1) = visibleRow s i + aggregate s (i+1) hidden := by
  rw [row_split hs,grouped,visibleRow,add_assoc]

end
end Br4.Polar
