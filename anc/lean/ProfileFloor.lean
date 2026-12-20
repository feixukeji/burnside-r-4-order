import RootJacobi

/-! Lower bound in Section 5 for *every* multiplicity profile with
one to three occurrences of every label. -/
namespace Br4.Polar
open Burnside Finset Subgroup
noncomputable section
variable {s i : ℕ}
set_option maxHeartbeats 1000000

lemma first_two {p : Profile s i} (pos : 2 ≤ (ordinary p).card) :
    p.val.count (initial p) = 1 ∨ p.val.count (initial p) = 2 := by
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (ordinary p).card by omega)
  have h := (least_root p j).trans_lt ((ordinary_iff p j).mp hj)
  change p.val.count (initial p) < 3 at h
  have n := supported p (initial p)
  omega

theorem double_bound (hi : 4 ≤ i) {p : Profile s i} (h : admissible p)
    (two : p.val.count (initial p) = 2) (m : 2 ≤ (ordinary p).card) :
    2^b (ordinary p).card ≤ viewSize hi p := by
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
  have bd := Plane.bounded_tail (Plane.bounded_tail (Plane.bounded_perm (under_three h) g))
  have k := Plane.bundles_lower _ _ nd.2.2 bd (by omega)
  haveI : Finite ((profile p).map (inspect hi p)) :=
    Finite.of_surjective _ ((inspect hi p).subgroupMap_surjective (profile p))
  rw [size]
  exact k.trans (Plane.compare (double_in hi q pair))

theorem profile_lower (hi : 4 ≤ i) (p : Profile s i) (h : admissible p) :
    2^b (ordinary p).card ≤ viewSize hi p := by
  by_cases m : 2 ≤ (ordinary p).card
  · rcases first_two m with a|a
    · exact single_bound hi h a m
    · exact double_bound hi h a m
  rw [b,if_pos (by omega),pow_zero,viewSize]
  haveI : Finite ((profile p).map (inspect hi p)) :=
    Finite.of_surjective _ ((inspect hi p).subgroupMap_surjective (profile p))
  exact Nat.card_pos

def mainTerm (m _d _k : ℕ) := b m
def baseRow (s i : ℕ) := Engel.count s i + aggregate s (i+1) (timesChoices mainTerm)

theorem layer_lower (hs : 5 ≤ s) (hi : 4 ≤ i) : 2^baseRow s i ≤ full s i :=
  path_lower hs hi mainTerm (profile_lower hi)

end
end Br4.Polar
