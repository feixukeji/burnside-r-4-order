import TopSignal

/-! A family of simultaneous separating characters for every repeated layer. This includes the top singleton and the exceptional one-double case. -/
namespace Br4.NextMark
open Burnside Forms Finset
noncomputable section
variable {i s : ℕ} {μ : Mark (i+1) → Fin s} {c : Fin s} {P : Chart (i+1)}
variable {K D R : List (Fin s)}
set_option maxHeartbeats 1100000

variable {d : Circuit μ c P} {hi : 3≤ i}

theorem signal (h : Supply μ c K D R) (hs : 5≤s)
    (ne : K++D≠[]) (odd : (D.length+R.length)%2=1)
    (pass : Polar.Pass hi d.toPaired) :
    Fold.key (law s) (sampled pass) (K.map x) (D.map x) (R.map x)=1 := by
  by_cases k : K=[]
  · subst K;exact double_signal h hs ne odd pass
  by_cases big : 3≤D.length+R.length
  · exact triple_signal h hs k odd big pass
  have a := List.length_pos_of_mem h.single
  have b := List.length_eq_zero_iff.mp (show D.length=0 by omega)
  have r := List.length_eq_one_iff.mp (show R.length=1 by omega)
  obtain ⟨j,rfl⟩ := r
  have t : c=j := List.mem_singleton.mp h.single
  subst j D
  exact top_signal h hs pass

open Polar

theorem read_basis (hs : 5≤s) (lo : s < i+1) {p : Profile s i}
    (a : Anchor p c) (m : admissible p) (n : (ordinary p).card%2=1)
    (u : CountsFor μ p c) (k : Pass hi d.toPaired) :
    (passed k (pointAt (by omega) p).toMul).toAdd=1 := by
  have h := supply_profile a m u
  have z := profile_degree m
  have w := ordinary_bound p
  have r := list_sizes p
  let K := (univ \ ordinary p).toList
  let D := (doubles p).toList
  let R := (ordinary p \ doubles p).toList
  have d₁ : D.length+R.length=(ordinary p).card := by
    simpa only [source,List.length_map] using r.2
  have d₂ : K.length=s-(ordinary p).card := by
    simpa only [source,List.length_map] using r.1
  have d₃ : D.length=(doubles p).card := by simp [D]
  have e := signal (K:=K) (D:=D) (R:=R) h hs
    (by intro b;have j := congrArg List.length b;rw [List.length_append,List.length_nil] at j;omega)
    (by rwa [d₁]) k
  rw [sampled,Fold.after_key _ _ _ _ _ _ (by simp only [List.length_map];omega)
    (by simp only [List.length_map,d₁,n])] at e
  exact e

theorem all_signals (hs : 5≤s) (lo : s < i+1) (h : 4≤ i) : separatePoints s h := by
  intro p
  by_cases e : exceptional p.val
  · exact exceptional_tests hs h p e
  obtain ⟨c,a⟩ := has_anchor p.property e
  obtain ⟨μ,n⟩ := allocation p.val c
  obtain ⟨P,⟨d⟩⟩ := circuit_exists (anchor_size a n).ge
  have m := (chosen_iff _).mp p.property
  have k := circuit_pass hs (by omega) d.toPaired a m.1 n
  exact by_test hs h p a n e k (read_basis (d:=d) hs lo a m.1 m.2.1 n k)

end
end Br4.NextMark
