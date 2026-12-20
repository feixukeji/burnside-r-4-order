import DuplicateMark

/-! The proposed vector of every odd profile lies in the actual polarization kernel, including after identification of the parts of a triple. -/
namespace Br4.Polar
open Burnside Lists Forms LV Finset
noncomputable section
variable {s i : ℕ}
set_option maxHeartbeats 1100000

open NextMark
variable {p : Profile s i}

lemma point_path_zero (h : 4≤ i) (P : Chart i) (D R : List (B (i+1)))
    (big : 5≤D.length+R.length) (odd : (D.length+R.length)%2=1) :
    Fold.point (law _) (onTop h (NextMark.read h P)) D R=0 := by
  cases D with
  | nil => rfl
  | cons a D =>
    rw [Fold.point_cons]
    obtain ⟨I,inst,l,x,y,f,u,v,t,p,r,s,m,b,k,e⟩ :=
      Fold.line_spec (law _) (onTop h (NextMark.read h P)) a (L:=D.map square++R.map letter)
        (by simp at big ⊢;omega) (by simp at odd ⊢;omega)
    have eq := s.length_eq
    simp only [List.length_cons,List.length_map,List.length_append] at big eq
    have pure (j : Slot (B (i+1))) (hit : j∈u::l.map f) : Pure j := by
      have b := s.mem_iff.mp hit
      rw [List.mem_append] at b
      rcases b with b|b
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp b;exact ⟨_,.inr rfl⟩
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp b;exact ⟨_,.inl rfl⟩
    exact e.symm.trans (doubled_zero h P t (by omega) m k (pure _ List.mem_cons_self)
      (fun j e => pure _ (List.mem_cons_of_mem _ (List.mem_map_of_mem e))) p r)

theorem point_unseen (hs : 5≤s) (h : 4≤ i) (p : Profile s i) (odd : (ordinary p).card%2=1) :
    inspect h p (pointAt (by omega) p).toMul=1 := by
  let D := source (univ \ ordinary p) ++ source (doubles p)
  let R := source (univ \ ordinary p) ++ source (ordinary p \ doubles p)
  have t := list_sizes p
  have big : 5≤D.length+R.length := by
    rw [List.length_append,List.length_append,t.1];omega
  have k : (D.length+R.length)%2=1 := by
    rw [List.length_append,List.length_append];omega
  funext P
  apply Multiplicative.toAdd.injective
  change scalar (test h (NextMark.read h P) p)
    (Fold.point (law s) (evaluate s (i:=i) (by omega)) D R) = (0:F)
  rw [(compatible h (NextMark.read h P) p).point D R big k]
  exact point_path_zero h P _ _ (by simpa) (by simpa)

theorem point_in_kernel (hs : 5≤s) (h : 4≤ i) (a : admissible p) (odd : (ordinary p).card%2=1) :
    (pointAt (by omega) p).toMul ∈ remainder h p :=
  ⟨point_mem hs (by omega) a odd,MonoidHom.mem_ker.mpr (point_unseen hs h p odd)⟩

end
end Br4.Polar
