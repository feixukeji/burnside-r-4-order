import DoubleExpansion

/-! The actual one-double image contains every pair difference in the cubic quotient. The other labels, including the initial one, occur once. -/
namespace Br4.Polar
open Burnside Lists Forms LV Finset
noncomputable section
variable {s i : ℕ}
set_option maxHeartbeats 1100000

variable {p : Profile s i} {a b : Fin (i+1)} {l : Cubic.W i}

lemma singleton_plan (hs : 2≤s) (k : ordinary p=univ) {d : Fin s} (t : doubles p={d}) :
    p.val.count (initial p)=1 := by
  have a : (univ.erase d).Nonempty := card_pos.mp (by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin];omega)
  obtain ⟨r,m⟩ := a
  have g := (ordinary_iff p r).mp (k.symm ▸ mem_univ r)
  have n : p.val.count r≠2 := by rw [Ne,←doubles_iff,t,mem_singleton];exact (mem_erase.mp m).1
  have q : p.val.count (initial p) ≤ p.val.count r := least_root p _
  have b := supported p (initial p)
  omega

theorem only_plan (hs : 2≤s) (k : ordinary p=univ) {d : Fin s} (t : doubles p={d}) :
    ∃ a b l, DoublePlan p a b l ∧ plan p a=d := by
  have one := singleton_plan hs k t
  have m := (doubles_iff p d).mp (by simp [t])
  have ne : initial p≠d := by rintro h;rw [h,m] at one;contradiction
  have g := counts p d
  rw [List.count_cons_of_ne ne,m] at g
  change ((Cubic.letters i).map (plan p)).count d=2 at g
  obtain ⟨x,r,q,e,h⟩ := Plane.pick (f:=plan p) (l:=Cubic.letters i) (a:=d) (by omega)
  obtain ⟨y,u,w,b,n⟩ := Plane.pick (f:=plan p) (l:=r) (a:=d) (by omega)
  have o := (w.cons x).trans q
  have nd : TwoNew x y u := ⟨o.nodup_iff.mpr (List.nodup_cons.mp (Cubic.nod i)).2⟩
  have z : (u.map (plan p)).count d=0 := by omega
  refine ⟨x,y,u,⟨one,o,⟨nd.fresh,b.trans e.symm,by rw [e];exact List.count_eq_zero.mp z⟩,?_⟩,e⟩
  apply List.nodup_iff_count_le_one.mpr
  intro j
  by_cases m : j=d
  · subst j;omega
  have j₁ := (ordinary_iff p j).mp (k.symm ▸ mem_univ j)
  have j₂ : p.val.count j≠2 := by rw [Ne,←doubles_iff,t,mem_singleton];exact m
  have r := counts p j
  rw [actors,List.count_cons,←(o.map (plan p)).count_eq,List.map_cons,List.map_cons] at r
  simp only [List.count_cons] at r
  omega

lemma DoublePlan.hit (t : DoublePlan p a b l) (hi : 4≤ i) {v : V (Fin (i+1))}
    (m : v∈words (a::b::l)) :
    (realize i (diff a b v)).toMul ∈ (profile p).map (present hi p) := by
  refine LV.induction (p:=fun v => (realize i (diff a b v)).toMul ∈ (profile p).map (present hi p))
    m (by simp) ?_ ?_
  · intro w q
    have k : (initial p::w.map (plan p)).Perm (initial p::actors p) :=
      ((q.trans t.perm).map _).cons _
    obtain ⟨z,u,r⟩ := as_full p _ ((Multiset.coe_eq_coe.mpr k).trans (all_labels p))
    exact ⟨generator z,Subgroup.subset_closure ⟨z,u,rfl⟩,t.pair_val hi z q r⟩
  intro _ _ _ _ h k
  rw [map_add,map_add,toMul_add]
  exact Subgroup.mul_mem _ h k

lemma read_realize {v : V (Fin (i+1))} (m : v∈words (Cubic.letters i)) :
    Plane.readings (realize i v).toMul=col (Cubic.letters i) v := by
  refine LV.induction (p:=fun v => Plane.readings (realize i v).toMul=col (Cubic.letters i) v)
    m (by simp) ?_ ?_
  · intro w q
    rw [realize_wt,toMul_ofMul,Plane.readings_atom q,col_wt]
  intro _ _ _ _ h k
  rw [map_add,toMul_add,map_mul,h,k,col_add]

end
end Br4.Polar
