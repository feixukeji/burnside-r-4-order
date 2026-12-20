import OnlyPlan

/-! The exceptional case uses the two smallest actors. The sum B+L descends through the full cubic and reads the missing end coefficient. -/
namespace Br4.Polar
open Burnside Lists Forms LV Finset
noncomputable section
variable {s i : ℕ}
set_option maxHeartbeats 1100000

variable {p : Profile s i} {a b : Fin (i+1)} {l : Cubic.W i}

lemma DoublePlan.form (d : DoublePlan p a b l) (hi : 4≤ i) (e : i%4=1) :
    ∃ φ : Cubic.Space i →* Multiplicative F, ∀ v∈words (a::b::l),
      (φ (realize i (diff a b v)).toMul).toAdd = ends a b v := by
  let o := l++[a,b]
  have q : o.Perm (Cubic.letters i) := List.perm_append_comm.trans d.perm
  have n := q.nodup_iff.mpr (List.nodup_cons.mp (Cubic.nod i)).2
  have z := q.length_eq.trans (Cubic.len _)
  have big : 3≤o.length := by omega
  have h : rel (Cubic.letters i) ≤ LinearMap.ker (Compare.B o+Compare.L o) := by
    rw [←rel_perm q]
    apply rel_of_plus
    · intro v m
      obtain ⟨r,t⟩ := Compare.plus_zero n big m
      rw [LinearMap.mem_ker,LinearMap.add_apply,r,t,zero_add]
    obtain ⟨r,t⟩ := Compare.same_order n big
    rw [LinearMap.mem_ker,LinearMap.add_apply,r,t,z,Compare.bVal,Compare.lVal,
      if_pos (by omega),if_pos (by omega),LV.two]
  obtain ⟨φ,k⟩ := read_lift _ h
  refine ⟨φ,?_⟩
  intro v m
  have r := Compare.low_read d.pair m
  rw [k _ ((words_perm d.perm).le (d.pair.pair.diff_mem m)),LinearMap.add_apply,r.1,r.2,add_zero]

theorem DoublePlan.nonzero (d : DoublePlan p a b l) (hi : 4≤ i) (e : i%4=1) :
    ∃ (φ : Cubic.Space i →* Multiplicative F) (v : Space s i),
      v∈remainder hi p ∧ (φ (present hi p v)).toAdd=1 := by
  obtain ⟨φ,k⟩ := d.form hi e
  have len := d.perm.length_eq.trans (Cubic.len _)
  obtain ⟨v,m,r,q⟩ := d.pair.pair.even_end (by omega) (by omega)
  obtain ⟨c,t,g⟩ := d.hit hi m
  refine ⟨φ,c,⟨t,?_⟩,by rw [g,k _ m,r]⟩
  change c ∈ (inspect hi p).ker
  rw [MonoidHom.mem_ker,present_paths,g,read_realize ((words_perm d.perm).le q.1)]
  exact (mem_col.mp ((Q_perm d.perm).le q)).2

lemma one_double_test (hs : 5≤s) (hi : 4≤ i) (p : Profile s i)
    (t : admissible p) (k : exception (ordinary p).card (doubles p).card (s-(ordinary p).card)) :
    ∃ φ : Space s i →* Multiplicative F, (φ (pointAt (by omega) p).toMul).toAdd=1 ∧
      ∀ q : Profile s i, p≠q → profile q ≤ φ.ker := by
  have m := ordinary_bound p
  have z := profile_degree t
  unfold exception at k
  have u : ordinary p=univ := eq_univ_of_card _ (by rw [Fintype.card_fin];omega)
  obtain ⟨d,g⟩ := Finset.card_eq_one.mp k.2.1
  obtain ⟨a,b,l,n,_⟩ := only_plan (by omega) u g
  obtain ⟨φ,v,w,e⟩ := n.nonzero hi (by omega)
  have r := (point_generates hs (by omega) (by omega) hi t (by omega)).mp w
  rcases r with rfl|rfl
  · rw [map_one (present hi p),map_one φ,toAdd_one] at e;exact (zero_ne_one e).elim
  refine ⟨φ.comp (present hi p),e,?_⟩
  intro q ne x b
  rw [MonoidHom.mem_ker,MonoidHom.comp_apply]
  have a := MonoidHom.mem_ker.mp
    (cross_zero hi (Cubic.equivalence i (by omega)).symm.toMonoidHom p q ne b)
  change φ (test _ _ p x)=1
  rw [a,map_one φ]

end
end Br4.Polar
