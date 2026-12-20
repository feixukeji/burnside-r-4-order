import OddSeparation

/-! Separation by the two comparison readings in the enlarged space.
The arity in the text is one more than the number of actors here. -/
namespace Br4.LV
open Compare Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {x y : I} {l o : List I} {u v : V I}
set_option maxHeartbeats 1000000

lemma TwoNew.low_zero (h : TwoNew x y o) (n : 1 ≤ o.length)
    (m : v ∈ floorS x y (x::y::o)) :
    Compare.L (o++[x,y]) v=0 := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp m
  have p : (o++[x,y]).Perm (x::y::o) := List.perm_append_comm
  rw [map_add,(plus_zero (p.nodup_iff.mpr h.clean)
    (by simp;omega) ((plus_perm p).ge ha)).2,(S_zero h hb).2,add_zero]

lemma TwoNew.under_S (h : TwoNew x y o) (n : 2 ≤ o.length)
    (m : v ∈ Q (x::y::o)) (k : v ∈ floorS x y (x::y::o))
    (e : Compare.B (x::y::o) v=0) : v ∈ plus (x::y::o) := by
  obtain ⟨a,ha,_,⟨b,hb,rfl⟩,rfl⟩ := mem_sup.mp k
  have p : (o++[x,y]).Perm (x::y::o) := List.perm_append_comm
  have z := plus_zero (p.nodup_iff.mpr h.clean) (by simp;omega) ((plus_perm p).ge ha)
  rw [(on_Q h.clean m p).1,map_add,z.1,zero_add,(low_read h hb).1] at e
  have d := h.pair.delta_zero (by simp;omega) hb e
  exact diff_in_split h.pair (by simp;omega) (add_mem (mem_sup_left ha) d) m

lemma TwoNew.transfer_L (h : TwoNew x y o) (n : 2 ≤ o.length)
    (m : v ∈ Q (x::y::o)) (k : u ∈ Q (x::o)) (g : v+j x y u ∈ floorS x y (x::y::o)) :
    Compare.L (x::y::o) v=Compare.L (x::o) u + Compare.B (x::o) u := by
  have p : (o++[x,y]).Perm (x::y::o) := List.perm_append_comm
  have z := h.low_zero (by omega) g
  rw [map_add,(insert_read h (Q_sub _ k) n).2,add_zero_iff] at z
  have t := on_Q h.insert.nd k (List.perm_append_singleton x o)
  rw [(on_Q h.clean m p).2,t.1,t.2,z]

lemma TwoNew.cover (h : TwoNew x y o) (m : v ∈ Q (x::y::o)) :
    ∃ u ∈ Q (x::o), v + j x y u ∈ floorS x y (x::y::o) := by
  have p : (y::x::o).Perm (x::y::o) := .swap _ _ _
  obtain ⟨u,k,r⟩ := h.insert.cover ((Q_perm p).ge m)
  exact ⟨u,k,(floorS_perm p _ _).le r⟩

theorem TwoNew.even_case (h : TwoNew x y o) (n : 3 ≤ o.length) (odd : o.length%2=1)
    (m : v ∈ Q (x::y::o)) (lb : Compare.B (x::y::o) v = 0) (ll : Compare.L (x::y::o) v=0) :
    v ∈ plus (x::y::o) := by
  obtain ⟨u,k,g⟩ := h.cover m
  have t := h.transfer_L (by omega) m k g
  have a := odd_scalar h.insert.nd (by simp;omega) (by simp;omega) k
  rw [ll,a.1,add_zero] at t
  exact h.under_S (by omega) m (Submodule.add_mem_iff_left _ (h.lift_zero (a.2 t.symm)) |>.mp g) lb

theorem separate_plus (nd : l.Nodup) (len : 4 ≤ l.length) (m : v ∈ Q l)
    (lb : Compare.B l v=0) (ll : Compare.L l v=0) : v ∈ plus l := by
  by_cases even : l.length%2=0
  · exact (odd_scalar nd len even m).2 ll
  match l with
  | [] | [_] => simp at len
  | x::y::o =>
    simp only [List.length_cons] at len even
    exact TwoNew.even_case ⟨nd⟩ (by omega) (by omega) m lb ll

theorem compare_plus (nd : l.Nodup) (len : 4 ≤ l.length) (m : u ∈ Q l) (k : v ∈ Q l) :
    u+v ∈ plus l ↔ Compare.B l u=Compare.B l v ∧ Compare.L l u=Compare.L l v := by
  constructor
  · exact read_zero (.refl _) nd (by omega)
  rintro ⟨p,q⟩
  exact separate_plus nd len (add_mem m k) (by rw [map_add,p,two]) (by rw [map_add,q,two])

end
end Br4.LV
