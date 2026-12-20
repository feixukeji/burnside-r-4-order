import WitnessValue

/-! A uniform invisible class with coordinates B=0, L=1.
The auxiliary actor used to prove invisibility can be adjoined
temporarily even if the given alphabet has no spare labels. -/
namespace Br4.LV
open Compare Submodule
noncomputable section
variable {I J : Type} [DecidableEq I] [DecidableEq J] {l w s : List I} {x y z t : I} {v : V I}
set_option maxHeartbeats 1250000

lemma rename_projection (g : I → J) (r : J → I) (e : Function.LeftInverse r g)
    (l : List I) (v : V I) :
    rename g (select l v) = select (l.map g) (rename g v) := by
  induction v using all_ind with
  | z => simp
  | a _ _ h k => simp only [map_add,h,k]
  | m w =>
    have a : (w.map g).Perm (l.map g) ↔ w.Perm l := by
      refine ⟨fun p => ?_,fun p => p.map _⟩
      have k := p.map r
      rwa [List.map_map,List.map_map,show r ∘ g=id from funext e,List.map_id,List.map_id] at k
    rw [select_wt,rename_wt,select_wt]
    simp only [a,apply_ite (rename g),map_zero,rename_wt]

omit [DecidableEq I] [DecidableEq J] in
lemma rename_inc (g : I → J) (w : List I) : rename g (inc w)=inc (w.map g) := by
  simp only [inc,total,map_list_sum,Marks.subs_map,List.map_map,Function.comp_def,rename_wt]

lemma rename_witness (g : I → J) (r : J → I) (e : Function.LeftInverse r g)
    (x z t : I) (w : List I) :
    rename g (witness x z t w)=witness (g x) (g z) (g t) (w.map g) := by
  rw [witness,witness,rename_projection g r e]
  simp only [obstruction,shortP,extraP,map_add (rename g),rename_mul,rename_inc,rename_wt,
    List.map_cons,List.map_append,List.map_nil]

theorem witness_Q (nd : (support3 x z t w).Nodup) :
    witness x z t w ∈ Q (support3 x z t w) := by
  let f : I → Option I := some
  let r : Option I → I := fun i => i.getD x
  have inv : Function.LeftInverse r f := fun _ => rfl
  have g : ((support3 x z t w).map f).Nodup := nd.map inv.injective
  have h : TwoNew (f x) none (w.map f ++ [f t,f z]) := by
    simp only [support3,List.map_cons,List.map_append,List.map_nil] at g
    have p := (List.Perm.swap none (f x) _).nodup_iff.mpr
      (show (none :: f x :: (w.map f ++ [f t,f z])).Nodup by
        rw [List.nodup_cons];exact ⟨by simp [f],g⟩)
    exact ⟨p⟩
  have k := h.witness_Q
  rw [←rename_witness f r inv x z t w] at k
  have e := rename_Q k r
  simp only [rename_comp,show r ∘ f=id from funext inv,rename_id,List.map_cons,
    List.map_append,List.map_map,List.map_id,List.map_nil] at e
  exact e

def Special (l : List I) (v : V I) :=
  v ∈ Q l ∧ Compare.B l v=0 ∧ Compare.L l v=1

lemma Special.perm (k : Special l v) (nd : l.Nodup) (p : s.Perm l) : Special s v := by
  have g := on_Q nd k.1 p
  exact ⟨(Q_perm p).ge k.1,g.1.symm.trans k.2.1,g.2.symm.trans k.2.2⟩

omit [DecidableEq I] in
lemma last_two (n : 3 ≤ l.length) :
    ∃ w t z, w ≠ [] ∧ l=w++[t,z] := by
  have k : l≠[] := by rintro rfl;contradiction
  obtain ⟨s,z,rfl⟩ : ∃ s z, l=s++[z] := ⟨_,_,(List.dropLast_append_getLast k).symm⟩
  have g : s≠[] := by rintro rfl;contradiction
  obtain ⟨w,t,rfl⟩ : ∃ w t, s=w++[t] := ⟨_,_,(List.dropLast_append_getLast g).symm⟩
  exact ⟨w,t,z,by rintro rfl;contradiction,by simp⟩

theorem witness_special (nd : (support3 x z t w).Nodup) (n : w≠[]) :
    Special (support3 x z t w) (witness x z t w) :=
  ⟨witness_Q nd,order_witness nd n (witness_Q nd)⟩

theorem exists_special (nd : l.Nodup) (big : 4 ≤ l.length) :
    ∃ v, Special l v := by
  obtain ⟨x,s,rfl⟩ := List.exists_cons_of_ne_nil (show l≠[] by rintro rfl;contradiction)
  obtain ⟨w,t,z,k,rfl⟩ := last_two (l:=s) (by simp at big;omega)
  exact ⟨_,witness_special nd k⟩

lemma special_eq (nd : l.Nodup) (big : 4 ≤ l.length) {u : V I} (m : Special l v)
    (n : Special l u) : v+u ∈ plus l :=
  (compare_plus nd big m.1 n.1).mpr
    ⟨m.2.1.trans n.2.1.symm,m.2.2.trans n.2.2.symm⟩

end
end Br4.LV
