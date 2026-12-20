import ComparisonTable

/-! Summing the split of each actor telescopes to the two exterior
splits. This is an identity of formal word combinations. -/
namespace Br4.LV
open Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {i j x y : I} {l w : List I} {u : V I}
set_option maxHeartbeats 1000000

lemma bridge {D : Type} [AddCommGroup D] [Module F D] (a b c : D) : a+b+(b+c)=a+c := by
  rw [_root_.add_assoc,←_root_.add_assoc b,two,zero_add]

lemma phi_before (xi : x ≠ i) (xy : x ≠ y) (w : List I) :
    phi i y (wt (x::w)) = wt [x]⊙phi i y (wt w) := by
  rw [phi_wt,phi_wt,expand_other _ _ xi,diff_wt,diff_wt,List.map_cons,
    Equiv.swap_apply_of_ne_of_ne xi xy,mul_add,wt_wt,wt_wt,List.singleton_append,List.singleton_append]

lemma sum_at_word (nd : w.Nodup) (off : y ∉ w) :
    (w.map (fun i => phi i y (wt w))).sum = wt [y]⊙wt w + wt w⊙wt [y] := by
  induction w with
  | nil => simp [two]
  | cons a w ih =>
    obtain ⟨m,n⟩ := List.nodup_cons.mp nd
    obtain ⟨ya,yw⟩ := not_or.mp (mt List.mem_cons.mpr off)
    have eq : (w.map (fun i => phi i y (wt (a::w)))).sum =
        wt [a]⊙(w.map (fun i => phi i y (wt w))).sum := by
      rw [map_list_sum,List.map_map]
      exact congrArg List.sum (List.map_congr_left
        (fun i hi => phi_before (fun z : a=i => m (z.symm ▸ hi)) (Ne.symm ya) w))
    have a0 : Insertion a y (a::w) := ⟨nd,List.mem_cons_self,off⟩
    have e := a0.phi_at (s:=[]) (t:=w) (.refl _)
    simp only [List.nil_append] at e
    rw [List.map_cons,List.sum_cons,eq,e,ih n yw,mul_add]
    simp only [wt_wt,List.nil_append,List.cons_append]
    rw [add_comm (wt (a::y::w)),bridge]

theorem sum_splits (nd : l.Nodup) (off : y ∉ l) (m : u ∈ words l) :
    (l.map (fun i => phi i y u)).sum = frame [y] [] u + frame [] [y] u := by
  refine induction (p:=fun v => (l.map (fun i => phi i y v)).sum =
    frame [y] [] v + frame [] [y] v) m (by simp) ?_ ?_
  · intro w q
    rw [←(q.map (fun i => phi i y (wt w))).sum_eq,
      sum_at_word (q.nodup_iff.mpr nd) (mt q.mem_iff.mp off),wt_mul,after_wt]
  · intro a b _ _ g k
    simp only [map_add,List.sum_map_add,g,k]
    rw [add_add_add_comm]

lemma Pair.swap_split (p : Pair x i l) (m : u ∈ Q l) (off : y ∉ l) :
    phi x y u + phi i y u ∈ plus (y::l) := by
  have s : Insertion x y l := ⟨p.nd,p.left,off⟩
  have r : Insertion i y l := ⟨p.nd,p.right,off⟩
  have g : Pair x i (y::l) := ⟨s.pair.nd,List.mem_cons_of_mem _ p.left,List.mem_cons_of_mem _ p.right,p.ne⟩
  have b := g.rel_diff (split_vanish s m)
  have c := r.split_rel (actor_fixed p m)
  have k := (plus _).add_mem b c
  have ny : y≠x := fun e => off (e.symm ▸ p.left)
  have ni : y≠i := fun e => off (e.symm ▸ p.right)
  rw [diff_eq,diff_eq,tau,rename_phi _ (Equiv.swap x i).injective,Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne ny ni,map_add (phi i y)] at k
  rw [add_comm (phi i y u),bridge] at k
  exact k

lemma rev_difference (m : u ∈ rel l) : rev u+u ∈ plus l := by
  suffices k : rel l ≤ (plus l).comap (rev+LinearMap.id) from k m
  apply rel_of_plus
  · intro v h;exact add_mem (rev_plus h) h
  · rw [mem_comap,LinearMap.add_apply,LinearMap.id_apply,rev_cubic]
    exact diff_mem (List.reverse_perm _)

lemma outside_plus (nd : l.Nodup) (big : 3 ≤ l.length) (m : u ∈ Q l) (off : y ∉ l) :
    frame [y] [] u + frame [] [y] u ∈ plus (y::l) := by
  have h := stable nd (by omega)
  have e := h.fixed.symmetric m |>.reverse h.fixed.alt nd big m
  have v := Q_sub _ m
  have z := (equal_rel nd (rev_mem v) v).mp e
  have left := (frame_outer z y).1
  rw [map_add] at left
  have right := rev_difference (h.killed y off _ m).2.1
  rw [rev_frame,List.reverse_singleton,List.reverse_nil] at right
  have k := (plus _).add_mem left right
  rwa [add_comm (frame _ _ (rev u)),bridge] at k

end
end Br4.LV
