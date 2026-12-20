import OrientedCubic

/-! The comparison table on the common full sum, with m the
number of actors. -/
namespace Br4.Compare
open LV Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {o w : List I} {x y : I} {v : V I}
set_option maxHeartbeats 1150000

lemma smaller_B (h : TwoNew x y o) (m : v ∈ words (x::o)) (big : 2 ≤ o.length) :
    B o (j x y v) = B o v := by
  refine eq_on (f:=(B o).comp (j x y)) m ?_
  intro w q
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp (q.mem_iff.mpr List.mem_cons_self)
  rw [LinearMap.comp_apply,j_wt,B_word,B_word,h.insert.expand_at q]
  exact (insert_basic h (List.perm_middle.symm.trans q).cons_inv big).1

lemma order_B (h : TwoNew x y o) (m : v ∈ words (x::y::o)) :
    B (o++[x,y]) v = B o v + direct x y v := by
  refine eq_on (g:=B o + direct x y) m ?_
  intro w q
  rw [B_word,LinearMap.add_apply,B_word,direct_read]
  exact trim_B h q

lemma joint_comparisons (h : TwoNew x y o) (big : 2 ≤ o.length) :
    B (x::y::o) (cubic (x::y::o)) = B (x::o) (cubic (x::o))+1 ∧
    L (x::y::o) (cubic (x::y::o)) =
      L (x::o) (cubic (x::o)) + B (x::o) (cubic (x::o)) := by
  have s := cubic_words (x::o)
  have c := h.insert.cubic (List.Perm.refl _)
  rw [expand_cons,expand_id _ h.fresh.left,S_perm x y (List.Perm.swap _ _ _)] at c
  obtain ⟨u,r⟩ := S_zero h c
  rw [map_add,add_zero_iff,smaller_B h s big] at u
  rw [map_add,add_zero_iff,(insert_read h s big).2] at r
  have g := on_Q h.clean (rel_Q h.clean (cubic_mem (.refl _)))
    (show (o++[x,y]).Perm (x::y::o) from List.perm_append_comm)
  have k := on_Q h.insert.nd (rel_Q h.insert.nd (cubic_mem (.refl _)))
    (List.perm_append_singleton x o)
  have e : B (o++[x]) (cubic (x::o)) = B o (cubic (x::o)) := by
    refine eq_on s ?_
    intro w q;rw [B_word,B_word];exact (ignore_single x q (by omega) [x]).1
  rw [g.1,g.2,k.1,k.2,r,order_B h (cubic_words _),direct_cube h (by rintro rfl;simp at big),e,u]
  exact ⟨rfl,rfl⟩

def bVal (m : ℕ) : F := if m%2=1 then 1 else 0
def lVal (m : ℕ) : F := if m%4<2 then 1 else 0

lemma values (m : ℕ) :
    bVal (m+1)=bVal m+1 ∧ lVal (m+1)=lVal m+bVal m := by
  unfold bVal lVal
  split_ifs <;> first | omega | decide

lemma start {a b c : I} (n : [a,b,c].Nodup) :
    B [a,b,c] (cubic [a,b,c])=1 ∧ L [a,b,c] (cubic [a,b,c])=0 := by
  have k := row_three [] [] n
  rw [full_row] at k
  rw [k]
  have h := n
  simp at h
  simp [compB,compL,outer,cuts,edges,win,h.1.1,h.1.2,h.2]
  decide

lemma same_order (nd : w.Nodup) (big : 3 ≤ w.length) :
    B w (cubic w)=bVal w.length ∧ L w (cubic w)=lVal w.length := by
  induction w using WellFounded.induction (InvImage.wf List.length Nat.lt_wfRel.wf) with
  | h w ih =>
    match w with
    | [] | [_] | [_,_] => simp at big
    | [a,b,c] => simpa [bVal,lVal] using start nd
    | a::b::c::d::w =>
      have h : TwoNew a b (c::d::w) := ⟨nd⟩
      have k := ih (a::c::d::w) (by change (a::c::d::w).length<_ ;simp) h.insert.nd (by simp)
      obtain ⟨p,q⟩ := joint_comparisons h (by simp)
      rw [p,q,k.1,k.2]
      exact ⟨(values _).1.symm,(values _).2.symm⟩

theorem table (nd : o.Nodup) (big : 3 ≤ o.length) (q : w.Perm o) :
    B o (cubic w)=bVal o.length ∧ L o (cubic w)=lVal o.length := by
  have g := on_Q nd (rel_Q nd (cubic_mem q)) q
  rw [g.1,g.2,←q.length_eq]
  exact same_order (q.nodup_iff.mpr nd) (big.trans_eq q.length_eq.symm)

theorem plus_zero (nd : o.Nodup) (big : 3 ≤ o.length) (m : v ∈ plus o) :
    B o v=0 ∧ L o v=0 := by
  suffices h : plus o ≤ LinearMap.ker (B o) ⊓ LinearMap.ker (L o) from h m
  apply plus_le
  · intro s w t p n
    exact proper_zero nd (by omega) (proper_mem p n)
  intro w q
  have e := table nd big q
  have k := same_order nd big
  rw [mem_inf,LinearMap.mem_ker,LinearMap.mem_ker,map_add,map_add,e.1,e.2,k.1,k.2,two,two]
  exact ⟨rfl,rfl⟩

end
end Br4.Compare
