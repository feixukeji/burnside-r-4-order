import ActionCalc

/-! A marked increment sees the same universal cubic norms under
the iterated adjoint. We also record the identity for reversal. -/
namespace Br4.LV
noncomputable section
variable {I : Type} [DecidableEq I] {z : I} {p v : V I}
set_option maxHeartbeats 900000

lemma action_laws (h : IsIncrement p) (m : p ∈ marked z) (s : List I) :
    ActionCalc.Laws (op (inc s)) (op p) := by
  refine ⟨op_cube s,?_⟩
  have k := deriv_legal s h m
  simpa only [deriv,op_add,op_mul] using k

lemma ad_middle (h : IsIncrement p) (m : p ∈ marked z) (s : List I) :
    op (ad p (inc s⊙inc s)) + op (ad p (inc s)) * op (inc s) + op p * op (inc s) * op (inc s)=0 := by
  have k := action_laws h m s
  rw [op_ad_square,k.square,op_ad_inc]
  exact k.between

lemma ad_cube (h : IsIncrement p) (m : p ∈ marked z) (s : List I) :
    op (ad p (power (inc s))) = 0 := by
  have k := action_laws h m s
  rw [power,ad_mul,op_ad_inc,op_ad_square,k.square]
  exact k.cubed

lemma ad_rev_inc (h : IsIncrement p) (m : p ∈ marked z) (s : List I) :
    op (ad p (inc s+inc s.reverse))=op (lie p (inc s+inc s.reverse)) := by
  have k := action_laws h m s
  have e := op_ad_unit p s.reverse
  rw [List.reverse_reverse,unit,map_add,ad_wt,act_nil,op_add,op_unit,op_add,op_one,op_rev s,
    ←_root_.add_assoc] at e
  have a : op (ad p (inc s.reverse))=
      (1+op (inc s))*op p*(1+op (inc s)+op (inc s)*op (inc s))+op p := by
    rw [←e,add_comm (op p),_root_.add_assoc,two,add_zero]
  rw [map_add,op_add,op_ad_inc,a,k.reversed,lie,op_add,op_mul,op_mul,op_add,op_rev,
    ←_root_.add_assoc (op (inc s)) (op (inc s)),two,zero_add]

omit [DecidableEq I] in
lemma inc_spans (p : V I → Prop) (z : p 0) (a : ∀ u v, p u → p v → p (u+v))
    (b : p (wt [])) (g : ∀ w, p (inc w)) (v : V I) : p v := by
  refine all_ind v z ?_ a
  intro w
  induction w using WellFounded.induction (InvImage.wf List.length Nat.lt_wfRel.wf) with
  | h w ih =>
    by_cases e : w=[]
    · rw [e];exact b
    obtain ⟨r,t,m⟩ := Block.proper w e
    have u (l : List (List I)) (q : l ⊆ r) : p (total l) := by
      induction l with
      | nil => exact z
      | cons j l k =>
        exact a _ _ (ih _ (m j (q List.mem_cons_self))) (k (fun _ h => q (List.mem_cons_of_mem _ h)))
    have eq : inc w+total r=wt w := by
      rw [inc,t,total,total,List.map_append,List.sum_append,List.map_singleton,
        List.sum_singleton,add_right_comm,two,zero_add]
    rw [←eq]
    exact a _ _ (g _) (u _ (List.Subset.refl _))

theorem ad_reverse (h : IsIncrement p) (m : p ∈ marked z) (v : V I) :
    op (ad p (v+rev v))=op (lie p (v+rev v)) := by
  refine inc_spans (fun a => op (ad p (a+rev a))=op (lie p (a+rev a))) (by simp) ?_ ?_ ?_ v
  · intro a b u t
    rw [map_add rev,add_add_add_comm,map_add,op_add,u,t,←op_add,←lie_add]
  · simp [two]
  · intro w;rw [rev_inc,ad_rev_inc h m]

end
end Br4.LV
