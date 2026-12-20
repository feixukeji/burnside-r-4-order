import ContractKernel

/-! Recovery of a split commutes with contraction at a disjoint
pair. The proof works for every arrangement of the two pairs. -/
namespace Br4.LV
open Plane Finset
open Plane.Tone (axis zero)
noncomputable section
variable {I : Type} [DecidableEq I] {a b x y : I} {l s r : List I} {v : V I}
set_option maxHeartbeats 1000000

omit [DecidableEq I] in
lemma Quad.old_pair (h : Quad a b x y l) : TwoNew a b (x::l) := by
  obtain ⟨m,n⟩ := List.nodup_cons.mp h.nd
  simp only [List.nodup_cons,List.mem_cons,not_or] at m n ⊢
  exact ⟨by simp only [List.nodup_cons,List.mem_cons,not_or];tauto⟩

omit [DecidableEq I] in
lemma Quad.order_insert (h : Quad a b x y l) : Insertion x y (a::b::x::l) := by
  have g := (List.perm_middle (l₁:=[a,b,x]) (l₂:=l) (a:=y)).nodup_iff.mp h.nd
  exact ⟨h.old_pair.clean,by simp,(List.nodup_cons.mp g).1⟩

def probeAt (a b : I) (P : Probe I) (s r : List I) (u v z : Tone) (f : Paint) :=
  let g := insertColors a b (f ∘ P.label) u v
  comb (f P.input) (f P.output) (s.map g ++ z :: r.map g)

lemma Quad.reduce_at (h : Quad a b x y l) (q : (s++r).Perm (a::b::l))
    (P : Panel (x::l)) (u v : Tone) :
    let R := (h.low.fresh.splitProbe P).val
    Plane.total R.vars (withPair a b R (s++x::y::r) u v) +
      Plane.total R.vars (withPair a b R (s++y::x::r) u v) =
    Plane.total P.val.vars (withPair a b P.val (s++x::r) u v) := by
  let g : Good P.val.vars (P.val.label x :: rest P.val l) :=
    P.property.perm (List.perm_middle (l₁:=[P.val.input,P.val.output])).symm
  let z := Classical.choice (split_any g)
  let G := probeAt a b P.val s r u v
  have dep : Depends (rest P.val l) (G axis) := by
    intro c d eq
    have k (w : List I) (sub : w ⊆ s++r) :
        w.map (insertColors a b (c ∘ P.val.label) u v) =
        w.map (insertColors a b (d ∘ P.val.label) u v) := by
      apply List.map_congr_left
      intro i hi
      simp only [insertColors,Function.comp_apply]
      split_ifs with p t <;> try rfl
      have m : i ∈ l := by simpa [p,t] using q.mem_iff.mp (sub hi)
      exact eq _ (by simp [rest,List.mem_map_of_mem m])
    unfold G probeAt
    simp only [k s (List.subset_append_left _ _),k r (List.subset_append_right _ _),
      eq P.val.input (by simp [rest]),eq P.val.output (by simp [rest])]
  have dead (c : Paint) : G zero c = 0 := by
    simp only [G,probeAt,comb,List.foldl_append]
    exact comb_zero _ _ _
  intro R
  have xv : R.label x=z.first := by
    change (if x=x then z.first else if x=y then z.second else z.relabel (P.val.label x))=_
    rw [if_pos rfl]
  have yv : R.label y=z.second := by
    change (if y=x then z.first else if y=y then z.second else z.relabel (P.val.label y))=_
    rw [if_neg h.right.ne.symm,if_pos rfl]
  have old (c : Paint) (w : List I) (sub : w ⊆ s++r) :
      w.map (insertColors a b (c ∘ R.label) u v) =
      w.map (insertColors a b ((c ∘ z.relabel) ∘ P.val.label) u v) := by
    apply List.map_congr_left
    intro i hi
    have e := h.second.apart _ (q.mem_iff.mp (sub hi))
    have d : R.label i=z.relabel (P.val.label i) := by
      change (if i=x then z.first else if i=y then z.second else z.relabel (P.val.label i))=_
      rw [if_neg e.1,if_neg e.2]
    simp [insertColors,d]
  have ex (c : Paint) : insertColors a b (c ∘ R.label) u v x=c z.first := by
    simp [insertColors,h.remote.xa.symm,h.remote.ya.symm,xv]
  have ey (c : Paint) : insertColors a b (c ∘ R.label) u v y=c z.second := by
    simp [insertColors,h.remote.xb.symm,h.remote.yb.symm,yv]
  rw [←total_add]
  refine Eq.trans ?_ ((z.recovery G dep dead).trans ?_)
  · apply sum_congr rfl
    intro i _
    simp only [withPair,List.map_append,List.map_cons,ex,ey,old _ s (List.subset_append_left _ _),
      old _ r (List.subset_append_right _ _),G,probeAt,comb,List.foldl_append]
    exact comb_pair _ _ _ _ _
  · apply sum_congr rfl
    intro j _
    have e (c : Paint) : insertColors a b (c ∘ P.val.label) u v x=c (P.val.label x) := by
      simp [insertColors,h.remote.xa.symm,h.remote.ya.symm]
    simp only [withPair,List.map_append,List.map_cons,e,G,probeAt]

end
end Br4.LV
