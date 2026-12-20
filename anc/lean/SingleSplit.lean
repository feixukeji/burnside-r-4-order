import TerminalFixed

/-! Vanishing of a single terminal split. Once the two outer
splits agree, changing the root of the output split evaluates to
their sum by the adjoint identity. This argument uses both parities
at once. -/
namespace Br4.LV
noncomputable section
variable {I : Type} [DecidableEq I] {x y z : I} {l : List I} {u : V I}
set_option maxHeartbeats 1000000

lemma Insertion.rotate (h : Insertion x y l) (m : u ∈ words l) :
    rot x (phi x y u)=frame [y] [] (rot x u) := by
  refine eq_on (f:=(rot x).comp (phi x y)) (g:=(frame [y] []).comp (rot x)) m ?_
  intro w q
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp (q.mem_iff.mpr h.old)
  obtain ⟨a,b,_⟩ := h.avoids q
  have d : x ∉ y::t := by simp [h.ne,b]
  have e : x ∉ s++[y] := by simp [a,h.ne]
  rw [LinearMap.comp_apply,LinearMap.comp_apply,h.phi_at q,map_add,
    rot_at a d,show s++y::x::t=s++[y]++x::t by simp,rot_at e b,
    rot_at a b,←wt_mul,dyn,ad_wt,ad_wt,act_last,lie,add_mul]
  rw [←_root_.add_assoc,LV.mul_assoc (act _ s) (wt [y]),wt_wt,List.singleton_append,two,zero_add,
    LV.mul_assoc]

lemma Fixed.pre (h : Fixed l) (big : 3 ≤ l.length) (nd : l.Nodup) (m : u ∈ Q l)
    (off : z ∉ l) (a : Alt (z::l)) : Symmetric (z::l) (frame [z] [] u) := by
  obtain ⟨x,y,p⟩ := choose_pair nd (by omega)
  have q : Pair x y (z::l) := ⟨List.nodup_cons.mpr ⟨off,nd⟩,List.mem_cons_of_mem _ p.left,
    List.mem_cons_of_mem _ p.right,p.ne⟩
  have xz : z≠x := fun e => off (e.symm ▸ p.left)
  have yz : z≠y := fun e => off (e.symm ▸ p.right)
  apply a.upgrade q (pre_Q z m)
  rw [tau,rename_frame,List.map_nil,List.map_singleton,
    Equiv.swap_apply_of_ne_of_ne xz yz,←wt_mul,←wt_mul,op_mul,op_mul]
  exact congrArg (op (wt [z]) * ·) (h.symmetric m _ _ p)

lemma Fixed.outer_eq (h : Fixed l) (big : 3 ≤ l.length) (nd : l.Nodup) (m : u ∈ Q l)
    (off : z ∉ l) (a : Alt (z::l)) :
    op (wt [z]⊙rev u)=op (u⊙wt [z]) := by
  have e := (h.pre big nd (rev_Q m) off a).reverse a (List.nodup_cons.mpr ⟨off,nd⟩)
    (by simp;omega) (pre_Q z (rev_Q m))
  rw [rev_frame,List.reverse_nil,List.reverse_singleton,rev_rev,←after_wt,←wt_mul] at e
  exact e.symm

theorem InJ.outer (k : InJ l) (h : Fixed l) (big : 3 ≤ l.length) (nd : l.Nodup)
    (off : z ∉ l) (a : Alt (z::l)) (m : u ∈ Q l) :
    frame [z] [] u ∈ rel (z::l) ∧ frame [] [z] u ∈ rel (z::l) := by
  have n := List.nodup_cons.mpr ⟨off,nd⟩
  have p : z ∈ z::l := List.mem_cons_self
  have last := Q_sub _ (post_Q z m)
  have d := k.action nd (by omega) m z off
  rw [op_add,h.outer_eq big nd m off a,two,←rot_post (lacks (Q_sub _ m) off)] at d
  have z₀ := rot_rel n p ((rel_op n (rot_words last z)).mp d)
  rw [rot_sq n p last] at z₀
  refine ⟨?_,z₀⟩
  rw [←rel_op n (Q_sub _ (pre_Q z m)),←wt_mul]
  have e := h.outer_eq big nd (rev_Q m) off a
  rw [rev_rev,op_mul (rev u),h.symmetric m |>.reverse h.alt nd big m] at e
  rw [e,←op_mul,after_wt,op_rel z₀]

theorem InJ.kills (k : InJ l) (h : Fixed l) (big : 3 ≤ l.length) (nd : l.Nodup)
    (a : ∀ z ∉ l, Alt (z::l)) : Kills l := by
  intro z off u m
  obtain ⟨p,t⟩ := k.outer h big nd off (a z off) m
  refine ⟨p,t,?_⟩
  intro x hx
  have d : Insertion x z l := ⟨nd,hx,off⟩
  have g := d.rotate (Q_sub _ m)
  have e := (k.outer h big nd off (a z off) (rot_Q nd hx m)).1
  rw [←g] at e
  have r := rot_rel d.pair.nd d.pair.left e
  rwa [rot_sq d.pair.nd d.pair.left (d.phi_words (Q_sub _ m))] at r

end
end Br4.LV
