import MergeSplit

namespace Br4.Triples
open LV Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {a b c x y z : I} {l w : List I} {v : V I} {f : Test I}
set_option maxHeartbeats 1200000

def edge (a c x z : I) (w : List I) := diff a c (wt (a::w++[x,z,c]))

lemma edge_value (p : Pair a c l) (big : 4 ≤ l.length)
    (order : (a::c::x::z::w).Perm l) (v : V I) (m : v ∈ words l)
    (h : plus l ≤ LinearMap.ker f) (g : splitSpace a c l ≤ LinearMap.ker f) :
    f (diff a c v) = ends a c v * f (edge a c x z w) := by
  have q := ((List.perm_append_comm (l₁:=w) (l₂:=[x,z])).cons c).cons a
  have k := p.delta big (q.trans order) m
  have e := compare_mod k (sup_le h g)
  rw [map_smul,smul_eq_mul] at e
  simpa only [edge,List.append_assoc,List.cons_append,List.nil_append] using e

lemma quad_agreement (h : Quad a c x z w)
    (even : w.length%2=0) (m : v ∈ Q (a::c::x::z::w))
    (cover : v ∈ spanTwo (a::c::x::z::w) a c x z)
    (k : plus (a::c::x::z::w) ≤ LinearMap.ker f)
    (g : splitSpace a c (a::c::x::z::w) ≤ LinearMap.ker f)
    (r : splitSpace x z (a::c::x::z::w) ≤ LinearMap.ker f)
    (e : f (edge a c x z w) + f (edge x z a c w)=0) : f v=0 := by
  obtain ⟨u,hu,t,ht,d,_,same,_⟩ := h.decompose even m cover
  rw [compare_mod d k,map_add,edge_value h.left (by simp) (.refl _) _ hu k g,
    edge_value h.right (by simp) (order4 _ _ _ _ _) _ ht k r,
    same,←_root_.mul_add,e,MulZeroClass.mul_zero]

structure Six (a b c x y z : I) (w : List I) : Prop where
  nd : (b::y::a::c::x::z::w).Nodup

omit [DecidableEq I] in
lemma Six.order (_h : Six a b c x y z w) :
    (a::b::c::x::y::z::w).Perm (b::y::a::c::x::z::w) := by
  have k : [0,1,2,3,4,5].Perm ([1,4,0,2,3,5] : List ℕ) := by decide
  let g : ℕ → I
    | 0 => a | 1 => b | 2 => c | 3 => x | 4 => y | _ => z
  exact (k.map g).append_right w

omit [DecidableEq I] in
lemma Six.tiny (h : Six a b c x y z w) : Quad a c x z w :=
  ⟨(List.nodup_cons.mp (List.nodup_cons.mp h.nd).2).2⟩

omit [DecidableEq I] in
lemma Six.names (h : Six a b c x y z w) :
    Triangle a b c (b::y::a::c::x::z::w) ∧ Triangle x y z (b::y::a::c::x::z::w) ∧
    Remote x y a b ∧ Remote x y b c ∧ Remote y z a b ∧ Remote y z b c := by
  have p := h.nd
  simp only [List.nodup_cons,List.mem_cons,not_or] at p
  refine ⟨⟨⟨h.nd,by simp,by simp,?_⟩,⟨h.nd,by simp,by simp,?_⟩,?_⟩,
    ⟨⟨h.nd,by simp,by simp,?_⟩,⟨h.nd,by simp,by simp,?_⟩,?_⟩,
    ⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩ <;> grind

omit [DecidableEq I] in
lemma Six.stages (h : Six a b c x y z w) :
    Insertion a b (y::a::c::x::z::w) ∧ Insertion x y (a::c::x::z::w) ∧
    Insertion x y (b::a::c::x::z::w) ∧ Insertion a b (a::c::x::z::w) := by
  have k := (List.Perm.swap y b _).nodup_iff.mp h.nd
  obtain ⟨b₁,n⟩ := List.nodup_cons.mp h.nd
  obtain ⟨y₁,t⟩ := List.nodup_cons.mp n
  obtain ⟨y₂,r⟩ := List.nodup_cons.mp k
  exact ⟨⟨n,by simp,b₁⟩,⟨t,by simp,y₁⟩,⟨r,by simp,y₂⟩,⟨t,by simp,(List.nodup_cons.mp r).1⟩⟩

lemma edge_eq (h : Quad a c x z w) :
    edge a c x z w = wt (a::w++[x,z,c]) + wt (c::w++[x,z,a]) := by
  rw [edge,diff_wt]
  have p : Block.Apart a c w := fun i m => h.first.apart _ (by simp [m] : i∈x::z::w)
  have q := h.remote.transpose
  simp [p.fixed,Equiv.swap_apply_of_ne_of_ne q.xa q.xb,Equiv.swap_apply_of_ne_of_ne q.ya q.yb]

lemma Six.edge_pattern (h : Six a b c x y z w) (f : Test I) :
    fromTwo f a b x y (edge a c x z w) + fromTwo f a b x y (edge x z a c w) =
      f (pattern a b c x y z w) := by
  have d := h.nd
  simp only [List.nodup_cons,List.mem_cons,not_or] at d
  have a0 : a∉w := by tauto
  have x0 : x∉w := by tauto
  have ya : y≠a := by tauto
  have cx : c≠x := by tauto
  have ca : c≠a := by grind
  have zx : z≠x := by grind
  have za : z≠a := by grind
  have xa : x≠a := by grind
  simp only [edge_eq h.tiny,edge_eq h.tiny.swap,fromTwo,LinearMap.comp_apply,
    pattern,map_add,j_wt,expand_append,expand_other _ _ cx,expand_other _ _ zx,
    expand_other _ _ za,expand_other _ _ ca,expand_other _ _ xa,expand_other _ _ xa.symm,
    expand_other _ _ ya,expand_cons,expand_id _ x0,expand_id _ a0]
  rw [_root_.add_assoc]
  rfl

end
end Br4.Triples
