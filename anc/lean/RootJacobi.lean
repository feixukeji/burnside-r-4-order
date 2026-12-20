import RootOrders

/-! At a doubled initial label the two choices of the root must
be added in the graded layer before using a fixed-root column. -/
namespace Br4.Polar
open Burnside Subgroup Finset Lists
noncomputable section
variable {s i : ℕ}
set_option maxHeartbeats 250000

lemma initial_identity {A I : Type} [Group A] (e : ExpFour A) (f : I → A) (a u v : A) (w : List I) :
    q (3+w.length) (Marks.act f (bracket (bracket u a) v) w) *
      q (3+w.length) (Marks.act f (bracket (bracket v a) u) w) =
    q (3+w.length) (Marks.act f (bracket (bracket u v) a) w) := by
  have symm (a b c : A) :
      q 3 (bracket (bracket a b) c) = q 3 (bracket (bracket b a) c) := by
    have e₁ := swap_at e (all_zero b) (all_zero a)
    norm_num only [Nat.reduceAdd] at e₁
    exact q_br_left e₁ (all_zero c) (by decide)
  have z := swap_at e (all_zero a) (br_base u v)
  have jac := Marks.jacobi_tail e (all_zero a) (all_zero u) (all_zero v) f w
  norm_num only [Nat.reduceAdd] at jac z
  rw [Marks.act_congr f w (symm u a v),Marks.act_congr f w (symm v a u),Marks.act_congr f w z]
  exact jac.symm

lemma initial_pair (a u v : Fin s) (w : Letters s) (n : 3+w.length=i+1) :
    coord i (u::a::v::w) * coord i (v::a::u::w) = coord i (u::v::a::w) := by
  apply Subtype.ext
  rw [Subgroup.coe_mul,coord_val (by simp;omega),coord_val (by simp;omega),coord_val (by simp;omega)]
  simp only [evalList,List.foldl_map,List.foldl_cons]
  have t := initial_identity (law s) x (x a) (x u) (x v) w
  rw [n] at t
  exact t

theorem initial_col (hi : 4 ≤ i) (y a : Fin (i+1)) (w : Letters (i+1))
    (g : (y::a::w).Perm (Cubic.letters i)) :
    reading hi (0::a::y::w) * reading hi (y::a::0::w) = Plane.column _ (y::a::w) := by
  have n := g.length_eq.trans (Cubic.len i)
  rw [←at_atom hi g,reading,reading,reading,←map_mul,initial_pair _ _ _ _ (by simp at n;omega)]

theorem double_in (hi : 4 ≤ i) {p : Profile s i} {y : Fin (i+1)} {l : Letters (i+1)}
    (q : (y::l).Perm (Cubic.letters i)) (h : Plane.Double 0 y l (plan p)) :
    Plane.bundles l (plan p) ≤
      ((profile p).map (inspect hi p)).map
        ((Plane.recoverRoot h.right).comp (Plane.reindex q)) := by
  apply Plane.bundles_le
  intro v g
  have len := q.length_eq.trans (Cubic.len i)
  cases v with
  | nil =>
    have z := g.length_eq
    simp at len z;omega
  | cons a b =>
    let f := plan p
    have full : ((0 : Fin (i+1))::y::l).Perm (List.finRange (i+1)) := by
      rw [←Cubic.root];exact q.cons _
    have m : (f 0::a::f 0::b).Perm ((List.finRange (i+1)).map f) := by
      apply List.Perm.trans _ (full.map _)
      have u : f y=f 0 := h.same
      rw [List.map_cons,List.map_cons,u]
      exact ((List.Perm.swap _ _ _).cons _).trans ((g.cons _).cons _)
    have raw := read_in hi p _ m
    have orders : Plane.orders (List.finRange (i+1)) = Plane.orders (0::y::l) := by
      ext w;rw [Plane.order_iff,Plane.order_iff]
      exact ⟨fun k => k.trans full.symm,fun k => k.trans full⟩
    have eq : Plane.lifts (List.finRange (i+1)) f (f 0::a::f 0::b) =
        Plane.lifts (0::y::l) (plan p) (plan p 0::a::plan p 0::b) := by
      rw [Plane.lifts,orders];rfl
    change (∏ w ∈ Plane.lifts (List.finRange (i+1)) f (f 0::a::f 0::b), reading hi w) ∈ _ at raw
    rw [eq,h.prefix] at raw
    refine ⟨_,raw,?_⟩
    rw [map_prod,Plane.bundle]
    apply prod_congr rfl
    intro v hv
    obtain ⟨k,e⟩ := Plane.lifts_iff.mp hv
    obtain ⟨r,t,rfl,_⟩ := List.map_eq_cons_iff.mp e
    rw [MonoidHom.comp_apply]
    change Plane.recoverRoot h.right (Plane.reindex q
      (reading hi (0::r::y::t) * reading hi (y::r::0::t))) = _
    rw [initial_col hi y r t ((k.cons y).trans q)]
    exact Plane.recoverRoot_col h.right k

end
end Br4.Polar
