import PlaneBoundary

namespace Br4.Plane
open Tone Finset
variable {s : Env} {p q l t : Seq} {x y a b : Token} {n : ℕ}
set_option maxHeartbeats 1100000

lemma move_two (p q : Seq) (a b : Token) :
    (p++a::b::q).Perm (a::b::(p++q)) :=
  List.perm_middle.trans (List.perm_middle.cons a)

def Shorter (n : ℕ) :=
  ∀ (s : Env) (x y : Token) (l : Seq), l.length<n → Good s (x::y::l) → value s x y l = 0

lemma adj (ih : Shorter n) (len : (p++a::b::q).length=n)
    (h : Good s (x::y::(p++a::b::q))) :
    value s x y (p++a::b::q) = value s x y (p++b::a::q) := by
  let G := fun u (c : Paint) => law (c x) (c y) (p.map c ++ u::q.map c)
  let l := x::y::(p++q)
  have g : Good s (a::b::l) := h.perm (move_two (x::y::p) q a b).symm
  have dep : Depends l (G axis) := by
    intro f k same
    have r : p.map f=p.map k := List.map_congr_left (fun j hj => same j (by simp [l,hj]))
    have t : q.map f=q.map k := List.map_congr_left (fun j hj => same j (by simp [l,hj]))
    unfold G
    rw [same x (by simp [l]),same y (by simp [l]),r,t]
  have dead (c : Paint) : G zero c = 0 := (exchange (c x) (c y) (p.map c)).dead _
  have shorter : Reduced l G := by
    intro v ρ i good
    have k : Good v (ρ x::ρ y::(p.map ρ++i::q.map ρ)) := by
      simp only [l,List.map_cons,List.map_append] at good
      exact good.perm (List.perm_middle (l₁:=ρ x::ρ y::p.map ρ))
    have z := ih v _ _ _ (by simp at len ⊢;omega) k
    simpa only [value,total,raw,G,List.map_append,List.map_cons,List.map_map,Function.comp_def] using z
  have z := contract dep dead shorter g
  have eq : value s x y (p++a::b::q) + value s x y (p++b::a::q) = 0 := by
    rw [value,value,←total_add]
    refine Eq.trans ?_ z
    apply sum_congr rfl
    intro u _
    simp only [raw,List.map_append,List.map_cons]
    exact (exchange _ _ _).flip _ _ _
  exact add_right_cancel (eq.trans (CharTwo.add_self_eq_zero _).symm)

lemma reorder (ih : Shorter n) (r : l.Perm t) (p : Seq) (len : (p++l).length=n)
    (h : Good s (x::y::(p++l))) : value s x y (p++l) = value s x y (p++t) := by
  induction r generalizing p with
  | nil => rfl
  | cons i r hr =>
    simpa using hr (p++[i]) (by simpa using len) (by simpa using h)
  | swap i j l => exact adj ih len h
  | trans r _ hr ht =>
    refine (hr p len h).trans (ht p ?_ (h.perm ((((r.symm.append_left p).cons y).cons x))))
    rw [←(r.append_left p).length_eq,len]

lemma drop_axis (s : Env) (x y : Token) (l : Seq) :
    value s x y (none::none::l) = value s x y (none::l) := by
  apply sum_congr rfl
  intro u _
  exact (exchange (color u x) (color u y) []).idem (l.map (color u))

lemma erase_active {a : Mark} (h : Good s (some a::some (mate a)::l)) :
    Good (s.erase a.1) l := by
  refine { h.remove_pair with active := ?_, fixed := fun a => h.fixed (mem_erase.mp a).2 }
  intro j hj ne
  refine mem_erase.mpr ⟨?_,h.remove_pair.active j hj ne⟩
  intro p
  rcases same_id p with g|g
  · exact h.fresh (List.mem_cons_of_mem _ (g ▸ hj))
  · exact h.fresh₂ (g ▸ hj)

lemma two_choices (a : Mark) (_j : a.1 ∈ s) (u : Env) (out : a.1 ∉ u)
    (f : W → F) (h : Local f) (r : W) :
    f (color u (some a)::color u (some (mate a))::r) +
    f (color (insert a.1 u) (some a)::color (insert a.1 u) (some (mate a))::r) =
    f (axis::r) := by
  have p : shade (insert a.1 u) a = !shade u a := by simp [shade,out]
  simp only [color_mark,shade_mate,p,Bool.not_not]
  rw [h.flip]
  cases shade u a <;> rfl

lemma drop_pair {a : Mark} (ha : a.1 ≠ 0)
    (h : Good s (x::y::some a::some (mate a)::l)) :
    value s x y (some a::some (mate a)::l) = value (s.erase a.1) x y (none::l) := by
  have g := h.perm (move_two [x,y] l (some a) (some (mate a))).symm
  have j := g.active a List.mem_cons_self ha
  rw [value,value,total,total,split_env j]
  apply sum_congr rfl
  intro u hu
  have z := absent_pair (v:=u) g
  have w : l.map (color (insert a.1 u)) = l.map (color u) :=
    List.map_congr_left (fun i hi => z i (by simp [hi]))
  simp only [raw,List.map_cons,w,z x (by simp),z y (by simp),color_axis]
  exact two_choices a j u (fun k => notMem_erase _ _ (mem_powerset.mp hu k))
    _ (exchange _ _ []) _

end Br4.Plane
