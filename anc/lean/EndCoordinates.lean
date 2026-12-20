import DoublePsi

/-! Compare the two end coefficients of an invisible sum of
disjoint interchange differences. Each equals L on the sum,
so they coincide and B is zero. -/
namespace Br4.LV
open Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {x y a b : I} {l s : List I} {v u : V I}
set_option maxHeartbeats 950000

omit [DecidableEq I] in
lemma Quad.order (_h : Quad a b x y l) :
    (l++x::y::[a,b]).Perm (a::b::x::y::l) := by
  have k := List.perm_append_comm (l₁:=l) (l₂:=[x,y,a,b])
  exact k.trans (order4 _ _ _ _ _)

lemma Quad.sym_match (h : Quad a b x y l) (u : V I) :
    Compare.M x y a b u=Compare.M a b x y u := by
  have z := h.remote
  obtain ⟨ax,ay,bx,by'⟩ := z
  have first : Compare.tint x y a b false=Compare.tint a b x y false := by
    funext i
    simp only [Compare.tint,Compare.tag,Function.comp_apply]
    split_ifs <;> first | rfl | grind
  have second : Compare.tint x y a b true=Plane.switch ∘ Compare.tint a b x y true := by
    funext i
    simp only [Compare.tint,Compare.tag,Function.comp_apply]
    split_ifs <;> first | rfl | grind
  have flip (r w) : (List.map Plane.switch w).foldl Plane.bracket (Plane.switch r) =
      Plane.switch (List.foldl Plane.bracket r w) := by
    have e (r j : Plane.Tone) : Plane.bracket (Plane.switch r) (Plane.switch j) =
        Plane.switch (Plane.bracket r j) := by cases r <;> cases j <;> rfl
    induction w generalizing r with
    | nil => rfl
    | cons j w ih => rw [List.map_cons,List.foldl_cons,List.foldl_cons,e,ih]
  have f (w : Plane.W) : Plane.comb .axis .axis (w.map Plane.switch)=Plane.comb .axis .axis w := by
    have e (i) : Plane.dot (Plane.switch i) .axis=Plane.dot i .axis := by cases i <;> rfl
    have c : Plane.switch .axis = .axis := rfl
    have v := flip .axis w
    rw [c] at v
    rw [Plane.comb,Plane.comb,v,e]
  apply LinearMap.congr_fun
  apply lin_ext
  intro w
  rw [Compare.M_read,Compare.M_read,first,second,←List.map_map,f]

lemma Quad.read_two (h : Quad a b x y l) (p : v ∈ words (a::b::x::y::l))
    (q : u ∈ words (a::b::x::y::l)) :
    Compare.B (l++x::y::[a,b]) (diff a b v+diff x y u)=ends a b v+ends x y u ∧
    Compare.L (l++x::y::[a,b]) (diff a b v+diff x y u)=Compare.M a b x y u := by
  have ord := h.order
  have k : (a::b::(l++[x,y])).Perm (a::b::x::y::l) :=
    ((List.perm_append_comm (l₁:=l) (l₂:=[x,y])).cons b).cons a
  have z : TwoNew a b (l++[x,y]) := ⟨k.nodup_iff.mpr h.nd⟩
  have g := Compare.low_read z ((words_perm k).ge p)
  simp only [List.append_assoc,List.cons_append,List.nil_append] at g
  have t := Compare.diff_order (s:=l) (x:=x) (y:=y) (t:=[a,b]) (ord.nodup_iff.mpr h.nd)
    ((words_perm ord).ge q)
  rw [map_add,map_add,g.1,g.2,t.1,t.2,zero_add]
  exact ⟨rfl,by simpa [Plane.wedge] using h.sym_match u⟩

lemma Quad.read_first (h : Quad a b x y l) (even : l.length%2=0)
    (p : v ∈ words (a::b::x::y::l)) (q : u ∈ words (a::b::x::y::l))
    (g : diff a b v + diff x y u ∈ Q (a::b::x::y::l)) :
    Compare.L (a::b::x::y::l) (diff a b v+diff x y u)=ends a b v := by
  rw [(Compare.on_Q h.nd g h.order).2,(h.read_two p q).2,h.end_to_match even p g]

theorem Quad.two_ends (h : Quad a b x y l) (even : l.length%2=0)
    (p : v ∈ words (a::b::x::y::l)) (q : u ∈ words (a::b::x::y::l))
    (g : diff a b v + diff x y u ∈ Q (a::b::x::y::l)) :
    Compare.L (a::b::x::y::l) (diff a b v+diff x y u)=ends a b v ∧
    ends a b v=ends x y u ∧ Compare.B (a::b::x::y::l) (diff a b v+diff x y u)=0 := by
  have z := order4 a b x y l
  have r := h.read_first even p q g
  have m : ends a b v=ends x y u := by
    rw [←r,(Compare.on_Q h.nd g z).2,add_comm]
    rw [add_comm] at g
    exact h.swap.read_first even ((words_perm z).ge q) ((words_perm z).ge p) ((Q_perm z).ge g)
  refine ⟨r,m,?_⟩
  rw [(Compare.on_Q h.nd g h.order).1,(h.read_two p q).1,m,two]

def Both (l : List I) :=
  ∀ a b x y, Pair a b l → Pair x y l → Remote a b x y →
    Q l ≤ Triples.spanTwo l a b x y

lemma read_zero {s : List I} (p : s.Perm l) (n : l.Nodup) (big : 3≤l.length)
    (g : v+u ∈ plus l) :
    Compare.B s v=Compare.B s u ∧ Compare.L s v=Compare.L s u := by
  have h := Compare.plus_zero (p.nodup_iff.mpr n) (by rw [p.length_eq];exact big)
    ((plus_perm p).ge g)
  rwa [map_add,map_add,add_zero_iff,add_zero_iff] at h

lemma Quad.decompose (h : Quad a b x y l) (even : l.length%2=0)
    (m : v ∈ Q (a::b::x::y::l)) (k : v ∈ Triples.spanTwo (a::b::x::y::l) a b x y) :
    ∃ u ∈ words (a::b::x::y::l), ∃ t ∈ words (a::b::x::y::l),
      v+(diff a b u + diff x y t) ∈ plus (a::b::x::y::l) ∧
      Compare.L (a::b::x::y::l) v=ends a b u ∧
      ends a b u=ends x y t ∧ Compare.B (a::b::x::y::l) v=0 := by
  obtain ⟨a₀,k₁,_,⟨t,ht,rfl⟩,rfl⟩ := mem_sup.mp k
  obtain ⟨f,hf,_,⟨u,hu,rfl⟩,rfl⟩ := mem_sup.mp k₁
  rw [_root_.add_assoc] at m ⊢
  have n := (Submodule.add_mem_iff_right _ (plus_Q h.nd hf)).mp m
  have b := h.two_ends even hu ht n
  have g := Compare.plus_zero h.nd (by simp) hf
  refine ⟨u,hu,t,ht,?_,?_,b.2.1,?_⟩
  · rw [_root_.add_assoc,two,add_zero];exact hf
  · rw [map_add,g.2,zero_add,b.1]
  · rw [map_add,g.1,zero_add,b.2.2]

end
end Br4.LV
