import DoubleFiber

/-! A triple occupies the first, third and fourth actor positions.
The second actor may itself belong to an arbitrary block. -/
namespace Br4.Plane
open Finset
noncomputable section
variable {I J : Type} [DecidableEq I] [DecidableEq J] {x y z : I} {l w : List I}
  {f : I → J} {a : J} {b : List J}
set_option maxHeartbeats 1000000

structure Three (x y z : I) (l : List I) (f : I → J) : Prop where
  nd : (x::y::z::l).Nodup
  second : f y=f x
  third : f z=f x
  absent : f x ∉ l.map f

abbrev Trio (I : Type) := I × I × I
def six (x y z : I) : Finset (Trio I) :=
  {(x,y,z),(x,z,y),(y,x,z),(y,z,x),(z,x,y),(z,y,x)}

def around : List I → Trio I → List I
  | [],_ => []
  | a::s,(i,j,k) => i::a::j::k::s

omit [DecidableEq I] in
lemma around_perm (r : I) (s : List I) (i j k : I) :
    (i::r::j::k::s).Perm (i::j::k::r::s) :=
  (List.perm_middle (l₁:=[j,k])).symm.cons _

lemma six_perm {i j k : I} (h : (i,j,k) ∈ six x y z) : [i,j,k].Perm [x,y,z] := by
  simp only [six,mem_insert,mem_singleton,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact .refl _
  · exact (.cons _ (.swap _ _ _))
  · exact .swap _ _ _
  · exact List.perm_append_singleton _ [i,j]
  · exact (List.perm_append_singleton _ [j,k]).symm
  · exact (List.Perm.swap _ _ _).trans (List.perm_append_singleton _ [j,i])

lemma Three.to_long (h : Three x y z l f)
    (m : w ∈ lifts l f (a::b)) {u : Trio I} (hu : u ∈ six x y z) :
    around w u ∈ lifts (x::y::z::l) f (f x::a::f x::f x::b) := by
  obtain ⟨q,e⟩ := lifts_iff.mp m
  obtain ⟨r,s,rfl,hr,hs⟩ := List.map_eq_cons_iff.mp e
  obtain ⟨i,j,k⟩ := u
  have p := six_perm hu
  have eq (d : I) (hd : d ∈ [i,j,k]) : f d = f x := by
    have v := p.mem_iff.mp hd
    simp at v
    rcases v with rfl|rfl|rfl
    · rfl
    · exact h.second
    · exact h.third
  refine lifts_iff.mpr ⟨(around_perm _ _ _ _ _).trans (p.append q),?_⟩
  simp [around,eq i (by simp),eq j (by simp),eq k (by simp),hr,hs]

lemma Three.from_long (h : Three x y z l f)
    (m : w ∈ lifts (x::y::z::l) f (f x::a::f x::f x::b)) :
    ∃ v ∈ lifts l f (a::b), ∃ u ∈ six x y z, around v u = w := by
  obtain ⟨q,e⟩ := lifts_iff.mp m
  obtain ⟨i,v,rfl,hi,hv⟩ := List.map_eq_cons_iff.mp e
  obtain ⟨r,v,rfl,hr,hv⟩ := List.map_eq_cons_iff.mp hv
  obtain ⟨j,v,rfl,hj,hv⟩ := List.map_eq_cons_iff.mp hv
  obtain ⟨k,s,rfl,hk,hs⟩ := List.map_eq_cons_iff.mp hv
  have p := (around_perm _ _ _ _ _).symm.trans q
  have eq (d : I) (hd : d ∈ i::j::k::r::s) (ed : f d=f x) : d=x ∨ d=y ∨ d=z := by
    have e := p.mem_iff.mp hd
    simp only [List.mem_cons] at e
    exact e.imp_right (fun g => g.imp_right (fun v => v.resolve_right
      (fun u => h.absent (List.mem_map.mpr ⟨d,u,ed⟩))))
  have mi := eq i (by simp) hi
  have mj := eq j (by simp) hj
  have mk := eq k (by simp) hk
  have nd := p.nodup_iff.mpr h.nd
  have ok : (i,j,k) ∈ six x y z := by
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    simp only [six,mem_insert,mem_singleton,Prod.mk.injEq]
    grind
  have src := (((six_perm ok).symm.append_right (r::s)).trans p).cons_inv.cons_inv.cons_inv
  exact ⟨r::s,lifts_iff.mpr ⟨src,by simp [hr,hs]⟩,(i,j,k),ok,rfl⟩

lemma Three.expand (h : Three x y z l f) (a : J) (b : List J) :
    bundle (x::y::z::l) f (f x::a::f x::f x::b) =
    ∏ w ∈ lifts l f (a::b), ∏ u ∈ six x y z, column _ (around w u) := by
  let g := fun t : List I × Trio I => column (x::y::z::l) (around t.1 t.2)
  refine Eq.trans ?_ (prod_product (lifts l f (a::b)) (six x y z) g)
  symm
  apply prod_bij (fun u _ => around u.1 u.2)
  · intro v hv;exact h.to_long (mem_product.mp hv).1 (mem_product.mp hv).2
  · rintro ⟨v,i,j,k⟩ mv ⟨w,d,e,g⟩ mw eq
    obtain ⟨_,_,rfl,_⟩ := List.map_eq_cons_iff.mp (lifts_iff.mp (mem_product.mp mv).1).2
    obtain ⟨_,_,rfl,_⟩ := List.map_eq_cons_iff.mp (lifts_iff.mp (mem_product.mp mw).1).2
    simp [around] at eq
    simp [eq]
  · intro w hw
    obtain ⟨v,m,u,n,e⟩ := h.from_long hw
    exact ⟨(v,u),mem_product.mpr ⟨m,n⟩,e⟩
  · intros;rfl

end
end Br4.Plane
