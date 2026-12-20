import Bundles

/-! The fiber of a word with an adjacent double is obtained from
the shortened fiber by insertion in the two possible orders. -/
namespace Br4.Plane
open Finset Subgroup
noncomputable section
variable {I J : Type} [DecidableEq I] [DecidableEq J] {x y : I} {l w r : List I}
  {f : I → J} {a b : List J}
set_option maxHeartbeats 1000000

structure Double (x y : I) (l : List I) (f : I → J) : Prop extends Fresh x y l where
  same : f y = f x
  absent : f x ∉ l.map f

def doubleAt (n : ℕ) (x y : I) (w : List I) (u : Bool) :=
  w.take n ++ if u then x::y::w.drop (n+1) else y::x::w.drop (n+1)

omit [DecidableEq I] [DecidableEq J] in
lemma double_here (x y : I) (s t : List I) (u : Bool) :
    doubleAt s.length x y (s++x::t) u = s ++ if u then x::y::t else y::x::t := by
  simp [doubleAt,List.drop_append,List.drop_eq_nil_of_le]

lemma Double.short (h : Double x y l f) (m : w ∈ lifts (x::l) f (a++f x::b)) :
    ∃ s t, w=s++x::t ∧ (s++t).Perm l ∧ s.map f=a ∧ t.map f=b := by
  obtain ⟨q,e⟩ := lifts_iff.mp m
  obtain ⟨s,r,rfl,es,er⟩ := List.map_eq_append_iff.mp e
  obtain ⟨i,t,rfl,ei,et⟩ := List.map_eq_cons_iff.mp er
  have hit := q.mem_iff.mp (show i ∈ s++i::t by simp)
  have ix : i=x := (List.mem_cons.mp hit).resolve_right
    (fun p => h.absent (List.mem_map.mpr ⟨i,p,ei⟩))
  subst i
  exact ⟨s,t,rfl,(List.perm_middle.symm.trans q).cons_inv,es,et⟩

lemma Double.to_long (h : Double x y l f) (m : w ∈ lifts (x::l) f (a++f x::b)) (u : Bool) :
    doubleAt a.length x y w u ∈ lifts (x::y::l) f (a++f x::f x::b) := by
  obtain ⟨s,t,rfl,q,rfl,rfl⟩ := h.short m
  rw [List.length_map,double_here,lifts_iff]
  cases u
  · exact ⟨(insert_pair y x q).trans (.swap _ _ _),by simp [h.same]⟩
  · exact ⟨insert_pair x y q,by simp [h.same]⟩

lemma Double.from_long (h : Double x y l f) (m : w ∈ lifts (x::y::l) f (a++f x::f x::b)) :
    ∃ r ∈ lifts (x::l) f (a++f x::b), ∃ u, doubleAt a.length x y r u = w := by
  obtain ⟨q,e⟩ := lifts_iff.mp m
  obtain ⟨s,r,rfl,es,er⟩ := List.map_eq_append_iff.mp e
  obtain ⟨i,r,rfl,ei,er⟩ := List.map_eq_cons_iff.mp er
  obtain ⟨j,t,rfl,ej,et⟩ := List.map_eq_cons_iff.mp er
  have cut := (insert_pair i j (List.Perm.refl (s++t))).symm.trans q
  have one (k : I) (mk : k ∈ i::j::(s++t)) (ek : f k=f x) : k=x ∨ k=y := by
    have hit := cut.mem_iff.mp mk
    simp only [List.mem_cons] at hit
    exact hit.imp_right (fun g => g.resolve_right (fun p => h.absent (List.mem_map.mpr ⟨_,p,ek⟩)))
  have ne : i ≠ j := fun eq => (List.nodup_cons.mp (cut.nodup_iff.mpr h.toFresh.full)).1 (by simp [eq])
  have k := one i (by simp) ei
  have z := one j (by simp) ej
  have pr : (i=x ∧ j=y) ∨ (i=y ∧ j=x) := by grind
  have g : (s++t).Perm l := by
    rcases pr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact cut.cons_inv.cons_inv
    · exact (cut.trans (.swap _ _ _)).cons_inv.cons_inv
  refine ⟨s++x::t,lifts_iff.mpr ⟨List.perm_middle.trans (g.cons _),by simp [es,et]⟩,?_⟩
  rw [←es,List.length_map]
  rcases pr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨true,double_here _ _ _ _ _⟩
  · exact ⟨false,double_here _ _ _ _ _⟩

lemma Double.distinct (h : Double x y l f) (m : w ∈ lifts (x::l) f (a++f x::b))
    (n : r ∈ lifts (x::l) f (a++f x::b)) (u v : Bool)
    (e : doubleAt a.length x y w u = doubleAt a.length x y r v) :
    w=r ∧ u=v := by
  obtain ⟨s,t,rfl,_,rfl,rfl⟩ := h.short m
  obtain ⟨i,j,rfl,_,ei,_⟩ := h.short n
  have len : s.length=i.length := by simpa using congrArg List.length ei.symm
  rw [List.length_map,double_here,len,double_here] at e
  have es := List.append_inj_left e len
  subst i
  have ne := h.diff
  cases u <;> cases v <;> simp [ne,ne.symm] at e ⊢ <;> exact e

lemma Double.expand (h : Double x y l f) (a b : List J) :
    bundle (x::y::l) f (a++f x::f x::b) =
      ∏ w ∈ lifts (x::l) f (a++f x::b), ∏ u : Bool, column _ (doubleAt a.length x y w u) := by
  let S := lifts (x::l) f (a++f x::b)
  let g := fun z : List I × Bool => column (x::y::l) (doubleAt a.length x y z.1 z.2)
  refine Eq.trans ?_ (prod_product S univ g)
  symm
  apply prod_bij (fun z _ => doubleAt a.length x y z.1 z.2)
  · intro z hz;exact h.to_long (mem_product.mp hz).1 _
  · intro z hz v hv e
    obtain ⟨p,r⟩ := h.distinct (mem_product.mp hz).1 (mem_product.mp hv).1 _ _ e
    exact Prod.ext p r
  · intro w hw
    obtain ⟨r,m,u,e⟩ := h.from_long hw
    exact ⟨(r,u),mem_product.mpr ⟨m,mem_univ _⟩,e⟩
  · intros;rfl

end
end Br4.Plane
