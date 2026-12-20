import DetectCap
import TripleRecovery

/-! For the last triple use one occurrence at the beginning and
the other two at the end. All six orders are needed. -/
namespace Br4.Plane
open Finset Subgroup
noncomputable section
variable {I J : Type} [DecidableEq I] [DecidableEq J] {x y z : I} {l w : List I} {f : I → J}
set_option maxHeartbeats 1300000

def outer (l : List I) (u : Trio I) := u.1 :: l ++ [u.2.1,u.2.2]
def outsideWord (l : List I) (x : I) (f : I → J) := f x :: l.map f ++ [f x,f x]

omit [DecidableEq I] in
lemma outer_perm (w : List I) (i j k : I) :
    (i::w++[j,k]).Perm (i::j::k::w) :=
  (List.perm_append_comm (l₁:=w) (l₂:=[j,k])).cons _

lemma Three.outer_mem (h : Three x y z l f) {u : Trio I} (hu : u ∈ six x y z) :
    outer l u ∈ lifts (x::y::z::l) f (outsideWord l x f) := by
  obtain ⟨i,j,k⟩ := u
  have p := six_perm hu
  have eq (d : I) (hd : d ∈ [i,j,k]) : f d = f x := by
    have v := p.mem_iff.mp hd
    simp at v
    rcases v with rfl|rfl|rfl
    · rfl
    · exact h.second
    · exact h.third
  exact lifts_iff.mpr ⟨(outer_perm l i j k).trans (p.append_right l),
    by simp [outer,outsideWord,eq i (by simp),eq j (by simp),eq k (by simp)]⟩

lemma Three.outer_all (h : Three x y z l f) (nd : (l.map f).Nodup)
    (m : w ∈ lifts (x::y::z::l) f (outsideWord l x f)) :
    ∃ u ∈ six x y z, outer l u=w := by
  obtain ⟨q,e⟩ := lifts_iff.mp m
  rw [outsideWord,List.cons_append] at e
  obtain ⟨i,v,rfl,hi,hv⟩ := List.map_eq_cons_iff.mp e
  obtain ⟨r,v,rfl,hr,hv⟩ := List.map_eq_append_iff.mp hv
  obtain ⟨j,v,rfl,hj,hv⟩ := List.map_eq_cons_iff.mp hv
  obtain ⟨k,rfl,hk⟩ := List.map_eq_singleton_iff.mp hv
  have p := (outer_perm _ _ _ _).symm.trans q
  have eq (d : I) (hd : d ∈ i::j::k::r) (ed : f d=f x) : d=x ∨ d=y ∨ d=z := by
    have e := p.mem_iff.mp hd
    simp only [List.mem_cons] at e
    exact e.imp_right (fun g => g.imp_right (fun v => v.resolve_right
      (fun u => h.absent (List.mem_map.mpr ⟨d,u,ed⟩))))
  have mi := eq i (by simp) hi
  have mj := eq j (by simp) hj
  have mk := eq k (by simp) hk
  have good := p.nodup_iff.mpr h.nd
  have ok : (i,j,k) ∈ six x y z := by
    simp only [List.nodup_cons,List.mem_cons,not_or] at good
    simp only [six,mem_insert,mem_singleton,Prod.mk.injEq]
    grind
  have src := (((six_perm ok).symm.append_right r).trans p).cons_inv.cons_inv.cons_inv
  have g : r = l := map_unique nd src (.refl l) hr
  subst r
  exact ⟨(i,j,k),ok,rfl⟩

lemma Three.outside (h : Three x y z l f) (nd : (l.map f).Nodup) :
    bundle (x::y::z::l) f (outsideWord l x f) = ∏ u ∈ six x y z, column _ (outer l u) := by
  symm
  apply prod_bij (fun u _ => outer l u)
  · exact fun _ hu => h.outer_mem hu
  · rintro ⟨i,j,k⟩ _ ⟨r,s,t⟩ _ eq
    simp [outer] at eq
    simp [eq]
  · intro w m
    obtain ⟨u,g,e⟩ := h.outer_all nd m
    exact ⟨u,g,e⟩
  · intros;rfl

omit [DecidableEq J] in
lemma Three.contract_six (h : Three x y z l f) (P : Panel l) (c : Paint) (line : c none=Tone.axis) :
    (∑ u ∈ six x y z, actAt (h.grow P) (outer l u) c) =
      if bracket (c (axisSplit P).first) (c (axisSplit P).second) = Tone.axis then
        closeAt P.val l (c ∘ (axisSplit P).relabel) else 0 := by
  have xy := h.fresh.diff
  have zx := h.fresh.apart _ (List.Subset.refl _) z List.mem_cons_self
  have xz := zx.1.symm
  have yz := zx.2.symm
  have c1 : (x,y,z) ∉ ({(x,z,y),(y,x,z),(y,z,x),(z,x,y),(z,y,x)} : Finset (Trio I)) := by simp [xy,xz,yz]
  have c2 : (x,z,y) ∉ ({(y,x,z),(y,z,x),(z,x,y),(z,y,x)} : Finset (Trio I)) := by simp [xy,xz]
  have c3 : (y,x,z) ∉ ({(y,z,x),(z,x,y),(z,y,x)} : Finset (Trio I)) := by simp [xz,yz]
  have c4 : (y,z,x) ∉ ({(z,x,y),(z,y,x)} : Finset (Trio I)) := by simp [yz]
  have c5 : (z,x,y) ∉ ({(z,y,x)} : Finset (Trio I)) := by simp [xy]
  rw [six,sum_insert c1,sum_insert c2,sum_insert c3,sum_insert c4,sum_insert c5,sum_singleton]
  simp only [actAt,outer,List.map_append,List.map_cons,List.map_nil,←List.map_map,Function.comp_apply,
    h.xval,h.yval,h.zval,h.old P (List.Subset.refl l),line]
  simp only [List.map_map]
  exact resolve_six _ _ _ _ _

theorem Three.recover_outer (h : Three x y z l f) (nd : (l.map f).Nodup) :
    h.recover (bundle (x::y::z::l) f (outsideWord l x f)) = closedColumn l := by
  rw [h.outside nd]
  funext P
  change (∏ u ∈ six x y z, column (x::y::z::l) (outer l u)) (h.panel P) = _
  rw [Finset.prod_apply]
  simp only [column,←ofAdd_sum]
  apply congrArg Multiplicative.ofAdd
  let R := h.grow P
  let G := fun u c => if u=Tone.axis then closeAt P.val l c else 0
  have dep : Depends (rest P.val l) (G Tone.axis) := by simpa [G] using close_dep P.val l
  have id := (axisSplit P).recovery G dep (fun _ => if_neg (by decide))
  change (∑ u ∈ six x y z, ∑ r ∈ R.vars.powerset, actAt R (outer l u) (color r)) =
    total P.val.vars (closeAt P.val l)
  rw [sum_comm]
  refine Eq.trans ?_ (id.trans ?_)
  · exact sum_congr rfl (fun i _ => h.contract_six P (color i) rfl)
  · simp [total,G]

theorem Three.bonus (h : Three x y z l f) (nd : (l.map f).Nodup)
    (big : 2 ≤ l.length) (even : (l.length+1)%2=0) :
    2^(b (l.length+1)+1) ≤ Nat.card (bundles (x::y::z::l) f) := by
  let A := bundles (x::y::z::l) f
  haveI := finite_im A h.recover
  have p : Fresh x y l :=
    ⟨h.fresh.diff,fun k => h.fresh.left (by simp [k]),fun k => h.fresh.right (by simp [k]),
      (List.nodup_cons.mp h.fresh.nd).2⟩
  have strict : span l < A.map h.recover := by
    refine lt_of_le_not_ge ?_ ?_
    · rw [←distinct_bundles nd]
      apply bundles_le
      intro v hv
      cases v with
      | nil => have e := hv.length_eq;simp at e;omega
      | cons a b =>
        have s : (f x::a::f x::f x::b).Perm ((x::y::z::l).map f) := by
          simp only [List.map_cons,h.second,h.third]
          exact (around_perm _ _ _ _ _).trans (((hv.cons _).cons _).cons _)
        exact ⟨_,in_bundle s,h.read a b⟩
    · intro sub
      have k := (lifts_iff.mp (h.outer_mem (u:=(x,y,z)) (by simp [six]))).1
      have v := (lifts_iff.mp (h.outer_mem (u:=(x,y,z)) (by simp [six]))).2
      have ord := k.map f
      rw [v] at ord
      exact p.outside_span big even (sub ⟨_,in_bundle ord,h.recover_outer nd⟩)
  rw [pow_succ]
  exact (Nat.mul_le_mul_right 2 (span_lower l p.nd)).trans
    ((proper_double strict).trans (Nat.le_of_dvd Nat.card_pos (card_map_dvd A _)))

end
end Br4.Plane
