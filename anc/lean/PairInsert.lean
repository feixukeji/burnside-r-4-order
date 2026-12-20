import ListPairs

/-! Slot x is replaced by the consecutive list x,y. The added actor y
is fresh and l is the source alphabet. -/
namespace Br4.LV
open Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {x y a : I} {l w s t : List I} {u : V I}
set_option maxHeartbeats 900000

structure Insertion (x y : I) (l : List I) : Prop where
  nd : l.Nodup
  old : x ∈ l
  fresh : y ∉ l

def block (x y : I) (i : I) := if i=x then [x,y] else [i]
def expand (x y : I) (w : List I) := w.flatMap (block x y)
def j (x y : I) := sub (block x y)
def phi (x y : I) := (diff x y).comp (j x y)

lemma j_wt (x y : I) (w : List I) : j x y (wt w) = wt (expand x y w) := sub_wt ..
lemma phi_wt (x y : I) (w : List I) : phi x y (wt w) = diff x y (wt (expand x y w)) := by
  rw [phi,LinearMap.comp_apply,j_wt]

lemma expand_append (x y : I) (s t : List I) :
    expand x y (s++t) = expand x y s ++ expand x y t := List.flatMap_append

lemma expand_cons (x y : I) (w : List I) :
    expand x y (x::w) = x::y::expand x y w := by simp [expand,block]

lemma expand_other (y : I) (w : List I) (h : a≠x) :
    expand x y (a::w) = a::expand x y w := by simp [expand,block,h]

lemma expand_id (y : I) (h : x ∉ w) : expand x y w = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.mem_cons,not_or] at h
    rw [expand_other _ _ (Ne.symm h.1),ih h.2]

lemma expand_nil (x y : I) (l : List I) : (expand x y l).isEmpty = l.isEmpty := by
  cases l with
  | nil => rfl
  | cons a l =>
    by_cases h : a=x
    · subst a;rw [expand_cons];rfl
    rw [expand_other _ _ h];rfl

lemma insert_cut (a : I) {l w : List I} (q : w.Perm l) (m : a ∈ l) :
    ∃ s t, w=s++a::t ∧ (s++t).Perm (l.erase a) := by
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp (q.mem_iff.mpr m)
  exact ⟨s,t,rfl,(List.cons_perm_iff_perm_erase.mp (List.perm_middle.symm.trans q)).2⟩

omit [DecidableEq I] in
lemma Insertion.ne (h : Insertion x y l) : x≠y := fun eq => h.fresh (eq ▸ h.old)
omit [DecidableEq I] in
lemma Insertion.pair (h : Insertion x y l) : Pair x y (y::l) :=
  ⟨List.nodup_cons.mpr ⟨h.fresh,h.nd⟩,List.mem_cons_of_mem _ h.old,List.mem_cons_self,h.ne⟩

omit [DecidableEq I] in
lemma Insertion.order (h : Insertion x y l) (q : w.Perm l) : Insertion x y w :=
  ⟨q.nodup_iff.mpr h.nd,q.mem_iff.mpr h.old,mt q.mem_iff.mp h.fresh⟩

omit [DecidableEq I] in
lemma Insertion.avoids (h : Insertion x y l) (q : (s++x::t).Perm l) :
    x ∉ s ∧ x ∉ t ∧ y ∉ s ∧ y ∉ t := by
  have m := (List.perm_middle.symm.trans q).nodup_iff.mpr h.nd
  have n := mt q.mem_iff.mp h.fresh
  simp only [List.nodup_cons,List.mem_append,List.mem_cons,not_or] at m n
  exact ⟨m.1.1,m.1.2,n.1,n.2.2⟩

lemma Insertion.expand_at (h : Insertion x y l) (q : (s++x::t).Perm l) :
    expand x y (s++x::t) = s++x::y::t := by
  have m := h.avoids q
  rw [expand_append,expand_cons,expand_id _ m.1,expand_id _ m.2.1]

lemma Insertion.target (h : Insertion x y l) (q : w.Perm l) :
    (expand x y w).Perm (y::l) := by
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp (q.mem_iff.mpr h.old)
  rw [h.expand_at q]
  simpa using (List.perm_middle (l₁:=s++[x]) (l₂:=t) (a:=y) |>.trans
    ((show (s++[x]++t).Perm l by simpa using q).cons _))

lemma Insertion.j_adj (h : Insertion x y l) (m : u ∈ words l) :
    j x y u ∈ adj x y (y::l) := by
  apply maps_to m
  intro w q
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp (q.mem_iff.mpr h.old)
  have g := h.target q
  rw [h.expand_at q] at g
  rw [j_wt,h.expand_at q]
  exact subset_span ⟨s,t,g,rfl⟩

lemma Insertion.j_range (h : Insertion x y l) : (words l).map (j x y) = adj x y (y::l) := by
  refine le_antisymm (map_le_iff_le_comap.mpr fun _ m => h.j_adj m) (adj_le ?_)
  intro s t q
  have g : (s++x::t).Perm l := by
    have b : (x::y::(s++t)).Perm (y::l) :=
      ((List.perm_middle.cons x).symm.trans List.perm_middle.symm).trans q
    exact List.perm_middle.trans (((List.Perm.swap _ _ _).trans b).cons_inv)
  exact ⟨_,atom g,by rw [j_wt,h.expand_at g]⟩

lemma Insertion.phi_range (h : Insertion x y l) : (words l).map (phi x y) = splitSpace x y (y::l) := by
  rw [phi,Submodule.map_comp,h.j_range];rfl

lemma Insertion.phi_at (h : Insertion x y l) (q : (s++x::t).Perm l) :
    phi x y (wt (s++x::t)) = wt (s++x::y::t)+wt (s++y::x::t) := by
  obtain ⟨a,b,c,d⟩ := h.avoids q
  have eq (v : List I) (e : x ∉ v) (f : y ∉ v) : v.map (Equiv.swap x y) = v :=
    Block.Apart.fixed (fun _ hi => ⟨fun z => e (z ▸ hi),fun z => f (z ▸ hi)⟩)
  rw [phi_wt,h.expand_at q,diff_wt,List.map_append,List.map_cons,List.map_cons,eq _ a c,eq _ b d,
      Equiv.swap_apply_left,Equiv.swap_apply_right]

end
end Br4.LV
