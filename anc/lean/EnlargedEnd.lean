import JoinRelations

/-! The end quotient in the enlarged presentation. Modulo interchange,
the common cubic is itself an adjacent insertion. This allows use of
the ordinary exterior calculation in both presentations. -/
namespace Br4.LV
open Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {x y : I} {l w s t : List I} {u : V I}
set_option maxHeartbeats 1000000

omit [DecidableEq I] in
lemma adj_perm (x y : I) (q : w.Perm l) : adj x y w = adj x y l := by
  have k {w l : List I} (g : w.Perm l) : adj x y w ≤ adj x y l :=
    adj_le (fun a b p => subset_span ⟨_,_,p.trans g,rfl⟩)
  exact le_antisymm (k q) (k q.symm)

lemma J_perm (x y : I) (q : w.Perm l) : J x y w = J x y l := by
  rw [J,J,S_perm _ _ q,adj_perm _ _ q]

lemma Pair.cubic_J (p : Pair x y l) {w : List I} (q : w.Perm l) :
    cubic w ∈ plus l ⊔ J x y l := by
  obtain ⟨r,e,h,g,n⟩ := p.expose
  have z : (y::x::r).Perm l := (List.Perm.swap _ _ _).trans e
  have k : Insertion x y (x::r) := ⟨List.nodup_cons.mpr ⟨h,n⟩,List.mem_cons_self,
    by simp [p.ne.symm,g]⟩
  have a := k.cubic (List.Perm.refl _)
  have b := k.j_adj (cubic_words _)
  have m : cubic (expand x y (x::r)) ∈ J x y (y::x::r) :=
    (aff_eq le_sup_left a).mp (mem_sup_right b)
  rw [J_perm _ _ z] at m
  exact (aff_eq le_sup_left (diff_mem' q ((k.target (.refl _)).trans z))).mpr (mem_sup_right m)

lemma Pair.rel_J (p : Pair x y l) : rel l ≤ plus l ⊔ J x y l :=
  rel_of_plus le_sup_left (p.cubic_J (.refl _))

abbrev Bit := Multiplicative F
def ends (x y : I) := applyTo (fun w => (EndTest.test x y w).toAdd)
lemma ends_wt (x y : I) (w : List I) : ends x y (wt w) = (EndTest.test x y w).toAdd :=
  app_wt ..

lemma read_row_sum (f : Test I) (s w t : List I) :
    f (row s w t) = ((Marks.shuffles w).map (fun z => f (wt (s++z++t)))).sum := by
  simp only [row,cubic,map_list_sum,List.map_map,Function.comp_def,frame_wt]

def reader {f : Test I} (n : l.Nodup) (h : rel l ≤ LinearMap.ker f) : Marks.E I Bit :=
  ⟨fun w => Multiplicative.ofAdd (trim l f w),by
    refine ⟨fun _ => by rw [←ofAdd_add,two,ofAdd_zero],?_,?_⟩
    · intro v hd
      dsimp only
      rw [trim,if_neg (fun q : v.Perm l => hd (q.nodup_iff.mpr n)),ofAdd_zero]
    intro a b c _
    apply Multiplicative.toAdd.injective
    change ((Marks.shuffles b).map (fun z => trim l f (a++z++c))).sum = 0
    by_cases q : (a++b++c).Perm l
    · have e := LinearMap.mem_ker.mp (h (row_mem q))
      rw [read_row_sum] at e
      refine Eq.trans (congrArg List.sum (List.map_congr_left ?_)) e
      intro v m
      exact if_pos ((((Marks.shuffle_perm m).append_left _).append_right _).trans q)
    · apply List.sum_eq_zero
      intro z hz
      obtain ⟨v,m,rfl⟩ := List.mem_map.mp hz
      exact if_neg (fun k => q
        ((((Marks.shuffle_perm m).symm.append_left a).append_right c).trans k))⟩

lemma Pair.gate (p : Pair x y l) {f : Test I} (h : rel l ≤ LinearMap.ker f)
    (k : K x y l ≤ LinearMap.ker f) : Block.Gate x y (reader p.nd h) := by
  constructor
  · intro w
    exact congrArg Multiplicative.ofAdd
      (p.invariant (show S x y l ≤ _ from le_trans (le_trans le_sup_left le_sup_left) k) w)
  · intro s t
    change Multiplicative.ofAdd (trim l f _) = 1
    rw [trim]
    split
    · rename_i m
      have e := LinearMap.mem_ker.mp (k (mem_sup_left (mem_sup_right
        (show wt _ ∈ adj x y l from subset_span ⟨s,t,m,rfl⟩))))
      rw [e,ofAdd_zero]
    · rfl
  · intro s z t
    change Multiplicative.ofAdd (trim l f _) = 1
    rw [trim]
    split
    · rename_i m
      have e := LinearMap.mem_ker.mp (k (mem_sup_right
        (show wt _ ∈ separated x y l from subset_span ⟨s,z,t,m,rfl⟩)))
      rw [e,ofAdd_zero]
    · rfl

omit [DecidableEq I] in
lemma Pair.end_order (_p : Pair x y l) (q : (x::y::w).Perm l) :
    (x::w++[y]).Perm l :=
  ((List.perm_append_singleton _ _).cons _).trans q

theorem Pair.end_decomp (p : Pair x y l) (q : (x::y::w).Perm l) (m : u ∈ words l) :
    u + ends x y u • wt (x::w++[y]) ∈ plus l ⊔ K x y l := by
  apply separation
  intro f g
  have k : K x y l ≤ LinearMap.ker f := le_trans le_sup_right g
  have h : rel l ≤ LinearMap.ker f :=
    p.rel_J.trans (sup_le (le_trans le_sup_left g) (le_trans le_sup_left k))
  have e : f u = ends x y u * f (wt (x::w++[y])) := by
    let b := (LinearMap.mulRight F (f (wt (x::w++[y])))).comp (ends x y)
    refine eq_on (f:=f) (g:=b) m ?_
    intro a ha
    have d := p.order ha
    have c := EndTest.classify (p.gate h k) d.nd d.left d.right p.ne w (q.trans ha.symm)
    change Multiplicative.ofAdd (trim l f a) = if _ then _ else Multiplicative.ofAdd
      (trim l f (x::w++[y])) at c
    rw [trim,if_pos ha,trim,if_pos (p.end_order q)] at c
    change f (wt a) = ends x y (wt a) * _
    rw [ends_wt]
    rcases cases₂ (EndTest.test x y a).toAdd with z|z
    · have eq : EndTest.test x y a = 1 := Multiplicative.toAdd.injective z
      rw [if_pos eq] at c
      rw [z,zero_mul];exact Multiplicative.ofAdd.injective c
    · have ne : EndTest.test x y a ≠ 1 := by intro t;rw [t,toAdd_one] at z;exact zero_ne_one z
      rw [if_neg ne] at c
      rw [z,one_mul];exact Multiplicative.ofAdd.injective c
  rw [map_add,map_smul,smul_eq_mul,e,two]

end
end Br4.LV
