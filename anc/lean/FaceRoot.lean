import MarkRetention
import Filtration

/-! The one-mark quotient from OneMark, with an arbitrary number of
generators. The entire correction has a lift in the next arity. -/
namespace Br4.Face.Root
open Burnside Subgroup Finset
variable {r : ℕ} [NeZero r]
set_option maxHeartbeats 1100000
abbrev root : B r := x 0
def dbl : B (r+1) →* B r := lift (law r) (Fin.cases root x)
lemma dbl_zero : dbl (x 0) = (root : B r) := by rw [dbl,lift_x];rfl
lemma dbl_succ (j : Fin r) : dbl (x j.succ) = x j := by rw [dbl,lift_x];rfl

def liftable (s : Finset (Fin r)) (z : B r) :=
  ∃ u : B (r+1), dbl u = z ∧ Br4.erase (r+1) 0 u = 1 ∧ Br4.erase (r+1) (0:Fin r).succ.val u = 1 ∧
    ∀ i ∈ s, Br4.erase (r+1) i.succ.val u = 1

def thick (s : Finset (Fin r)) (z : B r) :=
  (s = {0} ∧ z = root^2) ∨ z ∈ L (B r) (s.card+1) ∨ liftable s z

def atom (U : (Finset (Fin r))) : Set (B r) :=
  {z | ∃ s : (Finset (Fin r)), U ⊆ s ∧ Marks.Exact s z ∧ thick s z}
def bad (U : (Finset (Fin r))) := closure (atom U)

omit [NeZero r] in
lemma normal_from_letters (s : Set (B r))
    (h : ∀ z ∈ s, ∀ j, bracket z (x j) ∈ closure s) : (closure s).Normal where
  conj_mem z hz b := by
    let H := closure s
    let p := fun g : (B r) => ∀ t ∈ H, g⁻¹*t*g ∈ H
    have fix (j : Fin r) : p (x j) := by
      let c := (MulAut.conj (x j)⁻¹).toMonoidHom
      have sub : H ≤ H.comap c := by
        apply (closure_le _).mpr
        intro t ht
        have u : c t = t * bracket t (x j) := by
          simp only [c,MulEquiv.coe_toMonoidHom,MulAut.conj_apply,inv_inv,bracket]
          group
        change c t ∈ H
        rw [u]
        exact H.mul_mem (Subgroup.subset_closure ht) (h t ht j)
      intro t ht
      simpa only [mem_comap,c,MulEquiv.coe_toMonoidHom,MulAut.conj_apply,inv_inv] using sub ht
    have all (g : (B r)) : p g := by
      apply generate_positive (law r) p (s:=Set.range (x (d:=r))) _ _ _ (by rw [generated];exact mem_top _)
      · rintro _ ⟨j,rfl⟩;exact fix j
      · intro t ht;simpa using ht
      · intro a b _ _ ha hb t ht
        simpa only [mul_inv_rev,mul_assoc] using hb _ (ha t ht)
    simpa using all b⁻¹ z hz

variable {s U : (Finset (Fin r))} {z : (B r)}
lemma next_lift (h : liftable s z) (j : Fin r) :
    liftable (s ∪ {j}) (bracket z (x j)) := by
  obtain ⟨u,rfl,p,q,hfull⟩ := h
  refine ⟨bracket u (x j.succ),by rw [br_map,dbl_succ],?_,?_,?_⟩
  · simp [p,bracket]
  · rw [br_map,q];simp [bracket]
  intro i hi
  rcases mem_union.mp hi with hi|hi
  · rw [br_map,hfull i hi];simp [bracket]
  · obtain rfl := mem_singleton.mp hi
    rw [br_map,show Br4.erase (r+1) i.succ.val (x i.succ) = 1 by simp [Br4.erase]]
    simp [bracket]

lemma initial_pair (j : Fin r) :
    liftable ({j} ∪ {0} ∪ {0}) (bracket (bracket (x j) root) root) := by
  refine ⟨bracket (bracket (x j.succ) (x 0)) (x (0:Fin r).succ),?_,?_,?_,?_⟩
  · rw [br_map,br_map,dbl_succ,dbl_zero,show dbl (x (0:Fin r).succ) = root from dbl_succ (0:Fin r)]
  · rw [br_map,br_map,show Br4.erase (r+1) 0 (x 0) = 1 by simp [Br4.erase]]
    simp [bracket]
  · rw [br_map,show Br4.erase (r+1) (0:Fin r).succ.val (x (0:Fin r).succ) = 1 by simp [Br4.erase]]
    exact (br_one _ _).mpr (Commute.one_right _)
  intro i hi
  simp only [mem_union,mem_singleton] at hi
  rcases hi with (rfl|rfl)|rfl
  · rw [br_map,br_map,show Br4.erase (r+1) i.succ.val (x i.succ) = 1 by simp [Br4.erase]]
    simp [bracket]
  all_goals
    rw [br_map,show Br4.erase (r+1) (0:Fin r).succ.val (x (0:Fin r).succ) = 1 by simp [Br4.erase]]
    exact (br_one _ _).mpr (Commute.one_right _)

lemma square_step (h : U ⊆ {0}) (j : Fin r) :
    bracket (root^2) (x j) ∈ bad U := by
  rw [←br_swap,br_sq]
  apply Subgroup.inv_mem
  have e := (Marks.gen j).br (Marks.gen 0)
  apply Subgroup.mul_mem

  · apply Subgroup.subset_closure
    refine ⟨_,h.trans subset_union_right,e.sq,Or.inr (Or.inl ?_)⟩
    have h' := card_union_le ({j} : (Finset (Fin r))) {0}
    simp only [card_singleton] at h'
    exact down (sq_shift (law r) 0 (br_base _ _)) (by omega)
  · exact Subgroup.subset_closure ⟨_,h.trans subset_union_right,e.br (Marks.gen 0),
      Or.inr (Or.inr (initial_pair j))⟩

instance bad_normal (U : (Finset (Fin r))) : (bad U).Normal := by
  apply normal_from_letters
  rintro z ⟨s,sub,h,hz⟩ j
  rcases hz with ⟨rfl,rfl⟩|m|lift
  · exact square_step sub j
  · refine Subgroup.subset_closure ⟨_,sub.trans subset_union_left,h.br (Marks.gen j),Or.inr (Or.inl ?_)⟩
    have c := card_union_le s {j}
    rw [card_singleton] at c
    exact down (next_mem m _) (by omega)
  · exact Subgroup.subset_closure ⟨_,sub.trans subset_union_left,h.br (Marks.gen j),
      Or.inr (Or.inr (next_lift lift j))⟩

lemma force (h : z ∈ bad U) (i : Fin r) (e : Br4.erase r i.val z = 1) :
    z ∈ bad (insert i U) := by
  let f := QuotientGroup.mk' (bad (insert i U))
  have sub : bad U ≤ f.eqLocus (f.comp (Br4.erase r i.val)) := by
    apply (closure_le _).mpr
    rintro g ⟨s,sub,ex,a⟩
    change f g = f (Br4.erase r i.val g)
    rw [ex]
    split
    · rename_i hi
      rw [map_one,←MonoidHom.mem_ker,QuotientGroup.ker_mk']
      exact Subgroup.subset_closure ⟨s,insert_subset hi sub,ex,a⟩
    · rfl
  have eq : f z = f (Br4.erase r i.val z) := sub h
  rw [e,map_one,←MonoidHom.mem_ker,QuotientGroup.ker_mk'] at eq
  exact eq

lemma isolate (h : z ∈ bad ∅) (hz : z ∈ joint r) (U : (Finset (Fin r))) : z ∈ bad U := by
  induction U using Finset.induction_on with
  | empty => exact h
  | insert i _ _ ih => exact force ih i (hz _ i.isLt)


theorem correction (hr : 2 ≤ r) (h : z ∈ bad ∅) (hz : z ∈ joint r) :
    ∃ u ∈ joint (r+1), q (r+1) (dbl u) = q (r+1) z := by
  let f : B (r+1) →* B r := dbl
  let target := ((joint (r+1)).map ((q (r+1)).comp f)).comap (q (r+1))
  have le : bad univ ≤ target := by
    rw [bad,closure_le]
    rintro g ⟨w,sub,_,a⟩
    have e : w = univ := Finset.Subset.antisymm (subset_univ _) sub
    subst w
    change q (r+1) g ∈ (joint (r+1)).map ((q (r+1)).comp f)
    rcases a with ⟨b,_⟩|m|⟨u,rfl,h0,_,hh⟩
    · have b' := congrArg Finset.card b
      rw [card_univ,Fintype.card_fin,card_singleton] at b';omega
    · rw [card_univ,Fintype.card_fin] at m
      rw [q_kill.mpr m];exact one_mem _
    refine ⟨u,?_,rfl⟩
    rintro (_|j) hj
    · exact h0
    exact hh ⟨j,by omega⟩ (mem_univ _)
  exact le (isolate h hz univ)

end Br4.Face.Root
