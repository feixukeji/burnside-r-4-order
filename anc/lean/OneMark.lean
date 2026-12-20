import OddData
import TransferRows

/-! Kill the squares and commutators of the initial normal closure.
All full-support corrections survive in the proof as images of the
fold with doubled initial letter, up to weight nine. -/
namespace Br4.Odd
open Burnside Subgroup Finset Eight
abbrev Support := Finset (Fin 7)
abbrev root : G7 := x (0:Fin 7)
def dbl := merge 0
lemma dbl_zero : dbl (x 0) = root := lift_x (law 7) (x ∘ identify 0) 0
lemma dbl_succ (j : Fin 7) : dbl (x j.succ) = x j := by
  rw [dbl,merge,lift_x]
  exact congrArg x (show identify 0 j.succ = j from
    (show ∀ i : Fin 7, identify 0 i.succ = i by decide) j)

def liftable (s : Support) (z : G7) :=
  ∃ u : B 8, dbl u = z ∧ Br4.erase 8 0 u = 1 ∧ Br4.erase 8 1 u = 1 ∧
    ∀ i ∈ s, Br4.erase 8 i.succ.val u = 1

def thick (s : Support) (z : G7) :=
  (s = {0} ∧ z = root^2) ∨ z ∈ L G7 (s.card+1) ∨ liftable s z

def atom (U : Support) : Set G7 :=
  {z | ∃ s : Support, U ⊆ s ∧ Marks.Exact s z ∧ thick s z}
def bad (U : Support) := closure (atom U)

lemma normal_from_letters (s : Set G7)
    (h : ∀ z ∈ s, ∀ j, bracket z (x j) ∈ closure s) : (closure s).Normal where
  conj_mem z hz b := by
    let H := closure s
    let p := fun g : G7 => ∀ t ∈ H, g⁻¹*t*g ∈ H
    have fix (j : Fin 7) : p (x j) := by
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
    have all (g : G7) : p g := by
      apply generate_positive (law 7) p (s:=Set.range (x (d:=7))) _ _ _ (by rw [generated];exact mem_top _)
      · rintro _ ⟨j,rfl⟩;exact fix j
      · intro t ht;simpa using ht
      · intro a b _ _ ha hb t ht
        simpa only [mul_inv_rev,mul_assoc] using hb _ (ha t ht)
    simpa using all b⁻¹ z hz

variable {s U : Support} {z : G7}
lemma next_lift (h : liftable s z) (j : Fin 7) :
    liftable (s ∪ {j}) (bracket z (x j)) := by
  obtain ⟨u,rfl,p,q,r⟩ := h
  refine ⟨bracket u (x j.succ),by rw [br_map,dbl_succ],?_,?_,?_⟩
  · simp [p,bracket]
  · simp [q,bracket]
  intro i hi
  rcases mem_union.mp hi with hi|hi
  · rw [br_map,r i hi];simp [bracket]
  · obtain rfl := mem_singleton.mp hi
    rw [br_map,show Br4.erase 8 i.succ.val (x i.succ) = 1 by simp [Br4.erase]]
    simp [bracket]

lemma initial_pair (j : Fin 7) :
    liftable ({j} ∪ {0} ∪ {0}) (bracket (bracket (x j) root) root) := by
  refine ⟨bracket (bracket (x j.succ) (x 0)) (x 1),?_,?_,?_,?_⟩
  · rw [br_map,br_map,dbl_succ,dbl_zero,show dbl (x 1) = root from dbl_succ 0]
  · rw [br_map,br_map,show Br4.erase 8 0 (x 0) = 1 by simp [Br4.erase]]
    simp [bracket]
  · rw [br_map,show Br4.erase 8 1 (x 1) = 1 by simp [Br4.erase]]
    exact (br_one _ _).mpr (Commute.one_right _)
  intro i hi
  simp only [mem_union,mem_singleton] at hi
  rcases hi with (rfl|rfl)|rfl
  · rw [br_map,br_map,show Br4.erase 8 i.succ.val (x i.succ) = 1 by simp [Br4.erase]]
    simp [bracket]
  all_goals
    change Br4.erase 8 1 _ = 1
    rw [br_map,show Br4.erase 8 1 (x 1) = 1 by simp [Br4.erase]]
    exact (br_one _ _).mpr (Commute.one_right _)

lemma square_step (h : U ⊆ {0}) (j : Fin 7) :
    bracket (root^2) (x j) ∈ bad U := by
  rw [←br_swap,br_sq]
  apply Subgroup.inv_mem
  have e := (Marks.gen j).br (Marks.gen 0)
  apply Subgroup.mul_mem

  · apply Subgroup.subset_closure
    refine ⟨_,h.trans subset_union_right,e.sq,Or.inr (Or.inl ?_)⟩
    have h' := card_union_le ({j} : Support) {0}
    simp only [card_singleton] at h'
    exact down (sq_shift (law 7) 0 (br_base _ _)) (by omega)
  · exact Subgroup.subset_closure ⟨_,h.trans subset_union_right,e.br (Marks.gen 0),
      Or.inr (Or.inr (initial_pair j))⟩

instance bad_normal (U : Support) : (bad U).Normal := by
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

lemma force (h : z ∈ bad U) (i : Fin 7) (e : Br4.erase 7 i.val z = 1) :
    z ∈ bad (insert i U) := by
  let f := QuotientGroup.mk' (bad (insert i U))
  have sub : bad U ≤ f.eqLocus (f.comp (Br4.erase 7 i.val)) := by
    apply (closure_le _).mpr
    rintro g ⟨s,sub,ex,a⟩
    change f g = f (Br4.erase 7 i.val g)
    rw [ex]
    split
    · rename_i hi
      rw [map_one,←MonoidHom.mem_ker,QuotientGroup.ker_mk']
      exact Subgroup.subset_closure ⟨s,insert_subset hi sub,ex,a⟩
    · rfl
  have eq : f z = f (Br4.erase 7 i.val z) := sub h
  rw [e,map_one,←MonoidHom.mem_ker,QuotientGroup.ker_mk'] at eq
  exact eq

lemma isolate (h : z ∈ bad ∅) (hz : z ∈ joint 7) (U : Support) : z ∈ bad U := by
  induction U using Finset.induction_on with
  | empty => exact h
  | insert i _ _ ih => exact force ih i (hz _ i.isLt)

lemma full8 : joint 8 ≤ L (B 8) 7 := by
  have sub : totalWords 8 0 ≤ L (B 8) 7 := by
    rw [totalWords,closure_le]
    rintro _ ⟨i,_,z,hz,rfl⟩
    have lt := (card_le_card hz).trans (many 8 i z)
    rw [card_range] at lt
    exact down ((spans_words 8 i).mem z) (by omega)
  rw [←full_word_expansion,show L (B 8) 0 = ⊤ from rfl,inf_top_eq] at sub
  exact sub

theorem correction {S : Subgroup K} (prev : earlier S 6) :
    bad univ ≤ (S.map emb).comap (q 8) := by
  rw [bad,closure_le]
  rintro z ⟨s,sub,_,h⟩
  have e : s = univ := Finset.Subset.antisymm (subset_univ _) sub
  subst s
  rw [SetLike.mem_coe,mem_comap]
  rcases h with ⟨h,_⟩|m|⟨u,rfl,h0,_,hh⟩
  · exact absurd h (by decide)
  · rw [card_univ,Fintype.card_fin] at m
    rw [q_kill.mpr m];exact one_mem _
  · have joint8 : u ∈ joint 8 := by
      intro k hk
      obtain _|k := k
      · exact h0
      · exact hh ⟨k,by omega⟩ (mem_univ _)
    let a : Marks.multilinear 8 := Lists.onFull _ (full8 joint8) joint8
    refine ⟨_,prev 0 (by decide) (back.symm a),?_⟩
    change (induce 7 (merge 0) (back (back.symm a)).val).val = _
    rw [MulEquiv.apply_symm_apply]
    rfl
end Br4.Odd
