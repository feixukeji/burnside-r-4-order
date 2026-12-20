import SeedTree
import SeedCyclic
import ProfileLinear

/-! The degree r+2 part of the cyclic correction is supported on
profiles in which every letter outside the chosen three occurs once. -/
namespace Br4.Cyclic
open Burnside Finset Subgroup Polar
noncomputable section
variable {r : ℕ} {C : Finset (Fin r)}
set_option maxHeartbeats 1300000

def inside (C : Finset (Fin r)) (p : Profile r (r+1)) :=
  5 ≤ ∑ j ∈ C, p.val.count j

def wall (C : Finset (Fin r)) : Subgroup (Space r (r+1)) :=
  ⨆ p : {p : Profile r (r+1) // inside C p}, profile p.val

lemma cost_sum (C : Finset (Fin r)) (t : Tree r) :
    t.cost C = ∑ j ∈ C, t.word.count j := by
  unfold Tree.cost
  generalize t.word = w
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.count_cons,beq_iff_eq,sum_add_distrib,sum_boole]
    by_cases h : i∈C
    · have a : {j∈C | i=j}={i} := by ext j;simp;grind
      simp [a,h,ih]
    have a : {j∈C | i=j}=∅ := by ext j;simp;grind
    simp [a,h,ih]

lemma outside (c : C.card=3) {p : Profile r (r+1)} (h : inside C p)
    {i : Fin r} (out : i∉C) : p.val.count i=1 := by
  have k := supported p i
  have a : (insert i C).card = 4 := by rw [card_insert_of_notMem out,c]
  have l : ∑ _ ∈ univ \ insert i C, 1 ≤
      ∑ j ∈ univ \ insert i C, p.val.count j := sum_le_sum (fun j _ => supported p _)
  rw [sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset (subset_univ _),a,card_univ,Fintype.card_fin] at l
  have t := Polar.total p
  rw [←sum_sdiff (subset_univ (insert i C)),sum_insert out] at t
  unfold inside at h;omega

def lifted (C : Finset (Fin r)) :=
  ((wall C).comap (evalLayer r (r+1))).map (L (B r) (r+1)).subtype

lemma deeper (C : Finset (Fin r)) : L (B r) (r+2) ≤ lifted C := by
  intro u m
  have d : u ∈ L (B r) (r+1) := down m (by omega)
  refine ⟨⟨u,d⟩,?_,rfl⟩
  rw [SetLike.mem_coe,mem_comap,eval_kill d (.deep (L_le_D _ _ m))]
  exact one_mem _

lemma lift_tree (c : C.card=3) (t : Tree r) (h : 5≤t.cost C)
    (u : univ ⊆ t.word.toFinset) : t.eval ∈ lifted C := by
  obtain ⟨k,a,m⟩ := t.weight
  have n := depth_length c t h u
  by_cases big : r+2≤k
  · exact deeper C (down m big)
  have len : t.word.length=r+1+1 := by omega
  suffices g : Marks.act x t.eval [] ∈ lifted C from g
  apply t.expand
  · rw [List.length_nil,add_zero,len];exact deeper C
  intro i l p
  rw [List.append_nil] at p
  obtain ⟨z,e⟩ := as_input (i:=r+1) (i::l) (p.length_eq.trans len)
  have full : range r ⊆ letters r (r+1) z := by
    intro j hj
    let a : Fin r := ⟨j,mem_range.mp hj⟩
    apply (Lists.inputs_mem _ _ _ a).mpr
    rw [e]
    exact p.mem_iff.mpr (List.mem_toFinset.mp (u (mem_univ a)))
  let b : FullInput r (r+1) := ⟨z,full⟩
  have inC : inside C (label b) := by
    rw [cost_sum] at h
    change 5 ≤ ∑ j∈C, Multiset.count j (↑(Lists.inputsList r (r+1) z) : Multiset (Fin r))
    simp only [Multiset.coe_count,e,p.count_eq];exact h
  have eq : Marks.act x (x i) l=word r (r+1) z := by
    rw [←Lists.list_spec,e,Lists.evalList,List.foldl_map];rfl
  rw [eq]
  refine ⟨⟨_,(spans_words r (r+1)).mem z⟩,?_,rfl⟩
  change evalLayer r (r+1) ⟨_,(spans_words r (r+1)).mem b.val⟩ ∈ wall C
  rw [eval_generator]
  exact mem_iSup_of_mem (⟨label b,inC⟩ : {p : Profile r (r+1) // inside C p})
    (show generator b ∈ profile (label b) from subset_closure ⟨b,rfl,rfl⟩)

theorem wall_mem (c : C.card=3) {z : B r} (m : z∈depth C univ 5) (v : z∈L (B r) (r+1)) :
    evalLayer r (r+1) ⟨z,v⟩ ∈ wall C := by
  have le : depth C univ 5 ≤ lifted C := by
    rw [depth,closure_le]
    rintro _ ⟨t,h,u,rfl⟩
    exact lift_tree c t h u
  obtain ⟨⟨b,p⟩,d,e⟩ := le m
  change b=z at e;subst b;exact d

theorem cyclic_wall (c : C.card=3) {a b i : B r}
    (ha : a∈step C 1) (hb : b∈step C 1) (hi : i∈step C 1) (d : B r) :
    let v := NextMark.extract r r (mixed b i a d) * NextMark.extract r r (mixed i a b d) *
      NextMark.extract r r (mixed a b i d)
    ∃ h : v ∈ L (B r) (r+1), evalLayer r (r+1) ⟨v,h⟩ ∈ wall C := by
  have h := mixed_full ha hb hi d
  exact ⟨step_five c h,wall_mem c h _⟩

end
end Br4.Cyclic
