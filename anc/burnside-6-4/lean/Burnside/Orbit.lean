import Burnside.Reach

/-! Generation in the lower central series and the Nielsen orbit argument.
The positions 1 through 5 give a missing or singleton letter through length 9. -/
namespace Burnside
open Subgroup
variable {G : Type*} [Group G] {P : G → Prop} {xs : Letter → G}

lemma positive_induction [Finite G] {s : Set G} (p : G → Prop)
    (hp : ∀ g ∈ s, p g) (h1 : p 1)
    (hm : ∀ a b, a ∈ closure s → b ∈ closure s → p a → p b → p (a*b))
    {g : G} (hg : g ∈ closure s) : p g := by
  refine Subgroup.closure_induction (p:=fun g _ => p g) hp h1 hm ?_ hg
  intro z hz pz
  have power (k : ℕ) : p (z^k) := by
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [pow_succ]
      exact hm _ _ ((closure s).pow_mem hz k) hz ih pz
  have e : z⁻¹ = z ^ (orderOf z - 1) := by
    apply inv_eq_of_mul_eq_one_left
    rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos z), pow_orderOf_eq_one]
  rw [e]
  exact power _

lemma simple_generate [Finite G] (gen : closure (Set.range xs) = ⊤)
    (S : Subgroup G) (n : ℕ) (hS : L G (n+1) ≤ S)
    (h : ∀ a l, l.length = n → comb xs (xs a) l ∈ S) : L G n ≤ S := by
  induction n generalizing S with
  | zero =>
    rw [show L G 0 = ⊤ from rfl, ← gen, closure_le]
    rintro _ ⟨a,rfl⟩
    exact h a [] rfl
  | succ n ih =>
    let T := closure {u | ∃ a l, List.length l = n ∧ comb xs (xs a) l = u}
    have sub : T ≤ L G n := by
      apply (closure_le _).mpr
      rintro _ ⟨a,l,hl,rfl⟩
      simpa [hl] using comb_mem xs l (all_zero (xs a))
    have cover : L G n ≤ T ⊔ L G (n+1) := by
      apply ih _ le_sup_right
      intro a l hl
      exact (show T ≤ _ from le_sup_left) (subset_closure ⟨a,l,hl,rfl⟩)
    have all (u : G) (hu : u ∈ L G n) (z : G) : bracket u z ∈ S := by
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup_of_normal_right.mp (cover hu)
      refine br_product_left hS (sub ha) ?_ (hS (next_mem hb _))
      apply positive_induction (fun x => bracket x z ∈ S) _ _ _ ha
      · rintro _ ⟨k,l,hl,rfl⟩
        apply positive_induction (fun w => bracket (comb xs (xs k) l) w ∈ S) _ _ _
          (show z ∈ closure (Set.range xs) by rw [gen]; exact mem_top _)
        · rintro _ ⟨j,rfl⟩
          have p := h k (l++[j]) (by simp [hl])
          rw [comb_append] at p
          exact p
        · simp [bracket]
        · exact fun _ _ _ _ => br_product_right hS (sub (subset_closure ⟨k,l,hl,rfl⟩))
      · simp [bracket]
      · exact fun _ _ hx _ => br_product_left hS (sub hx)
    rw [step,commutator_le]
    intro u hu z _
    simpa only [br_inv,inv_inv] using all u⁻¹ ((L G n).inv_mem hu) z⁻¹

def Bumps (xs : Letter → G) (P : G → Prop) : Prop :=
  ∀ j r s : Letter, ∃ f : G ≃* G, Good P f ∧
    (∀ k, k ≠ j → f (xs k) = xs k) ∧
    q 2 (delta (f : G →* G) (xs j)) = q 2 (bracket (xs r) (xs s))

lemma sparse (l : List Letter) (h : l.length ≤ 9) :
    ∃ j : Letter, j ≠ 0 ∧ l.count j ≤ 1 := by
  have len (w : List Letter) : w.count 1 + w.count 2 + w.count 3 + w.count 4 + w.count 5 ≤
      w.length := by
    induction w with
    | nil => decide
    | cons a w ih =>
      simp only [List.count_cons, beq_iff_eq,List.length_cons]
      have u : ∀ a : Letter, (if a=1 then 1 else 0)+(if a=2 then 1 else 0)+
          (if a=3 then 1 else 0)+(if a=4 then 1 else 0)+(if a=5 then 1 else 0) ≤ 1 := by decide
      specialize u a
      omega
  by_contra! wrong
  have e := len l
  have a := wrong 1 (by decide)
  have b := wrong 2 (by decide)
  have c := wrong 3 (by decide)
  have d := wrong 4 (by decide)
  have f := wrong 5 (by decide)
  omega

lemma collapse_first (bumps : Bumps xs P) {n : ℕ} (all : L G n ≤ reach P (xs 0) n)
    (i j k : Letter) (s : List Letter) (hk : k ≠ 0) (absent : k ∉ s)
    (len : s.length=n) :
    comb xs (bracket (xs i) (xs j)) s ∈ reach P (xs 0) (n+1) := by
  obtain ⟨f,hf,fix,deltaf⟩ := bumps k i j
  have hm : comb xs (xs k) s ∈ L G n := by
    simpa [len] using comb_mem xs s (all_zero (xs k))
  have h := reachable_diff (all hm) hf (fix 0 (Ne.symm hk))
  apply transport reach_deep _ h
  have e := comb_delta (xs:=xs) (l:=s) hf.fixed (all_zero (xs k))
    (fun u hu => fix u (by rintro rfl;exact absent hu))
  have e' := comb_congr xs s deltaf
  rw [show 0+s.length+2=n+1+1 by omega] at e
  rw [show 2+s.length=n+1+1 by omega] at e'
  exact e.trans e'

lemma collapse_outer (bumps : Bumps xs P) {n : ℕ} (all : L G n ≤ reach P (xs 0) n)
    (a b j : Letter) (p s : List Letter) (hj : j ≠ 0) (ha : j ≠ a)
    (hp : j ∉ p) (hs : j ∉ s) (len : p.length+s.length+1=n) :
    comb xs (bracket (bracket (xs b) (xs j)) (comb xs (xs a) p)) s ∈
      reach P (xs 0) (n+1) := by
  obtain ⟨f,hf,fix,deltaf⟩ := bumps j b j
  let v := comb xs (xs a) p
  have hv : v ∈ L G p.length := by simpa using comb_mem xs p (all_zero (xs a))
  have hfv : (f : G →* G) v = v :=
    comb_fix (xs:=xs) (l:=p) (f:=f) (fix a (Ne.symm ha))
      (fun r hr => fix r (by rintro rfl;exact hp hr))
  have h1 := br_weight (all_zero (xs j)) hv
  rw [Nat.zero_add] at h1
  have hm : comb xs (bracket (xs j) v) s ∈ L G n := by
    rw [show n=p.length+1+s.length by omega];exact comb_mem xs s h1
  apply transport reach_deep _ (reachable_diff (all hm) hf (fix 0 (Ne.symm hj)))
  have e := comb_delta (xs:=xs) (l:=s) hf.fixed h1
    (fun r hr => fix r (by rintro rfl;exact hs hr))
  have q1 := delta_lower (k:=p.length+3) hf.fixed (all_zero (xs j)) hv hfv (by omega)
  have q2 := q_br_left (k:=p.length+3) deltaf hv (by omega)
  have e' := comb_congr xs s (q1.trans q2)
  rw [show p.length+1+s.length+2=n+1+1 by omega] at e
  rw [show p.length+3+s.length=n+1+1 by omega] at e'
  exact e.trans e'

lemma rotate_single (bumps : Bumps xs P) {n : ℕ} (all : L G n ≤ reach P (xs 0) n)
    (a j : Letter) (p s : List Letter) (hj : j ≠ 0) (ha : j ≠ a)
    (hp : j ∉ p) (hs : j ∉ s) (len : p.length+s.length=n) :
    comb xs (bracket (comb xs (xs a) p) (xs j)) s ∈ reach P (xs 0) (n+1) := by
  induction p using List.reverseRecOn generalizing s with
  | nil => exact collapse_first bumps all a j j s hj hs (by simpa using len)
  | append_singleton p b ih =>
    simp only [List.length_append,List.length_cons,List.length_nil] at len
    simp only [List.mem_append,List.mem_singleton,not_or] at hp
    have hv : comb xs (xs a) p ∈ L G p.length := by
      simpa using comb_mem xs p (all_zero (xs a))
    rw [comb_append]
    apply comb_jac (xs j) (xs b) hv
    · rw [show p.length+2+s.length+1=n+1+1 by omega];exact reach_deep
    · have t := ih (b::s) hp.1 (by simp [hp.2,hs]) (by simp;omega)
      apply comb_flip (l:=b::s) _ hv (all_zero (xs j)) t
      rw [show p.length+0+1+(b::s).length+1=n+1+1 by simp; omega]
      exact reach_deep
    · exact collapse_outer bumps all a b j p s hj ha hp.1 hs (by omega)

theorem reach_all [Finite G] (gen : closure (Set.range xs) = ⊤)
    (bumps : Bumps xs P) (n : ℕ) (pos : 1 ≤ n) (h : n ≤ 8) :
    L G n ≤ reach P (xs 0) n := by
  induction n,pos using Nat.le_induction with
  | base =>
    apply simple_generate gen _ _ reach_deep
    intro a l hl
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp hl
    obtain ⟨f,hf,_,e⟩ := bumps 0 a b
    refine ⟨br_base _ _,f,hf,?_⟩
    simpa [delta] using congrArg (fun z => q 2 (xs 0) * z) e
  | succ n pos ih =>
    have all := ih (by omega)
    apply simple_generate gen _ _ reach_deep
    intro a l hl
    obtain ⟨j,hj,sparsej⟩ := sparse (a::l) (by simp [hl];omega)
    cases l with
    | nil => simp at hl
    | cons b l =>
      rw [List.count_cons,List.count_cons] at sparsej
      rw [List.length_cons] at hl
      by_cases h' : j ∈ l
      · have e : 0 < l.count j := List.count_pos_iff.mpr h'
        obtain ⟨p,s,hps⟩ := List.mem_iff_append.mp h'
        have ha : j ≠ a := by intro hh;subst a;simp at sparsej;omega
        have hb : j ≠ b := by intro hh;subst b;simp at sparsej;omega
        have aux : p.count j = 0 ∧ s.count j = 0 := by
          rw [hps,List.count_append,List.count_cons_self] at sparsej
          omega
        subst l
        rw [show b :: (p ++ j::s) = (b::p) ++ j::s from rfl,comb_append]
        apply rotate_single bumps all a j (b::p) s hj ha
        · simpa [hb] using List.count_eq_zero.mp aux.1
        · exact List.count_eq_zero.mp aux.2
        · simp at hl ⊢; omega
      · exact collapse_first bumps all a b j l hj h' (by omega)
end Burnside
