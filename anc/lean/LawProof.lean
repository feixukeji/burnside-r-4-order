import Laws

namespace Br4.Laws
open Burnside Burnside.PC Burnside.Seed Burnside.High Burnside.Binary
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
attribute [local irreducible] input

lemma accepts_for_sound {fuel : ℕ} {d : Data} (ok : BaseData d) {n : ℕ} {w : PC.Word}
    (h : acceptsFor fuel d n w = true) : val (vals d) w ∈ L G n := by
  unfold acceptsFor at h
  split at h
  · contradiction
  rename_i l t ht
  obtain ⟨good,sz⟩ := Bool.and_eq_true_iff.mp h
  have small := of_decide_eq_true sz
  have prev : Correct d 5 := fun j hj i hi => down (ok.correct j hj i hi) (by decide)
  have tab := true_table ok.valid prev (by decide) (by decide)
  have he := collect_ok tab (by simp) ht
  rw [List.reverse_nil,val_nil,one_mul,eval_zero,mul_one] at he
  unfold value at he
  rw [val_map,val_map] at he
  have hm : val (vals d) l.reverse ∈ L G n := by
    apply Subgroup.list_prod_mem
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    have g := of_decide_eq_true (List.all_eq_true.mp good i (List.mem_reverse.mp hi))
    exact down ((name d i).mem g.2) (by omega)
  have res (i : ℕ) (hi : i ∈ bits t) : ∃ u ∈ L G n, residual d 5 i = q 6 u := by
    rcases small with h5|⟨rfl,h6⟩
    · obtain ⟨u,hu,eq⟩ := error_exists ok.valid prev (by decide) i
      exact ⟨u,down hu h5,eq⟩
    · refine ⟨1,Subgroup.one_mem _,?_⟩
      rw [residual,if_pos (bit_bound hi h6),map_one]
      dsimp only
      split
      · rename_i h
        exact q_kill.mpr (ok.correct _ h.1 _ h.2)
      · rfl
  have rr : eval (residual d 5) t ∈ (L G n).map (q 6) := by
    apply Subgroup.list_prod_mem
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    obtain ⟨u,hu,eq⟩ := res i hi
    exact ⟨u,hu,eq.symm⟩
  obtain ⟨u,hu,eq⟩ := rr
  apply q_kill.mp
  rw [←eq,←map_mul] at he
  exact (q_down he (show n ≤ 5+1 by omega)).trans (q_kill.mpr ((L G n).mul_mem hm hu))

lemma accepts_sound {d : Data} (ok : BaseData d) {n : ℕ} {w : PC.Word}
    (h : accepts d n w = true) : val (vals d) w ∈ L G n :=
  accepts_for_sound (fuel:=20000000) ok h

lemma deep {d : Data} (base : BaseData d) (steps : iterate 1 (start d) 11 = true)
    (facts : name d (five.loc 1526) = Name.chain 1 [0,2,3,3] ∧ nextRep d = 0) :
    comb x (x (d:=6) 1) [0,2,3,3,3] ∈ L G 7 := by
  rw [iterate] at steps
  have hc := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp steps).1).2
  have h := valid_start base
  have rep := (h.checked hc).reduce (col 1526 3)
  unfold nextRep at facts
  rw [facts.2,raw_col,Window.at_loc (by decide : 1526 < five.size),vals,facts.1] at rep
  exact q_kill.mp (rep.symm.trans (eval_zero _))

variable {A : Type*} [Group A]

theorem engel_of_deep (h : comb x (x (d:=6) 1) [0,2,3,3,3] ∈ L G 7)
    (lawA : ExpFour A) (a b c z : A) :
    bracket (bracket (bracket (bracket (bracket a b) c) z) z) z ∈ L A 7 := by
  let f : Letter → A := fun i => if i=1 then a else if i=0 then b else if i=2 then c else z
  have mapped := map_L (lift lawA f) h
  simpa [comb,br_map,f] using mapped

lemma grow_ok {d : Data} (letok : Letters d) (w : PC.Word) (j : Letter) :
    val (vals d) (grow w j) = bracket (val (vals d) w) (x j) := by
  rw [grow,val_append,val_append,val_append,cube_ok]
  simp only [val_cons,val_nil,letok.vals,mul_one,bracket,inv_cube (law 6)]
  simp only [pow_succ,pow_zero,one_mul,mul_assoc]

lemma fold_ok {d : Data} (letok : Letters d) (w : PC.Word) (l : List Letter) :
    val (vals d) (l.foldl grow w) = comb x (val (vals d) w) l := by
  induction l generalizing w with
  | nil => rfl
  | cons j l ih => rw [List.foldl_cons,ih,grow_ok letok];rfl

lemma chain_ok {d : Data} (letok : Letters d) (a : Letter) (l : List Letter) :
    val (vals d) (chain a l) = comb x (x a) l := by
  simp [chain,fold_ok letok,letok.vals]

/-- A group lift of t_a(b,c) followed by the indicated tail. -/
def T (a b c : A) (l : List A) : A :=
  ([a,a,c]++l).foldl bracket b * ([a,c,a]++l).foldl bracket b *
  ([c,a,a]++l).foldl bracket b

lemma map_comb (f : G →* A) (l : List Letter) (z : G) :
    f (comb x z l) = (l.map (fun j => f (x j))).foldl bracket (f z) := by
  induction l generalizing z with
  | nil => rfl
  | cons j l ih =>
    change f (comb x (bracket z (x j)) l) = _
    rw [ih,br_map]; rfl

lemma transfer {d : Data} (letok : Letters d) (lawA : ExpFour A)
    (f : Letter → A) (a b c : Letter) (l : List Letter) :
    lift lawA f (val (vals d) (triple a b c l)) = T (f a) (f b) (f c) (l.map f) := by
  simp [triple,chain_ok letok,map_comb,T,mul_assoc]

end Br4.Laws
