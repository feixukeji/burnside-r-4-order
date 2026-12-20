import Burnside.SeedData

namespace Burnside.Seed
open Binary High PC Subgroup

variable {d : Data} {a b : Window} {n k : Nat}

def Letters (d : Data) := ∀ i : Letter, name d i.val = Name.chain i []

lemma Letters.vals (letters : Letters d) (i : Letter) : PC.vals d i.val = x i := by
  unfold PC.vals
  rw [letters i]
  rfl

lemma Window.at_loc {i : Nat} (h : i < a.size) : a.words d i = vals d (a.loc i) :=
  if_pos h

lemma Window.pad (a : Window) (d : Data) : Padded a.size (a.words d) :=
  fun _ hi => if_neg (Nat.not_lt.mpr hi)

lemma Window.mem (hn : 2 ≤ n) (h : a.weights d a.size n = true) :
    InL n (a.words d) := by
  intro i
  by_cases hi : i<a.size
  · have hw := of_decide_eq_true (allBelow_spec h i hi)
    rw [at_loc hi]
    exact down ((name d (a.loc i)).mem (by omega)) (by omega)
  · rw [a.pad d i (by omega)]
    exact one_mem _

lemma Window.project (hn : 2 ≤ n) (h : BinaryFamily (Q n (a.words d)))
    {l : PC.Word} (hfit : a.fits d n l = true) :
    Represents n (a.words d) (a.mask l) (val (vals d) l) := by
  induction l with
  | nil => exact rep0 _ _
  | cons j l ih =>
    rw [fits,List.all_cons,Bool.and_eq_true_iff] at hfit
    have e := ih hfit.2
    simp only [Represents] at *
    rw [mask,eval_xor h,e,val_cons,map_mul]
    congr 1
    by_cases lt : j<a.hi
    · have hm := hfit.1
      rw [if_pos lt,decide_eq_true_eq] at hm
      rw [if_pos lt,eval_bit,Q,at_loc hm.1,hm.2]
    · have hm := hfit.1
      rw [if_neg lt,decide_eq_true_eq] at hm
      rw [if_neg lt,eval_zero,eq_comm,q_kill]
      exact down ((name d j).mem (by omega)) (by omega)

lemma column_ok (letters : Letters d) (valid : PC.valid d = true)
    (correct : Correct d 6) (hn : n ≤ 6) {j : Nat} (hj : j<a.size*6)
    (lt : 6 ≤ a.loc (j/6)) :
    q n (val (vals d) (column d a j)) = q n (raw (a.words d) j) := by
  apply q_down _ hn
  rw [raw,Window.at_loc (by omega)]
  unfold column
  dsimp only
  split
  · rename_i hi
    have l : (letter j).val < a.loc (j/6) := by omega
    have e := q_eq.mpr (correct _ hi _ l.le)
    simpa only [leftSide,lhs,beq_iff_eq,l.ne',if_false,letters (letter j),Name.word,comb,List.foldl_nil] using e
  · rename_i hi
    rw [val_nil,map_one,eq_comm,q_kill]
    exact next_mem (outside_ok valid (by omega)) _

lemma cols_ok (letters : Letters d) (valid : PC.valid d = true)
    (correct : Correct d 6) (hn : 2 ≤ n) (hn' : n ≤ 6)
    (h : BinaryFamily (Q n (b.words d))) (hc : columnsOK d a b n = true) (i : Nat) :
    Represents n (b.words d) (get (cols d a b) i) (raw (a.words d) i) := by
  rw [cols]
  by_cases hi : i<a.size*6
  · obtain ⟨lt,fit⟩ := Bool.and_eq_true_iff.mp (allBelow_spec hc _ hi)
    rw [get_tab _ hi]
    exact (Window.project hn h fit).change
      (column_ok letters valid correct hn' hi (of_decide_eq_true lt))
  · rw [get_tab_out _ (by omega),(a.pad d).raw _ (by omega)]
    exact rep0 _ _

lemma origins_size (h : originsOK d a b = true) : (origins d a b).size = b.size :=
  beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1

lemma origins_ok (h : originsOK d a b = true) (i : Nat) (hi : i<(origins d a b).size) :
    b.words d i = raw (a.words d) (get (origins d a b) i) := by
  rw [origins_size h] at hi
  have hh := allBelow_spec (Bool.and_eq_true_iff.mp h).2 i hi
  have defn := of_decide_eq_true hh
  rw [Window.at_loc hi,raw,Window.at_loc defn.1]
  exact (define_ok defn.2).symm

end Burnside.Seed
