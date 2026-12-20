import Burnside.WordOps

namespace Burnside.Seed
open Binary High PC Subgroup

def w3 : Window := ⟨27,27,97⟩
def w4 : Window := ⟨97,97,377⟩
def w5 : Window := ⟨377,377,1196⟩
def w6 : Window := ⟨1196,1196,2645⟩

variable {d : Data} {a b : Window} {n : Nat}
def Covers (d : Data) (a : Window) (n : Nat) :=
  Spans n (initial (a.words d) a.size)

def complete (a b : Window) (d : Data) (n : Nat) :=
  let m := cols d a b
  b.weights d b.size (n+1) && columnsOK d a b (n+2) &&
  allBelow (a.size*6) (fun i => decide (get m i < bit b.size))

lemma cover_step (letters : Letters d) (hv : valid d = true) (hc : Correct d 6)
    (hn : 1 ≤ n) (hn' : n+2 ≤ 6) (prev : Covers d a n)
    (ok : complete a b d n = true) : Covers d b (n+1) := by
  simp only [complete,Bool.and_eq_true_iff] at ok
  obtain ⟨⟨ww,cc⟩,sz⟩ := ok
  have m := Window.mem (by omega) ww
  have bin : BinaryFamily (Q (n+2) (b.words d)) :=
    by
      rw [show n+2=n-1+3 by omega]
      exact binary (m.lower (by omega))
  apply (Spans.step prev (law 6) (generated 6)).replace (g:=initial (b.words d) b.size) (fun i => m i.val)
  rintro ⟨i,t⟩
  have e := cols_ok letters hv hc (by omega) hn' bin cc (col i.val t)
  rw [raw_col] at e
  exact rep_list e (of_decide_eq_true (allBelow_spec sz (col i.val t) (by unfold col; omega)))

def pairOK (d : Data) := ∀ i j : Letter, i<j →
  ∃ t : Fin pairs.size, name d (pairs.loc t.val) = Name.chain j [i]

lemma cover_pair (h : pairOK d) (h2 : ∀ t : Fin pairs.size,
    ∃ i j, name d (pairs.loc t) = Name.chain j [i]) : Covers d pairs 1 := by
  apply (pair_spans 6).reduce
  · intro t
    obtain ⟨i,j,e⟩ := h2 t
    rw [initial,Window.at_loc t.isLt,vals,e]
    exact br_base (x j) (x i)
  · rintro ⟨⟨i,j⟩,hij⟩
    obtain ⟨t,ht⟩ := h i j hij
    apply (show closure _ ≤ _ from le_sup_left)
    change bracket (x i) (x j) ∈ _
    rw [← br_swap]
    apply Subgroup.inv_mem
    apply subset_closure
    refine ⟨t,?_⟩
    rw [initial,Window.at_loc t.isLt,vals,ht]
    rfl

structure BaseData (d : Data) : Prop where
  letters : Letters d
  valid : valid d = true
  correct : Correct d 6
  pair : Covers d pairs 1
  a : complete pairs w3 d 1 = true
  b : complete w3 w4 d 2 = true
  c : complete w4 w5 d 3 = true
  e : complete w5 w6 d 4 = true
  mem_three : Seed.three.weights d Seed.three.size 2 = true
  mem_four : Seed.four.weights d Seed.four.size 3 = true
  mem_five : Seed.five.weights d Seed.five.size 4 = true
  inspect : inspect d = true

lemma BaseData.cover3 (h : BaseData d) : Covers d w3 2 :=
  cover_step h.letters h.valid h.correct (by decide) (by decide) h.pair h.a
lemma BaseData.cover4 (h : BaseData d) : Covers d w4 3 :=
  cover_step h.letters h.valid h.correct (by decide) (by decide) h.cover3 h.b
lemma BaseData.cover5 (h : BaseData d) : Covers d w5 4 :=
  cover_step h.letters h.valid h.correct (by decide) (by decide) h.cover4 h.c
lemma BaseData.cover6 (h : BaseData d) : Covers d w6 5 :=
  cover_step h.letters h.valid h.correct (by decide) (by decide) h.cover5 h.e

lemma BaseData.span5 (h : BaseData d) : Spans 4 (initial (four.words d) four.deep) := by
  have e : initial (four.words d) four.deep = initial (w5.words d) w5.size := by
    funext i
    have hi : i.val < four.size := lt_of_lt_of_le i.isLt (by decide : four.deep ≤ four.size)
    rw [initial,initial,Window.at_loc hi,Window.at_loc (show i.val<w5.size from i.isLt)]
    simp only [Window.loc,if_pos i.isLt,if_pos (show i.val<w5.deep from i.isLt)]
    rfl
  rw [e]
  exact h.cover5

lemma BaseData.span6 (h : BaseData d) : Spans 5 (initial (five.words d) five.deep) := by
  have e : initial (five.words d) five.deep = initial (w6.words d) w6.size := by
    funext i
    have hi : i.val < five.size := lt_of_lt_of_le i.isLt (by decide : five.deep ≤ five.size)
    rw [initial,initial,Window.at_loc hi,Window.at_loc (show i.val<w6.size from i.isLt)]
    simp only [Window.loc,if_pos i.isLt,if_pos (show i.val<w6.deep from i.isLt)]
    rfl
  rw [e]
  exact h.cover6

end Burnside.Seed
