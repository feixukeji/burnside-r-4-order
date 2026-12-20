import Burnside.InitialSpans

namespace Burnside.Seed
open Binary High PC

variable {d : Data}
attribute [local irreducible] origins cols Binary.run tab
set_option maxRecDepth 5000

lemma valid_init (b : BaseData d) : Valid 0 (init d) (three.words d) (four.words d) := by
  have ok := b.inspect
  simp only [inspect,Bool.and_eq_true_iff] at ok
  obtain ⟨⟨⟨⟨⟨⟨_,c34⟩,c44⟩,_⟩,orig⟩,_⟩,ops⟩ := ok
  have h3 := Window.mem (by decide) b.mem_three
  have h4 := Window.mem (by decide) b.mem_four
  have size : (init d).size = four.size := origins_size orig
  have bin := binary h4
  have col34 := cols_ok b.letters b.valid b.correct (by decide) (by decide) bin c34
  have col44 := cols_ok b.letters b.valid b.correct (by decide) (by decide) bin c44
  refine ⟨h3,h4,size.symm ▸ four.pad d,?_,b.span5,col34,?_,?_,?_,?_⟩
  · rw [size]
    exact (by decide : four.deep ≤ four.size)
  · intro i hi
    exact congrArg _ (origins_ok orig i hi).symm
  · intro t i
    simp only [init,memo_eq]
    by_cases hi : i<four.size
    · have e := col44 (col i t)
      rw [raw_col,cols,get_tab _ (by unfold col;omega)] at e
      rw [get_tab _ hi]
      exact e
    · rw [get_tab_out _ (by omega),four.pad d _ (by omega)]
      simp [bracket,Represents]
  · intro op i
    simp only [init,cached_eq]
    by_cases hi : i<four.size
    · rw [get_tab _ hi,Window.at_loc hi]
      have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ops).1 op (by cases op <;> simp)
      exact (Window.project (by decide) bin (allBelow_spec h i hi)).change
        (change_ok b.valid b.correct (move_ok b.letters op) _)
    · rw [get_tab_out _ (by omega),four.pad d _ (by omega)]
      simp [Represents]
  · intro y i
    simp only [init,memo_eq]
    by_cases hi : i<three.size
    · rw [get_tab _ hi]
      have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ops).2 y (by fin_cases y <;> decide)
      exact (Window.project (by decide) bin (allBelow_spec h i hi)).change
        (diff_ok b.letters b.valid b.correct _ hi)
    · rw [get_tab_out _ (by omega),three.pad d _ (by omega)]
      simp [delta,Represents]

lemma valid_start (b : BaseData d) : Valid 1 (start d) (four.words d) (five.words d) := by
  have ok := b.inspect
  simp only [inspect,Bool.and_eq_true_iff] at ok
  obtain ⟨⟨⟨⟨_,cols⟩,_⟩,orig⟩,_⟩ := ok
  have h5 := Window.mem (by decide) b.mem_five
  apply (valid_init b).advance
  have hs : (connect d).names.size = five.size := origins_size orig
  refine ⟨h5,?_,?_,b.span6,?_,origins_ok orig⟩
  · rw [hs]
    exact five.pad d
  · rw [hs]; decide
  · exact cols_ok b.letters b.valid b.correct (by decide) (by decide) (binary h5) cols

def Bounded (n : Nat) :=
  ∃ f : Fin (width n) → G, Spans (n+2) f

lemma propagate {v w : Labels} {s : Layer} {k l : Nat}
    (h : Valid k s v w) (result : iterate k s l = true) :
    ∀ j, k+2 ≤ j → j ≤ k+2+l → Bounded j := by
  have here (e : s.deep = width (k+2)) : Bounded (k+2) := by
    unfold Bounded
    rw [←e]
    exact ⟨_,h.span⟩
  induction l generalizing s k v w with
  | zero =>
    rw [iterate,beq_iff_eq] at result
    intro j hj hj'
    rw [show j=k+2 by omega]
    exact here result
  | succ l ih =>
    rw [iterate] at result
    simp only [Bool.and_eq_true_iff,beq_iff_eq] at result
    obtain ⟨⟨e,c⟩,a⟩ := result
    intro j hj hj'
    by_cases eq : j=k+2
    · rw [eq];exact here e
    exact ih (h.advance (h.checked c)) a (by
      intro b
      unfold Bounded
      rw [←b]
      exact ⟨_,(h.advance (h.checked c)).span⟩) j (by omega) (by omega)

end Burnside.Seed
