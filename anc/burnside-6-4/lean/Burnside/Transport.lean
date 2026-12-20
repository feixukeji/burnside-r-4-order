import Burnside.Rows

namespace Burnside.High
open Binary Subgroup

/-- The next section can come from collection or from row reduction. -/
structure Transition (k : ℕ) (s : Layer) (w z : Labels) (r : Reduction) (t : ℕ) : Prop where
  hz : InL (k+4) z
  pad : Padded r.names.size z
  count : t ≤ r.names.size
  span : Spans (k+5) (initial z t)
  reduce : ∀ i, Represents (k+6) z (get r.M i) (raw w i)
  lift : ∀ i < r.names.size, z i = raw w (get r.names i)

def Layer.advance (s : Layer) (r : Reduction) (t : ℕ) : Layer :=
  let read := act (get r.M)
  let N := r.names.size
  let inc := tab N (fun i =>
    let j := get r.names i
    get (s.inner (letter j)) (j/6))
  ⟨t,r.names,r.M,
   recall (memo (fun x : Letter => tab N (fun i => read (app (get inc i) x)))),
   readOp (cached (fun op => tab N (fun i => read (s.trans op (get r.names i))))),
   recall (memo (fun y : Y => tab s.size (fun i => read (s.diff y (get s.names i)))))⟩

variable {k : Nat} {s : Layer} {v w z : Labels} {r : Reduction} {t : ℕ}

lemma Valid.advance (h : Valid k s v w) (a : Transition k s w z r t) :
    Valid (k+1) (s.advance r t) w z := by
  have red {m : Nat} {u : G} (e : Represents (k+6) (raw w) m u) :
      Represents (k+6) z (act (get r.M) m) u :=
    (idOp (k+4) (k+6)).push h.hw.raw (binary a.hz) a.reduce e
  refine ⟨h.hw,a.hz,a.pad,a.count,a.span,a.reduce,fun i hi => congrArg _ (a.lift i hi).symm,
    ?_,?_,?_⟩
  · intro x i
    simp only [Layer.advance,memo_eq]
    by_cases hi : i < r.names.size
    · rw [get_tab _ hi,get_tab _ hi,a.lift i hi]
      exact red ((h.inner _ _).app h.hw x)
    · rw [get_tab_out _ (by omega),a.pad _ (by omega)]
      simp [Represents,bracket]
  · intro op i
    simp only [Layer.advance,cached_eq]
    by_cases hi : i < r.names.size
    · rw [get_tab _ hi,a.lift i hi]
      exact red (h.trans _ _)
    · rw [get_tab_out _ (by omega),a.pad _ (by omega)]
      simp [Represents]
  · intro y i
    simp only [Layer.advance,memo_eq]
    by_cases hi : i < s.size
    · rw [get_tab _ hi]
      apply red
      simpa only [Layer.images,get_tab _ hi] using h.images y i
    · rw [get_tab_out _ (by omega),h.pad _ (by omega)]
      simp [Represents,Burnside.delta]

def select (r : Reduction) (w : Labels) : Labels :=
  fun i => if i < r.names.size then raw w (get r.names i) else 1

def check (s : Layer) (u : System) (r : Reduction) (t : Nat) : Bool :=
  confirm u r (s.size*6) && decide (t ≤ r.names.size) &&
  allBelow t (fun i => decide (get r.names i < s.deep*6)) &&
  allBelow (s.deep*6) (fun j => decide (get r.M j < bit t))

lemma rep_list {a n : ℕ} {u : G} (hh : Represents n z a u) (ha : a < bit t) :
    ∃ l : List (Fin t), q n u = q n (l.map (initial z t)).prod := by
  refine ⟨(bits a).attach.map (fun i => ⟨i.val,bit_bound i.property ha⟩),hh.val.symm.trans ?_⟩
  simp [initial,Word,eval,Function.comp_def]

lemma Valid.checked (h : Valid k s v w) (hc : check s s.system r t = true) :
    Transition k s w (select r w) r t := by
  simp only [check,Bool.and_eq_true_iff,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨cf,le⟩,small⟩,lim⟩ := hc
  have mem : InL (k+4) (select r w) := by
    intro i
    unfold select
    split
    · exact h.hw.raw _
    · exact one_mem _
  have pad : Padded r.names.size (select r w) :=
    fun i hi => if_neg (Nat.not_lt.mpr hi)
  have lift (i : Nat) (hi : i<r.names.size) :
      select r w i = raw w (get r.names i) := if_pos hi
  have red (i : Nat) : Represents (k+6) (select r w) (get r.M i) (raw w i) := by
    by_cases hi : i < s.size*6
    · exact confirms (binary h.hw.raw) h.sound cf _ (binary mem)
        (fun j hj => congrArg _ (lift j hj)) _ hi
    · have e := beq_iff_eq.mp (Bool.and_eq_true_iff.mp cf).1
      rw [get_out (by omega),h.pad.raw _ (by omega)]
      exact rep0 _ _
  refine ⟨mem,pad,le,?_,red,lift⟩
  apply (h.span.step (law 6) (generated 6)).replace
  · intro i
    rw [initial,lift _ (lt_of_lt_of_le i.isLt le)]
    have hi := of_decide_eq_true (allBelow_spec small _ i.isLt)
    exact next_mem (h.span.mem ⟨get r.names i.val/6,by omega⟩) _
  · rintro ⟨i,j⟩
    have e := red (col i.val j)
    rw [raw_col] at e
    exact rep_list e (of_decide_eq_true (allBelow_spec lim (col i.val j)
      (by unfold col; omega)))

end Burnside.High
