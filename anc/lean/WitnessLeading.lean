import WitnessFiltration

/-! Leading translations of left-normed words. In the top degree the
functional is symmetric. The linear commutator therefore acts one degree
deeper on every shift of the distinguished test. -/
namespace Br4.Witness
open Burnside Scalar
variable {r s n : ℕ} {g h : Pair r} {f : E r}
set_option maxHeartbeats 700000

lemma leading (hf : Small n f) (g : Pair r) (w : Letters r) (hw : n+w.length=r+1) :
    (g.lin f).val w = f.val w := by
  rw [Pair.linear]
  change f.val w + (g.inc f).val w = _
  rw [hf.inc g w (by omega),add_zero]

lemma leading_br (a : Filter n g) (h : Pair r) (w : Letters r)
    (hw : n+1+w.length=r+1) :
    (bracket g h).tr.val w = (g.inc h.tr).val w + (h.inc g.tr).val w := by
  rw [Pair.br_tr]
  exact leading (n:=n+1) (((a.operator 0 _ (Small.start _)).down (by omega)).add
    (a.vector.inc h)) _ _ hw

lemma swap_shift (v : Letters r) (a b : Fin r) :
    Small (v.length+3)
      (shift [a] (shift [b] (shift v (seed r))) + shift [b] (shift [a] (shift v (seed r)))) := by
  intro w hw
  let u := v++[b,a]++w
  let t := v++[a,b]++w
  have p : u.Perm t := ((List.Perm.swap a b []).append_left v).append_right w
  have l : r+1 ≤ u.length := by simp [u];omega
  have e : extension u = extension t := by
    have m : Scalar.full u = Scalar.full t := by simp only [Scalar.full,p.mem_iff]
    rw [extension,extension,m,←p.length_eq,if_neg (show u.length ≠ r by omega),if_neg (show u.length ≠ r by omega)]
  change extension (v++([b]++([a]++w))) + extension (v++([a]++([b]++w))) = 0
  simpa only [u,t,List.append_assoc,List.singleton_append,List.cons_append] using
    (show extension u + extension t = 0 by rw [e,CharTwo.add_self_eq_zero])

def Fast (n : ℕ) (g : Pair r) :=
  ∀ v : Letters r, Small (v.length+n+2) (g.inc (shift v (seed r)))

structure Setup (s r : ℕ) where
  label : Fin s → Fin r
  live : Fin s → Bool
  point : Fin s

namespace Setup
variable (p : Setup s r)
def letter (i : Fin s) : Pair r :=
  ⟨action (if p.live i then [p.label i] else []),
   if i=p.point then seed r else 0,_,rfl⟩

lemma increment (i : Fin s) (u : E r) :
    (p.letter i).inc u = if p.live i then shift [p.label i] u else 0 := by
  rw [Pair.inc_apply,letter]
  dsimp only
  split <;> simp [action_one,action_nil]

lemma fast_pair (i j : Fin s) : Fast 1 (bracket (p.letter i) (p.letter j)) := by
  intro v
  rw [Pair.br_lin]
  apply Small.linear
  by_cases a : p.live i = true
  · by_cases b : p.live j = true
    · simp only [increment,a,b,ite_true]
      exact swap_shift _ _ _
    · simp only [increment,a,b,ite_true]
      exact Small.trivial _
  · by_cases b : p.live j = true
    · simp only [increment,a,b,ite_true]
      exact Small.trivial _
    · simp only [increment,a,b]
      exact Small.trivial _

lemma fast_step (a : Fast n g) (j : Fin s) : Fast (n+1) (bracket g (p.letter j)) := by
  intro v
  rw [Pair.br_lin]
  apply Small.linear
  apply Small.add
  · rw [increment]
    split
    · rw [shift_comp]
      exact (a _).down (by simp;omega)
    · rw [map_zero];exact Small.trivial _
  · exact ((a v).inc _).down (by omega)

lemma next_value (a : Filter n g) (b : Fast n g) (i : Fin s) (w : Letters r)
    (hw : n+1+w.length=r+1) :
    (bracket g (p.letter i)).tr.val w =
      if p.live i then g.tr.val (p.label i::w) else 0 := by
  have d : (g.inc (p.letter i).tr).val w = 0 := by
    change (g.inc (if i=p.point then seed r else 0)).val w = 0
    split
    · have e : shift [] (seed r) = seed r := by apply Subtype.ext; rfl
      have z := b []
      rw [e] at z
      exact z w (by simp;omega)
    · rw [map_zero];rfl
  rw [leading_br a _ _ hw,d,zero_add,increment]
  split <;> rfl

def translate (i j : Fin s) (w : Letters r) : F :=
  if j=p.point ∧ p.live i then extension (p.label i::w) else 0

lemma at_pair (i j : Fin s) (w : Letters r) (hw : w.length=r) :
    (bracket (p.letter i) (p.letter j)).tr.val w = p.translate i j w + p.translate j i w := by
  have eq (i j : Fin s) : ((p.letter i).inc (p.letter j).tr).val w = p.translate i j w := by
    rw [increment,translate]
    change (if p.live i then shift [p.label i] (if j=p.point then seed r else 0) else 0).val w = _
    by_cases h : j=p.point <;> by_cases k : p.live i = true <;>
      simp only [h,k,ite_true,ite_false,and_true,false_and,true_and,map_zero] <;> rfl
  rw [leading_br (Filter.all _) _ _ (by omega),eq,eq]

end Setup
end Br4.Witness
