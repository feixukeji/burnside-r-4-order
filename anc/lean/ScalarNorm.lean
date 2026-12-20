import CubicParity

/-! The functional in Theorem 14 annihilates every contextual norm.
Group the triples of subwords by the union of their positions, before
forgetting positions with equal labels. -/
namespace Br4.Scalar
open Marks
abbrev Letters (r : ℕ) := List (Fin r)
variable {r : ℕ} {s w t a b c : Letters r}
set_option maxHeartbeats 900000

def full (w : Letters r) : Bool := decide (∀ i : Fin r, i ∈ w)
def extension (w : Letters r) : F :=
  if full w then if w.length = r then functional w else if w.length=r+1 then 1 else 0 else 0

lemma length_ge (h : full w = true) : r ≤ w.length := by
  have all : ∀ i : Fin r, i ∈ w := of_decide_eq_true h
  simpa using ((List.nodup_finRange r).subperm (fun j _ => all j)).length_le

lemma length_eq (h : full w = true) (hw : w.length = r) :
    w.Perm (List.finRange r) := by
  have all : ∀ i : Fin r, i ∈ w := of_decide_eq_true h
  exact (((List.nodup_finRange r).subperm (fun j _ => all j)).perm_of_length_le (by simp [hw])).symm

lemma full_iff (s t : Letters r) (m : Meets w a b c) :
    full (s++(a++b++c)++t) = full (s++w++t) := by
  simp only [full,List.mem_append,m.1,or_assoc]

def weighted (s t : Letters r) := onto (fun z => extension (s++z++t))

lemma middle_level (h : full (s++w++t) = true) (k : (s++w++t).length=r) :
    useAll w (weighted s t) = 0 := by
  let f := onto (fun z => functional (s++z++t))
  let g : Test (Fin r) := filled false false false
  have eq : useAll w (weighted s t) = useAll w (fun a b c =>
      level w.length f a b c + level (w.length+1) g a b c) := by
    apply use_congr
    intro a b c m
    have h0 := (full_iff s t m).trans h
    simp only [List.length_append] at k
    have e : (s++(a++b++c)++t).length = r ↔
        a.length+b.length+c.length=w.length := by simp only [List.length_append];omega
    have d : (s++(a++b++c)++t).length = r+1 ↔
        a.length+b.length+c.length=w.length+1 := by simp only [List.length_append];omega
    simp only [weighted,f,g,level,filled,onto,extension,h0,e,d,ite_true,Bool.not_false,Bool.and_true]
    split_ifs <;> first | rfl | omega | simp
  rw [eq,use_add,use_exact,show spread w f = _ from scalar (length_eq h k),use_double,
    (parity_counts _).2,CharTwo.add_self_eq_zero]

lemma high_level (h : full (s++w++t) = true) (k : (s++w++t).length=r+1) :
    useAll w (weighted s t) = 0 := by
  refine Eq.trans ?_ ((use_once w false false false).trans (parity_counts _).1)
  apply use_congr
  intro a b c m
  have h0 := (full_iff s t m).trans h
  have bnd := m.2
  simp only [List.length_append] at k
  have e : (s++(a++b++c)++t).length ≠ r := by simp only [List.length_append];omega
  have d : (s++(a++b++c)++t).length = r+1 ↔
      a.length+b.length+c.length=w.length := by simp only [List.length_append];omega
  simp only [weighted,level,filled,onto,extension,h0,if_neg e,d,ite_true,Bool.not_false,Bool.and_true]
  split_ifs <;> rfl

theorem use_norm (s w t : Letters r) : useAll w (weighted s t) = 0 := by
  by_cases h : full (s++w++t) = true
  · have le := length_ge h
    by_cases k : (s++w++t).length=r
    · exact middle_level h k
    by_cases k' : (s++w++t).length=r+1
    · exact high_level h k'
    refine Eq.trans ?_ (use_zero w)
    apply use_congr
    intro a b c m
    have bound := m.2
    have z : r+1 < (s++(a++b++c)++t).length := by simp only [List.length_append] at *;omega
    simp only [weighted,onto,extension,if_neg (show (s++(a++b++c)++t).length ≠ r by omega),if_neg z.ne',ite_self]
  · refine Eq.trans ?_ (use_zero w)
    apply use_congr
    intro a b c m
    simp only [weighted,onto,extension,full_iff s t m,if_neg h,ite_self]

/-- All positive words, arbitrary repetitions, both monomial contexts.
The value on a full word of length r+1 is one. -/
theorem norm (s w t : Letters r) :
    ((allocated w).map (fun z => extension (s++z++t))).sum = 0 := by
  rw [←original_eq]
  exact original_zero w _ (fun l => use_norm s l t)

end Br4.Scalar
