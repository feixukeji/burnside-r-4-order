import TripleNames
import InvisiblePlus

/-! From invariance under a single transposition to all exchanges
in a triple. The three coset representatives have odd cardinality,
so averaging preserves the reading on the common kernel. -/
namespace Br4.Triples
open LV
noncomputable section
variable {I : Type} [DecidableEq I] {a b c x y : I} {l : List I} {v : V I} {f : Test I}
set_option maxHeartbeats 900000

structure Triangle (a b c : I) (l : List I) : Prop where
  first : Pair a b l
  last : Pair b c l
  side : a≠c

def average (a b c : I) (f : Test I) := f + f.comp (tau b c) + (f.comp (tau b c)).comp (tau a b)

lemma avg_val (a b c : I) (f : Test I) (v : V I) :
    average a b c f v = f v + f (tau b c v) + f (tau b c (tau a b v)) := rfl

lemma respect (h : S a b l ≤ LinearMap.ker f) : Respects f l a b := by
  intro v m
  have e := LinearMap.mem_ker.mp (h (S_mem a b m))
  rw [diff_eq,map_add,LV.add_zero_iff] at e
  exact e.symm

lemma Triangle.first_avg (_t : Triangle a b c l) (h : Respects f l a b) :
    Respects (average a b c f) l a b := by
  intro v m
  rw [avg_val,avg_val,h v m,tau_sq,add_right_comm]

lemma Triangle.last_avg (t : Triangle a b c l) (h : Respects f l a b) :
    Respects (average a b c f) l b c := by
  intro v m
  have braid : tau b c (tau a b (tau b c v)) = tau a b (tau b c (tau a b v)) := by
    rw [tau_three t.first.ne t.side,tau_comm a b,tau_comm b c,tau_three t.last.ne.symm t.side.symm,tau_comm c a]
  rw [avg_val,avg_val,tau_sq,braid,h _ (t.last.tau_mem (t.first.tau_mem m)),add_comm (f (tau b c v))]

lemma respect_flip (h : Respects f l a b) : Respects f l b a := by
  intro v m;rw [tau_comm];exact h _ m

lemma Triangle.outer (t : Triangle a b c l) (h : Respects f l a b) (k : Respects f l b c) :
    Respects f l a c := by
  intro v m
  rw [←tau_three t.first.ne t.side,k _ (t.first.tau_mem (t.last.tau_mem m)),
    h _ (t.last.tau_mem m),k _ m]

lemma tau_far (g : Remote x y a b) (v : V I) :
    tau a b (tau x y v)=tau x y (tau a b v) := by
  have e := g.swap v
  simp only [diff_eq,map_add] at e
  rw [add_add_add_comm] at e
  exact add_left_cancel (add_left_cancel e)

lemma Triangle.keep_avg (t : Triangle a b c l) (h : Respects f l x y)
    (g : Remote x y a b) (k : Remote x y b c) : Respects (average a b c f) l x y := by
  intro v m
  rw [avg_val,avg_val,h _ m,tau_far k,tau_far g,tau_far k,
    h _ (t.last.tau_mem m),h _ (t.last.tau_mem (t.first.tau_mem m))]

lemma Triangle.plus_avg (t : Triangle a b c l) (g : plus l ≤ LinearMap.ker f) :
    plus l ≤ LinearMap.ker (average a b c f) := by
  have e {a b} (q : Pair a b l) (w : V I) (m : w ∈ plus l) : tau a b w ∈ plus l :=
    rename_plus q.nd (q.perm.nodup_iff.mpr q.nd) m |> (plus_perm q.perm).le
  intro v m
  rw [LinearMap.mem_ker,avg_val,LinearMap.mem_ker.mp (g m),
    LinearMap.mem_ker.mp (g (e t.last v m)),
    LinearMap.mem_ker.mp (g (e t.last _ (e t.first v m))),zero_add,zero_add]

lemma Triangle.read_avg (t : Triangle a b c l) (g : plus l ≤ LinearMap.ker f)
    (big : 4 ≤ l.length) (m : v ∈ Q l) : average a b c f v=f v := by
  have e {a b} (q : Pair a b l) (w : V I) (h : w ∈ Q l) : f (tau a b w)=f w :=
    (compare_mod (q.plus_fixed big h) g).symm
  rw [avg_val,e t.last v m,e t.last _ (t.first.tau_Q m),e t.first v m,two,zero_add]

end
end Br4.Triples
