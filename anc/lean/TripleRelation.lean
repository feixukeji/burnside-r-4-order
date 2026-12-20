import OrbitAverage
import TripleLayout
import TriplesRun

/-! The two-triple relation for sums in the enlarged presentation.
Both certificates are checked on actual substitutions, with any
ordered product of the remaining units in the variable block. -/
namespace Br4.Triples
open LV
noncomputable section
variable {I : Type} [DecidableEq I] {l w : List I} {a b c x y z : I} {f : Test I}
set_option maxHeartbeats 1100000

def Invariant (f : Test I) (l : List I) (a b c : I) :=
  Respects f l a b ∧ Respects f l b c ∧ Respects f l a c

theorem identity (nd : l.Nodup) (p : (a::b::c::x::y::z::w).Perm l)
    (k : plus l ≤ LinearMap.ker f) (h : Invariant f l a b c) (g : Invariant f l x y z) :
    f (pattern a b c x y z w) = 0 := by
  let n := names a b c x y z
  have s : Source n w l := ⟨nd,p⟩
  have e := s.setup (le_trans (prop_plus _) k) h.1 h.2.1 g.1 g.2.1
  have q : ((goal (middle w)).map (value (label n w) l f)).sum=0 := by
    unfold middle
    split
    · exact e.sound empty_ok
    · exact e.sound block_ok
  exact (s.eval f).symm.trans q

lemma Triangle.invariant_avg (t : Triangle a b c l) (h : Respects f l a b) :
    Invariant (average a b c f) l a b c :=
  ⟨t.first_avg h,t.last_avg h,t.outer (t.first_avg h) (t.last_avg h)⟩

lemma Triangle.preserve (t : Triangle a b c l) (g : Triangle x y z l) (h : Invariant f l x y z)
    (q : Remote x y a b) (r : Remote x y b c) (u : Remote y z a b) (v : Remote y z b c) :
    Invariant (average a b c f) l x y z :=
  let p := t.keep_avg h.1 q r
  let m := t.keep_avg h.2.1 u v
  ⟨p,m,g.outer p m⟩

def spanTwo (l : List I) (a b x y : I) := plus l ⊔ S a b l ⊔ S x y l

theorem average_both (t : Triangle a b c l) (g : Triangle x y z l)
    (q : Remote x y a b) (r : Remote x y b c) (u : Remote y z a b) (v : Remote y z b c)
    (big : 4 ≤ l.length) {w : V I} (m : w ∈ Q l)
    (k : ∀ f : Test I, plus l ≤ LinearMap.ker f → Invariant f l a b c →
      Invariant f l x y z → f w=0) : w ∈ spanTwo l a b x y := by
  apply separation
  intro f e
  have p : plus l ≤ LinearMap.ker f := le_trans (le_trans le_sup_left le_sup_left) e
  have h : Respects f l x y := respect (le_trans le_sup_right e)
  have i : Respects f l a b := respect (le_trans (le_trans le_sup_right le_sup_left) e)
  have j := g.invariant_avg h
  have s := g.keep_avg i q.transpose u.transpose
  have a₀ := t.invariant_avg s
  have b₀ := t.preserve g j q r u v
  have h₀ := k _ (t.plus_avg (g.plus_avg p)) a₀ b₀
  rwa [t.read_avg (g.plus_avg p) big m,g.read_avg p big m] at h₀

end
end Br4.Triples
