import SeedTriangle

/-! Reduction of the single-vertex equation to evaluating the two
commutators with one fixed square slot, modulo the three-letter wall. -/
namespace Br4.Cyclic
open Burnside Finset Subgroup Polar
noncomputable section
variable {r : ℕ} {h : 4≤r+1} {C : Finset (Fin r)}
set_option maxHeartbeats 1500000

def component (i j k : Fin r) (d : B r) :=
  NextMark.extract r r (mixed (x j) (x k) (x i) d)

def matchesStar (h : 4≤r+1) (C : Finset (Fin r)) (i j k : Fin r) (d : B r) :=
  ∃ m : component i j k d ∈ L (B r) (r+1),
    evalLayer r (r+1) ⟨component i j k d,m⟩ * spoke h i ∈ wall C

def ThreeReadings (r : ℕ) [NeZero r] (h : 4≤r+1) : Prop :=
  ∀ i j k : Fin r, (0:Fin r)∉({i,j,k} : Finset (Fin r)) →
    ({i,j,k} : Finset (Fin r)).card=3 →
    ∃ d : B r, matchesStar h {i,j,k} i j k d ∧ matchesStar h {i,j,k} j k i d ∧
      matchesStar h {i,j,k} k i j d

lemma combine (c : C.card=3) {i j k : Fin r} (a : i∈C) (b : j∈C) (t : k∈C)
    {d : B r} (p : matchesStar h C i j k d) (q : matchesStar h C j k i d)
    (s : matchesStar h C k i j d) : spoke h i * spoke h j * spoke h k ∈ wall C := by
  obtain ⟨u,g⟩ := p
  obtain ⟨v,l⟩ := q
  obtain ⟨w,o⟩ := s
  let E := evalLayer r (r+1)
  let A : L (B r) (r+1) := ⟨_,u⟩
  let B' : L (B r) (r+1) := ⟨_,v⟩
  let D : L (B r) (r+1) := ⟨_,w⟩
  obtain ⟨_,z⟩ := cyclic_wall c (leaf a) (leaf b) (leaf t) d
  change E (A*B'*D) ∈ wall C at z
  rw [map_mul,map_mul] at z
  have e : (E A*spoke h i)*(E B'*spoke h j)*(E D*spoke h k) =
      E A*E B'*E D*(spoke h i*spoke h j*spoke h k) := by ac_rfl
  have m := (wall C).mul_mem ((wall C).mul_mem g l) o
  rw [e] at m
  exact (Subgroup.mul_mem_cancel_left _ z).mp m

theorem seed_of_readings [NeZero r] (hr : 9≤r) (o : r%4=1) (p : ThreeReadings r h) :
    Face.Seed r := by
  apply seed_of_triples hr o (h:=h)
  intro i j k out size
  obtain ⟨_,a,b,t⟩ := p i j k out size
  exact combine size (by simp) (by simp) (by simp) a b t

/-- At a fixed rank only the arities 9, 13, 17, ... below twice the
rank require a mixed reading. -/
def UpTo (n : ℕ) :=
  ∀ r, 9≤r → r<2*n → r%4=1 → Face.Seed r

theorem to_seeds {n : ℕ} (p : UpTo n) : Face.SeedsUpTo n := by
  intro r hr hi o
  by_cases m : r%4=1
  · exact p r hr hi m
  exact Face.seed_three (by omega) (by omega)

theorem reduce {n : ℕ} (p : UpTo n) : FaceEquations n := Face.of_seeds (to_seeds p)

set_option exponentiation.threshold 7000000 in
theorem numeric (p : Face.Seed 9) (q : Face.Seed 13) (t : Face.Seed 17) :
    Nat.card (B 7) = 2^123046 ∧ Nat.card (B 8) = 2^837223 ∧ Nat.card (B 9) = 2^5709579 := by
  apply numerical_of_seeds
  apply to_seeds
  intro r hr hi o
  rcases (show r=9 ∨ r=13 ∨ r=17 by omega) with rfl|rfl|rfl
  · exact p
  · exact q
  exact t

end
end Br4.Cyclic
