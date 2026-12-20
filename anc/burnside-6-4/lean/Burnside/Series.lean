import Burnside.Sanov

/-! We use the indexing of mathlib. L G i is γ_(i+1), and q k reduces modulo γ_(k+1).
The paper commutator is the commutator of the inverse arguments in mathlib. -/
namespace Burnside
open Subgroup Group

abbrev L (G : Type*) [Group G] := lowerCentralSeries G
variable {G : Type*} [Group G] {i j k : ℕ}

def bracket (a b : G) : G := a⁻¹ * b⁻¹ * a * b

lemma br_inv (a b : G) : bracket a b = ⁅a⁻¹,b⁻¹⁆ := by
  simp [bracket, commutatorElement_def]

@[simp] lemma br_swap (a b : G) : (bracket a b)⁻¹ = bracket b a := by
  unfold bracket; group

lemma br_one (a b : G) : bracket a b = 1 ↔ Commute a b := by
  rw [bracket, ← mul_inv_rev, mul_assoc, inv_mul_eq_one]
  exact eq_comm

lemma br_mul (a b c : G) : bracket (a*b) c = b⁻¹ * bracket a c * b * bracket b c := by
  unfold bracket; group

lemma br_right (a b c : G) : bracket a (b*c) = bracket a c * (c⁻¹ * bracket a b * c) := by
  unfold bracket; group

lemma br_sq (a b : G) : bracket a (b^2) = bracket a b ^ 2 * bracket (bracket a b) b := by
  rw [pow_two, pow_two, br_right]; unfold bracket; group

lemma sq_br (a b : G) : bracket (a^2) b = a⁻¹ * bracket a b * a * bracket a b := by
  rw [pow_two, br_mul]

@[simp] lemma br_map {K : Type*} [Group K] (f : G →* K) (a b : G) :
    f (bracket a b) = bracket (f a) (f b) := by simp [bracket]

lemma step (G : Type*) [Group G] (i : ℕ) : L G (i+1) = ⁅L G i, ⊤⁆ := rfl

lemma down {a : G} (h : a ∈ L G j) (ij : i ≤ j) : a ∈ L G i :=
  lowerCentralSeries_antitone ij h

lemma next_mem {a : G} (ha : a ∈ L G i) (b : G) : bracket a b ∈ L G (i+1) := by
  rw [br_inv, step]
  exact commutator_mem_commutator ((L G i).inv_mem ha) (mem_top _)

lemma lc_induct {p : G → Prop} (a : G) (ha : a ∈ L G (i+1))
    (gen : ∀ u ∈ L G i, ∀ b : G, p (bracket u b)) (one : p 1)
    (mul : ∀ u v, u ∈ L G (i+1) → v ∈ L G (i+1) → p u → p v → p (u*v))
    (inv : ∀ u, u ∈ L G (i+1) → p u → p u⁻¹) : p a := by
  rw [step, Subgroup.commutator_def] at ha
  refine Subgroup.closure_induction (p:=fun x _ => p x) ?_ one mul inv ha
  rintro z ⟨u,hu,v,_,rfl⟩
  simpa only [br_inv,inv_inv] using gen u⁻¹ ((L G i).inv_mem hu) v⁻¹

lemma rotate_le (A B C N : Subgroup G) [N.Normal]
    (h : ⁅⁅B,C⁆,A⁆ ≤ N) (g : ⁅⁅C,A⁆,B⁆ ≤ N) : ⁅⁅A,B⁆,C⁆ ≤ N := by
  let f := QuotientGroup.mk' N
  have iff (U : Subgroup G) : U ≤ N ↔ U.map f = ⊥ := by
    rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  rw [iff, map_commutator, map_commutator]
  rw [iff, map_commutator, map_commutator] at h g
  exact commutator_commutator_eq_bot_of_rotate h g

theorem weights (G : Type*) [Group G] (i j : ℕ) :
    ⁅L G i, L G j⁆ ≤ L G (i+j+1) := by
  induction j generalizing i with
  | zero => exact le_rfl
  | succ j ih =>
    rw [step G j, commutator_comm]
    apply rotate_le
    · rw [commutator_comm (⊤ : Subgroup G)]
      simpa only [show i+1+j+1 = i+j.succ+1 by omega] using ih (i+1)
    · rw [show i+j.succ+1 = i+j+1+1 by omega, step G (i+j+1)]
      exact commutator_mono (ih i) le_rfl

lemma br_weight {a b : G} (ha : a ∈ L G i) (hb : b ∈ L G j) :
    bracket a b ∈ L G (i+j+1) := by
  rw [br_inv]
  exact weights G i j (commutator_mem_commutator ((L G i).inv_mem ha) ((L G j).inv_mem hb))

abbrev q (k : ℕ) : G →* G ⧸ L G k := QuotientGroup.mk' (L G k)

theorem q_kill {a : G} : q k a = 1 ↔ a ∈ L G k := QuotientGroup.eq_one_iff _

theorem q_eq {a b : G} : q k a = q k b ↔ a⁻¹ * b ∈ L G k := QuotientGroup.eq

lemma q_comm {a b : G} (ha : a ∈ L G i) (hb : b ∈ L G j)
    (w : k ≤ i+j+1) : Commute (q k a) (q k b) := by
  rw [← br_one, ← br_map, q_kill]
  exact down (br_weight ha hb) w

lemma map_L {K : Type*} [Group K] (f : G →* K) {a : G} (ha : a ∈ L G i) :
    f a ∈ L K i := lowerCentralSeries.map f i (Subgroup.mem_map_of_mem f ha)

lemma q_law (h : ExpFour G) (k : ℕ) : ExpFour (G ⧸ L G k) := by
  intro g
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective _ g
  rw [← map_pow, h, map_one]

theorem stabilize [IsNilpotent G] (n : ℕ) (h : L G n = L G (n+1)) : L G n = ⊥ := by
  have hh (m : ℕ) : L G (n+m) = L G n := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← Nat.add_assoc, step, ih]
      exact h.symm
  rw [← hh (nilpotencyClass G), eq_bot_iff, ← lowerCentralSeries_nilpotencyClass (G:=G)]
  exact lowerCentralSeries_antitone (Nat.le_add_left _ _)
end Burnside
