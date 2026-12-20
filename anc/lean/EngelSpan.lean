import PolarCube

/-! Generation of the Engel ideal by triples and ordinary tails of
generator letters. The central generators in degree five require a
separate argument only at that degree. -/
namespace Br4.Engel
open Burnside Subgroup Graded Marks
variable {A I : Type*} [Group A] {i j n r : ℕ} {u v : A}
set_option maxHeartbeats 900000

lemma actD (e : ExpFour A) (hu : u ∈ D A i) (f : I → A) (t : List I) :
    act f u t ∈ D A (i+t.length) := by
  induction t generalizing i u with
  | nil => exact hu
  | cons a t ih =>
    rw [List.length_cons,show i+(t.length+1)=i+0+1+t.length by omega]
    exact ih (D_br e hu (zero _))

lemma actD_mul (e : ExpFour A) (hu : u ∈ D A i) (hv : v ∈ D A i)
    (f : I → A) (t : List I) (eq : n = i+t.length+1) :
    q n (act f (u*v) t) = q n (act f u t) * q n (act f v t) := by
  cases t with
  | nil => exact map_mul _ _ _
  | cons a t =>
    have m := add_left (t:=i+2) e hu hv (zero (f a)) le_rfl
    rw [←map_mul] at m
    rw [List.length_cons] at eq
    rw [act_cons,act_cons,act_cons,show n=i+2+t.length by omega,
      act_congr f t m,act_mul_mod (i:=i+0+1) f t (br (i:=i) (j:=0) e hu (zero (f a))) (br (i:=i) (j:=0) e hv (zero (f a))) (by omega)]

abbrev W (r : ℕ) := List (Fin r)
def basic (a b c : Fin r) := triple (x a) (x b) (x c)
def item (a b c : Fin r) (t : W r) := act x (basic a b c) t

lemma act_in (_e : ExpFour A) (h : In A i u) (f : I → A) (t : List I) :
    In A (i+t.length) (act f u t) := by
  induction t generalizing i u with
  | nil => exact h
  | cons a t ih =>
    rw [List.length_cons,show i+(t.length+1)=i+0+1+t.length by omega]
    exact ih (.adj h (zero _))

lemma item_in (a b c : Fin r) (t : W r) : In (B r) (3+t.length) (item a b c t) :=
  act_in (law r) (triple_in (law r) _ _ _) _ _

variable {S : Subgroup (B r)}
def covered (S : Subgroup (B r)) (n i : ℕ) (u : B r) :=
  ∀ t : W r, i + t.length = n → act x u t ∈ S

lemma extend_input (le : L (B r) (n+1) ≤ S) (f : B r → B r)
    (mem : ∀ u, f u ∈ D (B r) i)
    (lin : ∀ u v, q (i+1) (f (u*v)) = q (i+1) (f u) * q (i+1) (f v))
    (gen : ∀ j, covered S n i (f (x j))) (u : B r) :
    covered S n i (f u) := by
  let P := fun u => covered S n i (f u)
  have mul (a b : B r) (ha : P a) (hb : P b) : P (a*b) := by
    intro t ht
    subst n
    have e := lin a b
    rw [←map_mul] at e
    have m := act_congr x t e
    rw [show i+1+t.length=i+t.length+1 by omega,
        actD_mul (law _) (mem _) (mem _) x t rfl,←map_mul] at m
    exact transport le m.symm (S.mul_mem (ha t rfl) (hb t rfl))
  apply generate_positive (law r) P (s:=Set.range x) _ _ (fun a b _ _ => mul a b)
    (by rw [generated];exact mem_top _)
  · rintro _ ⟨j,rfl⟩; exact gen j
  · intro t ht
    subst n
    have z := lin 1 1
    rw [one_mul] at z
    have h : q (i+1) (f 1) = q (i+1) 1 := by
      rw [map_one]
      exact mul_left_cancel (z.symm.trans (mul_one _).symm)
    have e := act_congr x t h
    rw [act_one,map_one,show i+1+t.length=i+t.length+1 by omega,q_kill] at e
    exact le e

lemma cover_cube (le : L (B r) (n+1) ≤ S)
    (gen : ∀ a b c, covered S n 3 (basic a b c)) (u v : B r) :
    covered S n 3 (cube u v) := by
  have all (a b c : B r) : covered S n 3 (triple a b c) := by
    apply extend_input le (fun z => triple z b c)
      (fun _ => L_le_D _ _ (triple_mem (law _) _ _ _)) (fun _ _ => triple_add (law _) _ _ _ _) _ a
    intro l
    apply extend_input le (fun z => triple (x l) z c)
      (fun _ => L_le_D _ _ (triple_mem (law _) _ _ _))
      (fun _ _ => triple_initial (law _) (zero _) (zero _) (zero _) _) _ b
    intro m
    exact extend_input le (fun z => triple (x l) (x m) z)
      (fun _ => L_le_D _ _ (triple_mem (law _) _ _ _))
      (fun _ _ => triple_last (law _) (zero _) (zero _) (zero _) _) (gen l m) c
  intro t ht
  subst n
  have h := act_congr x t (pure (law r) u v)
  rw [show 4+t.length=3+t.length+1 by omega] at h
  exact transport le h (all _ _ _ t rfl)

theorem span (hn : 4 ≤ n) (le : L (B r) (n+1) ≤ S)
    (gen : ∀ a b c, covered S n 3 (basic a b c))
    (sq : n=4 → ∀ z ∈ D (B r) 1, ∀ x, cube z x ∈ S)
    {w : B r} (h : In (B r) i w) : covered S n i w := by
  induction h with
  | @deep i z h =>
    intro t ht
    exact le (down (toL (actD (law r) h x t) (by omega)) (by omega))
  | first u v => exact cover_cube le gen u v
  | second h v =>
    intro t ht
    cases t with
    | nil => exact sq ht.symm _ h v
    | cons a t =>
      rw [List.length_cons] at ht
      exact le (down (act_weight x t (square_central (law r) h v (x a))) (by omega))
  | @mul i u v a b p q =>
    intro t ht
    have m := actD_mul (law r) (inside (law r) a) (inside (law r) b) x t
      (show n+1=i+t.length+1 by omega)
    rw [←map_mul] at m
    exact transport le m.symm (S.mul_mem (p t ht) (q t ht))
  | @inv i u h p =>
    intro t ht
    have g := inside (law r) h
    have m := actD_mul (law r) g ((D _ _).inv_mem g) x t (show n+1=i+t.length+1 by omega)
    rw [mul_inv_cancel,act_one,map_one,←map_mul] at m
    have z := le (q_kill.mp m.symm)
    exact (S.mul_mem_cancel_left (p t ht)).mp z
  | @adj i k u v a b p =>
    rcases k with _|k
    · apply extend_input le (fun z => bracket u z)
        (fun _ => D_br (law r) (inside (law r) a) (zero _))
        (fun _ _ => add_right (law r) (inside (law r) a) (zero _) (zero _) le_rfl) _ v
      intro j t ht
      exact p (j::t) (by simp;omega)
    · intro t ht
      exact le (down (act_weight x t (central (law r) a _ (Nat.succ_pos _) _ b)) (by omega))

end Br4.Engel
