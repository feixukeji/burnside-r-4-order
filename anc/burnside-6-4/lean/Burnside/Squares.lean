import Burnside.Series
namespace Burnside
open Subgroup
variable {G : Type*} [Group G] {a b c : G} {i j : ℕ}

/-- A class-three calculation used twice, first in the class-two quotient. -/
private lemma sq_pair (h : ExpFour G) (x y : G)
    (hxy : Commute (x^2) (y^2))
    (hx : Commute (x^2) (x⁻¹ * bracket x y * x))
    (hy : Commute (y^2) (x⁻¹ * bracket x y * x)) : bracket x y ^ 2 = 1 := by
  have H : ((y*x)^2)^2 = 1 := by rw [← pow_mul]; exact h _
  have hx4 : (x^2)^2 = 1 := by rw [← pow_mul]; exact h _
  have hy4 : (y^2)^2 = 1 := by rw [← pow_mul]; exact h _
  rw [show (y*x)^2 = y^2*x^2*(x⁻¹ * bracket x y * x) by
        unfold bracket; simp only [pow_two]; group,
      (hy.mul_left hx).mul_pow,hxy.symm.mul_pow,hx4,hy4,one_mul,one_mul] at H
  calc
    _ = x * (x⁻¹ * bracket x y * x)^2 * x⁻¹ := by simp only [pow_two]; group
    _ = 1 := by rw [H]; simp

lemma br_base (x y : G) : bracket x y ∈ L G 1 :=
  next_mem (i:=0) (mem_top x) y

lemma lc_square_by_generators (i j : ℕ) (hij : j ≤ i+1+(i+1)+1)
    (gen : ∀ u ∈ L G i, ∀ v : G, bracket u v ^ 2 ∈ L G j)
    {x : G} (hx : x ∈ L G (i+1)) : x ^ 2 ∈ L G j := by
  refine lc_induct (p:=fun z => z^2 ∈ L G j) x hx gen (by simp) ?_ ?_
  · intro u v hu hv h1 h2
    rw [← q_kill, map_pow, map_mul, (q_comm hu hv hij).mul_pow,
        ← map_pow, ← map_pow, (q_kill.mpr h1), (q_kill.mpr h2), mul_one]
  · intro u _ h
    rw [inv_pow]
    exact (L G j).inv_mem h

theorem sq_first (h : ExpFour G) (x y : G) : bracket x y ^ 2 ∈ L G 2 := by
  let f : G →* G ⧸ L G 2 := q 2
  have cx : Commute (f x) (bracket (f x) (f y)) := by
    rw [← br_map]
    exact q_comm (i:=0) (mem_top x) (br_base x y) le_rfl
  have cy : Commute (f y) (bracket (f x) (f y)) := by
    rw [← br_map]
    exact q_comm (i:=0) (mem_top y) (br_base x y) le_rfl
  have cc : Commute (f x ^ 2) (f y ^ 2) := by
    rw [← br_one,br_sq,sq_br,cx.inv_mul_cancel,← pow_two,← pow_mul,
        show 2*2=4 by rfl, q_law h 2, one_mul]
    have tmp := cy.pow_right 2
    exact (br_one _ _).mpr tmp.symm
  rw [← q_kill, map_pow, br_map]
  exact sq_pair (q_law h 2) _ _ cc (by rw [cx.inv_mul_cancel]; exact cx.pow_left 2)
    (by rw [cx.inv_mul_cancel]; exact cy.pow_left 2)

theorem sq_two (h : ExpFour G) {x : G} (hx : x ∈ L G 1) : x^2 ∈ L G 3 := by
  apply lc_square_by_generators 0 3 le_rfl _ hx
  intro a _ b
  have first {v : G} (hv : v ∈ L G 1) : v^2 ∈ L G 2 :=
    lc_square_by_generators 0 2 (by decide) (fun u _ z => sq_first h u z) hv
  have central (u v : G) : bracket (u^2) v ∈ L G 2 := by
    rw [← q_kill, br_map, map_pow, sq_br]
    have eq : Commute (q 2 u) (bracket (q 2 u) (q 2 v)) := by
      rw [← br_map]; exact q_comm (i:=0) (mem_top u) (br_base u v) le_rfl
    rw [eq.inv_mul_cancel, ← pow_two, ← br_map, ← map_pow, q_kill]
    exact sq_first h u v
  have third {v : G} (hv : v ∈ L G 2) : v^2 ∈ L G 3 := by
    apply lc_square_by_generators 1 3 (by decide) _ hv
    intro u hu w
    have hw := next_mem (first hu) w
    have hc := q_comm (k:=3) hu (next_mem hu w) (by decide)
    rw [← q_kill,sq_br,map_mul,map_mul,map_mul,map_inv,hc.inv_mul_cancel,
        ← pow_two,← map_pow,q_kill] at hw
    exact hw
  have commSq {u : G} (hu : u ∈ L G 1) (v : G) : Commute (q 3 (v^2)) (q 3 u) := by
    symm
    rw [← br_one, ← br_map, q_kill, br_sq]
    exact (L G 3).mul_mem (third (next_mem hu v)) (next_mem (next_mem hu v) v)
  have cc : Commute (q 3 a ^ 2) (q 3 b ^ 2) := by
    rw [← br_one, ← map_pow, ← map_pow, ← br_map, q_kill, br_sq]
    exact (L G 3).mul_mem (third (central a b)) (next_mem (central a b) b)
  have mem : a⁻¹ * bracket a b * a ∈ L G 1 :=
    Subgroup.Normal.conj_mem' inferInstance (bracket a b) (br_base a b) a
  rw [← q_kill, map_pow, br_map]
  apply sq_pair (q_law h 3) _ _ cc
  · simpa only [map_pow,map_mul,map_inv,br_map] using commSq mem a
  · simpa only [map_pow,map_mul,map_inv,br_map] using commSq mem b

theorem sq_shift (h : ExpFour G) (i : ℕ) {x : G} (hx : x ∈ L G (i+1)) :
    x^2 ∈ L G (i+3) := by
  induction i generalizing x with
  | zero => exact sq_two h hx
  | succ i ih =>
    apply lc_square_by_generators (i+1) (i+4) (by omega) _ hx
    intro a ha b
    have ha' : bracket (a^2) b ∈ L G (i+4) := next_mem (ih ha) b
    have hc := q_comm (k:=i+4) ha (next_mem ha b) (by omega)
    rw [← q_kill, sq_br, map_mul, map_mul, map_mul, map_inv, hc.inv_mul_cancel,
        ← pow_two, ← map_pow,q_kill] at ha'
    exact ha'

end Burnside
