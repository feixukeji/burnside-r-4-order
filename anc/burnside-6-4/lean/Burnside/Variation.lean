import Burnside.Spanning

/-! Congruences, substitution differences and substitutions on actual sections. -/
namespace Burnside
open Subgroup
variable {G : Type*} [Group G] {i j k : ℕ} {a b c : G}

lemma all_zero (a : G) : a ∈ L G 0 := mem_top _

lemma q_down (h : q i a = q i b) (hi : j ≤ i) : q j a = q j b :=
  q_eq.mpr (down (q_eq.mp h) hi)

lemma preserve (f : G →* G) (h : q i a = q i b) : q i (f a) = q i (f b) := by
  rw [q_eq,← map_inv,← map_mul]
  exact map_L f (q_eq.mp h)

lemma q_br_left (h : q i a = q i b) (hc : c ∈ L G j) (w : k ≤ i+j+1) :
    q k (bracket a c) = q k (bracket b c) := by
  have hh := q_eq.mp h
  have commute := q_comm (k:=k) hh (br_weight (all_zero a) hc) (by omega)
  conv_rhs => rw [show b = a*(a⁻¹*b) by group]
  rw [br_mul, map_mul, map_mul, map_mul, map_inv,commute.inv_mul_cancel,
      q_kill.mpr (down (br_weight hh hc) w),mul_one]

lemma q_br_right (h : q i a = q i b) (hc : c ∈ L G j) (w : k ≤ i+j+1) :
    q k (bracket c a) = q k (bracket c b) := by
  rw [← br_swap a,← br_swap b,map_inv,map_inv,q_br_left h hc w]

def delta (f : G →* G) (u : G) := u⁻¹ * f u

def Fixed (f : G →* G) (i : ℕ) : Prop :=
  ∀ ⦃z⦄, z ∈ L G i → q (i+1) z = q (i+1) (f z)

lemma fixed_mem {f : G →* G} (h : Fixed f i) (ha : a ∈ L G i) :
    delta f a ∈ L G (i+1) := q_eq.mp (h ha)

lemma fixed_step {f : G →* G} (all : Fixed f 0) (now : Fixed f i) :
    Fixed f (i+1) := by
  intro z hz
  refine lc_induct (p:=fun t => q (i+2) t = q (i+2) (f t)) z hz ?_ (by simp) ?_ ?_
  · intro a ha b
    rw [br_map f]
    exact (q_br_left (now ha) (all_zero b) le_rfl).trans
      (q_br_right (k:=i+2) (all (all_zero b)) (map_L f ha) (by omega))
  · intro u v _ _ h k
    simp only [map_mul,h,k]
  · intro u _ h
    simp only [map_inv,h]

lemma fixed_all {f : G →* G} (h : Fixed f 0) (i : ℕ) : Fixed f i := by
  induction i with
  | zero => exact h
  | succ i ih => exact fixed_step h ih

lemma delta_mul {f : G →* G} (h : Fixed f i) (ha : a ∈ L G i) (hb : b ∈ L G j)
    (bound : k ≤ j+(i+1)+1) :
    q k (delta f (a*b)) = q k (delta f a) * q k (delta f b) := by
  have hc := q_comm hb (fixed_mem h ha) bound
  rw [show delta f (a*b) = b⁻¹*delta f a*b*delta f b by simp only [delta,map_mul]; group,
    map_mul, map_mul, map_mul, map_inv, hc.inv_mul_cancel]

lemma delta_congr {f : G →* G} (h : Fixed f i) (h' : Fixed f (i+1))
    (ha : a ∈ L G i) (hab : q (i+1) a = q (i+1) b) :
    q (i+2) (delta f a) = q (i+2) (delta f b) := by
  have he := q_eq.mp hab
  conv_rhs => rw [show b = a*(a⁻¹*b) by group]
  rw [delta_mul h ha he (by omega),q_kill.mpr (fixed_mem h' he),mul_one]

lemma delta_lower {f : G →* G} (all : Fixed f 0) (ha : a ∈ L G i)
    (hb : b ∈ L G j) (fix : f b = b) (w : k ≤ i+j+3) :
    q k (delta f (bracket a b)) = q k (bracket (delta f a) b) := by
  have hm := fixed_mem (fixed_all all i) ha
  have hc := q_comm (k:=k) hm (br_weight ha hb) (by omega)
  rw [delta,br_map,fix]
  conv_lhs => rhs; rhs; lhs; rw [show f a = a*delta f a by simp [delta]]
  rw [br_mul, map_mul, map_inv, map_mul, map_mul, map_mul, map_inv,
    hc.inv_mul_cancel,inv_mul_cancel_left]

def Invisible (u : G) : Prop :=
  ∀ (i : ℕ) (z : G), z ∈ L G i → bracket u z ∈ L G (i+2)

lemma Invisible.mul {a b : G} (ha : Invisible a) (hb : Invisible b) : Invisible (a*b) := by
  intro i z hz
  rw [br_mul]
  exact (L G _).mul_mem
    (Subgroup.Normal.conj_mem' inferInstance _ (ha i z hz) b) (hb i z hz)

lemma Invisible.conj {a : G} (ha : Invisible a) (b : G) : Invisible (b⁻¹*a*b) := by
  intro i z hz
  rw [show bracket (b⁻¹*a*b) z = b⁻¹ * bracket a (b*z*b⁻¹) * b by unfold bracket; group]
  exact Subgroup.Normal.conj_mem' inferInstance _
    (ha i _ (Subgroup.Normal.conj_mem inferInstance z hz b)) b

lemma Invisible.square (h : ExpFour G) (a : G) : Invisible (a^2) := by
  intro i z hz
  rw [← br_swap]
  exact (L G _).inv_mem (br_y_sq_mem h hz _)

lemma Invisible.second {a b : G} (ha : Invisible a) (hb : b ∈ L G i) (c : G) :
    q (i+2) (bracket b (c*a)) = q (i+2) (bracket b c) := by
  have aux : bracket b a ∈ L G (i+2) := by
    rw [← br_swap]; exact (L G _).inv_mem (ha i b hb)
  rw [br_right, map_mul, q_kill.mpr aux, one_mul, map_mul,map_mul,map_inv,
    (q_comm (all_zero a) (next_mem hb c) (by omega)).inv_mul_cancel]

lemma central_displacement {f : G →* G} (h : ExpFour G) {d : ℕ}
    (xs : Fin d → G) (gen : closure (Set.range xs) = ⊤)
    (hyp : ∀ t, Invisible (delta f (xs t))) (i : ℕ) :
    Fixed f (i+1) := by
  have every (a : G) : Invisible (delta f a) := by
    have ha : a ∈ closure (Set.range xs) := by rw [gen];exact mem_top _
    apply generate_positive h (fun a => Invisible (delta f a)) _ _ _ ha
    · rintro _ ⟨t,rfl⟩;exact hyp t
    · intro j z _;simp [delta,bracket]
    · intro u v _ _ hu hv
      rw [show delta f (u*v) = v⁻¹*delta f u*v*delta f v by simp only [delta,map_mul];group]
      exact (hu.conj v).mul hv
  have right (j : ℕ) (a : G) (ha : a ∈ L G j) (b : G) :
      q (j+2) (bracket a b) = q (j+2) (bracket a (f b)) := by
    simpa [delta] using ((every b).second ha b).symm
  induction i with
  | zero =>
    intro z hz
    refine lc_induct (p:=fun t => q 2 t = q 2 (f t)) (i:=0) z hz ?_ (by simp) ?_ ?_
    · intro a _ b
      rw [br_map f]
      apply (right 0 a (all_zero a) b).trans
      rw [← br_swap (f b) a,← br_swap (f b) (f a),map_inv,map_inv,right 0 (f b) (all_zero _) a]
    · intro u v _ _ e1 e2; simp only [map_mul,e1,e2]
    · intro u _ e1; simp only [map_inv,e1]
  | succ i ih =>
    intro z hz
    refine lc_induct (p:=fun t => q (i+3) t = q (i+3) (f t)) (i:=i+1) z hz ?_ (by simp) ?_ ?_
    · intro a ha b
      rw [br_map f]
      apply (q_br_left (ih ha) (all_zero b) le_rfl).trans
      exact right _ _ (map_L f ha) b
    · intro u v _ _ h1 h2; simp only [map_mul,h1,h2]
    · intro u _ h1; simp only [map_inv,h1]

def beta (y : B 6) : B 6 →* B 6 := subst (fun j => if j=0 then x j * y^2 else x j)

theorem beta_fixed (y : B 6) (i : ℕ) : Fixed (beta y) (i+1) := by
  apply central_displacement (law 6) x (generated 6) _ i
  intro t
  by_cases h : t=0
  · simpa [delta,beta,h] using Invisible.square (law 6) y
  · intro j z hz; simp [delta,beta,h,bracket]

end Burnside
