import Burnside.Cubic

namespace Burnside
open Subgroup
variable {R G : Type*} [Ring R] [Group G]

/-- The conditions on the homogeneous cutoffs verified by the table. -/
structure Filtration (R : Type*) [Ring R] where
  J : ℕ → AddSubgroup R
  base : J 0 = ⊤
  down : Antitone J
  mul : ∀ {i j : ℕ} {u v : R}, u ∈ J i → v ∈ J j → u*v ∈ J (i+j)
  stop : J 18 = ⊥

namespace Filtration
variable (f : Filtration R) {a b : R} {i j k : ℕ}

lemma zero (a : R) : a ∈ f.J 0 := by rw [f.base];exact AddSubgroup.mem_top _

lemma times (ha : a ∈ f.J i) (hb : b ∈ f.J j) (w : k ≤ i+j) : a*b ∈ f.J k :=
  f.down w (f.mul ha hb)

lemma right (ha : a ∈ f.J i) (z : R) : a*z ∈ f.J i :=
  f.mul ha (f.zero z)

lemma left (ha : a ∈ f.J i) (z : R) : z*a ∈ f.J i :=
  f.times (f.zero z) ha (by omega)

lemma nine (ha : a ∈ f.J 9) (hb : b ∈ f.J 9) : a*b = 0 := by
  apply AddSubgroup.mem_bot.mp
  rw [←f.stop]
  exact f.mul ha hb

lemma sandwich (ha : a ∈ f.J 9) : Cubic.Sandwich a :=
  fun z => f.nine (f.right ha z) ha
end Filtration

namespace Cubic
variable [CharP R 2] {ρ : G →* R} {a b z : G}
    {X : R} {xs : Letter → G} {i j : ℕ}

lemma br_exact (ρ : G →* R) (a b : G) : inc ρ (bracket a b) =
    ρ a⁻¹ * ρ b⁻¹ * (inc ρ a * inc ρ b + inc ρ b * inc ρ a) := by
  have commute : inc ρ a * inc ρ b + inc ρ b * inc ρ a =
      ρ a * ρ b + ρ b * ρ a := by
    rw [← show ρ a * ρ b + ρ b * ρ a + (0:R) = _ from add_zero _]
    conv_rhs => rhs;rw [← CharTwo.add_self_eq_zero (ρ a + ρ b + 1)]
    unfold inc; noncomm_ring
  rw [commute,mul_add,← mul_assoc,← mul_assoc (ρ a⁻¹ * ρ b⁻¹) (ρ b),
      mul_assoc (ρ a⁻¹) (ρ b⁻¹) (ρ b),← map_mul ρ b⁻¹ b, inv_mul_cancel,map_one,mul_one,
      ← map_mul ρ a⁻¹ a,inv_mul_cancel,map_one]
  simp [inc,bracket]

lemma br_deg (f : Filtration R) (ha : inc ρ a ∈ f.J i)
    (hb : inc ρ b ∈ f.J j) : inc ρ (bracket a b) ∈ f.J (i+j) := by
  rw [br_exact]
  exact f.left ((f.J _).add_mem (f.mul ha hb) (f.times hb ha (by omega))) _

omit [CharP R 2] in
lemma inv_inc (ρ : G →* R) (a : G) : inc ρ a⁻¹ = ρ a⁻¹ * inc ρ a := by
  simp only [inc,mul_add,mul_one,← map_mul,inv_mul_cancel,map_one]
  exact add_comm _ _

lemma map_deg (f : Filtration R) (base : ∀ a, inc ρ a ∈ f.J 1)
    (i : ℕ) {u : G} (hu : u ∈ L G i) : inc ρ u ∈ f.J (i+1) := by
  induction i generalizing u with
  | zero => exact base _
  | succ i ih =>
    refine lc_induct (p:=fun z => inc ρ z ∈ f.J (i+2)) u hu ?_ ?_ ?_ ?_
    · exact fun x hx y => br_deg (i:=i+1) (j:=1) f (ih hx) (base y)
    · simp [inc,CharTwo.add_self_eq_zero]
    · intro x y _ _ hx hy
      rw [inc_mul]
      exact (f.J _).add_mem ((f.J _).add_mem (f.right hx _) hx) hy
    · intro x _ hx; rw [inv_inc];exact f.left hx _

end Cubic

def iter (xs : Letter → G) : ℕ → Set G
  | 0 => seeds xs
  | n+1 => {g | ∃ u ∈ iter xs n, ∃ y, g = bracket u y}

lemma iter_conj (xs : Letter → G) (n : ℕ) {a : G}
    (ha : a ∈ iter xs n) (b : G) : b * a * b⁻¹ ∈ iter xs n := by
  induction n generalizing a with
  | zero => exact seed_conj ha b
  | succ n ih =>
    obtain ⟨v,hv,w,rfl⟩ := ha
    exact ⟨_,ih hv, b*w*b⁻¹, by unfold bracket;group⟩

instance iter_normal (xs : Letter → G) (n : ℕ) : (closure (iter xs n)).Normal where
  conj_mem z hz b := by
    refine closure_induction (p:=fun z _ => b*z*b⁻¹ ∈ closure (iter xs n)) ?_ (by simp) ?_ ?_ hz
    · exact fun _ h => subset_closure (iter_conj xs n h b)
    · intro u v _ _ hu hv
      rw [show b*(u*v)*b⁻¹ = b*u*b⁻¹*(b*v*b⁻¹) by group]
      exact Subgroup.mul_mem _ hu hv
    · intro u _ hu
      rw [show b*u⁻¹*b⁻¹ = (b*u*b⁻¹)⁻¹ by group]
      exact Subgroup.inv_mem _ hu

lemma iter_covers [Finite G] {xs : Letter → G} (gen : closure (Set.range xs) = ⊤)
    (n : ℕ) : L G (n+1) ≤ closure (iter xs n) := by
  induction n with
  | zero => exact comm_mod_squares gen
  | succ n ih =>
    rw [step, commutator_le]
    intro u hu v _
    let T := closure (iter xs (n+1))
    have aux {a : G} (ha : a ∈ closure (iter xs n)) : bracket a v⁻¹ ∈ T := by
      apply positive_induction (fun z => bracket z v⁻¹ ∈ T) _ _ _ ha
      · intro y hy;exact subset_closure ⟨y,hy,v⁻¹,rfl⟩
      · simp [bracket]
      · intro a b _ _ ha hb
        rw [br_mul]
        exact T.mul_mem (Subgroup.Normal.conj_mem' inferInstance _ ha b) hb
    change ⁅u,v⁆ ∈ T
    simpa only [br_inv,inv_inv] using aux ((closure _).inv_mem (ih hu))

namespace Cubic
variable [CharP R 2] {ρ : G →* R} {xs : Letter → G} {X : R}

structure Conditions (ρ : G →* R) (xs : Letter → G) (f : Filtration R) : Prop where
  moves : Moves xs (cube ρ)
  ideal : ∀ u : G, inc ρ u ∈ f.J 1
  marked : ∀ y, Mark xs y → cube ρ y ∧ Balanced (inc ρ y)
  traceEq : ∀ u : G, D (inc ρ (xs 0)) (ρ u + ρ u⁻¹) = 0

variable {f : Filtration R}

lemma iter_ok (s : Conditions ρ xs f) (i : ℕ) {u : G} (hu : u ∈ iter xs i) :
    inc ρ u ∈ f.J (i+2) ∧ Sandwich (inc ρ u) ∧ Traced ρ (inc ρ (xs 0)) (inc ρ u) := by
  induction i generalizing u with
  | zero =>
    obtain ⟨y,hy,rfl⟩ := hu
    obtain ⟨h,b⟩ := s.marked _ hy
    refine ⟨?_,by rw [inc_sq];exact sSand h b,trace_seed s.traceEq h⟩
    rw [inc_sq,pow_two]
    exact f.mul (i:=1) (j:=1) (s.ideal y) (s.ideal y)
  | succ i ih =>
    obtain ⟨u,h,v,rfl⟩ := hu
    obtain ⟨m,p,t⟩ := ih h
    refine ⟨br_deg (i:=i+2) (j:=1) f m (s.ideal v), ?_, ?_⟩
    · rw [br_inc p];exact sandwich_both p v
    · rw [br_inc p];exact trace_add t (trace_conj t v)

lemma inc_trace9 [Finite G] (s : Conditions ρ xs f) {u : G} (hu : u ∈ L G 8) :
    inc ρ u ∈ f.J 9 ∧ Traced ρ (inc ρ (xs 0)) (inc ρ u) := by
  have mem := iter_covers s.moves.gen 7 hu
  apply positive_induction (fun u => inc ρ u ∈ f.J 9 ∧ Traced ρ (inc ρ (xs 0)) (inc ρ u))
    _ _ _ mem
  · intro a ha
    obtain ⟨m,_,t⟩ := iter_ok s 7 ha
    exact ⟨m,t⟩
  · simp [inc,CharTwo.add_self_eq_zero,Traced,D,conj]
  · rintro u v _ _ ⟨mu,tu⟩ ⟨mv,tv⟩
    rw [inc_mul, f.nine mu mv,zero_add]
    exact ⟨(f.J 9).add_mem mu mv,trace_add tu tv⟩

/-- The cubic criterion for every word, beyond the 163 search samples. -/
theorem criterion [Finite G] (s : Conditions ρ xs f) : ∀ g, cube ρ g := by
  have hx : cube ρ (xs 0) :=
    (s.marked _ ⟨1,0,1,Or.inl rfl,by simp⟩).1
  have base (z : G) (hz : z ∈ L G 8) : cube ρ (xs 0*z) := by
    obtain ⟨m,t⟩ := inc_trace9 s hz
    rw [cube_iff,E_step hx (f.sandwich m), D_eq_E hx]
    simpa [conj] using t 1
  have even (u : G) (hu : u ∈ squares xs) : cube ρ u := by
    have act (a b : G) (ha : a ∈ squares xs) (hb : b ∈ seeds xs)
        (hc : cube ρ a) : cube ρ (a*b) := by
      obtain ⟨y,hy,rfl⟩ := hb
      obtain ⟨cy,by'⟩ := s.marked y hy
      have ha' := (squares xs).mul_mem ha (show y^2 ∈ squares xs from subset_closure ⟨y,hy,rfl⟩)
      apply even_step cy by' hc (s.moves.times_mark base ha hy)
      rw [show y^3=y^2*y by rw [pow_succ], ←mul_assoc]
      exact s.moves.times_mark base ha' hy
    refine closure_induction_right (p:=fun z _ => cube ρ z) ?_ (fun a ha b hb => act a b ha hb) ?_ hu
    · simp [cube,inc,CharTwo.add_self_eq_zero]
    · intro a ha b hb h1
      have eq := inv_mark (ρ:=ρ) (x:=b) (by
        obtain ⟨y,hy,rfl⟩ := hb
        rw [inc_sq]
        exact sSand (s.marked _ hy).1 (s.marked _ hy).2)
      have t := act a b ha hb h1
      simpa only [cube,inc,map_mul,eq] using t
  exact s.moves.all_of_even base even

end Cubic
end Burnside
