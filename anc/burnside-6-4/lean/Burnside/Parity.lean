import Burnside.Nielsen

namespace Burnside
open Subgroup
variable {G : Type*} [Group G] {P : G → Prop} {xs : Letter → G} {i j : Letter}
    {a b z : G}

/-- Conjugates of letters and products of two distinct letters. -/
def Mark (xs : Letter → G) (y : G) : Prop :=
  ∃ g i v, (v = 1 ∨ ∃ j, j ≠ i ∧ v = xs j) ∧ y = g⁻¹ * (xs i * v) * g

def seeds (xs : Letter → G) : Set G := {u | ∃ y, Mark xs y ∧ u = y^2}
def squares (xs : Letter → G) := closure (seeds xs)

lemma seed_conj (hz : z ∈ seeds xs) (b : G) : b*z*b⁻¹ ∈ seeds xs := by
  obtain ⟨y,⟨g,i,v,hv,hy⟩,rfl⟩ := hz
  exact ⟨b*y*b⁻¹,⟨g*b⁻¹,i,v,hv, by rw [hy];group⟩,by simp only [pow_two];group⟩

instance squares_normal (xs : Letter → G) : (squares xs).Normal where
  conj_mem z hz b := by
    refine closure_induction (p:=fun z _ => b*z*b⁻¹ ∈ closure (seeds xs)) ?_ (by simp) ?_ ?_ hz
    · exact fun _ h => subset_closure (seed_conj h b)
    · intro u v _ _ hu hv
      rw [show b*(u*v)*b⁻¹ = b*u*b⁻¹*(b*v*b⁻¹) by group]
      exact Subgroup.mul_mem _ hu hv
    · intro u _ hu
      rw [show b*u⁻¹*b⁻¹ = (b*u*b⁻¹)⁻¹ by group]
      exact Subgroup.inv_mem _ hu

lemma seed_self (i : Letter) : xs i^2 ∈ squares xs :=
  subset_closure ⟨xs i,⟨1,i,1,Or.inl rfl,by simp⟩,rfl⟩

lemma comm_mod_squares [Finite G] (gen : closure (Set.range xs) = ⊤) :
    L G 1 ≤ squares xs := by
  let f := QuotientGroup.mk' (squares xs)
  have inv (i) : (f (xs i))⁻¹ = f (xs i) := by
    apply inv_eq_of_mul_eq_one_left
    rw [← pow_two, ← map_pow];exact (QuotientGroup.eq_one_iff _).mpr (seed_self _)
  have cc (i j : Letter) : Commute (f (xs i)) (f (xs j)) := by
    by_cases e : j=i
    · subst j;exact Commute.refl _
    have h : (xs i * xs j)^2 ∈ squares xs :=
      subset_closure ⟨xs i * xs j,⟨1,i,xs j,Or.inr ⟨j,e,rfl⟩,by simp⟩,rfl⟩
    have ht : f ((xs i * xs j)^2) = 1 := (QuotientGroup.eq_one_iff _).mpr h
    rw [map_pow,map_mul,pow_two] at ht
    have eq := inv_eq_of_mul_eq_one_left ht
    rw [mul_inv_rev,inv,inv] at eq
    exact eq.symm
  rw [show L G 1 = ⁅(⊤:Subgroup G),⊤⁆ from rfl,commutator_le]
  intro u _ v _
  rw [← QuotientGroup.eq_one_iff]
  change f ⁅u,v⁆ = 1
  simp only [commutatorElement_def,map_mul,map_inv]
  rw [← commutatorElement_def,commutatorElement_eq_one_iff_commute]
  have h (z) : z ∈ closure (Set.range xs) := by rw [gen];exact mem_top _
  refine positive_induction (fun u => Commute (f u) (f v)) ?_ (by simp) ?_ (h u)
  · rintro _ ⟨i,rfl⟩
    refine positive_induction (fun v => Commute (f (xs i)) (f v)) ?_ (by simp) ?_ (h v)
    · rintro _ ⟨j,rfl⟩;exact cc i j
    · intro a b _ _ ha hb;rw [map_mul];exact ha.mul_right hb
  · intro a b _ _ ha hb;rw [map_mul];exact ha.mul_left hb

lemma q1_comm (u v : G) : Commute (q 1 u) (q 1 v) :=
  q_comm (all_zero u) (all_zero v) le_rfl

lemma peel [Finite G] {s : Set Letter} {u : G} (hu : u ∈ closure (xs '' insert i s)) :
    ∃ v ∈ closure (xs '' s), ∃ n : ℕ, q 1 u = q 1 ((xs i)^n*v) := by
  refine positive_induction (fun u => ∃ v ∈ closure (xs '' s), ∃ n : ℕ,
    q 1 u = q 1 ((xs i)^n*v)) ?_ ⟨1,one_mem _,0,by simp⟩ ?_ hu
  · rintro _ ⟨k,hk,rfl⟩
    rcases hk with rfl|hk
    · exact ⟨1,one_mem _,1,by simp⟩
    · exact ⟨xs k,subset_closure ⟨k,hk,rfl⟩,0,by simp⟩
  · rintro a b _ _ ⟨v,hv,n,e1⟩ ⟨w,hw,m,e2⟩
    refine ⟨v*w, Subgroup.mul_mem _ hv hw, n+m, ?_⟩
    rw [map_mul,e1,e2,pow_add,map_mul,map_mul,map_mul,map_mul,map_mul]
    exact (q1_comm v (xs i^m)).mul_mul_mul_comm _ _

lemma peel_all [Finite G] (gen : closure (Set.range xs) = ⊤) (i : Letter) (u : G) :
    ∃ v ∈ other xs i, ∃ n : ℕ, q 1 u = q 1 ((xs i)^n*v) := by
  apply peel (i:=i) (s:={j|j≠i})
  rw [show insert i {j|j≠i} = Set.univ by ext j; simp; tauto,Set.image_univ,gen]
  exact mem_top _

lemma even_peel [Finite G] (gen : closure (Set.range xs) = ⊤) (i : Letter)
    (ha : a ∈ squares xs) : ∃ v ∈ other xs i, ∃ n : ℕ,
      q 1 a = q 1 ((xs i)^(2*n)*v) := by
  refine positive_induction (fun u => ∃ v ∈ other xs i, ∃ n : ℕ,
    q 1 u = q 1 ((xs i)^(2*n)*v)) ?_ ⟨1,one_mem _,0,by simp⟩ ?_ ha
  · rintro _ ⟨y,_,rfl⟩
    obtain ⟨v,hv,n,h⟩ := peel_all gen i y
    refine ⟨v^2,(other xs i).pow_mem hv 2,n,?_⟩
    rw [map_pow,h,map_mul,(q1_comm _ _).mul_pow, ← map_pow, ← map_pow,← pow_mul,
        Nat.mul_comm n 2,map_mul]
  · rintro a b _ _ ⟨v,hv,n,e1⟩ ⟨w,hw,m,e2⟩
    refine ⟨v*w, Subgroup.mul_mem _ hv hw,n+m,?_⟩
    rw [map_mul,e1,e2,Nat.mul_add,pow_add,map_mul,map_mul,map_mul,map_mul,map_mul]
    exact (q1_comm v (xs i^(2*m))).mul_mul_mul_comm _ _

lemma Moves.oddTimes [Finite G] (m : Moves xs P) (base : ∀ z ∈ L G 8, P (xs 0*z))
    {u s v : G} (hv : v ∈ other xs i) (hs : s ∈ squares xs)
    (hu : q 1 u = q 1 (xs i*v*s)) : P u := by
  obtain ⟨w,hw,n,e⟩ := even_peel m.gen i hs
  apply m.oddAt base ((other xs i).mul_mem hv hw)
  have eq : q 1 u = q 1 (xs i^(1+2*n)*(v*w)) := by
    rw [hu,map_mul,e,pow_add,pow_one,map_mul,map_mul,map_mul,map_mul,map_mul]
    exact (q1_comm v (xs i^(2*n))).mul_mul_mul_comm _ _
  rw [pow_eq_pow_mod _ (m.fourth i)] at eq
  rcases (show (1+2*n)%4 = 1 ∨ (1+2*n)%4 = 3 by omega) with e|e
  · left; rwa [e,pow_one] at eq
  · right
    have h : (xs i)⁻¹ = xs i^3 := by
      apply inv_eq_of_mul_eq_one_left;rw [← pow_succ];exact m.fourth i
    rw [h];rwa [e] at eq

lemma Moves.times_mark [Finite G] (m : Moves xs P) (base : ∀ z ∈ L G 8, P (xs 0*z))
    {s y : G} (hs : s ∈ squares xs) (hy : Mark xs y) : P (s*y) := by
  obtain ⟨g,i,v,hv,rfl⟩ := hy
  have h : v ∈ other xs i := by
    rcases hv with rfl|⟨j,hj,rfl⟩
    · exact one_mem _
    · exact other_mem hj
  apply m.oddTimes base h hs
  rw [map_mul,(q1_comm _ _).eq,map_mul (q _) (xs i * v) s,map_mul,map_mul,map_inv,
    (q1_comm g (xs i*v)).inv_mul_cancel]

lemma Moves.all_of_even [Finite G] (m : Moves xs P)
    (base : ∀ z ∈ L G 8, P (xs 0*z))
    (even : ∀ s ∈ squares xs, P s) (u : G) : P u := by
  suffices aux : ∀ T : Set Letter, T.Finite → ∀ a ∈ closure (xs '' T),
      ∀ s ∈ squares xs, P (a*s) by
    have hu : u ∈ closure (xs '' Set.univ) := by rw [Set.image_univ,m.gen];exact mem_top _
    simpa using aux _ Set.finite_univ u hu 1 (one_mem _)
  intro T hT
  induction T,hT using Set.Finite.induction_on with
  | empty =>
    intro a ha s hs
    simp only [Set.image_empty,closure_empty,mem_bot] at ha
    simpa [ha] using even s hs
  | @insert i T hi hT ih =>
    intro a ha s hs
    obtain ⟨v,hv,n,e⟩ := peel ha
    have hv' : v ∈ other xs i := closure_mono (Set.image_mono
      (show T ⊆ {j|j≠i} from fun j hj hji => hi (hji ▸ hj))) hv
    let k := n/2
    have hn : n=2*k ∨ n=1+2*k := by unfold k;omega
    have hs' := (squares xs).mul_mem ((squares xs).pow_mem (seed_self i) k) hs
    rcases hn with hn|hn
    · have ht : q 1 (v*((xs i^2)^k*s)) = q 1 (a*s) := by
        rw [map_mul (q _) a s,e,hn, pow_mul, map_mul (q _) _ v, (q1_comm _ v).eq,
          ← map_mul, ← map_mul, mul_assoc]
      have e' := comm_mod_squares m.gen (q_eq.mp ht)
      have ed := (squares xs).mul_mem hs' e'
      have hp := ih v hv _ ed
      rw [← mul_assoc, mul_inv_cancel_left] at hp
      exact hp
    · apply m.oddTimes base hv' hs'
      rw [map_mul (q _) a s,e,hn,pow_add,pow_one,pow_mul, map_mul (q _) (xs i*_),
        map_mul (q _) (xs i) _, mul_assoc, (q1_comm _ v).mul_mul_mul_comm]
      simp only [map_mul]
end Burnside
