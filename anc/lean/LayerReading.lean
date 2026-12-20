import MergedFamilies

/-! The actual full-support quotient gives a homogeneous reading concentrated at its own index. At index at least two its underlying additive group is binary. -/
namespace Br4.Polar
open Burnside Lists Forms LV Finset
noncomputable section
variable {s i : ℕ}
set_option maxHeartbeats 1100000

attribute [scoped instance] ab
abbrev Result (s i : ℕ) := Additive (Space s i)

lemma d_exact (hi : 2≤ i) : D (B s) i = L (B s) i := by
  rcases i with _|_|i
  · contradiction
  · contradiction
  rfl

def supportMap (s i : ℕ) : layer s i →* K s i :=
  (keep s i s).codRestrict (K s i) (Engel.keep_lands s i)

def evalLayer (s i : ℕ) : ↥(L (B s) i) →* Space s i :=
  (project s i).comp ((supportMap s i).comp (projectLayer s i))

lemma eval_kill {u : B s} (m : u ∈ L (B s) i) (h : Engel.In (B s) i u) :
    evalLayer s i ⟨u,m⟩=1 := by
  let v := projectLayer s i ⟨u,m⟩
  change project s i (supportMap s i v) = 1
  rw [←MonoidHom.mem_ker,project,QuotientGroup.ker_mk']
  have hv : v.val ∈ R s i := ⟨u,h,rfl⟩
  exact ⟨⟨_,Engel.keep_lands s i v,rfl⟩,project_R _ hv _⟩

lemma eval_generator (z : FullInput s i) (m : word s i z.val ∈ L (B s) i) :
    evalLayer s i ⟨word s i z.val,m⟩ = generator z := by
  have k : supportMap s i (projectLayer s i ⟨word s i z.val,m⟩) = raw z := by
    apply Subtype.ext
    change keep s i s (entry s i z.val) = entry s i z.val
    rw [keep_entry,if_pos z.property]
  exact congrArg (project s i) k

open scoped Classical in
def output (s i : ℕ) (u : B s) := if m : u ∈ L (B s) i then evalLayer s i ⟨u,m⟩ else 1

lemma output_at {u : B s} (m : u ∈ L (B s) i) :
    output s i u=evalLayer s i ⟨u,m⟩ := dif_pos m

def evaluate (s : ℕ) (hi : 2≤ i) : Fold.Reading (B s) (Result s i) where
  run j u := Multiplicative.ofAdd (Additive.ofMul (if j=i then output s i u else 1))
  mul := by
    intro j a b m n
    by_cases k : j=i
    · subst j
      rw [d_exact hi] at m n
      simp only [if_true,output_at m,output_at n,output_at ((L _ _).mul_mem m n)]
      exact map_mul (evalLayer s i) ⟨a,m⟩ ⟨b,n⟩
    simp [k]
  kill := by
    intro j a m
    by_cases k : j=i
    · subst j
      have h := Engel.inside (law s) m
      rw [d_exact hi] at h
      simp only [if_true,output_at h,eval_kill h m,ofMul_one,ofAdd_zero]
    simp [k]

lemma result_two (v : Space s i) : v*v=1 := by
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (relations s i) v
  obtain ⟨a,b⟩ := project_onto _ _ u.val
  have m : supportMap s i (projectLayer s i a)=u :=
    Subtype.ext (by rw [b];exact keep_fixed _ _ _ _ u.property)
  change project s i u * project s i u=1
  rw [←m]
  change evalLayer s i a * evalLayer s i a=1
  rw [←map_mul]
  apply eval_kill
  change Engel.In (B s) i (a.val*a.val)
  rw [←pow_two]
  exact .deep (D_square (law s) (L_le_D _ _ a.property))

scoped instance resultModule : Module F (Result s i) :=
  AddCommGroup.zmodModule (n:=2) (by
    intro v
    rw [two_smul]
    exact congrArg Additive.ofMul (result_two v.toMul))

end
end Br4.Polar
