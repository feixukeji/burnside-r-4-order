import Burnside.Orbit

/-! How elementary Nielsen moves imply the hypothesis on first differences. -/
namespace Burnside
open Subgroup
variable {G : Type*} [Group G] {P : G → Prop} {xs : Letter → G} {j : Letter}
    {a b : G}

def Saves (P : G → Prop) (f : G ≃* G) : Prop := ∀ z, P (f z) ↔ P z

def Replaces (xs : Letter → G) (P : G → Prop) (j : Letter) (b : G) : Prop :=
  ∃ f : G ≃* G, Saves P f ∧ (∀ i, i ≠ j → f (xs i) = xs i) ∧ f (xs j) = b

structure Moves (xs : Letter → G) (P : G → Prop) : Prop where
  gen : closure (Set.range xs) = ⊤
  fourth : ∀ i, xs i ^ 4 = 1
  swap : ∀ i, ∃ f : G ≃* G, Saves P f ∧ f (xs 0) = xs i
  neg : ∀ i, Replaces xs P i (xs i)⁻¹
  shear : ∀ i k, i ≠ k → Replaces xs P i (xs i * xs k)

lemma Replaces.chain (rep : Replaces xs P j a) (rep' : Replaces xs P j b)
    (t : G) (combination : ∀ f : G ≃* G, (∀ i, i ≠ j → f (xs i) = xs i) →
       f (xs j) = b → f a = t) : Replaces xs P j t := by
  obtain ⟨f,hf,fx,fa⟩ := rep
  obtain ⟨g,hg,gx,gb⟩ := rep'
  exact ⟨f.trans g,fun x => (hg _).trans (hf _),
    fun i hi => by simp only [MulEquiv.trans_apply,fx i hi,gx i hi],
    by rw [MulEquiv.trans_apply,fa];exact combination g gx gb⟩

def other (xs : Letter → G) (i : Letter) : Subgroup G :=
  closure (xs '' {j | j ≠ i})

lemma other_mem {k : Letter} (h : k ≠ j) : xs k ∈ other xs j :=
  subset_closure ⟨k,h,rfl⟩

lemma other_fixed {f : G ≃* G} (fix : ∀ i, i ≠ j → f (xs i) = xs i)
    (ha : a ∈ other xs j) : f a = a := by
  refine closure_induction (p:=fun z _ => f z = z) ?_ (map_one f) ?_ ?_ ha
  · rintro _ ⟨k,h,rfl⟩; exact fix k h
  · intro x y _ _ hx hy; rw [map_mul,hx,hy]
  · intro x _ hx; rw [map_inv,hx]

lemma Moves.right [Finite G] (m : Moves xs P) (ha : a ∈ other xs j) :
    Replaces xs P j (xs j * a) := by
  apply positive_induction (fun z => Replaces xs P j (xs j * z)) _ _ _ ha
  · rintro _ ⟨k,hk,rfl⟩;exact m.shear _ _ (Ne.symm hk)
  · exact ⟨MulEquiv.refl G,fun _ => Iff.rfl,fun _ _ => rfl,(mul_one _).symm⟩
  · intro u v _ hv hu' hv'
    apply hv'.chain hu'
    intro f h g
    rw [map_mul,g,other_fixed h (show v ∈ other xs j from hv),mul_assoc]

lemma Moves.conjugate [Finite G] (m : Moves xs P) (ha : a ∈ other xs j) :
    Replaces xs P j (a⁻¹ * xs j * a) := by
  have l : Replaces xs P j (a⁻¹ * xs j) := by
    have l1 : Replaces xs P j ((xs j*a)⁻¹) := by
      apply (m.neg j).chain (m.right ha)
      intro f _ h; rw [map_inv,h]
    apply l1.chain (m.neg j)
    intro f h e
    rw [map_inv,map_mul,e,other_fixed h ha];group
  apply l.chain (m.right ha)
  intro f h e
  rw [map_mul,map_inv,other_fixed h ha,e,mul_assoc]

lemma Moves.bump [Finite G] (m : Moves xs P) : Bumps xs P := by
  intro j r s
  suffices step : ∃ a : G, Replaces xs P j (xs j * a) ∧
      q 2 a = q 2 (bracket (xs r) (xs s)) by
    obtain ⟨a,⟨f,hf,fix,hj⟩,ha⟩ := step
    have eq : q 1 a = 1 :=
      (q_down ha (by decide : 1≤2)).trans (q_kill.mpr (br_base _ _))
    refine ⟨f, ⟨hf,?_⟩,fix,?_⟩
    · have key : q (G:=G) 1 = (q 1).comp (f : G →* G) := by
        apply MonoidHom.eq_of_eqOn_dense m.gen
        rintro _ ⟨i,rfl⟩
        change q 1 (xs i) = q 1 (f (xs i))
        by_cases e : i=j
        · rw [e,hj,map_mul,eq,mul_one]
        · rw [fix i e]
      intro u _
      exact DFunLike.congr_fun key u
    · simpa [delta,hj] using ha
  by_cases rs : r=s
  · subst s
    exact ⟨1, m.right (one_mem _), by simp [bracket]⟩
  by_cases rj : r=j
  · subst r
    refine ⟨bracket (xs j) (xs s), ?_,rfl⟩
    rw [show xs j * bracket (xs j) (xs s) = (xs s)⁻¹ * xs j * xs s by unfold bracket; group]
    exact m.conjugate (other_mem (Ne.symm rs))
  by_cases sj : s=j
  · subst s
    refine ⟨bracket (xs j) (xs r)⁻¹, ?_, ?_⟩
    · rw [show xs j * bracket (xs j) (xs r)⁻¹ =
          ((xs r)⁻¹)⁻¹ * xs j * (xs r)⁻¹ by unfold bracket;group]
      exact m.conjugate ((other xs j).inv_mem (other_mem rj))
    · rw [show bracket (xs j) (xs r)⁻¹ = xs r * bracket (xs r) (xs j) * (xs r)⁻¹ by
            unfold bracket;group,map_mul,map_mul,map_inv]
      exact (q_comm (all_zero _) (br_base _ _) (by decide)).mul_inv_cancel
  exact ⟨bracket (xs r) (xs s), m.right
    (by unfold bracket; exact (other xs j).mul_mem ((other xs j).mul_mem
      ((other xs j).mul_mem ((other xs j).inv_mem (other_mem rj))
        ((other xs j).inv_mem (other_mem sj))) (other_mem rj)) (other_mem sj)), rfl⟩

lemma Moves.deep [Finite G] (m : Moves xs P) (base : ∀ z ∈ L G 8, P (xs 0*z))
    (u : G) (hu : u ∈ L G 1) : P (xs 0*u) := by
  suffices aux : ∀ i, 1 ≤ i → i ≤ 8 → ∀ v ∈ L G i, P (xs 0*v) from aux 1 le_rfl (by decide) u hu
  intro i h1 h8
  induction h8 using Nat.decreasingInduction with
  | self => exact base
  | of_succ i hi ih =>
    intro v hv
    obtain ⟨_,f,hf,eq⟩ := reach_all m.gen m.bump i h1 hi.le hv
    let w := (xs 0)⁻¹ * f.symm (xs 0 * v)
    have hw : w ∈ L G (i+1) := by
      have same := preserve (f.symm : G →* G) eq
      change q (i+1) (f.symm (f (xs 0))) = q (i+1) (f.symm (xs 0 * v)) at same
      rw [MulEquiv.symm_apply_apply] at same
      exact q_eq.mp same
    apply (hf.symm.pred _).mp
    simpa [w] using ih (by omega) w hw

lemma Moves.oddAt [Finite G] (m : Moves xs P) (base : ∀ z ∈ L G 8, P (xs 0*z))
    {u : G} (ha : a ∈ other xs j)
    (h : q 1 u = q 1 (xs j * a) ∨ q 1 u = q 1 ((xs j)⁻¹ * a)) : P u := by
  obtain ⟨f,hf,hx⟩ := m.swap j
  have rep : ∃ v, Replaces xs P j v ∧ q 1 v = q 1 u := by
    rcases h with h|h
    · exact ⟨_,m.right ha,h.symm⟩
    · refine ⟨_,?_,h.symm⟩
      apply (m.right ha).chain (m.neg j)
      intro φ fix e
      rw [map_mul,e,other_fixed fix ha]
  obtain ⟨_,⟨g,hg,_,he⟩,eq⟩ := rep
  let r := f.trans g
  have move : q 1 (r (xs 0)) = q 1 u := by rw [show r (xs 0)=_ from MulEquiv.trans_apply _ _ _,hx,he,eq]
  have k := preserve (r.symm : G →* G) move
  change q 1 (r.symm (r (xs 0))) = q 1 (r.symm u) at k
  rw [MulEquiv.symm_apply_apply] at k
  have hz := m.deep base _ (q_eq.mp k)
  have pr : P (r.symm u) := by simpa using hz
  have full (z) : P (r z) ↔ P z := (hg _).trans (hf _)
  simpa using (full _).mpr pr
end Burnside
