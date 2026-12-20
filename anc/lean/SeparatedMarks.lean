import FaceMismatch

/-! A paired test which descends through the Engel relations and has value one on its own candidate is a separating coordinate for the entire weight. -/
namespace Br4.Polar
open Burnside Lists Forms LV Finset
noncomputable section
variable {s i : ℕ}
set_option maxHeartbeats 1100000

open NextMark Subgroup
variable {p q : Profile s i} {c : Fin s} {μ : Mark (i+1) → Fin s} {P : Chart (i+1)}

def CountsFor (μ : Mark (i+1) → Fin s) (p : Profile s i) (c : Fin s) :=
  ∀ j, (fiber μ j).length=p.val.count j + if j=c then 1 else 0

def Pass (hi : 3≤ i) (t : Paired μ P) :=
  relations s i ≤ ((t.test hi).restrict (K s i)).ker

def passed {hi : 3≤ i} {t : Paired μ P} (k : Pass hi t) : Space s i →* Multiplicative F :=
  QuotientGroup.lift _ _ k

lemma at_generator {hi : 3≤ i} {t : Paired μ P} (k : Pass hi t) (z : FullInput s i) :
    passed k (generator z)=t.test hi (entry s i z.val) := rfl

lemma pass_low (hs : 5≤s) (hi : 3≤ i) (t : Paired μ P)
    (n : i≠s) (m : i≠s+1) : Pass hi t := by
  intro u h
  have z : view s i u ∈ Engel.portion s i := h
  rw [Engel.outside _ _ hs n m,mem_bot] at z
  have e : u=1 := Subtype.ext (Subtype.ext z)
  rw [e];exact one_mem _

theorem other_profiles {hi : 3≤ i} {t : Paired μ P} (k : Pass hi t)
    (m : p∈chosen s i) (n : q∈chosen s i) (a : Anchor p c) (d : CountsFor μ p c)
    (ne : ¬exceptional p) (b : p≠q) : profile q ≤ (passed k).ker := by
  obtain ⟨j,g⟩ := mismatch m n a ne b
  rw [profile,closure_le]
  rintro _ ⟨z,r,rfl⟩
  rw [SetLike.mem_coe,MonoidHom.mem_ker,at_generator]
  apply Paired.short j
  rw [d,←Multiset.coe_count]
  exact (show p.val.count j+(if j=c then 1 else 0) < (label z).val.count j from by rw [r];exact g)

lemma by_test (hs : 5≤s) (hi : 4≤ i) (p : Chosen s i) (a : Anchor p.val c)
    (d : CountsFor μ p.val c) (ne : ¬exceptional p.val) {t : Paired μ P} (k : Pass (by omega) t)
    (b : (passed k (basisValue hi p)).toAdd=1) : Tests hi p := by
  refine ⟨passed k,fun q => ?_⟩
  split
  · rename_i e;subst q;exact b
  rename_i n
  have h := (chosen_iff q.val).mp q.property
  have z : basisValue hi q ∈ profile q.val := point_mem hs _ h.1 h.2.1
  rw [MonoidHom.mem_ker.mp
    (other_profiles k p.property q.property a d ne (fun e => n (Subtype.ext e.symm)) z),toAdd_one]

end
end Br4.Polar
