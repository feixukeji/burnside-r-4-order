import ExceptionReader

/-! An unconditional infinite family of repeated-letter layers, including the exceptional one-double case. -/
namespace Br4.Polar
open Burnside Lists Forms LV Finset
noncomputable section
variable {s i : ℕ}
set_option maxHeartbeats 1100000

variable {p : Profile s i}
def exceptional (p : Profile s i) :=
  exception (ordinary p).card (doubles p).card (s-(ordinary p).card)

def Tests (h : 4≤ i) (p : Chosen s i) :=
  ∃ ψ : Space s i →* Multiplicative F, ∀ q : Chosen s i,
    (ψ (basisValue h q)).toAdd=if q=p then 1 else 0

theorem exceptional_tests (hs : 5≤s) (hi : 4≤ i) (p : Chosen s i) (m : exceptional p.val) :
    Tests hi p := by
  obtain ⟨φ,g,e⟩ := one_double_test hs hi _ ((chosen_iff _).mp p.property).1 m
  refine ⟨φ,fun q => ?_⟩
  split
  · rename_i k;subst q;exact g
  rename_i n
  have k := (chosen_iff _).mp q.property
  have z : basisValue hi q ∈ profile q.val := point_mem hs _ k.1 k.2.1
  rw [MonoidHom.mem_ker.mp (e q.val (fun r => n (Subtype.ext r.symm)) z),toAdd_one]

lemma first_law (hs : 5≤s) (e : s%4≠3) : faceRule s (i:=s) (by omega) := by
  intro M B sub o d k
  have z : M.card≤s := by simpa using card_le_univ M
  unfold exception at k;omega

theorem first_tests (hs : 5≤s) (e : s%4≠3) :
    separatePoints s (i:=s) (by omega) := by
  intro p
  have k := (chosen_iff _).mp p.property
  have m := ordinary_bound p.val
  have z := profile_degree k.1
  apply exceptional_tests hs
  have o := k.2.1
  unfold exceptional exception;omega

theorem first_repeated (hs : 5≤s) (e : s%4≠3) :
    full s s=2^row s (s+1) :=
  row_from_points hs (by omega) (by omega) (by omega) (first_law hs e) (first_tests hs e)

end
end Br4.Polar
