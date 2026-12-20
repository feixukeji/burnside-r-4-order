import ChangeGroup
import PairedDescent

/-! Compatibility with block polarization on the actual quotient. Full-support projection in the source does not change the reading. -/
namespace Br4.Polar
open Burnside Lists Forms LV Finset
noncomputable section
variable {s i : ℕ}
set_option maxHeartbeats 1100000

open Subgroup
variable {p : Profile s i}

lemma plan_hit (p : Profile s i) (j : Fin s) :
    j ∈ (List.finRange (i+1)).map (plan p) := by
  change j∈marks (plan p)
  rw [plan_eq]
  exact (mem_filter.mp p.property).2 _

lemma plan_keep (p : Profile s i) (v : layer s i) :
    polar (plan p) (keep s i s v) = polar (plan p) v := by
  have b : (⊤ : Subgroup (layer s i)) ≤
      ((polar (plan p)).comp (keep s i s)).eqLocus (polar (plan p)) := by
    rw [←generates,closure_le]
    rintro _ ⟨z,rfl⟩
    change polar (plan p) (keep s i s (entry s i z))=polar (plan p) (entry s i z)
    rw [keep_entry]
    split
    · rfl
    rename_i h
    rw [map_one]
    refine (other _ _ ?_).symm
    intro k
    apply h
    intro j m
    let a : Fin s := ⟨j,mem_range.mp m⟩
    exact (inputs_mem s i z a).mpr (k.mem_iff.mpr (plan_hit p a))
  exact b (mem_top v)

def topRead (hi : 4≤ i) (ψ : Marks.multilinear (i+1) →* Multiplicative F) :
    Space (i+1) i →* Multiplicative F :=
  QuotientGroup.lift (relations (i+1) i) ψ (by
    intro u m
    rw [MonoidHom.mem_ker]
    have e : view (i+1) i u ∈ Engel.portion (i+1) i := m
    rw [Engel.outside _ _ (by omega) (by omega) (by omega),mem_bot] at e
    have eq : u=1 := Subtype.ext (Subtype.ext e)
    rw [eq,map_one])

def onTop (hi : 4≤ i) (ψ : Marks.multilinear (i+1) →* Multiplicative F) :=
  Fold.after (evaluate (i+1) (i:=i) (by omega)) (scalar (topRead hi ψ))

lemma top_eq (hi : 4≤ i) (ψ : Marks.multilinear (i+1) →* Multiplicative F)
    {u : B (i+1)} (m : u ∈ L (B (i+1)) i) :
    ((onTop hi ψ).run i u).toAdd =
      (ψ (projectFull i (projectLayer _ _ ⟨u,m⟩))).toAdd := by
  change (topRead hi ψ (if i=i then output (i+1) i u else 1)).toAdd=_
  rw [if_pos rfl,output_at m]
  rfl

theorem compatible (hi : 4≤ i) (ψ : Marks.multilinear (i+1) →* Multiplicative F)
    (p : Profile s i) :
    Fold.Compatible (expand (plan p)) (evaluate s (i:=i) (by omega)) (onTop hi ψ)
      (scalar (test hi ψ p)) := by
  intro j a m
  by_cases e : j=i
  · subst j
    rw [d_exact (by omega)] at m
    rw [top_eq hi ψ (map_L (expand (plan p)) m)]
    change (test hi ψ p (if i=i then output s i a else 1)).toAdd=_
    rw [if_pos rfl,output_at m]
    change (ψ (polar (plan p) (keep s i s (projectLayer _ _ ⟨a,m⟩)))).toAdd=_
    rw [plan_keep]
    rfl
  change (test hi ψ p (if j=i then output s i a else 1)).toAdd=
    (topRead hi ψ (if j=i then output (i+1) i (expand (plan p) a) else 1)).toAdd
  rw [if_neg e,if_neg e,map_one (test hi ψ p),map_one (topRead hi ψ)]

end
end Br4.Polar
