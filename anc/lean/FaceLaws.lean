import FaceCard
import Faces

/-! The star relations imply the full spanning assertion at a fixed support and weight. All vector values are in the actual quotient. -/
namespace Br4.Polar
open Burnside Lists Forms LV Finset
noncomputable section
variable {s i : ℕ}
set_option maxHeartbeats 1100000

open Subgroup
def faceValue (h : 4≤ i) (M D : Labels s) : Space s i :=
  (keyAt (by omega) (univ \ M) D (M \ D)).toMul

def faceRule (s : ℕ) (h : 4≤ i) :=
  ∀ M B : Labels s, B ⊆ M → M.card%2=1 →
    i+1=3*(s-M.card)+M.card+(B.card+1) →
    ¬exception M.card (B.card+1) (s-M.card) →
    ∏ j ∈ M \ B, faceValue h M (insert j B)=1

def basisValue (h : 4≤ i) (p : Chosen s i) := (pointAt (by omega) p.val).toMul
def candidateSpan (s : ℕ) (h : 4≤ i) := closure (Set.range (basisValue (s:=s) h))

lemma basis_belongs (hs : 5≤s) (h : 4≤ i) (p : Chosen s i) :
    basisValue h p ∈ collective s h := by
  have a := (chosen_iff _).mp p.property
  exact Subgroup.mem_iSup_of_mem p.val (point_in_kernel hs h a.1 a.2.1)

lemma candidate_sub (hs : 5≤s) (h : 4≤ i) : candidateSpan s h ≤ collective s h := by
  rw [candidateSpan,closure_le]
  rintro _ ⟨p,rfl⟩
  exact basis_belongs hs h p

lemma face_mem (h : 4≤ i) {M D : Labels s} (sub : D ⊆ M)
    (e : i+1=3*(s-M.card)+M.card+D.card) (k : Pick M D) :
    faceValue h M D∈candidateSpan s h := by
  obtain ⟨p,g,r⟩ := make_profile sub e
  have a : ordinary p=M := congrArg Sigma.fst r
  have b : doubles p=D := congrArg (fun t : Shape s => t.2) r
  have cp : p∈chosen s i := mem_filter.mpr ⟨g,by rw [a,b];exact k⟩
  apply Subgroup.subset_closure
  exact ⟨⟨p,cp⟩,by change faceValue h (ordinary p) (doubles p)=_;rw [a,b]⟩

lemma faces_span (h : 4≤ i) (r : faceRule s h) {M D : Labels s}
    (sub : D ⊆ M) (o : M.card%2=1) (e : i+1=3*(s-M.card)+M.card+D.card) :
    faceValue h M D∈candidateSpan s h := by
  by_cases k : Pick M D
  · exact face_mem h sub e k
  have n : ¬exception M.card D.card (s-M.card) := fun b => k ⟨o,Or.inl b⟩
  have m : M.Nonempty := card_pos.mp (by omega)
  let a := M.min' m
  have am : a∈M := min'_mem _ _
  have b : a∈D := by
    by_contra b
    exact k ⟨o,Or.inr (by rw [omitOne,dif_pos m];exact subset_erase.mpr ⟨sub,b⟩)⟩
  let B := D.erase a
  have sub' : B ⊆ M := (erase_subset _ _).trans sub
  have card : B.card+1=D.card := by
    have := card_pos.mpr (show D.Nonempty from ⟨a,b⟩)
    rw [show B=D.erase a from rfl,card_erase_of_mem b];omega
  have hb : a∈M \ B := mem_sdiff.mpr ⟨am,notMem_erase _ _⟩
  have t := r M B sub' o (by rw [card];exact e) (by rw [card];exact n)
  rw [←prod_erase_mul _ _ hb,show insert a B=D from insert_erase b] at t
  rw [show faceValue h M D=(∏ j ∈ (M \ B).erase a, faceValue h M (insert j B))⁻¹ from
    eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans t)]
  apply Subgroup.inv_mem
  apply Subgroup.prod_mem
  intro j m'
  obtain ⟨ne,g⟩ := mem_erase.mp m'
  obtain ⟨inM,out⟩ := mem_sdiff.mp g
  apply face_mem h (insert_subset inM sub') (by rw [card_insert_of_notMem out,card];exact e)
  refine ⟨o,Or.inr ?_⟩
  rw [omitOne,dif_pos m]
  exact insert_subset (mem_erase.mpr ⟨ne,inM⟩) (erase_subset_erase a sub)

end
end Br4.Polar
