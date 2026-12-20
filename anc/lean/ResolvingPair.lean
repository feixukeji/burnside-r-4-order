import WholeMarks

/-! Two marks at a square give their bracket. At a triple the single mark can be deleted from the square, in either order of the two slots. -/
namespace Br4.NextMark
open Burnside Forms
noncomputable section
variable {i r s : ℕ}
set_option maxHeartbeats 1100000

open Marks
abbrev S (r : ℕ) := Slot (B r)
def unit (i : Fin r) := letter (x i)
def merged (i j : Fin r) := join (law r) (unit i) (unit j)

variable (hi : 4≤ i) (P : Chart i)

lemma rated_letter (s t : Slots (i+1)) (a b : B (i+1)) :
    rated hi P (s++letter (a*b)::t) =
    rated hi P (s++letter a::t)+rated hi P (s++letter b::t) := score_letter _ _ _ _ _ _

lemma rated_sum (s t : Slots (i+1)) {u v : B (i+1)} {j : ℕ} (a : u∈D _ j) (b : v∈D _ j) :
    rated hi P (s++(⟨j,u,(a)⟩:S _)::t) + rated hi P (s++⟨j,v,b⟩::t)=
    rated hi P (s++⟨j,u⁻¹*v,(D _ _).mul_mem (Subgroup.inv_mem _ a) b⟩::t) := by
  have z := score_mul (law _) (Polar.onTop hi (read hi P)) s t a (Subgroup.inv_mem _ a)
  have k : rated hi P (s++⟨j,u*u⁻¹,(D _ _).mul_mem a (Subgroup.inv_mem _ a)⟩::t)=0 := by
    exact rated_zero hi P (mark_none _ _ (by simp))
  have e : rated hi P (s++⟨j,u,a⟩::t) = rated hi P (s++⟨j,u⁻¹,Subgroup.inv_mem _ a⟩::t) :=
    (LV.add_zero_iff _ _).mp (z.symm.trans k)
  rw [e]
  exact (score_mul _ _ _ _ _ _).symm

def omitMark (j : Fin r) := (QuotientGroup.mk' (plane j)).comp (mark r)

lemma change_pair (s t w : Slots (i+1)) {j : Fin (i+1)} {u v : B (i+1)}
    (e : omitMark j (u^2)=omitMark j (v^2)) :
    rated hi P (s++square u::(t++unit j::w))=rated hi P (s++square v::(t++unit j::w)) := by
  have h : mark (i+1) ((u^2)⁻¹*v^2)∈plane j :=
    (QuotientGroup.eq).mp e
  apply (LV.add_zero_iff _ _).mp
  exact (rated_sum hi P s (t++unit j::w) (square_mem u) (square_mem v)).trans
    (rated_zero hi P (repeated_mark _ _ _ (j:=j) h (plane_mem _)))

lemma change_pair' (s t w : Slots (i+1)) {j : Fin (i+1)} {u v : B (i+1)}
    (e : omitMark j (u^2)=omitMark j (v^2)) :
    rated hi P (s++unit j::(t++square u::w))=rated hi P (s++unit j::(t++square v::w)) := by
  have h : mark (i+1) ((u^2)⁻¹*v^2)∈plane j := (QuotientGroup.eq).mp e
  apply (LV.add_zero_iff _ _).mp
  simpa only [List.append_assoc,List.cons_append] using
    (rated_sum hi P (s++unit j::t) w (square_mem u) (square_mem v)).trans
      (rated_zero hi P (by
        rw [List.append_assoc,List.cons_append]
        exact repeated_mark _ _ _ (j:=j) (plane_mem _) h))

lemma pair_eq_bracket (a b : Fin r) :
    mark r (square (x a*x b)).val=mark r (merged a b).val := by
  have k (j : Fin r) := inv_eq_of_mul_eq_one_left
    ((pow_two _).symm.trans (elementary j _ (plane_mem j)))
  change mark r ((x a*x b)^2)=mark r (bracket (x a) (x b))
  rw [map_pow,map_mul,br_map,pow_two]
  change Marks.b r a * Marks.b r b * _ = bracket (Marks.b r a) (Marks.b r b)
  rw [bracket,k,k,mul_assoc (Marks.b r a * Marks.b r b)]
  rfl

lemma square_to_join (s t : Slots (i+1)) (a b : Fin (i+1)) :
    rated hi P (s++square (x a*x b)::t)=rated hi P (s++merged a b::t) :=
  rated_slot hi P s t rfl (pair_eq_bracket _ _)

end
end Br4.NextMark
