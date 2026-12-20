import MarkPairing

/-! Descended tests with one more mark than the weight, in the
unrestricted exponent-four group. A single alternating circuit is
needed for nonvanishing, not for descent. -/
namespace Br4.NextMark
open Burnside Subgroup Finset Lists Plane
noncomputable section
variable {i s : ℕ}
set_option maxHeartbeats 1200000

def read (hi : 4 ≤ i) (P : Chart i) : Marks.multilinear (i+1) →* Bit where
  toFun u := Polar.paths hi u P
  map_one' := congrFun (map_one _) _
  map_mul' _ _ := congrFun (map_mul _ _ _) _

theorem by_color (hi : 4 ≤ i) (p : Mark i → Fin s) (P : Chart i) (z : Inputs s i) :
    (read hi P (Polar.polar p (entry s i z))).toAdd =
    ∑ r ∈ P.val.vars.powerset, ∑ w ∈ lifts (List.finRange (i+1)) p (inputsList s i z),
      combValue P (color r) w := by
  let u := Polar.polar p (entry s i z)
  have eq : read hi P u = evalLayer hi P u.val := by
    change Polar.paths hi u P = Polar.paths hi (Polar.projectFull i u.val) P
    rw [Polar.project_fixed]
  have m : (Polar.choices p z).toFinset = lifts (List.finRange (i+1)) p (inputsList s i z) := by
    ext w
    rw [List.mem_toFinset,Polar.choices_iff,lifts_iff,and_comm]
  unfold u at eq
  rw [eq,Polar.formula,map_list_prod,List.map_map,
    ←List.prod_toFinset _ (Polar.choices_nodup _ _),m,toAdd_prod,sum_comm (s:=P.val.vars.powerset)]
  apply sum_congr rfl
  intro w hw
  exact any_word hi P (lifts_iff.mp hw).1

theorem Paired.kills_next (hi : 3 ≤ i) {p : Mark (i+1) → Fin s} {P : Chart (i+1)}
    (h : Paired p P) : kills p (read (by omega) P) := by
  intro z
  apply Multiplicative.toAdd.injective
  rw [by_color,toAdd_one]
  exact sum_eq_zero fun u _ => h.zero u (inputsList _ _ z)

def Paired.test (hi : 3 ≤ i) {p : Mark (i+1) → Fin s} {P : Chart (i+1)}
    (h : Paired p P) : layer s i →* Bit :=
  descend (by omega) (h.kills_next hi)

theorem Paired.on_element (hi : 3 ≤ i) {p : Mark (i+1) → Fin s} {P : Chart (i+1)}
    (h : Paired p P) (u : L (B s) i) :
    h.test hi (projectLayer s i u) =
      read (by omega) P (component (i+1) (Polar.expand p u.val)) :=
  evaluate (by omega) (h.kills_next hi) u

theorem Paired.detect (hi : 3 ≤ i) {p : Mark (i+1) → Fin s} {P : Chart (i+1)}
    (h : Paired p P) {u : B s} (m : u ∈ L (B s) i)
    (ne : read (by omega) P (component (i+1) (Polar.expand p u)) ≠ 1) :
    u ∉ L (B s) (i+1) := by
  intro k
  have z : projectLayer s i ⟨u,m⟩ = 1 := Subtype.ext (q_kill.mpr k)
  exact ne (by rw [←h.on_element hi ⟨u,m⟩,z,map_one])

end
end Br4.NextMark
