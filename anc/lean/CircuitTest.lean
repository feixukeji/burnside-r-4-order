import CircuitTokens

/-! For the empty orientation every block starts with p,t or is a singleton on the line. Every other orientation has a conflicting active pair away from c. -/
namespace Br4.NextMark
open Plane Finset
noncomputable section
variable {i s n : ℕ} {μ : Mark i → Fin s} {c : Fin s}
set_option maxHeartbeats 1100000

open Plane.Tone
structure Aligned (μ : Mark i → Fin s) (g : Mark i → Tone) : Prop where
  single : ∀ j a, Polar.fiber μ j=[a] → g a=axis
  active : ∀ j a b t, Polar.fiber μ j=a::b::t →
    g a=Tone.p ∧ g b=Tone.t ∧ ∀ z∈t, g z=axis

def Conflict (μ : Mark i → Fin s) (c : Fin s) (g : Mark i → Tone) :=
  ∃ j, j ≠ c ∧ ∃ a b t, Polar.fiber μ j=a::b::t ∧ g a=g b

structure Circuit (μ : Mark i → Fin s) (c : Fin s) (P : Chart i) extends Paired μ P where
  empty : Aligned μ (colorOf P (color ∅))
  bad : ∀ u∈P.val.vars.powerset, u≠∅ → Conflict μ c (colorOf P (color u))

namespace Active
variable (u : Active μ c n)

lemma off_end {a : Mark i} {j : Fin s} (m : μ a=j)
    (d : ∀ k, u.label k=j → a≠u.start (k,false) ∧ a≠u.start (k,true)) : u.token a=none := by
  rw [token,dif_neg]
  rintro ⟨⟨k,b⟩,rfl⟩
  have s := d k ((u.block (k,b)).symm.trans m)
  cases b
  · exact s.1 rfl
  exact s.2 rfl

lemma active_colors : Aligned μ (colorOf u.chart (color ∅)) := by
  constructor
  · intro j a d
    have p := (Polar.fiber_iff μ j a).mp (by simp [d])
    rw [color_token,chart_at,u.off_end p,Plane.color_axis]
    intro k h
    obtain ⟨s,m⟩ := u.order k
    simp [h,d] at m
  intro j a b t h
  obtain ⟨k,q⟩ := u.covers j (by simp [h])
  obtain ⟨s,m⟩ := u.order k
  rw [q,h,List.cons.injEq,List.cons.injEq] at m
  obtain ⟨rfl,rfl,rfl⟩ := m
  refine ⟨?_,?_,?_⟩
  · rw [color_token,chart_at,token_start];simp [edgeTag,shade,plane]
  · rw [color_token,chart_at,token_start];simp [edgeTag,shade,plane]
  intro z mz
  have e := (Polar.fiber_iff μ j z).mp (by simp [h,mz])
  rw [color_token,chart_at,u.off_end e,Plane.color_axis]
  intro y a
  have d := u.unique (a.trans q.symm)
  subst y
  have b : (Polar.fiber μ j).Nodup := (List.nodup_finRange _).filter _
  rw [h] at b
  exact ⟨fun e => (List.nodup_cons.mp b).1 (List.mem_cons_of_mem _ (e ▸ mz)),
    fun e => (List.nodup_cons.mp b.tail).1 (e ▸ mz)⟩

def circuit : Circuit μ c u.chart where
  toPaired := u.paired
  empty := u.active_colors
  bad := by
    intro w hw n₀
    obtain ⟨j,k,z⟩ := broken_edge (n:=n) hw n₀
    obtain ⟨t,r⟩ := u.order j
    exact ⟨_,fun e => k (u.unique (e.trans u.final.symm)),_,_,_,r,by
      rw [color_token,color_token,chart_at,chart_at,token_start,token_start];exact z⟩
end Active

theorem circuit_exists (h : 2≤(Polar.fiber μ c).length) :
    ∃ P, Nonempty (Circuit μ c P) := by
  obtain ⟨n,⟨u⟩⟩ := active_exists h
  exact ⟨u.chart,⟨u.circuit⟩⟩

end
end Br4.NextMark
