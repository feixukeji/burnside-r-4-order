import ActiveBlocks

/-! The circuit is a valid paired chart in the previously constructed space of path tests. -/
namespace Br4.NextMark
open Plane Finset
noncomputable section
variable {i s n : ℕ} {μ : Mark i → Fin s} {c : Fin s}
set_option maxHeartbeats 1100000

open scoped Classical
namespace Active
variable (u : Active μ c n)

def token (a : Mark i) : Token :=
  if h : ∃ j, u.start j=a then some (edgeTag h.choose) else none

def turn (a : Mark i) : Mark i :=
  if h : ∃ j, u.start j=a then u.start (h.choose.1,!h.choose.2) else a

lemma token_start (j : Endpoints n) : u.token (u.start j)=some (edgeTag j) := by
  have k : ∃ d, u.start d=u.start j := ⟨_,rfl⟩
  rw [token,dif_pos k,u.injective k.choose_spec]
lemma turn_start (j : Endpoints n) : u.turn (u.start j)=u.start (j.1,!j.2) := by
  have k : ∃ d, u.start d=u.start j := ⟨_,rfl⟩
  rw [turn,dif_pos k,u.injective k.choose_spec]

lemma token_data {a : Mark i} {m : Plane.Mark} (h : u.token a=some m) :
    ∃ j, u.start j=a ∧ edgeTag j=m := by
  rw [token] at h
  split at h
  · rename_i k;exact ⟨_,k.choose_spec,Option.some.inj h⟩
  contradiction

lemma good : Good (freeEdges n) ((List.finRange (i+1)).map u.token) := by
  constructor
  · rw [selected,List.filterMap_map]
    apply List.Nodup.filterMap _ (List.nodup_finRange _)
    intro a b m h k
    obtain ⟨j,rfl,t⟩ := u.token_data (Option.mem_def.mp h)
    obtain ⟨l,rfl,v⟩ := u.token_data (Option.mem_def.mp k)
    rw [edge_inj (t.trans v.symm)]
  · intro m h
    obtain ⟨a,_,e⟩ := List.mem_map.mp h
    obtain ⟨j,_,rfl⟩ := u.token_data e
    obtain ⟨d,k⟩ := edge_onto (mate (edgeTag j)) (edge_bound j)
    exact List.mem_map.mpr ⟨u.start d,List.mem_finRange _,by rw [token_start,k]⟩
  · intro m h off
    obtain ⟨a,_,e⟩ := List.mem_map.mp h
    obtain ⟨j,_,rfl⟩ := u.token_data e
    exact mem_erase.mpr ⟨off,mem_range.mpr (Nat.lt_succ_of_le (edge_bound _))⟩
  exact notMem_erase _ _

def chart : Chart i :=
  ⟨⟨freeEdges n,u.token 0,none,u.token⟩,by
    have t := u.good
    rw [←Cubic.root,List.map_cons] at t
    exact (none_ok.mpr t).perm (List.Perm.swap _ _ _)⟩

lemma chart_at (a : Mark i) : tokenOf u.chart a=u.token a := by
  by_cases k : a=0
  · subst a;rfl
  rw [tokenOf,if_neg k];rfl

def paired : Paired μ u.chart where
  mate := u.turn
  inv := by
    intro a
    by_cases h : ∃ j, u.start j=a
    · obtain ⟨⟨j,b⟩,rfl⟩ := h;rw [turn_start,turn_start];simp
    simp [turn,h]
  block := by
    intro a
    by_cases h : ∃ j, u.start j=a
    · obtain ⟨j,rfl⟩ := h;rw [turn_start,u.block,u.block]
    rw [turn,dif_neg h]
  active := ⟨u.start (0,false),by rw [turn_start];exact (u.different _).symm⟩
  fixed := by
    intro a
    rw [chart_at]
    by_cases h : ∃ j, u.start j=a
    · obtain ⟨⟨i,b⟩,rfl⟩ := h
      rw [turn_start,token_start,u.injective.eq_iff];cases b <;> simp
    rw [turn,dif_neg h,token,dif_neg h];simp
  line := rfl

end Active

end
end Br4.NextMark
