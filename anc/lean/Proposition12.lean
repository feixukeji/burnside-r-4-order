import EngelProjection

/-! Proposition 12 in the actual full-support layer of B(r,4). -/
namespace Br4.Engel
open Burnside Subgroup Finset
variable {r n : ℕ}
set_option maxHeartbeats 750000

/-- The intersection is taken after projection to the layer. -/
def portion (r n : ℕ) : Subgroup (Q r n) :=
  ((killed r n r).map (layer r n).subtype) ⊓ (ideal (B r) n).map (q (n+1))

def target (o : Fin r) (n : ℕ) : Subgroup (B r) :=
  ((((names o n).comap (layer r n).subtype).comap (keep r n r)).map
    (layer r n).subtype).comap (q (n+1))

lemma into_target {o : Fin r} {u : B r} (v : layer r n)
    (hv : v.val = q (n+1) u) (m : (keep r n r v).val ∈ names o n) : u ∈ target o n :=
  ⟨v,m,hv⟩

lemma target_basic (o : Fin r) (hr : 5 ≤ r) (a b c : Fin r) :
    covered (target o n) n 3 (basic a b c) := by
  intro t eq
  have h := item_mem a b c t
  rw [eq] at h
  let v : layer r n := ⟨_,mem_map_of_mem _ h⟩
  apply into_target v rfl
  rw [project_item a b c t eq v rfl r le_rfl]
  split
  · rename_i all
    exact reduce_item o hr (fun i => all i i.isLt) eq
  · exact one_mem _

lemma target_square (o : Fin r) (hr : 5 ≤ r) (hn : r ≤ n+1) (eq : n=4)
    (z : B r) (hz : z ∈ D (B r) 1) (u : B r) : cube z u ∈ target o n := by
  subst n
  have e : r=5 := by omega
  subst r
  have m : cube z u ∈ L (B 5) 4 := Graded.toL (cube_mem (law 5) hz u) (by decide)
  let v : layer 5 4 := ⟨_,mem_map_of_mem _ m⟩
  apply into_target v rfl
  have a : Marks.toMarked 5 v.val = 1 := central_endpoint hz u
  rw [keep_mark v a]
  exact one_mem _

lemma target_all (o : Fin r) (hr : 5 ≤ r) (hn : r ≤ n+1) :
    ideal (B r) n ≤ target o n := by
  have le : L (B r) (n+1) ≤ target o n := by
    intro z hz
    rw [target,mem_comap,q_kill.mpr hz]
    exact one_mem _
  intro z hz
  have h : In (B r) n z := hz
  exact span (by omega) le (target_basic o hr) (target_square o hr hn) h [] rfl

theorem portion_le (o : Fin r) (hr : 5 ≤ r) : portion r n ≤ names o n := by
  by_cases small : n+1 < r
  · have dim : Nat.card (killed r n r) = 1 := full_too_short r n small
    have trivial := (Subgroup.eq_bot_iff_card _).mpr dim
    unfold portion
    rw [trivial,Subgroup.map_bot,bot_inf_eq]; exact bot_le
  rintro _ ⟨⟨w,hw,e⟩,z,hz,rfl⟩
  obtain ⟨v,hv,m⟩ := target_all o hr (by omega) hz
  have eq : v=w := Subtype.ext (m.trans e.symm)
  change (keep r n r v).val ∈ names o n at hv
  rw [eq,keep_fixed r n r _ hw] at hv
  exact e ▸ hv

/-- With n zero based, the two potentially nonzero weights are r+1 and
r+2. The bound applies to the entire ideal, including all brackets. -/
theorem upper (r n : ℕ) (hr : 5 ≤ r) :
    Nat.card (portion r n) ≤ 2 ^ count r n := by
  let o : Fin r := ⟨0,by omega⟩
  exact (Subgroup.card_le_of_le (portion_le o hr)).trans (names_bound o n)

theorem outside (r n : ℕ) (hr : 5 ≤ r) (a : n ≠ r) (b : n ≠ r+1) :
    portion r n = ⊥ := by
  have h := upper r n hr
  rw [count,if_neg a,if_neg b,add_zero,pow_zero] at h
  exact (Subgroup.eq_bot_iff_card _).mpr (le_antisymm h Nat.card_pos)

end Br4.Engel
