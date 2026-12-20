import TwoTripleBase

/-! Odd terminal cases after imposing vanishing on the fully polarized kernel. The no-actor base with two triples is included. -/
namespace Br4.LV
open Submodule Module
noncomputable section
variable {I C : Type} [DecidableEq I] [AddCommGroup C] [Module F C]
variable {x y z a b' : I} {l w s t : List I} {v : V I} {g : V I →ₗ[F] C}
set_option maxHeartbeats 1100000

variable {p : Blocks I} {b c d e f : I}

def Vanishes (g : V I →ₗ[F] C) (p : Blocks I) (l : List I) :=
  ∀ v ∈ words (narrow p l), sumAll p v ∈ Q (wide p l) → g v=0

theorem Cancel.short_bound (h : Cancel x y (x::y::l) g) (ne : l≠[])
    (m : v∈words (x::y::l)) (d : ends x y v=1) (z : g v=0) :
    finrank F ↥((words (x::y::l)).map g) ≤ Br4.b (l.length+1) := by
  have nd : TwoNew x y l := ⟨h.pair.nd⟩
  refine (finrank_mono (h.surject m d z)).trans ?_
  have t := LV.rank_null (words l) (g.comp (front x y))
  have e := finrank_mono (le_inf (Q_sub _) (h.shrink ne))
  have q := rank_sub l
  rw [exact_image nd.nd (List.length_pos_iff.mpr ne)] at q
  omega

lemma Vanishes.tail (h : (wide ((a,b,c)::p) l).Nodup) (m : Vanishes g ((a,b,c)::p) l)
    (n : p≠[]) : Vanishes (g.comp (front a c)) p l := by
  have u := List.length_pos_iff.mpr n
  intro v e z
  have a₁ : wide p l ≠ [] := List.length_pos_iff.mp (by rw [wide_len];omega)
  have b₁ : narrow p l ≠ [] := List.length_pos_iff.mp (by rw [narrow_len];omega)
  exact m _ (front_mem a c b₁ e) (add_triple h a₁ e z)

theorem Vanishes.last (h : (wide [(a,b,c)] l).Nodup)
    (k : Cancel a c (a::c::l) g) (big : 2≤l.length) (even : l.length%2=0)
    (m : Vanishes g [(a,b,c)] l) :
    finrank F ↥((words (a::c::l)).map g) ≤ Br4.b (l.length+1) := by
  have t : Third a b c (a::c::l) := wide_third h
  obtain ⟨v,w,z,r⟩ := t.special (by simp;omega) (by simp;omega)
  refine k.short_bound (by rintro rfl;contradiction) w z (m _ w ?_)
  rw [sumAll,LinearMap.comp_apply,sumAll,LinearMap.id_apply,complete,LinearMap.comp_apply,
    ←Q_perm (wide_perm [] a b c l)]
  exact r

lemma Vanishes.zero (m : Vanishes g [(a,b,c),(d,e,f)] []) (h : [a,b,c,d,e,f].Nodup)
    (k : Cancels g [(a,c),(d,f)] []) :
    finrank F ↥((words [a,c,d,f]).map g) ≤ Br4.b 1 := by
  have t : Cancel a c [a,c,d,f] g := k _ _ List.mem_cons_self
  have u : Cancel d f [a,c,d,f] g := k _ _ (by simp)
  have l : Pair d f [d,f] := ⟨t.pair.nd.tail.tail,by simp,by simp,u.pair.ne⟩
  have n := t.short_S u l
  let r := g.comp (front a c)
  refine (finrank_mono (t.remove u)).trans ?_
  have a₁ : r (wt [d,f])=0 := by
    rw [show r (wt [d,f])=g (wt [a,d,c,f]) from by simp [r,front_wt]]
    exact m _ (atom ((List.Perm.swap _ _ _).cons _)) (two_triples h)
  have a₂ : r (wt [f,d])=0 := (swap_at l n (s:=[]) (t:=[]) (r:=[]) (.refl _)).symm.trans a₁
  have k₁ : (words [d,f]).map r = ⊥ := by
    rw [eq_bot_iff,map_le_iff_le_comap]
    change words [d,f] ≤ LinearMap.ker r
    apply words_le
    intro w p
    have o := List.mem_permutations'.mpr p
    change w∈[[d,f],[f,d]] at o
    simp at o
    rcases o with rfl|rfl
    · exact a₁
    exact a₂
  rw [k₁,finrank_bot];exact Nat.zero_le _

end
end Br4.LV
