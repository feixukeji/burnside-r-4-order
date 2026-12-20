import ColorRoute

/-! A contraction shortens a test by one position, preserving its
admissible matching. The evaluation of the remaining positions may
depend on their order but may only inspect their colors. -/
namespace Br4.Plane
open Tone Finset
variable {s : Env} {l : Seq} {a b : Mark} {x y : Token}
set_option maxHeartbeats 700000

def Depends (l : Seq) (f : Paint → F) := ∀ g g' : Paint, (∀ a ∈ l, g a = g' a) → f g = f g'

lemma restrict_colors {l : Seq} {g g' : Paint} (e : ∀ a ∈ l, g a = g' a) :
    l.map g = l.map g' := List.map_congr_left e

lemma both_sides {f : Paint → F} (h : Depends l f)
    (g : Good s (some a::some b::l)) (ne : a.1 ≠ b.1) (ha : a.1 ≠ 0) :
    total s (fun r => if r (some a) = r (some b) then 0 else f r) =
    total (s.erase a.1) (fun r => f (r ∘ route a b)) := by
  have mem := g.active a List.mem_cons_self ha
  unfold total
  rw [split_env mem]
  apply sum_congr rfl
  intro u hu
  have out : a.1 ∉ u := fun k => notMem_erase _ _ (mem_powerset.mp hu k)
  have change : shade (insert a.1 u) a = !shade u a := by simp [shade,out]
  have eq (v : Env) : color v (some a) = color v (some b) ↔ shade v a = shade v b := by
    rw [color_mark,color_mark]
    cases shade v a <;> cases shade v b <;> decide
  simp only [eq,change,shade_change ne.symm]
  by_cases p : shade u a = shade u b
  · have opp : shade (insert a.1 u) a ≠ shade (insert a.1 u) b := by
      rw [change,shade_change ne.symm,p];simp
    rw [if_pos p,zero_add,if_neg (by rw [p];simp)]
    apply h
    exact replace g ne _ _ (fun i hi => by simp [hi]) opp
  · have own : (!shade u a) = shade u b := by
      cases h1 : shade u a <;> cases h2 : shade u b <;> simp [h1,h2] at p ⊢
    rw [if_neg p,if_pos own,add_zero]
    exact h _ _ (replace g ne u u (fun _ _ => Iff.rfl) p)

def Reduced (l : Seq) (G : Tone → Paint → F) :=
  ∀ (v : Env) (ρ : Token → Token) (i : Token), Good v (i::l.map ρ) →
    total v (fun r => G (r i) (r ∘ ρ)) = 0

lemma contract_active {G : Tone → Paint → F} (dep : Depends l (G axis))
    (zeroG : ∀ r, G zero r = 0) (ih : Reduced l G)
    (g : Good s (some a::some b::l)) (ne : a.1 ≠ b.1) (ha : a.1 ≠ 0) :
    total s (fun r => G (bracket (r (some a)) (r (some b))) r) = 0 := by
  have eq : total s (fun r => G (bracket (r (some a)) (r (some b))) r) =
      total s (fun r => if r (some a)=r (some b) then 0 else G axis r) := by
    apply sum_congr rfl
    intro v _
    dsimp only
    rw [different]
    simp only [color_mark]
    have inj (x y : Bool) : plane x = plane y ↔ x=y := by cases x <;> cases y <;> decide
    simp only [inj]
    split <;> simp [zeroG]
  rw [eq,both_sides dep g ne ha]
  exact ih _ _ none (none_ok.mpr (g.routed ne))

theorem contract {G : Tone → Paint → F} (dep : Depends l (G axis))
    (zeroG : ∀ r, G zero r = 0) (ih : Reduced l G) (g : Good s (x::y::l)) :
    total s (fun r => G (bracket (r x) (r y)) r) = 0 := by
  have unit (i) (h : Good s (i::l)) : total s (fun r => G (r i) r) = 0 :=
    ih s id i (by simpa)
  cases x with
  | none =>
    cases y with
    | none => simp [total,bracket,zeroG]
    | some b =>
      refine Eq.trans ?_ (unit (some b) (none_ok.mp g))
      apply sum_congr rfl
      intro v _
      simp only [color_axis,color_mark]
      cases shade v b <;> rfl
  | some a =>
    cases y with
    | none =>
      refine Eq.trans ?_ (unit (some a) (none_ok.mp (g.perm (List.Perm.swap _ _ _))))
      apply sum_congr rfl
      intro v _
      simp only [color_axis,color_mark]
      cases shade v a <;> rfl
    | some b =>
      by_cases same : a.1=b.1
      · obtain rfl := g.partners same
        refine Eq.trans ?_ (unit none (none_ok.mpr g.remove_pair))
        apply sum_congr rfl
        intro v _
        dsimp only
        rw [different,shade_mate,if_neg (by cases shade v a <;> decide),color_axis]
      by_cases hot : a.1=0
      · simp_rw [show ∀ r : Paint, bracket (r (some a)) (r (some b)) = bracket (r (some b)) (r (some a)) from fun r => comm _ _]
        exact contract_active dep zeroG ih (g.perm (List.Perm.swap _ _ _))
          (Ne.symm same) (by omega)
      · exact contract_active dep zeroG ih g same hot

end Br4.Plane
