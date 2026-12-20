import WordColors

/-! The split is defined on the path quotient and is injective there. -/
namespace Br4.LV
open Plane Finset
open Plane.Tone (zero axis)
noncomputable section
variable {I : Type} [DecidableEq I] {x y : I} {l : List I} {u : V I}
set_option maxHeartbeats 1100000

def atColor (x : I) (P : Probe I) (u : V I) (a : Tone) (c : Paint) :=
  see (c P.input) (c P.output) (fun i => if i=x then a else c (P.label i)) u

lemma atColor_dep (m : u ∈ words (x::l)) (P : Probe I) :
    Depends (rest P l) (atColor x P u axis) := by
  intro f g eq
  unfold atColor
  rw [eq P.input (by simp [rest]),eq P.output (by simp [rest])]
  apply see_eq m
  intro i hi
  split
  · rfl
  · rename_i ne
    have a := (List.mem_cons.mp hi).resolve_left ne
    exact eq _ (by simp [rest,List.mem_map_of_mem a])

lemma atColor_close (off : x ∉ l) (m : u ∈ Q (x::l)) (P : Probe I) :
    Reduced (rest P l) (atColor x P u) := by
  intro v ρ a h
  let R : Probe I :=
    ⟨v,ρ P.input,ρ P.output,fun i => if i=x then a else ρ (P.label i)⟩
  have g : R.valid (x::l) := by
    have e : l.map R.label = l.map (ρ ∘ P.label) := by
      apply List.map_congr_left
      intro i hi
      simp [R,show i≠x from fun eq => off (eq ▸ hi)]
    have k : R.label x = a := by simp [R]
    rw [Probe.valid,List.map_cons,k,e]
    simp only [rest,List.map_cons,List.map_map] at h
    exact h.perm (List.perm_middle (l₁:=[ρ P.input,ρ P.output]))
  have z := (mem_Q.mp m).2 R g
  rw [listen_total] at z
  refine Eq.trans ?_ z
  apply sum_congr rfl
  intro r _
  dsimp only [paint,atColor,R,Function.comp_apply]
  congr 2
  funext i
  simp only [Function.comp_apply];split <;> rfl

theorem Insertion.split_Q (h : Insertion x y l) (m : u ∈ Q l) :
    phi x y u ∈ Q (y::l) := by
  refine mem_Q.mpr ⟨h.phi_words (Q_sub _ m),?_⟩
  intro P ok
  let a := l.erase x
  have q : (x::a).Perm l := (List.perm_cons_erase h.old).symm
  have off : x ∉ a := (List.nodup_cons.mp (q.nodup_iff.mpr h.nd)).1
  have g : Good P.vars (P.label x::P.label y::rest P a) := by
    have nd := valid_perm ok ((List.Perm.swap _ _ _).trans (q.cons y))
    simp only [Probe.valid,List.map_cons] at nd
    exact nd.perm (move_two [P.input,P.output] _ _ _).symm
  have k : u ∈ Q (x::a) := by rw [Q_perm q];exact m
  have d := atColor_dep (Q_sub _ k) P
  have z (c : Paint) : atColor x P u zero c=0 :=
    see_dead (Q_sub _ k) _ _ _ List.mem_cons_self (if_pos rfl)
  rw [listen_total]
  refine Eq.trans ?_ (contract d z (atColor_close off k P) g)
  apply sum_congr rfl
  intro v _
  exact h.see_split (Q_sub _ m) _ _ _

theorem Insertion.iff_Q (h : Insertion x y l) (m : u ∈ words l) :
    phi x y u ∈ Q (y::l) ↔ u ∈ Q l := ⟨h.detect m,h.split_Q⟩

lemma Pair.split_invisible (p : Pair x y l) (m : u ∈ splitSpace x y l) (k : u ∈ Q l) :
    ∃ v ∈ Q (l.erase y), u = phi x y v := by
  have q := (List.perm_cons_erase p.right).symm
  have a := q.nodup_iff.mpr p.nd
  have b : Insertion x y (l.erase y) :=
    ⟨(List.nodup_cons.mp a).2,(List.mem_erase_of_ne p.ne).mpr p.left,(List.nodup_cons.mp a).1⟩
  rw [←Q_perm q] at k
  rw [splitSpace,←adj_perm _ _ q,←show _ = adj x y _ from b.j_range,←Submodule.map_comp] at m
  obtain ⟨v,hv,rfl⟩ := m
  exact ⟨v,b.detect hv k,rfl⟩

end
end Br4.LV
