import VertexMarks

/-! Descent for all support and weight cases of the one-extra-mark construction. Both low-degree Engel families are covered. -/
namespace Br4.NextMark
open Burnside Forms
noncomputable section
variable {i s : ℕ}
set_option maxHeartbeats 1100000

open Polar
variable {μ : Mark (i+1) → Fin s} {P : Chart (i+1)} {c : Fin s} {p : Profile s i}

lemma vertex_pass (hs : 5≤s) {μ : Mark (s+2) → Fin s} {P : Chart (s+2)}
    (t : Paired μ P) {c : Fin s} (h : (Polar.fiber μ c).length=2) :
    Polar.Pass (by omega) t := by
  obtain ⟨a,b,n⟩ := len_two h
  refine pass_names hs _ t c ?_
  intro j
  obtain ⟨z,m⟩ := choose_free [j.val,c] (by simp;omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at m
  obtain ⟨w,r⟩ := exposure (l:=List.finRange s) [j.val,z]
    (by simp [Ne.symm m.1]) (fun _ _ => List.mem_finRange _) (List.nodup_finRange _)
  have l := Engel.len r
  simp only [List.length_append,List.length_cons,List.length_nil] at l
  refine ⟨Engel.item j.val j.val z w,down (Engel.item_mem _ _ _ _) (by omega),
    .inr ⟨rfl,z,w,r,rfl⟩,?_⟩
  by_cases e : j.val=c
  · exact short_vertex _ _ _ _ _ (by rw [e,h])
  have g := r.mem_iff.mpr (List.mem_finRange c)
  have f : c∈w := (List.mem_cons.mp ((List.mem_cons.mp g).resolve_left (Ne.symm e))).resolve_left (Ne.symm m.2)
  exact other_vertex _ _ n e m.2 w (by omega) f (r.nodup_iff.mpr (List.nodup_finRange _)).tail.tail

lemma anchor_size (a : Anchor p c) (k : CountsFor μ p c) :
    (Polar.fiber μ c).length=2 := by rw [k,a.once,if_pos rfl]

theorem circuit_pass (hs : 5≤s) (hi : 3≤ i) (t : Paired μ P) (a : Anchor p c)
    (m : admissible p) (k : CountsFor μ p c) : Polar.Pass hi t := by
  by_cases e : i=s
  · subst i
    have r := ordinary_bound p
    have d := profile_degree m
    have n : (doubles p).card=1 := by omega
    have u : ordinary p=Finset.univ := Finset.eq_univ_of_card _ (by rw [Fintype.card_fin];omega)
    obtain ⟨b,g⟩ := Finset.card_eq_one.mp n
    refine edge_pass hs t c b ?_
    intro j q ne
    have y := (ordinary_iff p j).mp (by rw [u];exact Finset.mem_univ j)
    have w : p.val.count j≠2 := fun z => ne (by simpa [g] using (doubles_iff p j).mpr z)
    have z := supported p j
    rw [k,if_neg q];omega
  by_cases h : i=s+1
  · subst i;exact vertex_pass hs t (anchor_size a k)
  exact pass_low hs hi t e h

lemma covers (k : CountsFor μ p c) : Function.Surjective μ := by
  intro j
  have d : 0<(Polar.fiber μ j).length := by rw [k];have := supported p j;omega
  obtain ⟨a,m⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp d)
  exact ⟨_,(Polar.fiber_iff _ _ _).mp m⟩

theorem allocation (p : Profile s i) (c : Fin s) :
    ∃ μ : Mark (i+1) → Fin s, CountsFor μ p c := by
  let w := c::p.val.toList
  obtain ⟨μ,h⟩ := marks_of_list (i:=i+1) w (by simp [w,card_profile])
  refine ⟨μ,?_⟩
  intro j
  rw [fiber_len,←Multiset.coe_count,show ((List.finRange (i+2)).map μ : Multiset (Fin s))=↑w from h]
  rw [show (w:Multiset (Fin s))=c ::ₘ p.val from by change c ::ₘ ↑p.val.toList=_;rw [Multiset.coe_toList],Multiset.count_cons]

end
end Br4.NextMark
