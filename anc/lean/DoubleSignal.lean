import TagLayout

/-! With no triple the chosen circuit reads one on the distinguished candidate, even if the root has to be a square. -/
namespace Br4.NextMark
open Burnside Forms Finset
noncomputable section
variable {i s : ℕ} {μ : Mark (i+1) → Fin s} {c : Fin s} {P : Chart (i+1)}
variable {K D R : List (Fin s)}
set_option maxHeartbeats 1100000

open LV
variable {d : Circuit μ c P} {hi : 3≤ i}

theorem double_signal (h : Supply μ c [] D R) (hs : 5≤s)
    (ne : D≠[]) (odd : (D.length+R.length)%2=1)
    (pass : Polar.Pass hi d.toPaired) :
    Fold.point (law s) (sampled pass) (D.map x) (R.map x)=1 := by
  cases D with
  | nil => contradiction
  | cons j D =>
    have len := h.size
    simp only [List.length_cons,List.length_nil,zero_add] at len odd
    have n : (D++R).Nodup := h.except.nd
    obtain ⟨a,t,q,ae,k⟩ := tag_root n (by rw [List.length_append];omega)
      (List.mem_append_right D h.single)
    let f := tagRole [] D
    have l := h.initial q
    have o := initial_pair h q
    have p : TwoNew (fstTag j) (sndTag j) t := ⟨o.tail⟩
    have z := q.length_eq
    rw [List.length_cons,List.length_map,List.length_append] at z
    obtain ⟨v,m,b,g⟩ := p.pair.even_end (by simp;omega) (by simp;omega)
    have eq := l.functional (d:=d) (z:=fstTag c) k rfl o ae pass h.onto m
    have e₁ := p.apart _ k
    have r : a∉fstTag j::sndTag j::t := (List.nodup_cons.mp o).1
    rw [normal_last _ p.pair (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ k))
      e₁.1 e₁.2 r m,b] at eq
    have e₂ := q.map (input f)
    rw [List.map_cons,h.except.map] at e₂
    have px : input f (fstTag j)=letter (x j) :=
      role_plain (by
        have n : j∉D++R := (List.nodup_cons.mp (show (j::(D++R)).Nodup from h.nd)).1
        simp only [List.nil_append];exact fun g => n (List.mem_append_left _ g))
    have py : input f (sndTag j)=letter (x j) := by rw [input,show f _=_ from role_second [] D j];rfl
    have e₃ := Fold.read_named (law s) (sampled pass) p px py e₂ (by simp;omega) m g
    rw [b,one_smul] at e₃
    rw [List.map_cons,Fold.point_cons,←e₃];exact eq

end
end Br4.NextMark
