import TripleLabels

/-! The marked functional is nonzero on the intrinsic triple candidate for all odd m at least three. This uses the fully polarized lift, with no choice of section. -/
namespace Br4.NextMark
open Burnside Forms Finset
noncomputable section
variable {i s : ℕ} {μ : Mark (i+1) → Fin s} {c : Fin s} {P : Chart (i+1)}
variable {K D R : List (Fin s)}
set_option maxHeartbeats 1100000

open LV
variable {d : Circuit μ c P} {hi : 3≤ i}
variable {t : List (Tag s)} {a : Tag s}

lemma label_vanish {C : Type} [AddCommGroup C] [Module LV.F C] (G : Fold.Reading (B s) C)
    (h : Supply μ c K D R) (hs : 5≤s) (ne : K≠[])
    (q : (a::t).Perm ((D++R).map fstTag))
    (zero : Fold.key (law s) G (K.map x) (D.map x) (R.map x)=0) :
    Vanishes (Fold.read (law s) G (input (tagRole K D) a) (input (tagRole K D))) (wideTags K) t := by
  cases K with
  | nil => contradiction
  | cons j K =>
    let T := j::K
    let u := input (tagRole T D) a
    have n := h.size
    rw [List.length_cons] at n
    have b := q.length_eq
    rw [List.length_cons,List.length_map,List.length_append] at b
    have m := q.map (input (tagRole T D))
    have eq := outside_labels h q
    rw [List.map_cons,List.map_cons,List.cons.injEq] at eq
    rw [List.map_cons,h.outside.map,←eq.2] at m
    have g := labels_names T D
    have g₁ : Fold.names (initialSlots T D) (wideTags T)=x j::K.map x := g
    refine Fold.vanishing (law s) G (h.order q).tail (labels_same T D)
      (by simp [wideTags];omega) g₁ ?_ (labels_read G u h q)
    rw [List.map_cons,Fold.key_layout (law s) G _ _ _ _ (by simp;omega)] at zero
    let B := (K.map x).map square
    let L := (x j::K.map x).map letter
    let w := t.map (initialSlots T D)
    have k : (u::(B++(L++w))).Perm (B++(L++((D.map x).map square++(R.map x).map letter))) := by
      rw [←List.append_assoc,←List.append_assoc]
      exact List.perm_middle.symm.trans (m.append_left _)
    exact (Fold.hval_perm (law s) G (x j) k (by simp [B,L,w];omega)).trans zero

theorem triple_signal (h : Supply μ c K D R) (hs : 5≤s) (ne : K≠[])
    (odd : (D.length+R.length)%2=1) (big : 3≤D.length+R.length)
    (pass : Polar.Pass hi d.toPaired) :
    Fold.key (law s) (sampled pass) (K.map x) (D.map x) (R.map x)=1 := by
  have nd := (List.nodup_append.mp h.nd).2.1
  obtain ⟨a,t,q,off,m⟩ := tag_root nd (by rw [List.length_append];omega)
    (List.mem_append_right D h.single)
  have len := q.length_eq
  rw [List.length_cons,List.length_map,List.length_append] at len
  let b := fun i => (tagRole K D i).sq
  have nd' := h.order q
  have ne' : wideTags K≠[] := by simpa [wideTags]
  obtain ⟨v,k,g,u⟩ := triple_detect b (fun _ _ r => supply_sq r D)
    nd' m (by omega) ne'
  have r := (h.layout q).functional (d:=d) m rfl
    (nd'.sublist ((wide_sub (wideTags K) t).cons₂ a)) off pass h.onto k
  rcases LV.cases₂ (Fold.key (law s) (sampled pass) (K.map x) (D.map x) (R.map x)) with z|z
  · have w := label_vanish (sampled pass) h hs ne q z v k g
    exact (zero_ne_one (w.symm.trans (r.trans u))).elim
  exact z

end
end Br4.NextMark
