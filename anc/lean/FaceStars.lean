import FaceTransport
import FoldPoint

/-! The face with fixed set U specializes to the face with any larger
fixed set H. A term already doubled at a new position misses the layer. -/
namespace Br4.Face
open Burnside Forms Polar LV Fold Finset
noncomputable section
variable {A C : Type} [Group A] [AddCommGroup C] [Module F C] {r n m : ℕ}
set_option maxHeartbeats 1300000

lemma two_tags {T : Type} (u : T) (L : List T) :
    ∃ (I : Type) (x y : I) (l : List I) (f : I → T),
    TwoNew x y l ∧ f x=u ∧ f y=u ∧ l.map f=L := by
  have h := List.map_get_finRange (u::u::L)
  have k := List.nodup_finRange (u::u::L).length
  generalize List.finRange (u::u::L).length = l at h k
  obtain ⟨x,w,rfl,q,t⟩ := List.map_eq_cons_iff.mp h
  obtain ⟨y,l,rfl,g,b⟩ := List.map_eq_cons_iff.mp t
  exact ⟨Fin (L.length+2),x,y,l,(u::u::L).get,⟨k⟩,q,g,b⟩

lemma along_hval (e : ExpFour A) (G : Reading A C) (p : Fin r → Slot A) (h : 2 ≤ n)
    (d : Duo r A) (L : List (Duo r A)) (k : Fits (sub e p) n m (d::d::L))
    (le : n+extra p ≤ m) (big : 4 ≤ L.length) (even : L.length%2=0)
    {a : B r} {b : A} (dl : d.1=letter a) (dr : n+extra p=m → d.2=letter b) :
    Along e G p h (hval (law r) (evaluate r h) a (L.map Prod.fst))
      (if n+extra p=m then hval e G b (L.map Prod.snd) else 0) := by
  classical
  cases L with
  | nil => contradiction
  | cons u L =>
    obtain ⟨I,x,y,l,f,t,g,w,q⟩ := two_tags d L
    have len := congrArg List.length q
    simp only [List.length_map,List.length_cons] at len big even
    obtain ⟨v,z,b1,b2⟩ := t.pair.even_end (by simp;omega) (by simp;omega)
    have fit : Fits (sub e p) n m (u::(x::y::l).map f) := by
      rw [List.map_cons,List.map_cons,g,w,q]
      exact k.perm (List.perm_middle (l₁:=[d,d])).symm
    have R := along_read e G p h u f fit le z
    have fst : OneLine (law r) (evaluate r h) a ((u::L).map Prod.fst)
        (read (law r) (evaluate r h) u.1 (Prod.fst ∘ f) v) := by
      exact ⟨I,inferInstance,l,x,y,Prod.fst ∘ f,u.1,v,t,by rw [Function.comp_apply,g,dl],
        by rw [Function.comp_apply,w,dl],.of_eq (by rw [←List.map_map,q,List.map_cons]),z,b1,b2,rfl⟩
    rw [fst.value (by simp;omega)] at R
    by_cases eq : n+extra p=m
    · have snd : OneLine e G b ((u::L).map Prod.snd) (read e G u.2 (Prod.snd ∘ f) v) := by
        exact ⟨I,inferInstance,l,x,y,Prod.snd ∘ f,u.2,v,t,by rw [Function.comp_apply,g,dr eq],
          by rw [Function.comp_apply,w,dr eq],.of_eq (by rw [←List.map_map,q,List.map_cons]),z,b1,b2,rfl⟩
      rwa [snd.value (by simp;omega)] at R
    rw [if_neg eq] at R ⊢
    exact R

def vertex {J : Type} [DecidableEq J] (e : ExpFour A) (G : Reading A C)
    (f : J → A) (D : List A) (R : Finset J) (j : J) :=
  point e G (f j::D) ((R.erase j).toList.map f)

def star {J : Type} [DecidableEq J] (e : ExpFour A) (G : Reading A C)
    (f : J → A) (D : List A) (R : Finset J) :=
  ∑ j ∈ R, vertex e G f D R j

def atSet (e : ExpFour A) (G : Reading A C) (f : Fin r → A) (H : SetOf r) :=
  star e G f (H.toList.map f) (rest H)

variable (e : ExpFour A) (G : Reading A C) (f : Fin r → A) {U H : SetOf r}

lemma along_vertex (hr : 5 ≤ r) (odd : r%2=1) (le : U ⊆ H)
    (j : Fin r) (m : j ∈ rest U) (h : 2 ≤ r+U.card) :
    Along e G (slots f U H) h
      (vertex (law r) (evaluate r h) x (U.toList.map x) (rest U) j)
      (if j ∈ rest H then vertex e G f (H.toList.map f) (rest H) j else 0) := by
  have l := tail_len f U H j m
  have k := card_le_card le
  have ex := slots_extra f U H le
  have R := along_hval e G (slots f U H) h (paired f U H j) (tail f U H j)
    (fits_tail f U H e le j m) (by omega) (by omega) (by omega)
    (a:=x j) (b:=f j) rfl (by
      intro eq
      have z : j ∉ H := by intro a;rw [if_pos a] at eq;omega
      simp [paired,slots,z])
  rw [tail_left] at R
  by_cases z : j ∈ H
  · rw [if_pos z,if_neg (by omega)] at R
    have bad : j ∉ rest H := fun a => (mem_sdiff.mp a).2 z
    rw [if_neg bad]
    exact R
  rw [if_neg z,if_pos (by omega)] at R
  have q := tail_right f U H le j
  rw [erase_eq_of_notMem z,union_eq_left.mpr le] at q
  rw [hval_perm e G (f j) q (by rw [List.length_map];omega)] at R
  have ok : j ∈ rest H := mem_sdiff.mpr ⟨mem_univ _,z⟩
  rw [if_pos ok]
  exact R

theorem enlarge (hr : 5 ≤ r) (odd : r%2=1) (le : U ⊆ H)
    (z : atSet (law r) (evaluate r (i:=r+U.card) (by omega)) x U = 0) :
    atSet e G f H = 0 := by
  have h : 2 ≤ r+U.card := by omega
  have a := Along.sum (rest U) _ _ (fun j m => along_vertex e G f hr odd le j m h)
  have k := a.zero_of_zero (by omega) z
  have t : (rest U).filter (· ∈ rest H) = rest H := by
    ext j
    simp only [rest,mem_filter,mem_sdiff,mem_univ,true_and]
    have := @le j
    tauto
  rw [←sum_filter,t] at k
  exact k

end
end Br4.Face
