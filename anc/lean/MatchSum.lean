import OrderSwap
import AllEnds

/-! Summing the four-terminal readings over the two lower priorities.
Each eligible cut determines its other two labels uniquely. -/
namespace Br4.Compare
open LV Plane
open scoped Classical
noncomputable section
variable {I : Type} [DecidableEq I] {l s t : List I} {x y a b c d i j : I}
set_option maxHeartbeats 1200000

def pairBit (i j a b : I) : LV.F := if [i,j].Perm [a,b] then 1 else 0

lemma pairBit_eq (i j a b : I) (ne : i ≠ j) :
    pairBit i j a b=1 ↔ (a=i ∧ b=j) ∨ (a=j ∧ b=i) := by
  unfold pairBit
  split
  · rename_i q
    have g := q.symm.mem_iff.mp (show a∈[a,b] by simp)
    have k := q.symm.mem_iff.mp (show b∈[a,b] by simp)
    have ab : a≠b := fun e => (List.nodup_cons.mp
      (q.nodup_iff.mp (by simp [ne]))).1 (by simp [e])
    simp at g k
    grind
  · rename_i q
    have p : [i,j].Perm [j,i] := List.Perm.swap _ _ _
    exact iff_of_false zero_ne_one (by rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩);exact q (.refl _);exact q p)

lemma wedge_bit (nd : t.Nodup) (ne : i≠j) :
    wedge t (pairBit i j) = if i ∈ t ∧ j ∈ t then 1 else 0 := by
  split
  · rename_i h
    obtain ⟨r,q⟩ := arrange (s:=[i,j]) (l:=t) (by simp [ne]) (by simp [h.1,h.2])
    have k := q.nodup_iff.mpr nd
    simp only [List.nodup_append] at k
    have off (z) (hz : z ∈ r) : z≠i ∧ z≠j :=
      ⟨fun e => k.2.2 i (by simp) z hz e.symm,fun e => k.2.2 j (by simp) z hz e.symm⟩
    have rev (a b) : pairBit i j a b=pairBit i j b a := by
      simp only [pairBit]
      apply if_congr _ rfl rfl
      exact ⟨fun p => p.trans (.swap _ _ _),fun p => p.trans (.swap _ _ _)⟩
    have no (a b) (hb : b∈r) : pairBit i j a b=0 := by
      rcases cases₂ (pairBit i j a b) with e|e
      · exact e
      have := (pairBit_eq i j a b ne).mp e
      obtain ⟨p,q⟩ := off _ hb
      tauto
    have z (a) : (r.map (pairBit i j a)).sum=0 := by
      apply List.sum_eq_zero
      intro v hv
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
      exact no _ _ hb
    have zz : wedge r (pairBit i j) = 0 :=
      (wedge_eq k.2.1 (g:=fun _ _ => 0) (fun a _ b hb _ => no a b hb)).trans (wedge_zero _)
    rw [←wedge_perm q rev]
    change wedge (i::j::r) _ = _
    rw [wedge,wedge,List.map_cons,List.sum_cons,z,z,zz,add_zero,add_zero,add_zero]
    exact (pairBit_eq _ _ _ _ ne).mpr (.inl ⟨rfl,rfl⟩)
  · rename_i h
    refine (wedge_eq nd ?_).trans (wedge_zero _)
    intro a ha b hb _
    rcases cases₂ (pairBit i j a b) with g|g
    · exact g
    rcases (pairBit_eq _ _ _ _ ne).mp g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> tauto

omit [DecidableEq I] in
lemma halves (nd : [a,b,c,d].Nodup) : [a,b].Disjoint [c,d] :=
  List.disjoint_iff_ne.mpr (List.nodup_append.mp (show ([a,b]++[c,d]).Nodup from nd)).2.2

lemma win_four (lnd : (s++x::y::t).Nodup) (k : [a,b,c,d].Nodup)
    (mem : [a,b,c,d] ⊆ s++x::y::t) :
    win [a,b] [c,d] (s++x::y::t) + win [a,b] [c,d] (s++y::x::t) =
      wedge t (fun i j => crossing x y i j a b c d) := by
  have tnd := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_append.mp lnd).2.1).2).2
  rw [win_swap (halves k)]
  by_cases h : separatedAt x y a b c d
  case neg =>
    rw [if_neg (fun z => h z.1)]
    simpa only [crossing,h,and_false,if_false] using (wedge_zero t).symm
  have ne : x ≠ y := fun e => (List.nodup_cons.mp (List.nodup_append.mp lnd).2.1).1 (by simp [e])
  have sub : [x,y] ⊆ [a,b,c,d] := by simp [separatedAt] at h ⊢; tauto
  obtain ⟨r,q⟩ := arrange (by simp [ne]) sub
  have len := q.length_eq
  obtain ⟨i,j,rfl⟩ : ∃ i j, r=[i,j] := by
    match r with
    | [] | [_] | _::_::_::_ => simp at len
    | [i,j] => exact ⟨i,j,rfl⟩
  have good : [x,y,i,j].Nodup := q.nodup_iff.mpr k
  have ij : i≠j := by simp at good; tauto
  have eq (u v) : [a,b,c,d].Perm [x,y,u,v] ↔ [i,j].Perm [u,v] :=
    ⟨fun z => (q.trans z).cons_inv.cons_inv,fun z => q.symm.trans ((z.cons y).cons x)⟩
  have e : (fun u v => crossing x y u v a b c d) = pairBit i j := by
    funext u v;simp [crossing,pairBit,h,eq]
  rw [e,wedge_bit tnd ij]
  apply if_congr _ rfl rfl
  refine ⟨fun g => ?_,fun z => ⟨h,?_⟩⟩
  · have inside (v : I) (hv : v ∈ [i,j]) : v ∈ t := by
      have m := q.mem_iff.mp (List.mem_append_right _ hv)
      have z := mem m
      have u : v ∉ s := fun r => g.2 r m
      have d := List.nodup_append.mp (show ([x,y]++[i,j]).Nodup from good)
      have f : v ≠ x := fun r => d.2.2 x (by simp) _ hv r.symm
      have p : v ≠ y := fun r => d.2.2 y (by simp) _ hv r.symm
      simpa [u,f,p] using z
    exact ⟨inside i (by simp),inside j (by simp)⟩
  · intro r hr hm
    have sub' : [x,y,i,j] ⊆ x::y::t := by simp [z.1,z.2]
    exact (List.nodup_append.mp lnd).2.2 r hr _ (sub' (q.mem_iff.mpr hm)) rfl

end
end Br4.Compare
