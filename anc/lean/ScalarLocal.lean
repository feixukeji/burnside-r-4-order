import ScalarRun
import ScalarGaps

namespace Br4.Scalar
variable {I J : Type*} {s w t : W}
set_option maxHeartbeats 800000

lemma spread_congr (l : List I) (f g : Test I)
    (eq : ∀ a b c, (a++b++c).Perm l → f a b c = g a b c) : spread l f = spread l g := by
  induction l generalizing f g with
  | nil => exact eq [] [] [] (List.Perm.refl _)
  | cons i l ih =>
    rw [spread,spread]
    apply ih
    intro a b c p
    have x : (i::a++b++c).Perm (i::l) := p.cons i
    have y : (a++i::b++c).Perm (i::l) :=
      ((List.perm_middle (a:=i) (l₁:=a) (l₂:=b)).append_right c).trans x
    have z : (a++b++i::c).Perm (i::l) := List.perm_middle.trans (p.cons i)
    unfold branch
    rw [eq _ _ _ x,eq _ _ _ y,eq _ _ _ z]

lemma spread_zero (l : List I) : spread l (fun _ _ _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => simpa only [spread,branch,add_zero] using ih

lemma spread_map (g : I → J) (l : List I) (f : Test J) :
    spread (l.map g) f = spread l (fun a b c => f (a.map g) (b.map g) (c.map g)) := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih => rw [List.map_cons,spread,spread,ih];rfl

lemma spread_sum {K : Type*} (idx : Finset K) (l : List I) (f : K → Test I) :
    spread l (fun a b c => ∑ i ∈ idx, f i a b c) = ∑ i ∈ idx, spread l (f i) := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    simp only [spread]
    refine Eq.trans ?_ (ih (fun k => branch i (f k)))
    apply congrArg (spread l)
    funext a b c
    simp only [branch,Finset.sum_add_distrib]

lemma local_checked {m : ℕ} (ok : checkAt m = true)
    (h : occ s + occ w + occ t = m) : localSum s w t = answer s w t := by
  obtain ⟨p,hp,sp,_⟩ := compress s
  obtain ⟨u,hu,wu,hw⟩ := compress w
  obtain ⟨v,hv,tv,_⟩ := compress t
  have a := List.all_eq_true.mp ok (occ s) (List.mem_range.mpr (by omega))
  have b := List.all_eq_true.mp a (occ w) (List.mem_range.mpr (by omega))
  rw [show m-occ s-occ w=occ t by omega] at b
  have eq : localSum p u v = answer p u v := beq_iff_eq.mp
    (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp b p hp) u hu) v hv)
  have e : (fun z => score (s++z++t)) = (fun z => score (p++z++v)) :=
    funext (fun z => ((sp.append (same z)).append tv).score_eq)
  have c : localSum s w t = localSum p u v := by
    unfold localSum
    rw [e,hw _ (start _ _)]
  rw [c,eq]
  simp only [answer,occ,sp.2.1,tv.2.1,hot,wu.2.1,response,wu.2.2]

lemma count_scan (w : W) : ((shape w).foldl step init).1.val = min (occ w) 5 := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    have sh : shape (w++[a]) = shape w ++ [a.isSome] := by simp [shape]
    rw [sh,List.foldl_append,List.foldl_cons,List.foldl_nil]
    generalize h : (shape w).foldl step init = u at *
    obtain ⟨k,e,o⟩ := u
    change k.val = _ at ih
    cases a with
    | none =>
      rw [show occ (w++[none]) = occ w by simp [occ,flags]]
      simp only [Option.isSome_none,step];split <;> exact ih
    | some a =>
      rw [show occ (w++[some a]) = occ w + 1 by simp [occ,flags]]
      simp only [Option.isSome_some,step]
      split
      · rename_i e;subst k;simp at ih ⊢; omega
      · rename_i e
        have z : k.val ≠ 5 := fun g => e (Fin.ext g)
        change (k+1).val = _
        rw [Fin.val_add,show (1:Fin 6).val = 1 from rfl,Nat.mod_eq_of_lt (by omega)]
        omega

lemma occ_append (s t : W) : occ (s++t) = occ s + occ t := by simp [occ,flags]
lemma occ_perm {s t : W} (h : s.Perm t) : occ s = occ t := (h.filterMap id).length_eq

lemma no_score (h2 : occ w ≠ 2) (h4 : occ w ≠ 4) : score w = 0 := by
  unfold score
  unfold occ at h2 h4
  dsimp only
  split <;> first | rfl | contradiction | (rename_i eq; simp [eq] at h2 h4)

lemma no_response (h2 : occ w ≠ 2) (h4 : occ w ≠ 4) : response (shape w) = 0 := by
  have h := count_scan w
  unfold response
  generalize (shape w).foldl step init = u at *
  obtain ⟨k,e,o⟩ := u
  change k.val = _ at h
  rw [finish,if_neg (by omega),if_neg (by omega)]

/-- The local contribution for a specified choice of two or four
letters. It is zero when a chosen position belongs to the context. -/
theorem local_formula (s w t : W) : localSum s w t = answer s w t := by
  by_cases h : occ s + occ w + occ t = 2
  · exact local_checked passed.1 h
  by_cases k : occ s + occ w + occ t = 4
  · exact local_checked passed.2 k
  have l : localSum s w t = 0 := by
    refine (spread_congr _ _ _ ?_).trans (spread_zero _)
    intro a b c p
    unfold onto
    split
    · rfl
    · have z : occ (s++(a++b++c)++t) = occ s + occ w + occ t := by
        rw [occ_append,occ_append,occ_perm p]
      exact no_score (z.symm ▸ h) (z.symm ▸ k)
  rw [l,answer]
  split
  · rename_i h
    rw [no_response (by omega) (by omega),mul_zero]
  · rfl

end Br4.Scalar
