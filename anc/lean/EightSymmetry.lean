import EightData
import CubicPresentation

namespace Br4.Eight
open Burnside Burnside.Binary Burnside.Model
attribute [local irreducible] words hashIndex number seeds echelon
set_option maxHeartbeats 900000

lemma all8 : ∀ i : Fin 8, i ∈ (7:Fin 8)::alpha := by decide
lemma nod : ((7:Fin 8)::alpha).Nodup := by decide
lemma nd : alpha.Nodup := (List.nodup_cons.mp nod).2

lemma cut_spec (a s w t : W) : (s,w,t) ∈ cuts a ↔ s++w++t = a := by
  constructor
  · intro h
    obtain ⟨i,_,hj⟩ := List.mem_flatMap.mp h
    obtain ⟨j,_,e⟩ := List.mem_map.mp hj
    cases e
    rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
  · intro h
    subst a
    rw [List.append_assoc]
    apply List.mem_flatMap.mpr
    refine ⟨s.length,List.mem_range.mpr (by simp),?_⟩
    apply List.mem_map.mpr
    exact ⟨w.length,by simp,by simp⟩

lemma row_perm {s w t v : W} (h : v ∈ contextRow (s,w,t)) :
    v.Perm (s++w++t) := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
  exact ((Marks.shuffle_perm hz).append_left s).append_right t

lemma seed_spec {l : Row} (h : l ∈ seeds) :
    ∃ s w t, s++w++t = alpha ∧ l = contextRow (s,w,t) := by
  unfold seeds at h
  obtain ⟨⟨s,w,t⟩,hc,rfl⟩ := List.mem_map.mp h
  exact ⟨s,w,t,(cut_spec _ _ _ _).mp hc,rfl⟩

lemma seed_mem (s w t : W) (h : s++w++t=alpha) : contextRow (s,w,t) ∈ seeds := by
  unfold seeds
  exact List.mem_map.mpr ⟨_,(cut_spec _ _ _ _).mpr h,rfl⟩

lemma word_mem (i : ℕ) : (wordAt i).Perm alpha := by
  unfold wordAt words alphabet
  rw [Array.getD_eq_getD_getElem?,List.getElem?_toArray]
  cases h : alpha.permutations[i]? with
  | none => exact List.Perm.refl _
  | some w => exact List.mem_permutations.mp (List.mem_of_getElem? h)

lemma word_fallback (i : ℕ) (hi : number ≤ i) : wordAt i = wordAt 0 := by
  unfold number at hi
  unfold wordAt words
  rw [Array.getD_eq_getD_getElem?,List.getElem?_toArray,List.getElem?_eq_none hi]
  rfl

def canonical (t : Reduction) (u : W) :=
  ∀ a b c : W, a++b++c=u → sum (val t) (contextRow (a,b,c)) = 0

lemma checked_swaps {t : Reduction} (ok : checkLow t = true)
    (i j : Fin 8) (hi : i ∈ alpha) (hj : j ∈ alpha) :
    ∃ f : ℕ → ℕ, ∀ v, v.Perm alpha →
      val t (v.map (Equiv.swap i j)) = Binary.act f (val t v) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 i hi) j hj
  unfold swapOK at h
  refine ⟨get (High.tab 204 (fun k => val t ((freeWord t k).map (Equiv.swap i j)))),?_⟩
  intro v hv
  exact beq_iff_eq.mp (List.all_eq_true.mp h v (List.mem_permutations.mpr hv))

lemma act_as_eval (f : ℕ → ℕ) (x : ℕ) :
    Binary.act f x = (eval (fun j => XorRow.mk (f j)) x).val := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases e : x = 0
    · simp [e,Binary.act]
    rw [Binary.act,dif_neg e,eval_strip _ e,XorRow.mul,ih _ (strip_decrease e)]

lemma act_sum {t : Reduction} (p : Fin 8 → Fin 8) (f : ℕ → ℕ)
    (hp : ∀ v, v.Perm alpha → val t (v.map p) = Binary.act f (val t v))
    (l : Row) (hl : ∀ w ∈ l, w.Perm alpha) :
    sum (val t) (l.map (List.map p)) = Binary.act f (sum (val t) l) := by
  induction l with
  | nil => simp [sum,Binary.act]
  | cons w l ih =>
    rw [List.map_cons,show ∀ x y, sum (val t) (x::y) = val t x ^^^ sum (val t) y from
      fun _ _ => rfl]
    change _ = Binary.act f (val t w ^^^ sum (val t) l)
    rw [hp w (hl w List.mem_cons_self),ih (fun v hv => hl _ (List.mem_cons_of_mem _ hv))]
    simpa only [Model.linear_eq,←act_as_eval] using (Model.linear_xor f (val t w) (sum (val t) l)).symm

lemma swap_preserves {t : Reduction} (ok : checkLow t = true) {w : W}
    (hw : w.Perm alpha) (good : canonical t w)
    (i j : Fin 8) (hi : i ∈ w) (hj : j ∈ w) :
    canonical t (w.map (Equiv.swap i j)) := by
  let p := Equiv.swap i j
  obtain ⟨f,hf⟩ := checked_swaps ok i j (hw.mem_iff.mp hi) (hw.mem_iff.mp hj)
  intro s v b e
  obtain ⟨x,z,rfl,hx,rfl⟩ := List.map_eq_append_iff.mp e.symm
  obtain ⟨a,y,rfl,rfl,rfl⟩ := List.map_eq_append_iff.mp hx
  have nd' := hw.nodup_iff.mpr nd
  have yn : (y.map p).Nodup :=
    (List.nodup_append.mp (List.nodup_append.mp nd').1).2.1.map p.injective
  have eq : contextRow (a.map p,y.map p,z.map p) = (contextRow (a,y,z)).map (List.map p) := by
    simp only [contextRow,Marks.shuffle_map _ _ yn,List.map_map,Function.comp_def,List.map_append]
  rw [eq,act_sum p f hf _ (fun u hu => (row_perm hu).trans hw),good a y z rfl]
  simp [Binary.act]

lemma swap_inside (i j : Fin 8) (l r : W) (h : (l ++ j::i::r).Nodup) :
    (l ++ j::i::r).map (Equiv.swap i j) = l ++ i::j::r := by
  have hl := List.nodup_append.mp h
  have e : l.map (Equiv.swap i j) = l := by
    refine (List.map_congr_left (g:=id) ?_).trans (List.map_id _)
    intro k hk
    exact Equiv.swap_apply_of_ne_of_ne (hl.2.2 k hk i (by simp)) (hl.2.2 k hk j (by simp))
  have f : r.map (Equiv.swap i j) = r := by
    refine (List.map_congr_left (g:=id) ?_).trans (List.map_id _)
    intro k hk
    have a := List.nodup_cons.mp hl.2.1
    have b := List.nodup_cons.mp a.2
    exact Equiv.swap_apply_of_ne_of_ne (fun g => b.1 (g ▸ hk))
      (fun g => a.1 (List.mem_cons_of_mem i (g ▸ hk)))
  rw [List.map_append,e,List.map_cons,List.map_cons,Equiv.swap_apply_left,Equiv.swap_apply_right,f]

lemma perm_preserves {t : Reduction} (ok : checkLow t = true)
    {w v : W} (h : w.Perm v) (l : W) (hw : (l++w).Perm alpha) :
    canonical t (l++w) → canonical t (l++v) := by
  induction h generalizing l with
  | nil => exact id
  | cons j h ih => simpa using ih (l++[j]) (by simpa using hw)
  | swap i j s =>
    intro good
    rw [←swap_inside i j l s (hw.nodup_iff.mpr nd)]
    exact swap_preserves ok hw good i j (by simp) (by simp)
  | trans u _ ih ik =>
    exact fun g => ik l ((u.append_left l).symm.trans hw) (ih l hw g)

lemma good_all {t : Reduction} (ok : checkLow t = true) {w : W} (h : w.Perm alpha) :
    canonical t w := by
  apply perm_preserves ok h.symm [] (by simp)
  intro s v u eq
  have c := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  exact beq_iff_eq.mp (List.all_eq_true.mp c _ (seed_mem s v u eq))

lemma sum_as_product (f : W → ℕ) (l : Row) :
    (l.map (fun w => XorRow.mk (f w))).prod = XorRow.mk (sum f l) := by
  induction l with
  | nil => rfl
  | cons w l ih => rw [List.map_cons,List.prod_cons,ih];rfl

theorem allowed {t : Reduction} (ok : checkLow t = true) :
    Marks.allowed alpha (fun w => XorRow.mk (val t w)) := by
  refine ⟨fun w _ => XorRow.ext (Nat.xor_self _),?_⟩
  intro s w u h
  have e := good_all ok h s w u rfl
  have a := sum_as_product (val t) (contextRow (s,w,u))
  rw [e] at a
  simp only [contextRow,List.map_map,Function.comp_def] at a
  exact a

end Br4.Eight
