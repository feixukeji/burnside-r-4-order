import PairExchange

/-! Extending the alphabet by two fresh actors. -/
namespace Br4.Plane
open Tone Finset
noncomputable section
variable {I : Type} [DecidableEq I] {x y : I} {l w a b : List I}
set_option maxHeartbeats 1000000

def rest (P : Probe I) (l : List I) := P.input :: P.output :: l.map P.label

structure Extension (P : Probe I) (l : List I) where
  vars : Env
  left : Token
  right : Token
  map : Token → Token
  valid : Good vars (left :: right :: (rest P l).map map)

variable {P : Probe I}

def Extension.grow (e : Extension P l) (x y : I) : Probe I :=
  ⟨e.vars,e.map P.input,e.map P.output,
    fun i => if i=x then e.left else if i=y then e.right else e.map (P.label i)⟩

lemma Extension.first_eq (e : Extension P l) : (e.grow x y).label x = e.left := by simp [grow]
lemma Extension.second_eq (e : Extension P l) (h : Fresh x y l) :
    (e.grow x y).label y = e.right := by simp [grow,h.diff.symm]
lemma Extension.old (e : Extension P l) (h : Fresh x y l) (m : w ⊆ l) :
    w.map (e.grow x y).label = w.map (e.map ∘ P.label) := by
  apply List.map_congr_left
  intro i hi
  simp [grow,(h.apart _ m i hi).1,(h.apart _ m i hi).2]

def Extension.panel (e : Extension P l) (h : Fresh x y l) : Panel (x::y::l) :=
  ⟨e.grow x y,by
    rw [Probe.valid,List.map_cons,List.map_cons,e.first_eq,e.second_eq h,e.old h (List.Subset.refl l)]
    have k := e.valid
    simp only [rest,List.map_cons,List.map_map] at k
    exact k.perm (move_two [e.map P.input,e.map P.output] _ _ _)⟩

def applyAt (P : Probe I) (a b : List I) (z : Tone) (c : Paint) :=
  comb (c P.input) (c P.output) (a.map (c ∘ P.label) ++ z :: b.map (c ∘ P.label))

omit [DecidableEq I] in
lemma depends_at (P : Probe I) (q : (a++b).Perm l) (z : Tone) :
    Depends (rest P l) (applyAt P a b z) := by
  intro c d eq
  have m (i) (hi : i ∈ a++b) := eq (P.label i) (by simp [rest,List.mem_map_of_mem (q.mem_iff.mp hi)])
  have r : a.map (c ∘ P.label) = a.map (d ∘ P.label) :=
    List.map_congr_left (fun i hi => m i (by simp [hi]))
  have t : b.map (c ∘ P.label) = b.map (d ∘ P.label) :=
    List.map_congr_left (fun i hi => m i (by simp [hi]))
  unfold applyAt
  rw [eq P.input (by simp [rest]),eq P.output (by simp [rest]),r,t]

omit [DecidableEq I] in
lemma applyAt_zero (P : Probe I) (a b : List I) (c : Paint) : applyAt P a b zero c = 0 :=
  by simpa only [List.append_nil] using (local_comb (c P.input) (c P.output) (a.map (c ∘ P.label)) []).dead (b.map (c ∘ P.label))

lemma Extension.split_read (e : Extension P l) (h : Fresh x y l) (q : (a++b).Perm l) :
    measure (e.grow x y) (a++x::y::b) + measure (e.grow x y) (a++y::x::b) =
    total e.vars (fun c => applyAt P a b (bracket (c e.left) (c e.right)) (c ∘ e.map)) := by
  have m : a++b ⊆ l := fun _ hi => q.mem_iff.mp hi
  have r := e.old h ((List.subset_append_left _ _).trans m)
  have t := e.old h ((List.subset_append_right _ _).trans m)
  rw [measure,measure,←total_add]
  apply sum_congr rfl
  intro j _
  simp only [List.map_append,List.map_cons,Function.comp_apply,←List.map_map,e.first_eq,e.second_eq h,r,t]
  simp only [List.map_map]
  simpa only [List.append_nil] using (local_comb (color j (e.map P.input)) (color j (e.map P.output))
    (a.map (color j ∘ e.map ∘ P.label)) []).flip (color j e.left) (color j e.right) (b.map (color j ∘ e.map ∘ P.label))

def Fresh.splitProbe (h : Fresh x y l) (p : Panel (x::l)) : Panel (x::y::l) :=
  let g : Good p.val.vars (p.val.label x :: rest p.val l) :=
    p.property.perm (List.perm_middle (l₁:=[p.val.input,p.val.output])).symm
  let s := Classical.choice (split_any g)
  (Extension.mk (P:=p.val) (l:=l) s.vars s.first s.second s.relabel s.valid).panel h

def Fresh.retrieve (h : Fresh x y l) : Vector (x::y::l) →* Vector (x::l) where
  toFun v p := v (h.splitProbe p)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem Fresh.retrieve_col (h : Fresh x y l) (q : (a++b).Perm l) :
    h.retrieve (h.D (column _ (a++x::y::b))) = column _ (a++x::b) := by
  rw [h.D_pair q]
  funext p
  let g : Good p.val.vars (p.val.label x :: rest p.val l) :=
    p.property.perm (List.perm_middle (l₁:=[p.val.input,p.val.output])).symm
  let s := Classical.choice (split_any g)
  let e : Extension p.val l := ⟨s.vars,s.first,s.second,s.relabel,s.valid⟩
  change Multiplicative.ofAdd (measure (e.grow x y) (a++x::y::b)) *
     Multiplicative.ofAdd (measure (e.grow x y) (a++y::x::b)) =
     Multiplicative.ofAdd (measure p.val (a++x::b))
  rw [←ofAdd_add,e.split_read h q]
  apply congrArg Multiplicative.ofAdd
  refine (s.recovery (applyAt p.val a b) (depends_at _ q _) (applyAt_zero _ _ _)).trans ?_
  simp only [measure,applyAt,List.map_append,List.map_cons,Function.comp_apply]

end
end Br4.Plane
