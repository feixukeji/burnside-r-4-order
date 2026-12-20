import PlaneNorm

/-! Collapse the two outside contexts one position at a time. -/
namespace Br4.Plane
open Tone Finset
variable {s : Env} {x y : Token} {l w r : Seq}
set_option maxHeartbeats 1000000

def context (x y : Tone) (l w r : W) :=
  Scalar.spread w (Scalar.onto (fun v => comb x y (l++v++r)))

lemma context_left (x y z : Tone) (l w r : W) :
    context x y (z::l) w r = context (bracket x z) y l w r := rfl

lemma context_right (x y z : Tone) (l w r : W) :
    context x y l w (r++[z]) = context x (bracket y z) l w r := by
  unfold context
  apply congrArg (Scalar.spread w)
  apply congrArg Scalar.onto
  funext v
  rw [←List.append_assoc,comb_append]

lemma context_dead (y : Tone) (l w r : W) :
    context zero y l w r = 0 ∧ context y zero l w r = 0 := by
  have k (v : W) : v.foldl bracket zero = zero := by
    induction v with
    | nil => rfl
    | cons i v ih => rw [List.foldl_cons,bracket];exact ih
  constructor
  · refine Eq.trans (congrArg (Scalar.spread w) ?_) (Scalar.spread_zero _)
    funext a b c
    unfold Scalar.onto comb
    split
    · rfl
    · dsimp only;rw [k];rfl
  · refine Eq.trans (congrArg (Scalar.spread w) ?_) (Scalar.spread_zero _)
    funext a b c
    unfold Scalar.onto comb
    split
    · rfl
    · dsimp only;cases (l++(a++b++c)++r).foldl bracket y <;> rfl

lemma deps {f : Tone → W → W → W → F} {i : Token} :
    Depends (i::(l++w++r)) (fun c => f (c i) (l.map c) (w.map c) (r.map c)) := by
  intro g h eq
  have p : l.map g = l.map h := List.map_congr_left fun j m => eq j (by simp [m])
  have q : w.map g = w.map h := List.map_congr_left fun j m => eq j (by simp [m])
  have z : r.map g = r.map h := List.map_congr_left fun j m => eq j (by simp [m])
  dsimp only;rw [p,q,z,eq i List.mem_cons_self]

def sumCtx (s : Env) (x y : Token) (l w r : Seq) :=
  total s (fun c => context (c x) (c y) (l.map c) (w.map c) (r.map c))

theorem context_zero (h : Good s (x::y::(l++w++r))) :
    sumCtx s x y l w r = 0 := by
  generalize e : l.length+r.length=n
  induction n using Nat.strong_induction_on generalizing s x y l w r with
  | h n ih =>
    cases l with
    | cons a l =>
      let G (z : Tone) (c : Paint) := context z (c y) (l.map c) (w.map c) (r.map c)
      have g : Good s (x::a::y::(l++w++r)) := h.perm ((List.Perm.swap _ _ _).cons x)
      have sh : Reduced (y::(l++w++r)) G := by
        intro v ρ i hv
        simp only [List.map_cons,List.map_append] at hv
        have z := ih _ (by simp at e; simp;omega) hv (rfl :
          (l.map ρ).length+(r.map ρ).length=(l.map ρ).length+(r.map ρ).length)
        simpa only [sumCtx,total,G,List.map_map,Function.comp_def] using z
      have m := contract (G:=G) (deps (f:=context axis)) (fun c => (context_dead _ _ _ _).1) sh g
      simpa only [sumCtx,List.cons_append,List.map_cons,context_left,G] using m
    | nil =>
      by_cases empty : r=[]
      · subst r
        have z := paired_zero (s:=s) (x:=x) (y:=y) (l:=w) (by simpa using h)
        simpa only [sumCtx,total,List.map_nil,context,List.nil_append,List.append_nil,
          value,raw,law] using z
      obtain ⟨t,a,rfl⟩ := (show ∃ t a, r=t++[a] from ⟨_,_,(List.dropLast_append_getLast empty).symm⟩)
      let G (z : Tone) (c : Paint) := context (c x) z ([] : W) (w.map c) (t.map c)
      have g : Good s (y::a::x::(w++t)) := by
        simp only [List.nil_append,←List.append_assoc] at h
        have m := h.perm (List.Perm.swap x y _)
        exact m.perm ((List.perm_append_singleton a (x::(w++t))).symm.cons y)
      have sh : Reduced (x::(w++t)) G := by
        intro v ρ i hv
        have k : Good v (ρ x::i::([]++w.map ρ++t.map ρ)) := by
          simp only [List.map_cons,List.map_append] at hv
          exact hv.perm (List.Perm.swap _ _ _)
        have z := ih _ (by simp at e; simp;omega) k (rfl :
          ([] : Seq).length+(t.map ρ).length=([] : Seq).length+(t.map ρ).length)
        simpa only [sumCtx,total,G,List.map_nil,List.map_map,Function.comp_def] using z
      have d : Depends (x::(w++t)) (G axis) :=
        deps (l:=[]) (w:=w) (r:=t) (i:=x) (f:=fun b _ s t => context b axis [] s t)
      have m := contract d (fun c => (context_dead _ _ _ _).2) sh g
      simpa only [sumCtx,List.map_nil,List.map_append,List.map_singleton,context_right,G] using m

end Br4.Plane
