import PlaneLaws

namespace Br4.Plane
open Tone Scalar
variable {f g : Scalar.Test Tone}
set_option maxHeartbeats 1300000

lemma rows_sum (w : W) (f g : Scalar.Test Tone) :
    spread w f + spread w g = spread w (fun a b c => f a b c + g a b c) := by
  induction w generalizing f g with
  | nil => rfl
  | cons x w ih =>
    rw [spread,spread,spread,ih]
    apply congrArg (spread w)
    funext a b c
    simp only [branch]
    ac_rfl

lemma cross_terms (a b c d e f g h i j k l : F) :
    a+b+c+(d+e+f)+(g+h+i)+(j+d+g+(b+k+h)+(c+f+l)) =
    (a+j)+(e+k)+(i+l) := by
  calc
    _ = (a+j)+(e+k)+(i+l)+(b+b)+(c+c)+(d+d)+(f+f)+(g+g)+(h+h) := by ac_rfl
    _ = _ := by simp [CharTwo.add_self_eq_zero]

lemma flip_branch (p : Columns f) (x y : Tone) (a b c : W) :
    branch y (branch x f) a b c + branch x (branch y f) a b c =
      branch (bracket x y) f a b c := by
  have one : f (x::y::a) b c + f (y::x::a) b c = f (bracket x y::a) b c :=
    (p.one [] b c).flip x y a
  have two : f a (x::y::b) c + f a (y::x::b) c = f a (bracket x y::b) c :=
    (p.two a [] c).flip x y b
  have three : f a b (x::y::c) + f a b (y::x::c) = f a b (bracket x y::c) :=
    (p.three a b []).flip x y c
  simp only [branch]
  rw [cross_terms,one,two,three]

lemma v_branch (p : Columns f) : branch axis (branch axis f) = branch axis f := by
  funext a b c
  have one : f (axis::axis::a) b c = f (axis::a) b c := (p.one [] b c).idem a
  have two : f a (axis::axis::b) c = f a (axis::b) c := (p.two a [] c).idem b
  have three : f a b (axis::axis::c) = f a b (axis::c) := (p.three a b []).idem c
  simp only [branch,one,two,three]
  have k (a b c d e g : F) : a+b+c+(b+d+e)+(c+e+g) = a+d+g := by
    calc
      _ = a+d+g+(b+b)+(c+c)+(e+e) := by ac_rfl
      _ = _ := by simp [CharTwo.add_self_eq_zero]
  exact k _ _ _ _ _ _

lemma zero_branch (p : Columns f) : branch zero f = (fun _ _ _ => 0) := by
  funext a b c
  have one : f (zero::a) b c = 0 := (p.one [] b c).dead _
  have two : f a (zero::b) c = 0 := (p.two a [] c).dead _
  have three : f a b (zero::c) = 0 := (p.three a b []).dead _
  simp only [branch,one,two,three,add_zero]

lemma process (p : Columns f) (s : W) : Local (fun w => spread (s++w) f) := by
  induction s generalizing f with
  | nil =>
    constructor
    · intro a b w
      simp only [List.nil_append,spread]
      rw [rows_sum,show (fun l r t => branch b (branch a f) l r t + branch a (branch b f) l r t) =
        branch (bracket a b) f from funext (fun l => funext fun r => funext fun t => flip_branch p _ _ _ _ _)]
    · intro w
      simp only [List.nil_append,spread,v_branch p]
    · intro w
      simp only [List.nil_append,spread,zero_branch p,spread_zero]
  | cons i l ih =>
    simpa only [List.cons_append,spread] using ih (p.push i)

theorem exchange (x y : Tone) (s : W) : Local (fun w => law x y (s++w)) :=
  process (start x y) s

lemma dead_endpoint (a : Tone) (w : W) :
    law zero a w = 0 ∧ law a zero w = 0 := by
  have z (l : W) : l.foldl bracket zero = zero := by
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.foldl_cons,bracket];exact ih
  constructor
  · refine Eq.trans (congrArg (spread w) ?_) (spread_zero _)
    funext l r t
    unfold onto comb
    split
    · rfl
    · rw [z];rfl
  · refine Eq.trans (congrArg (spread w) ?_) (spread_zero _)
    funext l r t
    unfold onto comb
    split
    · rfl
    · cases (l++r++t).foldl bracket a <;> rfl

end Br4.Plane
