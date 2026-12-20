import NoExterior
import FirstActor

/-! The value with X and Y at the two ends is independent of the
order of all intervening actors. Square invariance is obtained by
applying the cubic norm to a word with one extra initial actor. -/
namespace Br4.Block
open Marks
variable {I D : Type*} [DecidableEq I] [CommGroup D]
variable {x y : I} {f : Marks.E I D}
set_option maxHeartbeats 700000

def Silent (x : I) (f : Marks.E I D) :=
  ∀ s : List I, s ≠ [] → shift [x] (shift s f) = 1

lemma stop_before (g : Gate x y f) : Silent x (frame [] [y] f) := by
  intro s hs
  apply Subtype.ext
  funext w
  change f.val ([]++(s++(x::w))++[y]) = 1
  simpa only [List.nil_append,List.append_assoc,List.cons_append] using
    outside (s:=s) (w:=w) (t:=[]) g (.inl hs)

lemma quiet (h : Silent x f) (z : List I) (v : List I) :
    shift [x] (shift v (diff z f)) = 1 := by
  change shift [x] (shift v (((subs z).map (fun w => shift w f)).prod)) = _
  rw [map_list_prod,map_list_prod,List.map_map,List.map_map]
  apply List.prod_eq_one
  intro a ha
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
  simp only [Function.comp_apply,shift_comp _ v]
  exact h _ (fun eq => Cubic.nonempty_sub hw (List.append_eq_nil_iff.mp eq).1)

lemma inc_cons (x : I) (w : List I) (f : Marks.E I D) :
    diff (x::w) f = diff w f * (shift [x] f * diff w (shift [x] f)) := by
  have h := action_cons x w f
  rw [action_one,map_mul] at h
  change f * diff (x::w) f = f * diff w f * _ at h
  rw [mul_assoc] at h
  exact mul_left_cancel h

lemma no_first (x : I) (w : List I) (h : shift [x] f=1) : diff (x::w) f = diff w f := by
  rw [inc_cons,h,map_one,one_mul,mul_one]

lemma second_norm (h : Silent x f) (w : List I) : diff w (diff w (shift [x] f)) = 1 := by
  let a : Marks.E I D →* Marks.E I D := diff (x::w)
  have p : shift [x] (a f) = 1 := quiet h (x::w) []
  have b : Silent x (a f) := fun v _ => quiet h (x::w) v
  have c : shift [x] (a (a f)) = 1 := quiet b (x::w) []
  have e := operator_cube (x::w) f
  rw [no_first x w c,no_first x w p,inc_cons,map_mul,map_mul,map_mul,map_mul,
    operator_cube,operator_cube,one_mul,mul_one] at e
  exact e

def Even (f : Marks.E I D) := ∀ w, action w (action w f) = f
lemma even_of_norm (h : Silent x f) : Even (shift [x] f) := by
  intro w
  let g := shift [x] f
  change (g*diff w g)*diff w (g * diff w g) = g
  rw [map_mul,show diff w (diff w g)=1 from second_norm h w,mul_one,
    mul_assoc,invol,mul_one]

lemma Even.advance (h : Even f) (i : I) : Even (action [i] f) := by
  intro w
  have eq := h (i::(w++[i]))
  simp only [action_cons i (w++[i]),action_cat,action_twice] at eq
  have r := congrArg (action [i]) eq
  rwa [action_twice] at r

lemma Even.mul {g : Marks.E I D} (a : Even f) (b : Even g) : Even (f*g) := by
  intro w;rw [map_mul,map_mul,a w,b w]

lemma Even.inc (h : Even f) (i : I) : Even (shift [i] f) := by
  have a := h.mul (h.advance i)
  rwa [action_one,←mul_assoc,invol,one_mul] at a

lemma Even.commute (h : Even f) (i j : I) :
    shift [i] (shift [j] f) = shift [j] (shift [i] f) := by
  have e := h [j,i]
  simp only [action_cons j [i]] at e
  have b := congrArg (action [i]) e
  rw [action_twice] at b
  have c := congrArg (action [j]) b
  rw [action_twice] at c
  have expand (a b : I) : action [a] (action [b] f) =
      f * shift [a] f * shift [b] f * shift [a] (shift [b] f) := by
    rw [action_one b f,map_mul,action_one,action_one,mul_assoc (f * _)]
  rw [expand,expand,mul_right_comm f (shift [j] f)] at c
  exact mul_left_cancel c

lemma Even.symmetric (h : Even f) {s t : List I} (p : s.Perm t) : f.val s = f.val t := by
  induction p generalizing f with
  | nil => rfl
  | cons i p ih => exact ih (h.inc i)
  | swap i j l => exact congrArg (fun g : Marks.E I D => g.val l) (h.commute i j)
  | trans _ _ p q => exact (p h).trans (q h)

theorem endpoints (h : Gate x y f) {s t : List I} (p : s.Perm t) :
    f.val (x::s++[y]) = f.val (x::t++[y]) :=
  (even_of_norm (stop_before h)).symmetric p

end Br4.Block
