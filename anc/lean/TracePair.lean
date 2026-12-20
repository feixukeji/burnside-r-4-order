import PairExtend

/-! The inverse form is the sum of the line tensor and the two
orientations of the plane tensor. The result is symmetric in x,y. -/
namespace Br4.Plane
open Tone Finset Subgroup
noncomputable section
variable {I : Type} [DecidableEq I] {x y : I} {l w a b : List I}
set_option maxHeartbeats 1000000

def insertColors (x y : I) (f : I → Tone) (u v : Tone) (i : I) : Tone :=
  if i=x then u else if i=y then v else f i

def withPair (x y : I) (P : Probe I) (w : List I) (u v : Tone) (c : Paint) :=
  comb (c P.input) (c P.output) (w.map (insertColors x y (c ∘ P.label) u v))

def traceAt (x y : I) (P : Probe I) (w : List I) (c : Paint) :=
  let f := withPair x y P w
  f axis axis c + (f p t c + f t p c)

lemma Extension.as_pair {P : Probe I} (e : Extension P l) (x y : I) (w : List I) :
    measure (e.grow x y) w =
    total e.vars (fun c => withPair x y P w (c e.left) (c e.right) (c ∘ e.map)) := by
  apply sum_congr rfl
  intro j _
  have eq : color j ∘ (e.grow x y).label =
      insertColors x y ((color j ∘ e.map) ∘ P.label) (color j e.left) (color j e.right) := by
    funext i
    simp only [grow,insertColors,Function.comp_apply];split_ifs <;> rfl
  simp only [withPair,eq];rfl

lemma pair_dep (P : Probe I) (q : w.Perm (x::y::l)) (u v : Tone) :
    Depends (rest P l) (withPair x y P w u v) := by
  intro f g eq
  unfold withPair
  rw [eq P.input (by simp [rest]),eq P.output (by simp [rest])]
  apply congrArg
  apply List.map_congr_left
  intro i hi
  simp only [insertColors,Function.comp_apply]
  split_ifs with a b
  · rfl
  · rfl
  have m : i ∈ l := by simpa [a,b] using q.mem_iff.mp hi
  exact eq _ (by simp [rest,List.mem_map_of_mem (f:=P.label) m])

def lineExt (d : Panel l) : Extension d.val l :=
  ⟨d.val.vars,none,none,id,by rw [List.map_id,none_ok,none_ok];exact d.property⟩

def planeExt (d : Panel l) : Extension d.val l :=
  let j := Classical.choose (fresh_index d.val.vars)
  let hj := Classical.choose_spec (fresh_index d.val.vars)
  ⟨insert j d.val.vars,some (j,false),some (j,true),id,by
    rw [List.map_id];exact d.property.augment j hj.1 hj.2⟩

def Fresh.trace (h : Fresh x y l) : Vector (x::y::l) →* Vector l where
  toFun v d := v ((lineExt d).panel h) * v ((planeExt d).panel h)
  map_one' := funext fun _ => one_mul _
  map_mul' _ _ := funext fun _ => mul_mul_mul_comm _ _ _ _

lemma plane_read (q : w.Perm (x::y::l)) (d : Panel l) :
    measure ((planeExt d).grow x y) w = total d.val.vars
      (fun c => withPair x y d.val w p t c + withPair x y d.val w t p c) := by
  let j := Classical.choose (fresh_index d.val.vars)
  have hj : j ≠ 0 ∧ j ∉ d.val.vars := Classical.choose_spec (fresh_index d.val.vars)
  rw [Extension.as_pair]
  change total (insert j d.val.vars)
    (fun c => withPair x y d.val w (c (some (j,false))) (c (some (j,true))) c) = _
  rw [total,split_env (mem_insert_self j _),erase_insert hj.2]
  apply sum_congr rfl
  intro u hu
  have off : j ∉ u := fun m => hj.2 (mem_powerset.mp hu m)
  have eq := pair_dep d.val q t p (color (insert j u)) (color u)
    (absent_pair (a:=(j,false)) (d.property.augment j hj.1 hj.2))
  simp [shade,off,plane,eq]

lemma Fresh.trace_col (h : Fresh x y l) (q : w.Perm (x::y::l)) (d : Panel l) :
    h.trace (column _ w) d = Multiplicative.ofAdd (total d.val.vars (traceAt x y d.val w)) := by
  change Multiplicative.ofAdd (measure ((lineExt d).grow x y) w) *
    Multiplicative.ofAdd (measure ((planeExt d).grow x y) w) = _
  rw [←ofAdd_add,plane_read q,Extension.as_pair,lineExt]
  simp only [Function.comp_id,←total_add]
  rfl

lemma swap_trace (ne : x ≠ y) (P : Probe I) (w : List I) :
    traceAt x y P (w.map (Equiv.swap x y)) = traceAt x y P w := by
  have z (u v : Tone) (f : I → Tone) :
      insertColors x y f u v ∘ Equiv.swap x y = insertColors x y f v u := by
    funext i
    by_cases a : i=x
    · subst i
      simp [insertColors,ne.symm]
    by_cases b : i=y
    · subst i;simp [insertColors,a]
    simp [insertColors,Equiv.swap_apply_of_ne_of_ne a b,a,b]
  funext c
  simp only [traceAt,withPair,List.map_map,z]
  rw [add_comm (comb _ _ (w.map (insertColors x y _ t p)))]

theorem Fresh.trace_D (h : Fresh x y l) :
    span (x::y::l) ≤ (h.trace.comp h.D).ker := by
  apply span_le
  intro w q
  rw [MonoidHom.mem_ker,MonoidHom.comp_apply,apply_D,tau_col,map_mul]
  funext d
  rw [Pi.mul_apply,h.trace_col q,h.trace_col ((q.map _).trans h.swap),swap_trace h.diff,
    ←ofAdd_add,CharTwo.add_self_eq_zero,ofAdd_zero];rfl

end
end Br4.Plane
