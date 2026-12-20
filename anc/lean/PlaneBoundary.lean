import ColorContraction

namespace Br4.Plane
open Tone Finset
variable {s u : Env} {l : Seq} {a b : Mark} {x y : Token}
set_option maxHeartbeats 750000

lemma order_pair (h : some a ∈ l) (k : some b ∈ l) (ne : a ≠ b) :
    ∃ w, (some a::some b::w).Perm l :=
  ⟨_,List.cons_perm_iff_perm_erase.mpr ⟨h,List.cons_perm_iff_perm_erase.mpr
    ⟨(List.mem_erase_of_ne (fun eq => ne (Option.some.inj eq).symm)).mpr k,List.Perm.refl _⟩⟩⟩

lemma fixed_color {j : ℕ} (v : Env) (x : Token) (off : ∀ c : Mark, c.1=j → x ≠ some c) :
    color (insert j v) x = color v x := by
  cases x with
  | none => rfl
  | some a =>
    have ne : a.1 ≠ j := fun e => off a e rfl
    simp [shade,ne]

lemma absent_pair {v : Env} (h : Good s (some a::some (mate a)::l)) (x : Token) (hx : x ∈ l) :
    color (insert a.1 v) x = color v x := by
  apply fixed_color
  intro c same e
  subst x
  rcases same_id same with rfl|e
  · exact h.fresh (List.mem_cons_of_mem _ hx)
  · exact h.fresh₂ (e ▸ hx)

lemma switch_perm (g : Good s l) (j : ℕ) (out : j ∉ u) :
    (l.map (color (insert j u))).Perm (l.map (color u)) := by
  let a : Mark := (j,false)
  by_cases h : some a ∈ l
  · obtain ⟨w,p⟩ := order_pair h (g.both a h) (mate_ne _).symm
    have eq : w.map (color (insert j u)) = w.map (color u) :=
      List.map_congr_left (fun _ hx => absent_pair (g.perm p) _ hx)
    refine (p.map _).symm.trans (List.Perm.trans ?_ (p.map _))
    simp only [List.map_cons,eq]
    have e : color (insert j u) (some a) = color u (some (mate a)) := by simp [a,shade,mate,out]
    have f : color (insert j u) (some (mate a)) = color u (some a) := by simp [a,shade,mate,out]
    rw [e,f]
    exact List.Perm.swap _ _ _
  · apply List.Perm.of_eq
    apply List.map_congr_left
    intro x hx
    apply fixed_color
    intro c k e
    subst x
    have z : c.1=a.1 := k
    rcases same_id z with eq|eq
    · exact h (eq ▸ hx)
    · have e := g.both _ hx
      rw [eq,mate_mate] at e
      exact h e

def raw (x y : Token) (w : Seq) (c : Paint) := law (c x) (c y) (w.map c)
def value (s : Env) (x y : Token) (w : Seq) := total s (raw x y w)

lemma short_value (x y a b c d e : Token) :
    let f := raw x y
    ∀ m : Env, f [] (color m) = 0 ∧ f [a] (color m) = 0 ∧
      f [a,b] (color m) = 0 ∧ f [a,b,c] (color m) = 0 ∧ f [a,b,c,d] (color m) = 0 ∧
      f [a,b,c,d,e] (color m) =
        if ([x,y,a,b,c,d,e].map (color m)).Perm [axis,p,p,p,t,t,t] then 1 else 0 := by
  intro f m
  have g := List.all_eq_true.mp tested _ (live m x)
  have q := List.all_eq_true.mp g _ (live m y)
  have h := List.all_eq_true.mp q _ (live m a)
  have k := List.all_eq_true.mp h _ (live m b)
  have l := List.all_eq_true.mp k _ (live m c)
  have n := List.all_eq_true.mp l _ (live m d)
  have z := List.all_eq_true.mp n _ (live m e)
  simp only [Bool.and_eq_true,beq_iff_eq] at z
  exact ⟨z.1.1.1.1.1,z.1.1.1.1.2,z.1.1.1.2,z.1.1.2,z.1.2,z.2⟩

lemma short_zero (h : l.length ≤ 4) : value s x y l = 0 := by
  apply sum_eq_zero
  intro m _
  match l with
  | [] => exact (short_value x y x x x x x m).1
  | [a] => exact (short_value x y a x x x x m).2.1
  | [a,b] => exact (short_value x y a b x x x m).2.2.1
  | [a,b,c] => exact (short_value x y a b c x x m).2.2.2.1
  | [a,b,c,d] => exact (short_value x y a b c d x m).2.2.2.2.1
  | _::_::_::_::_::_ => simp at h;omega

lemma five_zero (g : Good s (x::y::l)) (ne : s.Nonempty) (h : l.length=5) :
    value s x y l = 0 := by
  obtain ⟨j,hj⟩ := ne
  rw [value,total,split_env hj]
  apply sum_eq_zero
  intro v hv
  have out : j ∉ v := fun k => notMem_erase _ _ (mem_powerset.mp hv k)
  have eq := switch_perm g j out
  have p : (([x,y]++l).map (color (insert j v))).Perm ([axis,Plane.Tone.p,Plane.Tone.p,Plane.Tone.p,t,t,t]) ↔
      ((x::y::l).map (color v)).Perm [axis,Plane.Tone.p,Plane.Tone.p,Plane.Tone.p,t,t,t] :=
    ⟨eq.symm.trans,eq.trans⟩
  match l with
  | [a,b,c,d,e] =>
    have k := (short_value x y a b c d e v).2.2.2.2.2
    have t' := (short_value x y a b c d e (insert j v)).2.2.2.2.2
    change raw _ _ _ _ + raw _ _ _ _ = 0
    rw [k,t']
    simp only [List.cons_append,List.nil_append] at p
    simp only [p,CharTwo.add_self_eq_zero]
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ => simp at h

end Br4.Plane
