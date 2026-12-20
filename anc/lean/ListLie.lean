import GapKernel

/-! Associative Lie products in characteristic two and iteration
of the right adjoint on formal word combinations. -/
namespace Br4.LV
noncomputable section
variable {I : Type} {s t : List I} {u v w : V I}
set_option maxHeartbeats 1000000

def lie (u v : V I) := u⊙v + v⊙u
lemma lie_comm (u v : V I) : lie u v=lie v u := add_comm _ _
lemma lie_add (u v w : V I) : lie u (v+w) = lie u v + lie u w := by
  rw [lie,mul_add,add_mul,add_add_add_comm];rfl
lemma add_lie (u v w : V I) : lie (u+v) w = lie u w + lie v w := by
  rw [lie_comm,lie_add,lie_comm w u,lie_comm w v]
@[simp] lemma lie_zero (u : V I) : lie u 0=0 := by simp [lie]
@[simp] lemma zero_lie (u : V I) : lie 0 u=0 := by simp [lie]
@[simp] lemma lie_self (u : V I) : lie u u=0 := two _
lemma jacobi (u v w : V I) :
    lie (lie u v) w + lie (lie u w) v = lie u (lie v w) := by
  have step (a b c d e f : V I) : a+b+(c+d)+(e+c+(b+f))=a+e+(f+d) := by
    calc
      _ = a+e+(f+d)+(c+c)+(b+b) := by ac_rfl
      _ = _ := by rw [two,two,add_zero,add_zero]
  simp only [lie,add_mul,mul_add,mul_assoc]
  exact step _ _ _ _ _ _

lemma rev_lie (u v : V I) : rev (lie u v)=lie (rev u) (rev v) := by
  rw [lie,map_add,rev_mul,rev_mul,add_comm,lie]

def act (u : V I) (w : List I) := w.foldl (fun a i => lie a (wt [i])) u
def ad (u : V I) := applyTo (act u)
abbrev dyn (x : I) := ad (wt [x])

lemma ad_wt (u : V I) (w : List I) : ad u (wt w) = act u w := app_wt ..
@[simp] lemma act_nil (u : V I) : act u []=u := rfl
lemma act_cons (u : V I) (x : I) (w : List I) : act u (x::w)=act (lie u (wt [x])) w := rfl
lemma act_app (u : V I) (s t : List I) : act u (s++t)=act (act u s) t := List.foldl_append
lemma act_last (u : V I) (s : List I) (x : I) : act u (s++[x])=lie (act u s) (wt [x]) := by
  rw [act_app];rfl
@[simp] lemma act_one (u : V I) (x : I) : act u [x]=lie u (wt [x]) := rfl
@[simp] lemma act_zero (w : List I) : act (0 : V I) w = 0 := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [act_cons,zero_lie,ih]
lemma act_add (u v : V I) (w : List I) : act (u+v) w = act u w + act v w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih => rw [act_last,act_last,act_last,ih,add_lie]

lemma ad_add (u v w : V I) : ad (u+v) w = ad u w + ad v w := by
  have k : ad (u+v) = ad u + ad v := by
    apply lin_ext;intro t;rw [LinearMap.add_apply,ad_wt,ad_wt,ad_wt,act_add]
  rw [k];rfl

@[simp] lemma ad_zero (w : V I) : ad 0 w=0 := by
  have k : ad (0 : V I)=0 := by apply lin_ext;intro t;rw [ad_wt,act_zero];rfl
  rw [k];rfl

lemma ad_mul (u v w : V I) : ad u (v⊙w) = ad (ad u v) w := by
  induction v using all_ind with
  | z => simp
  | a _ _ h k => rw [add_mul,map_add,map_add,ad_add,h,k]
  | m s =>
    have e : (ad u).comp (times (wt s))=ad (ad u (wt s)) := by
      apply lin_ext;intro t;rw [LinearMap.comp_apply,wt_wt,ad_wt,ad_wt,ad_wt,act_app]
    exact LinearMap.congr_fun e _

structure Primitive (v : V I) : Prop where
  reverse : rev v=v
  eval : ∀ u, ad u v=lie u v

lemma primitive (a : I) : Primitive (wt [a]) := by
  exact ⟨by simp,fun u => by rw [ad_wt,act_one]⟩

lemma Primitive.br (h : Primitive u) (k : Primitive v) : Primitive (lie u v) := by
  refine ⟨by rw [rev_lie,h.reverse,k.reverse],?_⟩
  intro w
  change ad w (u⊙v+v⊙u) = _
  rw [map_add,ad_mul,ad_mul,h.eval,k.eval,k.eval,h.eval,jacobi]

lemma Primitive.run (h : Primitive u) (w : List I) : Primitive (act u w) := by
  induction w using List.reverseRecOn with
  | nil => exact h
  | append_singleton w a ih => rw [act_last];exact ih.br (primitive a)

lemma prim_dyn (x : I) (w : List I) : Primitive (dyn x (wt w)) := by
  rw [dyn,ad_wt];exact (primitive x).run w

lemma act_rev (u : V I) (w : List I) : rev (act u w)=act (rev u) w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih => rw [act_last,rev_lie,ih,rev_wt,List.reverse_singleton,act_last]

end
end Br4.LV
