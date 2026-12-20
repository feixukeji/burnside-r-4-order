import RotatePaths

/-! Equivariance for label changes in the list algebra. -/
namespace Br4.LV
noncomputable section
variable {I J : Type} {l w : List I} {v : V I}
set_option maxHeartbeats 850000

lemma rename_same (m : v ∈ words l) {g : I → I} (e : ∀ j ∈ l, g j=j) : rename g v=v := by
  refine eq_on m (g:=LinearMap.id) ?_
  intro w q
  rw [rename_wt,List.map_congr_left (g:=id) (fun i h => e i (q.mem_iff.mp h)),List.map_id]
  rfl

lemma rename_mul (g : I → J) (u v : V I) :
    rename g (u⊙v)=rename g u ⊙ rename g v := by
  induction u using all_ind with
  | z => simp
  | a _ _ h k => rw [add_mul,map_add,map_add,add_mul,h,k]
  | m s =>
    induction v using all_ind with
    | z => simp
    | a _ _ h k => rw [mul_add,map_add,map_add,mul_add,h,k]
    | m t => simp

lemma rename_lie (g : I → J) (u v : V I) :
    rename g (lie u v) = lie (rename g u) (rename g v) := by
  rw [lie,map_add,rename_mul,rename_mul,lie]

lemma rename_act (g : I → J) (u : V I) (w : List I) :
    rename g (act u w) = act (rename g u) (w.map g) := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w i ih =>
    rw [act_last,rename_lie,ih,rename_wt,List.map_append,List.map_singleton,act_last]

lemma rename_dyn (g : I → J) (x : I) (v : V I) :
    rename g (dyn x v)=dyn (g x) (rename g v) := by
  induction v using all_ind with
  | z => simp
  | a _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]
  | m w => rw [dyn,dyn,ad_wt,rename_act,rename_wt,rename_wt,List.map_singleton,ad_wt]

lemma rename_rev (g : I → J) (v : V I) :
    rename g (rev v)=rev (rename g v) := by
  induction v using all_ind with
  | z => simp
  | a _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]
  | m w => simp

variable [DecidableEq I] {x y : I}

lemma tau_rev (x y : I) (v : V I) : tau x y (rev v)=rev (tau x y v) :=
  rename_rev _ _

lemma rename_rot [DecidableEq J] (f : I → J) (inj : Function.Injective f)
    (m : v ∈ words l) (n : l.Nodup) (e : x ∈ l) :
    rename f (rot x v)=rot (f x) (rename f v) := by
  refine eq_on (f:=(rename f).comp (rot x)) (g:=(rot (f x)).comp (rename f)) m ?_
  intro w q
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp (q.mem_iff.mpr e)
  obtain ⟨a,b⟩ := lone (q.nodup_iff.mpr n)
  rw [LinearMap.comp_apply,LinearMap.comp_apply,rot_at a b,rename_mul,rename_dyn,rename_wt,
    rename_wt,rename_wt,List.map_append,List.map_cons,rot_at (by simpa [inj.eq_iff]) (by simpa [inj.eq_iff])]

lemma tau_rot (a b : I) (m : v ∈ words l) (n : l.Nodup) (e : x ∈ l) :
    tau a b (rot x v)=rot (Equiv.swap a b x) (tau a b v) := rename_rot _ (Equiv.swap a b).injective m n e

lemma tau_comm (x y : I) : tau x y=tau y x := by rw [tau,tau,Equiv.swap_comm]
lemma diff_comm (x y : I) : diff x y=diff y x := by rw [diff,diff,tau_comm]

lemma rename_j [DecidableEq J] (f : I → J) (inj : Function.Injective f) (x y : I) (v : V I) :
    rename f (j x y v) = j (f x) (f y) (rename f v) := by
  induction v using all_ind with
  | z => simp
  | a _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]
  | m w =>
    rw [j_wt,rename_wt,rename_wt,j_wt]
    have e (i : I) : (block x y i).map f = block (f x) (f y) (f i) := by
      simp [block,inj.eq_iff,apply_ite (List.map f)]
    simp only [expand,List.map_flatMap,List.flatMap_map,e]

lemma rename_diff [DecidableEq J] (f : I → J) (inj : Function.Injective f) (x y : I) (v : V I) :
    rename f (diff x y v) = diff (f x) (f y) (rename f v) := by
  rw [diff_eq,diff_eq,map_add,tau,tau,rename_comp,rename_comp]
  have e : f ∘ Equiv.swap x y = Equiv.swap (f x) (f y) ∘ f := by
    funext i
    by_cases a : i=x
    · subst i;simp
    by_cases b : i=y
    · subst i;simp
    simp [Equiv.swap_apply_of_ne_of_ne a b,Equiv.swap_apply_of_ne_of_ne (inj.ne a) (inj.ne b)]
  rw [e]

lemma rename_phi [DecidableEq J] (f : I → J) (inj : Function.Injective f) (x y : I) (v : V I) :
    rename f (phi x y v) = phi (f x) (f y) (rename f v) := by
  rw [phi,phi,LinearMap.comp_apply,LinearMap.comp_apply,rename_diff f inj,rename_j f inj]

end
end Br4.LV
