import MarkStages

/-! Local two-slot rules at any two positions of a word of distinct indices. -/
namespace Br4.NextMark
open Burnside Forms Plane
noncomputable section
variable {I : Type} {r i : ℕ} [DecidableEq I] {x y z : I} {w t s : List I} {l : List I}
set_option maxHeartbeats 1100000

variable {A : Type} {p : Stages I r}

lemma patch_comm (f : I → List A) {x y a b : I} (r : LV.Remote x y a b) (u v j k : A) :
    patch (patch f x y u v) a b j k=patch (patch f a b j k) x y u v := by
  funext i
  by_cases h : i=x
  · subst i;simp [patch,r.xa,r.xb]
  by_cases t : i=y
  · subst i;simp [patch,h,r.ya,r.yb]
  simp [patch,h,t]

lemma flat_patch (f : I → List A) (u v : A) (a : x∉w) (b : y∉w) :
    w.flatMap (patch f x y u v)=w.flatMap f :=
  List.flatMap_congr fun i m => patch_away f (fun h : i=x => a (h ▸ m)) (fun h : i=y => b (h ▸ m)) _ _

lemma enter_swap (p : Stages I r) (f : I → Slots r) (u v : S r)
    (h : LV.TwoNew x y (LV.pack (indices p) t)) :
    enter p (patch f x y u v)=patch (enter p f) x y u v := by
  induction p generalizing f with
  | nil => rfl
  | cons a p ih =>
    rcases a with ⟨a,b,c⟩
    have j : LV.TwoNew a b (LV.pack (indices p) t) := ⟨h.nd⟩
    have r := h.remote_pair j.pair
    have k : LV.TwoNew x y (LV.pack (indices p) t) := h.drop.drop
    rw [enter,enter,patch_comm f r]
    exact ih _ k

lemma ordered_patches (p : LV.Pair x y w) (q : (s++x::(t++y::l)).Perm w)
    (f : I → List A) (a b : A) :
    (s++x::(t++y::l)).flatMap (patch f x y a b)=
      s.flatMap f++a::(t.flatMap f++b::l.flatMap f) ∧
    (s++y::(t++x::l)).flatMap (patch f x y a b)=
      s.flatMap f++b::(t.flatMap f++a::l.flatMap f) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := LV.split_support p q
  simp only [List.flatMap_append,List.flatMap_cons,patch_left,patch_right _ p.ne,
    flat_patch _ _ _ h₁ h₂,flat_patch _ _ _ h₃ h₄,flat_patch _ _ _ h₅ h₆,List.singleton_append]
  exact ⟨trivial,trivial⟩

lemma pair_position (hi : 4≤ i) (P : Chart i) (f : I → Slots (i+1)) (p : LV.Pair x y w) :
    Local (fun u v => rated hi P (w.flatMap (patch f x y u v))) := by
  obtain ⟨s,t,l,k,a|a⟩ := p.both_orders (.refl _)
  · have e (u v : S (i+1)) : w.flatMap (patch f x y u v) =
        s.flatMap f++u::(t.flatMap f++v::l.flatMap f) := by rw [a];exact (ordered_patches p k f u v).1
    simp only [e];exact local_forward _ _ _ _ _
  rw [LV.tau_layout p k] at a
  have e (u v : S (i+1)) : w.flatMap (patch f x y u v) =
      s.flatMap f++v::(t.flatMap f++u::l.flatMap f) := by rw [a];exact (ordered_patches p k f u v).2
  simp only [e];exact local_back _ _ _ _ _

end
end Br4.NextMark
