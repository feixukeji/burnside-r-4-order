import PointBound

/-! Linear postcomposition, including passage to a quotient that kills a given list of distinguished vectors. -/
namespace Br4.Fold
open LV Forms
noncomputable section
variable {I A C : Type} [Group A] [AddCommGroup C] [Module F C]
variable {l w s t : List I} {x y z : I} {v : V I} {a : A} {f : I → Slot A} {u : Slot A}
variable (e : Burnside.ExpFour A) (G : Reading A C)
set_option maxHeartbeats 1100000

variable {D : Type} [AddCommGroup D] [Module F D]
variable (T : C →ₗ[F] D)

def after : Reading A D where
  run i u := Multiplicative.ofAdd (T (G.run i u).toAdd)
  mul := by
    intro i a b ha hb
    simp only [G.mul ha hb,toAdd_mul,map_add,ofAdd_add]
  kill := by
    intro i a h
    simp only [G.kill h,toAdd_one,map_zero,ofAdd_zero]

lemma after_value (u : Slot A) (l : List (Slot A)) :
    value e (after G T) u l=T (value e G u l) := by
  rw [value,value,read_idx e _ _ _ rfl,read_idx e G _ _ rfl]
  rfl

lemma after_read (u : Slot A) (f : I → Slot A) (v : V I) :
    read e (after G T) u f v=T (read e G u f v) := by
  induction v using all_ind with
  | z => simp
  | a _ _ h k => rw [map_add,map_add,map_add,h,k]
  | m w => rw [read_wt,read_wt,after_value]

lemma after_family (L : List (Slot A)) :
    family e (after G T) L = (family e G L).map T := by
  apply le_antisymm
  · refine family_le _ _ ?_
    intro u w m
    rw [after_value]
    exact Submodule.mem_map_of_mem (family_mem e G m)
  rw [Submodule.map_le_iff_le_comap]
  refine family_le _ _ ?_
  intro u w m
  rw [Submodule.mem_comap,←after_value e G T]
  exact family_mem _ _ m

lemma after_hval (a : A) {L : List (Slot A)} (big : 4≤L.length) (even : L.length%2=0) :
    hval e (after G T) a L=T (hval e G a L) := by
  apply Eq.symm
  refine OneLine.value ?_ big
  obtain ⟨I,inst,l,x,y,f,u,v,d,p,q,h,m,b,t,r⟩ := line_spec e G a big even
  exact ⟨I,inst,l,x,y,f,u,v,d,p,q,h,m,b,t,by rw [after_read,r]⟩

lemma after_point (D R : List A) (big : 5≤D.length+R.length) (odd : (D.length+R.length)%2=1) :
    point e (after G T) D R=T (point e G D R) := by
  cases D with
  | nil => simp [point]
  | cons a D =>
    rw [point_cons,point_cons]
    exact after_hval e G T _ (by simp at big ⊢;omega) (by simp at odd ⊢;omega)

lemma after_key (K D R : List A) (big : 5≤D.length+R.length+K.length)
    (odd : (D.length+R.length)%2=1) :
    key e (after G T) K D R=T (key e G K D R) := by
  exact after_point e G T (K++D) (K++R) (by simp;omega) (by simp;omega)

end
end Br4.Fold
