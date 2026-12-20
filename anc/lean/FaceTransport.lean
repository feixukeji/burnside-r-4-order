import FaceDescent
import FaceLayout
import LayerReading

/-! The same full-support group word witnesses the relation between two
readings. No choice of representatives is required for addition. -/
namespace Br4.Face
open Burnside Forms Polar LV Fold Finset
noncomputable section
variable {A C : Type} [Group A] [AddCommGroup C] {r n m : ℕ}
set_option maxHeartbeats 1400000

def Along (e : ExpFour A) (G : Reading A C) (p : Fin r → Slot A) (h : 2 ≤ n)
    (a : Result r n) (b : C) :=
  ∃ g ∈ joint r, g ∈ D (B r) n ∧
    ((evaluate r h).run n g).toAdd = a ∧
    (G.run (n+extra p) (sub e p g)).toAdd = b

variable {e : ExpFour A} {G : Reading A C} {p : Fin r → Slot A} {h : 2 ≤ n}
variable {a a' : Result r n} {b b' : C}

lemma Along.zero : Along e G p h 0 0 := by
  refine ⟨1,Subgroup.one_mem _,Subgroup.one_mem _,?_,?_⟩
  · rw [Form.kill _ (.deep (Subgroup.one_mem _)),toAdd_one]
  rw [map_one,Form.kill _ (.deep (Subgroup.one_mem _)),toAdd_one]

lemma Along.add (x : Along e G p h a b) (y : Along e G p h a' b') :
    Along e G p h (a+a') (b+b') := by
  obtain ⟨u,hu,mu,rfl,rfl⟩ := x
  obtain ⟨v,hv,mv,rfl,rfl⟩ := y
  refine ⟨u*v,(joint r).mul_mem hu hv,(D _ _).mul_mem mu mv,?_,?_⟩
  · rw [Form.mul _ mu mv,toAdd_mul]
  rw [map_mul,Form.mul _ (weight e p hu (Graded.toL mu h)) (weight e p hv (Graded.toL mv h)),
    toAdd_mul]

lemma Along.sum {I : Type} (s : Finset I) (f : I → Result r n) (g : I → C)
    (t : ∀ j ∈ s, Along e G p h (f j) (g j)) :
    Along e G p h (∑ j ∈ s, f j) (∑ j ∈ s, g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty];exact .zero
  | @insert j s out ih =>
    rw [sum_insert out,sum_insert out]
    exact (t _ (mem_insert_self ..)).add (ih (fun k m => t _ (mem_insert_of_mem m)))

lemma Along.zero_of_zero (x : Along e G p h a b) (hn : 5 ≤ n) (z : a = 0) : b = 0 := by
  obtain ⟨u,hu,mu,rfl,rfl⟩ := x
  have m := Graded.toL mu h
  change Additive.ofMul (if n=n then output r n u else 1) = 0 at z
  rw [if_pos rfl,output_at m] at z
  have k : evalLayer r n ⟨u,m⟩ = 1 := congrArg Additive.toMul z
  let v : layer r n := Lists.projectLayer r n ⟨u,m⟩
  have full : v ∈ Polar.K r n := by
    intro j hj
    apply Subtype.ext
    change q (n+1) (Br4.erase r j u) = 1
    rw [hu j hj,map_one]
  change project r n (supportMap r n v) = 1 at k
  rw [←MonoidHom.mem_ker,project,QuotientGroup.ker_mk'] at k
  have k' : (keep r n r v).val ∈ Engel.portion r n := k
  rw [keep_fixed _ _ _ v full] at k'
  rw [G.kill (specialize e p hn hu m k'.2),toAdd_one]

lemma along_value (e : ExpFour A) (G : Reading A C) (p : Fin r → Slot A) (h : 2 ≤ n)
    {u : Duo r A} {l : List (Duo r A)} (k : Fits (sub e p) n m (u::l))
    (le : n+extra p ≤ m) :
    Along e G p h (value (law r) (evaluate r h) u.1 (l.map Prod.fst))
      (if n+extra p=m then value e G u.2 (l.map Prod.snd) else 0) := by
  have a := k.source
  have b := k.target
  rw [List.map_cons] at a b
  have ma := act_slot_mem (law r) a
  have mb := act_slot_mem e b
  rw [cost_cons] at a b
  refine ⟨_,k.joint_mem,ma,?_,?_⟩
  · rw [value,read_idx _ _ _ _ (n:=n) (by omega)]
  rw [k.map_act]
  split
  · rename_i eq
    rw [value,read_idx _ _ _ _ (n:=m) (by omega),eq]
  · rw [G.kill (.deep (D_anti _ (by omega : n+extra p+1 ≤ m) mb)),toAdd_one]

lemma along_read [Module F C] (e : ExpFour A) (G : Reading A C) (p : Fin r → Slot A) (h : 2 ≤ n)
    {I : Type} (u : Duo r A) (f : I → Duo r A) {l : List I} {v : V I}
    (k : Fits (sub e p) n m (u::l.map f)) (le : n+extra p ≤ m) (a : v ∈ words l) :
    Along e G p h (read (law r) (evaluate r h) u.1 (Prod.fst ∘ f) v)
      (if n+extra p=m then read e G u.2 (Prod.snd ∘ f) v else 0) := by
  refine LV.induction (p:=fun v => Along e G p h (read (law r) (evaluate r h) u.1 (Prod.fst ∘ f) v)
    (if n+extra p=m then read e G u.2 (Prod.snd ∘ f) v else 0)) a ?_ ?_ ?_
  · simp only [map_zero,ite_self];exact .zero
  · intro w q
    have b := along_value e G p h (k.perm ((q.map f).cons u)) le
    rw [read_wt,read_wt]
    simpa only [List.map_map] using b
  · intro _ _ _ _ ih ik
    rw [map_add,map_add]
    split <;> rename_i eq
    · rw [if_pos eq] at ih ik
      exact ih.add ik
    rw [if_neg eq] at ih ik
    simpa only [add_zero] using ih.add ik

end
end Br4.Face
