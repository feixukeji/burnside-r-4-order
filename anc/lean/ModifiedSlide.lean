import ModifiedInsertion

/-! Sliding the modified insertion modulo the ordinary relations and
interchanges. It sends each proper cubic to zero in that quotient. -/
namespace Br4.LV
open Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {x y z a b : I} {l s t : List I} {u : V I} {f : Test I}
set_option maxHeartbeats 1000000

def position (x y : I) (s : List I) (a : I) (t : List I) :=
  wt (s++x::a::y::t)+wt (s++x::y::a::t)+wt (s++a::x::y::t)

def initial (x y : I) : List I → V I
  | [] => 0
  | a::t => position x y [] a t

lemma local_move {g : Reading I} (h : Patch.Policy x y false g)
    (m : Block.Apart x y (s++a::b::t)) :
    evaluate g (position x y s a (b::t)) = evaluate g (position x y (s++[a]) b t) := by
  have d := m a (by simp)
  have e := m b (by simp)
  have p : Block.Apart x y s := fun i hi => m i (List.mem_append_left _ hi)
  have q : Block.Apart x y t := fun i hi => m i (by simp [hi])
  have z := (h.context p q).local_slide d.1 d.2 e.1 e.2
  simp only [eval_frame,frame_wt,List.append_assoc,List.cons_append,List.nil_append] at z
  rw [position,position,List.append_assoc,List.append_assoc,List.append_assoc,List.singleton_append,
    List.singleton_append,List.singleton_append]
  simp only [map_add (evaluate g)]
  rw [add_right_comm _ _ (evaluate g (wt (s++a::x::y::b::t)))]
  have r (a b c d e : F) (h : a+b+(c+d)=0) : a+e+c=b+e+d := by
    rw [add_add_add_comm,add_zero_iff] at h
    rw [add_right_comm a,add_right_comm b,h]
  exact r _ _ _ _ _ z

lemma move_first {g : Reading I} (h : Patch.Policy x y false g)
    (m : Block.Apart x y (s++a::t)) :
    evaluate g (position x y s a t)=evaluate g (initial x y (s++a::t)) := by
  induction s using List.reverseRecOn generalizing a t with
  | nil => rfl
  | append_singleton s b ih =>
    rw [List.append_assoc,List.singleton_append] at m ⊢
    rw [←local_move h m]
    exact ih m

lemma TwoNew.policyS (h : TwoNew x y l) (k : baseS x y (x::y::l) ≤ LinearMap.ker f) :
    Patch.Policy x y false (reader h.clean (le_trans le_sup_left k)) :=
  Patch.install h.pair (le_trans le_sup_left k) (le_trans le_sup_right k) (fun e => by contradiction)

lemma TwoNew.mod_compare (h : TwoNew x y l) (k : baseS x y (x::y::l) ≤ LinearMap.ker f)
    (mz : z ∈ l) (m : u ∈ words l) :
    f (modify x y z u)=evaluate (reader h.clean (le_trans le_sup_left k)) (applyTo (initial x y) u) := by
  refine eq_on (f:=f.comp (modify x y z)) (g:=(evaluate (reader h.clean (le_trans le_sup_left k))).comp
    (applyTo (initial x y))) m ?_
  intro w q
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp (q.mem_iff.mpr mz)
  obtain ⟨a,b⟩ := lone (q.nodup_iff.mpr h.nd)
  rw [LinearMap.comp_apply,LinearMap.comp_apply,app_wt,
    ←eval_reader (mod_words h mz (atom q)) h.clean (le_trans le_sup_left k),mod_at x y a b]
  exact move_first (h.policyS k) (h.order q).apart

theorem TwoNew.mod_move (h : TwoNew x y l) (mz : z∈l) (ma : a∈l) (m : u ∈ words l) :
    modify x y z u + modify x y a u ∈ baseS x y (x::y::l) := by
  apply separation
  intro f k
  rw [map_add,h.mod_compare k mz m,h.mod_compare k ma m,two]

theorem TwoNew.mod_proper (h : TwoNew x y l) (mz : z∈l) (m : u ∈ proper l) :
    modify x y z u ∈ baseS x y (x::y::l) := by
  suffices g : proper l ≤ (baseS x y (x::y::l)).comap (modify x y z) from g m
  rw [proper,span_le]
  rintro _ ⟨s,w,t,q,d,rfl⟩
  change modify x y z (row s w t) ∈ baseS x y (x::y::l)
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil (s++t) (by simp;tauto)
  have p : a∈l := q.mem_iff.mp (by simp only [List.mem_append] at ha ⊢;tauto)
  have off : a∉w := by
    have k : (w++(s++t)).Perm l :=
      by rw [←List.append_assoc];exact (List.perm_append_comm.append_right _).trans q
    exact fun m => (List.nodup_append.mp (k.nodup_iff.mpr h.nd)).2.2 _ m _ ha rfl
  refine (aff_eq le_rfl (h.mod_move mz p (rel_words _ (row_mem q)))).mpr ?_
  rw [mod_apply]
  exact mem_sup_left (add_mem (add_mem (plug_row h p (.refl _) q off)
    (plug_row h p (.cons _ (.swap _ _ _)) q off)) (plug_row h p (.swap _ _ _) q off))

end
end Br4.LV
