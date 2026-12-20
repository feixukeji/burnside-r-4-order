import MatchingCut

/-! A four-actor comparison change is a path reading. -/
namespace Br4.Compare
open Plane LV
open Plane.Tone (axis)
noncomputable section
variable {I : Type} [DecidableEq I] {l s w : List I} {x y i j : I}
set_option maxHeartbeats 1000000

lemma arrange (n : s.Nodup) (h : s ⊆ l) : ∃ t, (s++t).Perm l := by
  induction s generalizing l with
  | nil => exact ⟨l,.refl _⟩
  | cons a s ih =>
    obtain ⟨off,k⟩ := List.nodup_cons.mp n
    have p : s ⊆ l.erase a := fun z m =>
      (List.mem_erase_of_ne (fun e : z=a => off (e ▸ m))).mpr (h (List.mem_cons_of_mem _ m))
    obtain ⟨t,g⟩ := ih k p
    exact ⟨t,List.cons_perm_iff_perm_erase.mpr ⟨h List.mem_cons_self,g⟩⟩

structure Four (x y i j : I) (l : List I) : Prop where
  nd : l.Nodup
  distinct : [x,y,i,j].Nodup
  mem : [x,y,i,j] ⊆ l

omit [DecidableEq I] in
lemma Four.perm (h : Four x y i j l) (q : w.Perm l) : Four x y i j w :=
  ⟨q.nodup_iff.mpr h.nd,h.distinct,fun _ t => q.mem_iff.mpr (h.mem t)⟩

lemma Four.order (h : Four x y i j l) : ∃ r, (x::y::i::j::r).Perm l ∧
    (∀ a ∈ r, a ∉ [x,y,i,j]) ∧ Fresh x y (i::j::r) ∧ Fresh i j r := by
  obtain ⟨r,k⟩ := arrange h.distinct h.mem
  have d := k.nodup_iff.mpr h.nd
  refine ⟨r,k,(fun a m hi => (List.nodup_append.mp d).2.2 _ hi _ m rfl),?_⟩
  change (x::y::i::j::r).Nodup at d
  have get {a b : I} {z : List I} (g : (a::b::z).Nodup) : Fresh a b z := by
    obtain ⟨s,t⟩ := List.nodup_cons.mp g
    obtain ⟨p,q⟩ := List.nodup_cons.mp t
    simp only [List.mem_cons,not_or] at s
    exact ⟨s.1,s.2,p,q⟩
  exact ⟨get d,get (List.nodup_cons.mp (List.nodup_cons.mp d).2).2⟩

def label4 (x y i j : I) : I → Token :=
  Plane.put x y (some (0,false)) (some (0,true)) (Plane.put i j (some (1,false)) (some (1,true)) (fun _ => none))

def probe4 (x y i j : I) : Probe I := ⟨{1},none,none,label4 x y i j⟩

lemma Four.valid (h : Four x y i j l) : (probe4 x y i j).valid l := by
  obtain ⟨r,q,_,a,b⟩ := h.order
  apply valid_perm (p:=q.symm)
  change Good {1} (none::none::(x::y::i::j::r).map (label4 x y i j))
  rw [none_ok,none_ok,label4,a.selection,b.selection]
  have g : Good ∅ (some (0,false)::some (0,true)::r.map (fun _ => none)) :=
    (blank r).add_pair (0,false) (by simp) (Finset.Subset.refl _) (by simp) (by simp)
  exact (g.augment 1 (by decide) (by simp)).perm (move_two [_,_] _ _ _)

lemma paint4 (x y i j : I) :
    color ∅ ∘ label4 x y i j = tint x y i j false ∧
    color {1} ∘ label4 x y i j = tint x y i j true := by
  constructor <;> funext k <;> simp only [label4,Plane.put,tint,tag,Function.comp_apply] <;>
    split_ifs <;> rfl

lemma Four.degree (h : Four x y i j l) (u : Bool) :
    Compare.degree (l.map (tint x y i j u))=4 := by
  obtain ⟨r,q,off,_,_⟩ := h.order
  have k : (r.map (tint x y i j u)).map weight = r.map (fun _ => (0:ℕ)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro a m
    simp [tint,(tag4 _ _ _ _ _).mpr (off _ m),weight,side]
  have e : Compare.degree (r.map (tint x y i j u))=0 := by
    rw [Compare.degree,k];simp
  have z : (([x,y,i,j]++r).map (tint x y i j u)).Perm (l.map (tint x y i j u)) := q.map _
  unfold Compare.degree at *
  rw [←(z.map weight).sum_eq,List.map_append,List.map_append,List.sum_append,e,add_zero,
    tint,←List.map_map,tags h.distinct]
  cases u <;> decide

def M (x y i j : I) : LV.Test I := listen (probe4 x y i j)

lemma M_read (x y i j : I) (l : List I) :
    M x y i j (wt l) = comb axis axis (l.map (tint x y i j false)) +
      comb axis axis (l.map (tint x y i j true)) := by
  have g : ({1} : Env).powerset = {∅,{1}} := by decide
  rw [M,listen_wt,Plane.measure,Plane.total,probe4]
  simp only [g,Finset.sum_insert (by simp : (∅:Env) ∉ ({ {1} } : Finset Env)),
    Finset.sum_singleton,color_axis,(paint4 ..).1,(paint4 ..).2]

theorem Four.on_Q (h : Four x y i j l) {v : V I} (m : v ∈ Q l) : M x y i j v=0 :=
  (mem_Q.mp m).2 _ h.valid

theorem Four.cut_sum (a d : I) (h : Four x y i j (a::w++[d])) :
    M x y i j (wt (a::w++[d])) =
      ((edges w).map (fun q => crossing x y i j a q.1 q.2 d)).sum := by
  have r (u : Bool) := h.degree u
  simp only [List.map_append,List.map_nil,List.map_cons] at r
  rw [M_read]
  simp only [List.map_append,List.map_nil,List.map_cons,
    four_actors _ _ _ (r false),four_actors _ _ _ (r true),edgeSum,edges_map,List.map_map]
  rw [←List.sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨b,c⟩ m
  exact rule h.distinct (edge_local h.nd m)

end
end Br4.Compare
