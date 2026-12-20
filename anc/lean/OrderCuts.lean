import StablePaths

/-! The two comparison readings B and L of the enlarged presentation.
An order is given by a list from largest to smallest. -/
namespace Br4.Compare
open LV
noncomputable section
variable {I J : Type} [DecidableEq I] {a b c d x y : I} {l s t w o : List I}
set_option maxHeartbeats 900000

def win (u v : List I) : List I → F
  | [] => 0
  | i::r => if i ∈ u then 1 else if i ∈ v then 0 else win u v r

def edges : List I → List (I×I)
  | [] | [_] => []
  | a::b::s => (a,b)::edges (b::s)

omit [DecidableEq I] in
lemma edges_cons (a b : I) (s : List I) : edges (a::b::s)=(a,b)::edges (b::s) := rfl

omit [DecidableEq I] in
lemma edge_length (s : List I) : (edges s).length=s.length-1 := by
  induction s using edges.induct <;> simp [edges, *]

omit [DecidableEq I] in
lemma edge_mem : (x,y) ∈ edges w ↔ ∃ p t, w=p++x::y::t := by
  constructor
  · induction w using edges.induct with
    | case1 | case2 => simp [edges]
    | case3 a b l ih =>
      intro m
      rcases List.mem_cons.mp m with e|e
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        exact ⟨[],l,rfl⟩
      obtain ⟨p,t,h⟩ := ih e
      exact ⟨a::p,t,by rw [List.cons_append,h]⟩
  · rintro ⟨p,t,rfl⟩
    induction p with
    | nil => exact List.mem_cons_self
    | cons i l ih =>
      cases l with
      | nil => exact List.mem_cons_of_mem _ ih
      | cons j l => exact List.mem_cons_of_mem _ ih

omit [DecidableEq I] in
lemma edge_sub (m : (x,y) ∈ edges w) : x ∈ w ∧ y ∈ w := by
  obtain ⟨a,b,rfl⟩ := edge_mem.mp m
  simp

omit [DecidableEq I] in
lemma edge_local (n : (a::w++[d]).Nodup) (m : (b,c) ∈ edges w) :
    [a,b,c,d].Nodup := by
  obtain ⟨s,t,rfl⟩ := edge_mem.mp m
  simp only [List.cons_append,List.append_assoc,List.nodup_cons,List.mem_append,List.mem_cons,
    List.not_mem_nil,not_or,List.nodup_nil] at n ⊢
  have k := (List.nodup_append.mp n.2).2.1
  simp only [List.nodup_cons,List.mem_append,List.mem_cons,List.not_mem_nil,not_or] at k
  tauto

omit [DecidableEq I] in
lemma edges_map (g : I → J) (w : List I) :
    edges (w.map g)=(edges w).map (Prod.map g g) := by
  induction w using edges.induct with
  | case1 | case2 => rfl
  | case3 a b w ih => rw [List.map_cons,List.map_cons,edges_cons,edges_cons,List.map_cons,←ih];rfl

def outer (f : I → List I → I → F) : List I → F
  | [] => 0
  | a::l => match l.reverse with
    | [] => 0
    | d::t => f a t.reverse d

omit [DecidableEq I] in
lemma outer_eq (a d : I) (w : List I) (f : I → List I → I → F) :
    outer f (a::w++[d])=f a w d := by simp [outer]

omit [DecidableEq I] in
lemma outside (k : 2 ≤ w.length) : ∃ a s d, w=a::s++[d] := by
  cases w with
  | nil => simp at k
  | cons a w =>
    have h : w ≠ [] := by intro e;simp [e] at k
    exact ⟨a,_,_,by rw [List.cons_append,List.dropLast_append_getLast h]⟩

def compB (o : List I) := outer (fun a _ d => win [a] [d] o)
def cuts (o : List I) (a d : I) (w : List I) :=
  ((edges w).map (fun i => win [a,i.1] [i.2,d] o)).sum
def compL (o : List I) := outer (fun a w d => cuts o a d w)
def B (o : List I) : Test I := applyTo (compB o)
def L (o : List I) : Test I := applyTo (compL o)
@[simp] lemma B_word (o w : List I) : B o (wt w)=compB o w := app_wt ..
@[simp] lemma L_word (o w : List I) : L o (wt w)=compL o w := app_wt ..
lemma B_eq (o w : List I) (a d : I) : compB o (a::w++[d]) = win [a] [d] o := outer_eq ..
lemma L_eq (o w : List I) (a d : I) : compL o (a::w++[d]) = cuts o a d w := outer_eq ..

omit [DecidableEq I] in
lemma ends_ne (n : (a::w++[d]).Nodup) : a≠d := by
  intro e
  exact (List.nodup_cons.mp n).1 (by simp [e])

lemma win_skip {u v r : List I} (h : ∀ i ∈ o, i ∉ u ∧ i ∉ v) :
    win u v (o++r)=win u v r := by
  induction o with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨a,b⟩ := h i List.mem_cons_self
    rw [List.cons_append,win,if_neg a,if_neg b,ih (fun _ m => h _ (List.mem_cons_of_mem _ m))]

lemma win_found {u v r : List I} (k : ∃ i ∈ o, i ∈ u ∨ i ∈ v) :
    win u v (o++r)=win u v o := by
  obtain ⟨j,m,h⟩ := k
  induction o with
  | nil => simp at m
  | cons i l ih =>
    rw [List.cons_append,win,win]
    by_cases e : i ∈ u
    · simp [e]
    by_cases f : i ∈ v
    · simp [f,e]
    have z : j≠i := by rintro rfl;tauto
    rw [if_neg e,if_neg e,if_neg f,if_neg f,ih ((List.mem_cons.mp m).resolve_left z)]

lemma win_congr {u v r t : List I} (h : ∀ i ∈ o, (i∈u ↔ i∈r) ∧ (i∈v ↔ i∈t)) :
    win u v o=win r t o := by
  induction o with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨a,b⟩ := h i List.mem_cons_self
    rw [win,win,if_congr a rfl (if_congr b rfl (ih (fun _ m => h _ (List.mem_cons_of_mem _ m))))]

end
end Br4.Compare
