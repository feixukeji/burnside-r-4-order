import FormRelations

/-! Simultaneous weighted substitutions on the group lifts of the Engel generators. -/
namespace Br4.Face
open Burnside Forms Graded Engel Marks Finset
noncomputable section
variable {A : Type} [Group A] {r i j : ℕ}
set_option maxHeartbeats 1000000

def extra (p : Fin r → Slot A) := ∑ a, (p a).idx
def sub (e : ExpFour A) (p : Fin r → Slot A) := lift e (fun a => (p a).val)

@[simp] lemma sub_x (e : ExpFour A) (p : Fin r → Slot A) (a : Fin r) :
    sub e p (x a) = (p a).val := lift_x ..

theorem weight (e : ExpFour A) (p : Fin r → Slot A) {g : B r}
    (hg : g ∈ joint r) (h : g ∈ L (B r) i) :
    sub e p g ∈ D A (i + extra p) := by
  let w (k : ℕ) := if hk : k < r then (p ⟨k,hk⟩).idx else 0
  have eq (a : Fin r) : w a.val = (p a).idx := dif_pos a.isLt
  have hw (a : Fin r) : sub e p (x a) ∈ D A (w a.val) := by rw [eq,sub_x];exact (p a).mem
  have k := weighted_D e w (sub e p) hw hg h
  rw [←Fin.sum_univ_eq_sum_range] at k
  simpa only [eq,extra] using k

lemma cover_cost (p : Fin r → Slot A) (t : List (Fin r)) (h : ∀ a, a ∈ t) :
    t.length + extra p ≤ cost (t.map p) := by
  have aux (l : List (Fin r)) :
      l.length + ∑ a ∈ l.toFinset, (p a).idx ≤ cost (l.map p) := by
    induction l with
    | nil => simp [cost]
    | cons a l ih =>
      rw [List.toFinset_cons,List.length_cons,List.map_cons,cost_cons]
      by_cases m : a ∈ l.toFinset
      · rw [insert_eq_of_mem m];omega
      rw [sum_insert m];omega
  have m : t.toFinset = univ := by ext a;simp [h a]
  simpa only [m,extra] using aux t

lemma in_down {g : A} (e : ExpFour A) (h : In A i g) (le : j ≤ i) : In A j g := by
  rcases le.eq_or_lt with h'|h'
  · rwa [h']
  exact .deep (D_anti A h' (inside e h))

lemma act_in_slots (_e : ExpFour A) (p : Fin r → Slot A) (t : List (Fin r))
    {g : A} (h : In A i g) :
    In A (i + cost (t.map p)) (act (fun a => (p a).val) g t) := by
  induction t generalizing i g with
  | nil => exact h
  | cons a t ih =>
    rw [List.map_cons,cost_cons,act_cons,show i+((p a).idx+1+cost (t.map p))=
      i+(p a).idx+1+cost (t.map p) by omega]
    exact ih (.adj h (p a).mem)

/-- A positive index on the repeated input gives excess weight.
For index zero, the following letter lets us use the sliding identity. -/
lemma triple_step (e : ExpFour A) (a b c d : Slot A) :
    In A (b.idx+c.idx+a.idx+d.idx+4)
      (bracket (triple a.val b.val c.val) d.val) := by
  by_cases z : a.idx = 0
  · rw [z,add_zero]
    exact Slide.followed_pair e b.mem c.mem d.mem a.val
  have h : triple a.val b.val c.val ∈ D A (b.idx+c.idx+a.idx+a.idx+3) := by
    apply Subgroup.mul_mem
    · apply Subgroup.mul_mem
      · exact D_anti A (by omega : b.idx+c.idx+a.idx+a.idx+3 ≤ b.idx+a.idx+a.idx+c.idx+3)
          (term_mem e b.mem a.mem a.mem c.mem)
      exact D_anti A (by omega : b.idx+c.idx+a.idx+a.idx+3 ≤ b.idx+a.idx+c.idx+a.idx+3)
        (term_mem e b.mem a.mem c.mem a.mem)
    exact term_mem e b.mem c.mem a.mem a.mem
  exact .deep (D_anti A (by omega : b.idx+c.idx+a.idx+d.idx+4+1 ≤
    b.idx+c.idx+a.idx+a.idx+3+d.idx+1) (D_br e h d.mem))

theorem item_sub (e : ExpFour A) (p : Fin r → Slot A) (a b c : Fin r)
    (t : List (Fin r)) (ht : t ≠ []) (h : ∀ z, z ∈ b::c::a::t) :
    In A (3+t.length+extra p) (sub e p (act x (triple (x a) (x b) (x c)) t)) := by
  cases t with
  | nil => contradiction
  | cons d t =>
    have k := cover_cost p _ h
    simp only [List.map_cons,cost_cons,List.length_cons] at k
    have m := act_in_slots e p t (triple_step e (p a) (p b) (p c) (p d))
    rw [act_map,show (⇑(sub e p) ∘ x) = fun a => (p a).val from funext (sub_x e p),act_cons]
    simp only [triple,term,map_mul,br_map,sub_x]
    exact in_down e m (by rw [List.length_cons];omega)

end
end Br4.Face
