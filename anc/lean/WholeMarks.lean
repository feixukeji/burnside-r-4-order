import ReadingWord

/-! Whole-word readings factor through the marked group at the specified weight and vanish on two slots in the same marked normal closure. -/
namespace Br4.NextMark
open Burnside Forms
noncomputable section
variable {i r s : ℕ}
set_option maxHeartbeats 1100000

abbrev Slots (s : ℕ) := List (Slot (B s))
variable (hi : 4≤ i) (P : Chart i)
def rated (w : Slots (i+1)) := score (law _) (Polar.onTop hi (read hi P)) w

lemma rated_top (w : Slots (i+1)) (d : cost w=i+1) :
    rated hi P w=(read hi P (component i (liftWord w))).toAdd := by
  have g : w≠[] := by intro m;rw [m] at d;contradiction
  have h : liftWord w ∈ L (B (i+1)) i := by
    cases w with
    | nil => contradiction
    | cons a w =>
      rw [cost_cons] at d
      have k := feed_mem (law _) a.mem w
      rw [show a.idx+cost w=i by omega] at k
      exact Graded.toL k (by omega)
  rw [rated,score_index _ _ g,show cost w-1=i by omega,Polar.top_eq hi _ h,component_eq]

lemma rated_other (w : Slots (i+1)) (d : cost w≠i+1) :
    rated hi P w=0 := by
  by_cases n : w=[]
  · rw [n];rfl
  rw [rated,score_index _ _ n]
  change (Polar.topRead hi (read hi P) (if cost w-1=i then _ else 1)).toAdd=0
  rw [if_neg (by omega),map_one (Polar.topRead hi _),toAdd_one]

lemma rated_congr {w t : Slots (i+1)} (n : cost w=cost t)
    (g : Marks.mark _ (liftWord w)=Marks.mark _ (liftWord t)) :
    rated hi P w=rated hi P t := by
  by_cases h : cost t=i+1
  · rw [rated_top hi P _ (n.trans h),rated_top hi P _ h,component_congr (by omega) g]
  rw [rated_other _ _ _ h,rated_other _ _ _ (by rwa [n])]

lemma rated_zero {w : Slots (i+1)} (g : Marks.mark _ (liftWord w)=1) :
    rated hi P w=0 := by
  by_cases h : cost w=i+1
  · rw [rated_top hi P _ h,component_zero (by omega) g,map_one (read hi P),toAdd_one]
  exact rated_other _ _ _ h

lemma mark_slot (s t : Slots r) {a b : Slot (B r)} (h : Marks.mark _ a.val=Marks.mark _ b.val) :
    Marks.mark _ (liftWord (s++a::t))=Marks.mark _ (liftWord (s++b::t)) := by
  cases s with
  | nil => rw [List.nil_append,List.nil_append,lift_cons,lift_cons,feed,feed,Marks.act_map,Marks.act_map,h]
  | cons c s =>
    rw [List.cons_append,List.cons_append,lift_cons,lift_cons,feed_append,feed_append,
       feed_cons,feed_cons,feed,feed,feed,Marks.act_map,Marks.act_map,
      br_map,br_map,h]

lemma rated_slot (s t : Slots (i+1)) {a b : Slot (B (i+1))} (e : a.idx=b.idx)
    (h : Marks.mark _ a.val=Marks.mark _ b.val) :
    rated hi P (s++a::t)=rated hi P (s++b::t) :=
  rated_congr hi P (by rw [cost_append,cost_append,cost_cons,cost_cons,e]) (mark_slot s t h)

lemma mark_none (s t : Slots r) {a : Slot (B r)} (h : Marks.mark _ a.val=1) :
    Marks.mark _ (liftWord (s++a::t))=1 := by
  cases s with
  | nil => rw [List.nil_append,lift_cons,feed,Marks.act_map,h,Marks.act_one]
  | cons c s =>
    rw [List.cons_append,lift_cons,feed_append,feed_cons,feed,Marks.act_map,
      br_map,h,show ∀ a : Marks.M r, bracket a 1=1 from fun a => by simp [bracket],Marks.act_one]

lemma repeated_mark (s t w : Slots r) {a b : Slot (B r)} {j : Fin r}
    (p : Marks.mark _ a.val ∈ Marks.plane j) (q : Marks.mark _ b.val ∈ Marks.plane j) :
    Marks.mark _ (liftWord (s++a::(t++b::w)))=1 := by
  have n : s++a::t≠[] := by simp
  have k : Marks.mark _ (liftWord (s++a::t)) ∈ Marks.plane j := by
    cases s with
    | nil =>
      rw [List.nil_append,lift_cons,feed,Marks.act_map]
      exact Marks.act_mem p _ _
    | cons c s =>
      rw [List.cons_append,lift_cons,feed,Marks.act_map]
      exact Marks.act_mem_letter _ _ _ (by simp) p
  rw [show s++a::(t++b::w)=s++a::t++b::w by simp,lift_append n,feed_cons,
    feed,Marks.act_map,br_map,(br_one _ _).mpr ((Marks.elementary j).comm k q),Marks.act_one]

end
end Br4.NextMark
