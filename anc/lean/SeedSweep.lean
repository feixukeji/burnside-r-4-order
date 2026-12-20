import SeedScan
import SeedPriority

/-! Compare the two sides of the interior cuts in A,b,x,B,C.
Here x and b have the two highest priorities and each column increases. -/
namespace Br4.Cyclic.Scan
open Compare LV
variable {I : Type} {p : I → ℕ} {a b x d : I} {s t u : List I}
set_option maxHeartbeats 1400000

lemma sweep_step (p : I → ℕ) (a d i j : I) (s : List I) :
    sweep p a d (i::j::s)=wins p a i j d+sweep p a d (j::s) := rfl

lemma peel (k : asc p (a::(s++[b,x]))) (t : List I) :
    sweep p a d (s++b::x::t)=sweep p a d (x::t) := by
  have z (i j : I) (e : p a < p j) (g : p i < p j) : wins p a i j d=0 :=
    if_neg (by omega)
  induction s with
  | nil =>
    have u := (List.pairwise_cons.mp k).1 x (by simp)
    have v := (List.pairwise_cons.mp (List.pairwise_cons.mp k).2).1 x (by simp)
    rw [List.nil_append,sweep_step,z b x u v,zero_add]
  | cons i s ih =>
    obtain ⟨m,n⟩ := List.pairwise_cons.mp k
    obtain ⟨y,w⟩ := List.pairwise_cons.mp n
    have h : asc p (a::(s++[b,x])) :=
      List.pairwise_cons.mpr ⟨fun j e => m j (List.mem_cons_of_mem _ e),w⟩
    rw [List.cons_append,←ih h]
    cases s with
    | nil => rw [List.nil_append,sweep_step,z i b (m _ (by simp)) (y _ (by simp)),zero_add]
    | cons j s => rw [List.cons_append,sweep_step,z i j (m _ (by simp)) (y _ (by simp)),zero_add]

lemma sweep_right (p : I → ℕ) (a d : I) (u : List I) (y : I)
    (high : p d < p a) (low : lower p u d) :
    sweep p a d (y::u)=(u.map fun _ => (1:F)).sum := by
  induction u generalizing y with
  | nil => rfl
  | cons j u ih =>
    have v := low j List.mem_cons_self
    rw [sweep_step,ih _ (fun _ h => low _ (List.mem_cons_of_mem _ h)),wins,
      if_pos (by omega),List.map_cons,List.sum_cons]

lemma early_iff (h : asc p (a::s)) (j : I) : early p (a::s) j = if p j < p a then 1 else 0 := by
  apply if_congr _ rfl rfl
  rw [ltAll,List.all_eq_true]
  constructor
  · intro k;exact of_decide_eq_true (k _ List.mem_cons_self)
  intro k i m
  apply decide_eq_true
  rcases List.mem_cons.mp m with rfl|m
  · exact k
  exact k.trans ((List.pairwise_cons.mp h).1 i m)

lemma sweep_high (ha : asc p (a::s)) (high : p d < p a) (low : lower p u d)
    (ord : asc p (b::t)) :
    sweep p a d ((b::t)++u) = (t.map (early p (a::s))).sum + (u.map fun _ => (1:F)).sum := by
  induction t generalizing b with
  | nil =>
    rw [List.map_nil,List.sum_nil,zero_add,List.singleton_append,sweep_right _ _ _ _ _ high low]
  | cons j t ih =>
    obtain ⟨m,n⟩ := List.pairwise_cons.mp ord
    have v := m j List.mem_cons_self
    have k : wins p a b j d = early p (a::s) j := by
      rw [early_iff ha,wins];exact if_congr (by omega) rfl rfl
    rw [List.cons_append,List.cons_append,sweep_step,k,←List.cons_append,ih n,List.map_cons,List.sum_cons,add_assoc]

lemma below_iff (low : lower p u d) (y : I) : below p (u++[d]) y=true ↔ p d < p y := by
  rw [below,List.all_eq_true]
  constructor
  · intro k;exact of_decide_eq_true (k _ (by simp))
  intro k i m
  apply decide_eq_true
  rcases List.mem_append.mp m with m|m
  · exact (low i m).trans k
  rwa [List.mem_singleton.mp m]

lemma late_iff (low : lower p u d) (s : List I) :
    lateB p s (u++[d])=true ↔ ∃ i∈s, p d < p i := by
  have sc : seen (u++[d])=true := by cases u <;> rfl
  rw [lateB,sc,Bool.true_and,List.any_eq_true];simp only [below_iff low]

lemma lose (ha : p a ≤ p d) (low : lower p u d) (x : I) (m : p x < p d) :
    sweep p a d (x::u)=0 := by
  induction u generalizing x with
  | nil => rfl
  | cons i u ih =>
    rw [sweep_step,ih (fun _ k => low _ (List.mem_cons_of_mem _ k)) i (low _ List.mem_cons_self),
      wins,if_neg (by omega),zero_add]

lemma sweep_low (ha : p a ≤ p d) (low : lower p u d) (ord : asc p (b::t)) :
    sweep p a d ((b::t)++u) =
      if seen u && lateB p (b::t) (u++[d]) then 1 else 0 := by
  induction t generalizing b with
  | nil =>
    cases u with
    | nil => simp [seen,sweep,edges]
    | cons x u =>
      have g := low x List.mem_cons_self
      rw [List.singleton_append,sweep_step,lose ha (fun _ k => low _ (List.mem_cons_of_mem _ k)) x g,
        add_zero,wins]
      apply if_congr _ rfl rfl
      rw [Bool.and_eq_true,late_iff low]
      simp [seen];omega
  | cons j t ih =>
    obtain ⟨m,n⟩ := List.pairwise_cons.mp ord
    have v := m j List.mem_cons_self
    have e : wins p a b j d = 0 := if_neg (by omega)
    rw [List.cons_append,List.cons_append,sweep_step,e,zero_add,←List.cons_append,ih n]
    apply if_congr _ rfl rfl
    rw [Bool.and_eq_true,Bool.and_eq_true,late_iff low,late_iff low]
    constructor
    · rintro ⟨w,i,k,r⟩
      exact ⟨w,i,List.mem_cons_of_mem _ k,r⟩
    rintro ⟨w,i,k,r⟩
    rcases List.mem_cons.mp k with g|k
    · subst i;exact ⟨w,j,List.mem_cons_self,r.trans v⟩
    exact ⟨w,i,k,r⟩

lemma late_first (h : asc p (a::s)) (low : lower p u d) :
    lateA p (a::s) (u++[d])=true ↔ p d < p a := by
  have sc : seen (u++[d])=true := by cases u <;> rfl
  rw [lateA,sc,Bool.true_and,show seen (a::s)=true from rfl,Bool.true_and,List.all_eq_true]
  simp only [below_iff low]
  refine ⟨fun k => k a List.mem_cons_self,fun k i m => ?_⟩
  rcases List.mem_cons.mp m with rfl|m
  · exact k
  exact k.trans ((List.pairwise_cons.mp h).1 _ m)

end Br4.Cyclic.Scan
