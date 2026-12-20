import SeedMachine

/-! Meaning of the seven bits. Lists a, b and c are built from left to
right, with the incoming value larger than anything already present. -/
namespace Br4.Cyclic.Scan
open Scalar
variable {I : Type} (p : I → ℕ) {a b c : List I} {z : I}
set_option maxHeartbeats 1300000

def ltAll (a : List I) (z : I) := a.all fun x => decide (p z < p x)
def below (c : List I) (z : I) := c.all fun x => decide (p x < p z)
def early (a : List I) (z : I) : F := if ltAll p a z then 1 else 0
def seen (a : List I) := !a.isEmpty
def lateA (a c : List I) := seen c && seen a && a.all (below p c)
def lateB (b c : List I) := seen c && b.any (below p c)
def cost (a b c : List I) : F :=
  (b.tail.map (early p a)).sum + (c.tail.map (fun _ => (1:F))).sum

def record (a b c : List I) : State :=
  (seen a,seen b,seen c,seen c.tail,lateA p a c,lateB p b c,cost p a b c)

def lower (a : List I) (z : I) := ∀ x ∈ a, p x < p z

lemma below_true (h : lower p c z) : below p c z=true :=
  List.all_eq_true.mpr fun x m => decide_eq_true (h x m)

lemma below_false {x : I} (h : p x < p z) : below p (c++[z]) x=false := by
  simp [below,not_lt.mpr h.le]

lemma old_cost (h : lower p b z) : cost p (a++[z]) b c = cost p a b c := by
  have e : b.tail.map (early p (a++[z])) = b.tail.map (early p a) := by
    apply List.map_congr_left
    intro x m
    simp [early,ltAll,h x (List.mem_of_mem_tail m)]
  rw [cost,cost,e]

lemma record_first (h : lower p b z) (k : lower p c z) :
    record p (a++[z]) b c = first (record p a b c) := by
  rw [record,old_cost p h,record,first]
  have t := below_true p k
  cases a <;> simp [lateA,seen,t]

lemma tail_step (a : List I) (z : I) (f : I → F) :
    ((a++[z]).tail.map f).sum = (a.tail.map f).sum + if seen a then f z else 0 := by
  cases a <;> simp [seen]

lemma middle_cost (h : lower p a z) :
    cost p a (b++[z]) c = cost p a b c + if seen b && !seen a then 1 else 0 := by
  have k : ltAll p a z = !seen a := by
    cases a with
    | nil => rfl
    | cons i a =>
      have m := h i List.mem_cons_self
      simp [ltAll,seen,not_lt.mpr m.le]
  rw [cost,cost,tail_step,add_right_comm,early,k]
  cases seen b <;> simp

lemma record_middle (h : lower p a z) (k : lower p c z) :
    record p a (b++[z]) c = middle (record p a b c) := by
  rw [record,middle_cost p h,record,middle]
  simp [lateB,seen,below_true p k]

lemma lateA_false (h : lower p a z) : lateA p a (c++[z])=false := by
  cases a with
  | nil => simp [lateA,seen]
  | cons i a => simp [lateA,below_false p (h i List.mem_cons_self)]

lemma lateB_false (h : lower p b z) : lateB p b (c++[z])=false := by
  have a : b.any (below p (c++[z])) = false := by
    rw [List.any_eq_false];intro i m
    simp [below_false p (h i m)]
  simp [lateB,a]

lemma record_last (h : lower p a z) (k : lower p b z) :
    record p a b (c++[z]) = last (record p a b c) := by
  rw [record,lateA_false p h,lateB_false p k,record,last,cost,cost,tail_step,add_assoc]
  cases c <;> simp [seen]

lemma spread_record (w : List I) (asc : w.Pairwise (fun a b => p a < p b))
    (a b c : List I) (h : ∀ z ∈ w, lower p a z ∧ lower p b z ∧ lower p c z) :
    spread w (fun l m n => value (record p (a++l) (b++m) (c++n))) =
      run w.length (record p a b c) := by
  induction w generalizing a b c with
  | nil => simp [spread,run]
  | cons z w ih =>
    obtain ⟨s,t,u⟩ := h z List.mem_cons_self
    obtain ⟨v,e⟩ := List.pairwise_cons.mp asc
    have use (d : List I) (k : ∀ y ∈ w, lower p d y) (y) (m : y ∈ w) :
        lower p (d++[z]) y := by
      intro j n
      rcases List.mem_append.mp n with n|n
      · exact k y m j n
      obtain rfl := List.mem_singleton.mp n
      exact v _ m
    have old (y) (m : y∈w) := h y (List.mem_cons_of_mem z m)
    have aa (y) (m : y∈w) := (old _ m).1
    have bb (y) (m : y∈w) := (old _ m).2.1
    have cc (y) (m : y∈w) := (old _ m).2.2
    rw [spread,List.length_cons,run,←record_first p t u,←record_middle p s u,←record_last p s t,
      ←ih e _ _ _ (fun y m => ⟨use _ aa y m,bb y m,cc y m⟩),
      ←ih e _ _ _ (fun y m => ⟨aa y m,use _ bb y m,cc y m⟩),
      ←ih e _ _ _ (fun y m => ⟨aa y m,bb y m,use _ cc y m⟩)]
    have plus (l : List I) (f g : Test I) :
        spread l (fun a b c => f a b c+g a b c) = spread l f+spread l g := by
      induction l generalizing f g with
      | nil => rfl
      | cons a l ih =>
        rw [spread,spread,spread,←ih]
        apply congrArg (spread l);funext x y z
        simp only [branch];ac_rfl
    rw [←plus,←plus]
    simp only [List.append_assoc,List.singleton_append];rfl

end Br4.Cyclic.Scan
