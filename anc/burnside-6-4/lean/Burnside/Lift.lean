import Burnside.Names

namespace Burnside.PC
open Binary

def residual (d : Data) (c k : Nat) : B 6 ⧸ L (B 6) (c+1) :=
  if k < d.machine.extras then
    let p := slot d k
    if p.1 < d.machine.old ∧ p.2 ≤ p.1 then q (c+1) (errorWord d p.1 p.2)
    else 1
  else q (c+1) (vals d (d.machine.old + (k - d.machine.extras)))

def value (d : Data) (c k : Nat) := q (c+1) (vals d k)

variable {d : Data} {c : Nat}

lemma error_exists (h : valid d = true) (prev : Correct d c) (hc : c ≤ 5)
    (k : Nat) : ∃ x ∈ L (B 6) c, residual d c k = q (c+1) x := by
  unfold residual
  split
  · dsimp only
    split
    · rename_i E
      exact ⟨_,prev _ E.1 _ E.2,rfl⟩
    · exact ⟨1,Subgroup.one_mem _,(map_one _).symm⟩
  · exact ⟨_,down (outside_ok h (Nat.le_add_right _ _)) hc,rfl⟩

lemma val_map {G K : Type*} [Group G] [Group K] (f : G →* K) (u : ℕ → G) (l : Word) :
    val (fun i => f (u i)) l = f (val u l) := by
  induction l with
  | nil => exact (map_one _).symm
  | cons a l ih => rw [val_cons,val_cons,ih,map_mul]

lemma true_table (h : valid d = true) (prev : Correct d c) (hc : c ≤ 5) (h2 : 2 ≤ c) :
    TrueTable d.machine (value d c) (residual d c) := by
  have cent (i a) : Commute (residual d c i) a := by
    obtain ⟨u,hu,he⟩ := error_exists h prev hc i
    obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective _ a
    rw [he]
    exact q_comm hu (all_zero b) (by omega)
  refine ⟨⟨?_,fun i _ => cent i _⟩,cent,?_,?_⟩
  · intro i
    obtain ⟨u,hu,he⟩ := error_exists h prev hc i
    rw [he,← pow_two,← map_pow,q_kill]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show c≠0 by omega)
    exact down (sq_shift (law 6) k hu) (by omega)
  · intro i hi
    simp [value,residual,Nat.add_sub_cancel' hi]
  · intro j i hi hj
    have eq : eval (residual d c) (tag d j i) = q (c+1) (errorWord d j i) := by
      by_cases t : tag d j i = 0
      · rw [t,eval_zero, q_kill.mpr (down (empty_tag h hj hi t) (by omega))]
      obtain ⟨_,_,u,v,w⟩ := used_tag h hj hi t
      rw [u,eval_bit,residual,if_pos v,w]
      simp [hi,hj]
    have word : val (value d c) (head d j i) * eval (residual d c) (tag d j i) =
        q (c+1) (leftSide d j i) := by
      rw [eq,errorWord]
      unfold value
      rw [val_map, ← map_mul,mul_inv_cancel_left]
    by_cases ji : j = i
    · subst j
      simpa only [expand,beq_self_eq_true,if_true,leftSide,lhs,pow_two,map_mul,value,head,tag,vals]
        using word.symm
    · have br : leftSide d j i = bracket (vals d j) (vals d i) := by
        simp [leftSide,vals,lhs,ji]
      rw [br,br_map] at word
      rw [expand, if_neg (by simpa using ji),val_cons,val_cons,mul_assoc,mul_assoc]
      change value d c j * value d c i =
        value d c i * (value d c j * (val (value d c) (head d j i) * eval (residual d c) (tag d j i)))
      rw [word]
      unfold value bracket
      group

inductive Sample where
  | triple (a b c : Nat)
  | power (w : Word)
  deriving Inhabited

def Sample.row (m : Machine) (budget : Nat) : Sample → Nat
  | .triple a b c => testOverlap m budget a b c
  | .power w => testPower m budget w

def matrix (m : Machine) (budget : Nat) (l : List Sample) :=
  l.foldl (fun s z => addRow s (z.row m budget)) (empty m.extras)

lemma matrix_ok {A : Type*} [Group A] {m : Machine} {v e : Nat → A}
    (h : TrueTable m v e) (lawA : ExpFour A) (budget : Nat) (l : List Sample) :
    Sound e (matrix m budget l) := by
  suffices aux : ∀ (s : System), Sound e s →
      Sound e (l.foldl (fun s z => addRow s (z.row m budget)) s) from
    aux _ (empty_sound _ _)
  induction l with
  | nil => exact fun _ hs => hs
  | cons a t ih =>
    intro s hs
    apply ih
    apply add_sound h.linear hs
    cases a with
    | triple a b c => exact overlap_ok h budget a b c
    | power w => exact power_ok h lawA budget w

def full (d : Data) (budget : ℕ) (l : List Sample) : Bool :=
  let s := matrix d.machine budget l
  allBelow d.machine.extras (fun i => get s.piv i != 0 && (get s.piv i).log2 == i)

theorem correct_six (h : valid d = true) {budget : ℕ} {l : List Sample}
    (he : full d budget l = true) : Correct d 6 := by
  have aux (c : ℕ) (hc : c ≤ 6) (h2 : 2 ≤ c) : Correct d c := by
    induction c,h2 using Nat.le_induction with
    | base => exact base h
    | succ c h2 ih =>
      have tr := true_table h (ih (by omega)) (by omega) h2
      have hm := matrix_ok tr (q_law (law 6) _) budget l
      have hz := zero_of_full hm (n:=d.machine.extras) he
      intro j hj i hi
      by_cases t : tag d j i=0
      · exact down (empty_tag h hj hi t) hc
      obtain ⟨_,_,_,v,w⟩ := used_tag h hj hi t
      have z := hz _ v
      rw [residual,if_pos v,w] at z
      simp only [hj,hi,and_self,if_true] at z
      exact q_kill.mp z
  exact aux _ le_rfl (by decide)

end Burnside.PC
