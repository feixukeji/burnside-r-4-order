import OrderCuts

/-! Compute each comparison from a numerical priority giving the same
order. This permits induction on the increasing ordinary columns. -/
namespace Br4.Cyclic.Scan
open Compare LV
variable {I : Type} [DecidableEq I] {a b c d : I} {l w : List I}
set_option maxHeartbeats 1200000

def asc (p : I → ℕ) (l : List I) := l.Pairwise (fun a b => p a < p b)

lemma number (nd : l.Nodup) : ∃ p : I → ℕ, asc p l := by
  induction l with
  | nil => exact ⟨fun _ => 0,.nil⟩
  | cons i l ih =>
    obtain ⟨m,n⟩ := List.nodup_cons.mp nd
    obtain ⟨p,g⟩ := ih n
    let q (x : I) := if x=i then 0 else p x+1
    have k (a) (h : a∈l) : q a=p a+1 := if_neg (fun e : a=i => m (e ▸ h))
    refine ⟨q,List.pairwise_cons.mpr ⟨fun a h => by rw [k a h];simp [q],?_⟩⟩
    exact g.imp_of_mem (fun {a b} u v t => by rw [k _ u,k _ v];omega)

def wins (p : I → ℕ) (a b c d : I) : F :=
  if max (p a) (p b) > max (p c) (p d) then 1 else 0

variable {p : I → ℕ}

lemma order_win (o : List I) (order : o.Pairwise (fun x y => p x > p y))
    (nd : [a,b,c,d].Nodup) (ha : a∈o) (hb : b∈o) (hc : c∈o) (hd : d∈o) :
    win [a,b] [c,d] o=wins p a b c d := by
  induction o with
  | nil => contradiction
  | cons i o ih =>
    obtain ⟨h,t⟩ := List.pairwise_cons.mp order
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,
      and_true] at nd
    have hi (x) (m : x∈i::o) (e : x≠i) := h _ ((List.mem_cons.mp m).resolve_left e)
    rw [win]
    by_cases u : i∈[a,b]
    · rw [if_pos u,wins,if_pos]
      have k : c≠i := by simp at u;grind
      have r : d≠i := by simp at u;grind
      have := hi c hc k
      have := hi d hd r
      simp at u;rcases u with rfl|rfl <;> omega
    rw [if_neg u]
    have m : i≠a ∧ i≠b := by simpa using u
    by_cases v : i∈[c,d]
    · rw [if_pos v,wins,if_neg]
      have := hi a ha m.1.symm
      have := hi b hb m.2.symm
      simp at v;rcases v with rfl|rfl <;> omega
    have n : i≠c ∧ i≠d := by simpa using v
    rw [if_neg v]
    exact ih t ((List.mem_cons.mp ha).resolve_left m.1.symm)
      ((List.mem_cons.mp hb).resolve_left m.2.symm)
      ((List.mem_cons.mp hc).resolve_left n.1.symm)
      ((List.mem_cons.mp hd).resolve_left n.2.symm)

def sweep (p : I → ℕ) (a d : I) (w : List I) :=
  ((edges w).map (fun i => wins p a i.1 i.2 d)).sum

lemma eval_L (o : List I) (order : o.Pairwise (fun x y => p x > p y))
    (nd : o.Nodup) (q : (a::w++[d]).Perm o) :
    compL o (a::w++[d]) = sweep p a d w := by
  rw [L_eq,cuts,sweep]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨i,j⟩ m
  have n := edge_local (q.nodup_iff.mpr nd) m
  have k := edge_sub m
  exact order_win o order n (q.mem_iff.mp List.mem_cons_self)
    (q.mem_iff.mp (by simp [k.1])) (q.mem_iff.mp (by simp [k.2])) (q.mem_iff.mp (by simp))

end Br4.Cyclic.Scan
