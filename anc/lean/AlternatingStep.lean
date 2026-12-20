import RemotePairs

/-! The two braid words for a 3-cycle comparison. Since three
remote differences kill the common kernel, all transpositions give
the same action on it. -/
namespace Br4.LV
open Finset
noncomputable section
variable {I : Type} [DecidableEq I] {a b c x y : I} {l : List I} {u : V I} {n : ℕ}
set_option maxHeartbeats 950000

lemma spare (nd : l.Nodup) (r : List I) (big : r.length+2 ≤ l.length) :
    ∃ x y, Pair x y l ∧ x ∉ r ∧ y ∉ r := by
  have s := Finset.le_card_sdiff r.toFinset l.toFinset
  have t := List.toFinset_card_le r
  rw [List.toFinset_card_of_nodup nd] at s
  obtain ⟨x,hx,y,hy,k⟩ := Finset.one_lt_card.mp
    (show 1 < (l.toFinset \ r.toFinset).card by omega)
  simp only [mem_sdiff,List.mem_toFinset] at hx hy
  exact ⟨x,y,⟨nd,hx.1,hy.1,k⟩,hx.2,hy.2⟩

lemma tau_three (ab : a≠b) (ac : a≠c) (u : V I) :
    tau b c (tau a b (tau b c u))=tau a c u := by
  rw [tau,tau,tau,rename_comp,rename_comp]
  have e : ⇑(Equiv.swap b c) ∘ (⇑(Equiv.swap a b) ∘ ⇑(Equiv.swap b c)) =
      ⇑(Equiv.swap a c) := by
    change ⇑(Equiv.swap b c * Equiv.swap a b * Equiv.swap b c) = _
    rw [Equiv.swap_mul_swap_mul_swap ab ac,Equiv.swap_comm c a]
  rw [Function.comp_assoc,e]

lemma three_formula (a b c : I) (u : V I) :
    diff b c (diff a b (diff b c u)) = tau a b u + tau a b (tau b c u) +
      (tau b c (tau a b u) + tau b c (tau a b (tau b c u))) := by
  rw [diff_eq a b,map_add,diff_sq,zero_add,diff_eq b c,diff_eq b c,map_add,map_add]

lemma three_eq (ab : a≠b) (bc : b≠c) (ac : a≠c) (u : V I) :
    diff b c (diff a b (diff b c u)) + diff a b (diff b c (diff a b u)) =
    tau a b u + tau b c u := by
  rw [three_formula,tau_three ab ac,diff_comm a b,diff_comm b c,three_formula,
    tau_three bc.symm ac.symm,tau_comm c a,tau_comm c b,tau_comm b a]
  have e (a b c d e : V I) :
      a+b+(c+d)+(e+c+(b+d)) = a+e := by
    calc
      _ = a+e+(b+b)+(c+c)+(d+d) := by ac_rfl
      _ = _ := by simp [two]
  exact e _ _ _ _ _

def Alt (l : List I) := ∀ a b c, Pair a b l → Pair b c l →
  ∀ v ∈ Q l, tau a b v + tau b c v ∈ rel l

omit [DecidableEq I] in
lemma Remote.back (g : Remote x y a b) : Remote x y b a :=
  ⟨g.xb,g.xa,g.yb,g.ya⟩

theorem alternating (len : l.length=n+1) (big : 4 ≤ n) (h : InJ l)
    (ih : FixedAt I n) : Alt l := by
  intro a b c s t v m
  by_cases ac : a=c
  · subst c;rw [tau_comm b a,two];exact zero_mem _
  obtain ⟨x,y,p,g,k⟩ := spare s.nd [a,b,c] (by simp;omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at g k
  have first : Remote x y a b := ⟨g.1,g.2.1,k.1,k.2.1⟩
  have last : Remote x y b c := ⟨g.2.1,g.2.2,k.2.1,k.2.2⟩
  have fixed := ih _ p.previous.nd (by have := p.prev_length;omega)
  have left := first.three last p s t (by omega) h fixed m
  have right := last.back.three first.back p t.swap s.swap (by omega) h fixed m
  rw [diff_comm c b,diff_comm b a] at right
  rw [←three_eq s.ne t.ne ac]
  exact add_mem right left

lemma Alt.equal (g : Alt l) (s : Pair a b l) (t : Pair x y l) (m : u ∈ Q l) :
    op (tau a b u) = op (tau x y u) := by
  have one {i j k} (p : Pair i j l) (q : Pair j k l) :
      op (tau i j u)=op (tau j k u) := by
    have e := op_rel (g i j k p q u m)
    rwa [op_add,add_zero_iff] at e
  by_cases eq : b=x
  · subst x;exact one s t
  have p : Pair b x l := ⟨s.nd,s.right,t.left,eq⟩
  exact (one s p).trans (one p t)

end
end Br4.LV
