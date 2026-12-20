import DoubleInsertion

/-! In odd arity the enlarged common kernel is contained in the
sum of any two disjoint interchange images. -/
namespace Br4.LV
open Submodule Triples
noncomputable section
variable {I : Type} [DecidableEq I] {a b c x y z : I} {l w : List I} {u v : V I}
set_option maxHeartbeats 1400000

omit [DecidableEq I] in
lemma Remote.distinct (k : Remote a b x y) (p : Pair a b l) (q : Pair x y l) :
    [b,y,a,x].Nodup := by
  simp [p.ne.symm,q.ne.symm,k.xa,k.ya,k.xb.symm,k.yb]

lemma Remote.arrange (k : Remote a b x y) (p : Pair a b l) (q : Pair x y l) :
    ∃ w, (b::y::a::x::w).Perm l :=
  Compare.arrange (k.distinct p q) (by simp [p.left,p.right,q.left,q.right])

lemma tiny_kernel {n : l.Nodup} (len : l.length=2) (m : v ∈ Q l) : v=0 := by
  have p := lower_image n
  have h := split_rank l
  have k := words_bound l
  rw [len,show Br4.b (2+1)=2 by decide] at p
  rw [len,show Nat.factorial 2=2 by decide] at k
  have z : Q l=⊥ := Submodule.finrank_eq_zero.mp (by omega)
  rw [z,mem_bot] at m;exact m

lemma first_four (p : Pair a b [b,y,a,x]) (_q : Pair x y [b,y,a,x]) (g : Remote a b x y)
    (m : u ∈ Q [b,y,a,x]) : u ∈ spanTwo [b,y,a,x] a b x y := by
  apply separation
  intro f k
  obtain ⟨off,nd⟩ := List.nodup_cons.mp p.nd
  obtain ⟨oy,n⟩ := List.nodup_cons.mp nd
  have r : Insertion a b [y,a,x] := ⟨nd,by simp,off⟩
  have s : Insertion x y [a,x] := ⟨n,by simp,oy⟩
  have h : Respects f [b,y,a,x] a b := respect (le_trans (le_trans le_sup_right le_sup_left) k)
  have t : Respects f [b,y,a,x] x y := respect (le_trans le_sup_right k)
  obtain ⟨v,mv,e⟩ := (remote_cover (le_trans (le_trans le_sup_left le_sup_left) k) r s g h t).2 _ m
  rw [e,tiny_kernel (n:=n) rfl mv,map_zero]

lemma reorder_inv {f : Test I} (h : Invariant f l a b c) (q : w.Perm l) : Invariant f w a b c := by
  unfold Invariant Respects at h ⊢
  rw [words_perm q]
  exact h

lemma six_case (h : Six a b c x y z w) (even : w.length%2=0)
    (ih : Both (a::c::x::z::w)) (m : v ∈ Q (b::y::a::c::x::z::w)) :
    v ∈ spanTwo (b::y::a::c::x::z::w) a b x y := by
  obtain ⟨t,g,r,s,p,q⟩ := h.names
  obtain ⟨p₁,p₂,p₃,p₄⟩ := h.stages
  apply average_both t g r s p q (by simp) m
  intro f k ha hx
  obtain ⟨k',read⟩ := remote_cover k p₁ p₂ r.transpose ha.1 hx.1
  obtain ⟨v',m',e⟩ := read _ m
  rw [e]
  have first : Remote x y a c := ⟨r.xa,s.xb,r.ya,s.yb⟩
  have last : Remote a b x z := ⟨r.xa.symm,p.ya.symm,r.xb.symm,p.yb.symm⟩
  have van : splitSpace x z (a::c::x::z::w) ≤ LinearMap.ker (fromTwo f a b x y) := by
    rw [from_symm r.transpose]
    exact kill_first p₃ p₄ last (reorder_inv hx (.swap _ _ _))
  refine quad_agreement h.tiny even m' (ih _ _ _ _ h.tiny.left h.tiny.right h.tiny.remote m')
    k' (kill_first p₁ p₂ first ha) van ?_
  rw [h.edge_pattern]
  exact Triples.identity h.nd h.order k ha hx

lemma spanTwo_perm (p : w.Perm l) (a b x y : I) : spanTwo w a b x y=spanTwo l a b x y := by
  rw [spanTwo,spanTwo,plus_perm p,S_perm _ _ p,S_perm _ _ p]

theorem both_pairs (l : List I) (even : l.length%2=0) : Both l := by
  induction l using WellFounded.induction (InvImage.wf List.length Nat.lt_wfRel.wf) with
  | h l ih =>
    intro a b x y p q k v m
    obtain ⟨r,s⟩ := k.arrange p q
    have e := s.length_eq
    match r with
    | [] =>
      rw [←Q_perm s] at m
      rw [←spanTwo_perm s]
      exact first_four (p.order s) (q.order s) k m
    | [_] => simp at e;omega
    | c::z::w =>
      have t : (b::y::a::c::x::z::w).Perm l :=
        ((((List.Perm.swap _ _ _).cons a).cons y).cons b).trans s
      have h : Six a b c x y z w := ⟨t.nodup_iff.mpr p.nd⟩
      have g := t.length_eq
      simp only [List.length_cons] at g
      have hS := ih (a::c::x::z::w) (by change _ < l.length;simp;omega) (by simp;omega)
      rw [←Q_perm t] at m
      rw [←spanTwo_perm t]
      exact six_case h (by omega) hS m

end
end Br4.LV
