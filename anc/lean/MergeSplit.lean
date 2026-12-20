import RemoteJoin

/-! After duplicating a, adjacent ac and ca become abc and cab.
Their sum is invisible to a reading invariant in the triple. -/
namespace Br4.Triples
open LV Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {a b c x y z : I} {s t l w : List I} {v : V I} {f : Test I}
set_option maxHeartbeats 1000000

lemma Invariant.cycle (k : Invariant f l a b c) (nd : l.Nodup)
    (q : (s++a::b::c::t).Perm l) :
    f (wt (s++a::b::c::t))=f (wt (s++c::a::b::t)) := by
  have g : (s++a::c::b::t).Perm l :=
    (((List.Perm.swap b c t).cons a).append_left s).trans q
  have e (s t : List I) (i j : I) (p : (s++i::j::t).Perm l) (h : Respects f l i j) :
      f (wt (s++i::j::t))=f (wt (s++j::i::t)) := by
    have z := h.zero (S_mem i j (atom p))
    rwa [LinearMap.mem_ker,diff_adj (p.nodup_iff.mpr nd),map_add,add_zero_iff] at z
  have u : (s++[a]++b::c::t).Perm l := by simpa using q
  have m := e _ _ _ _ u k.2.1
  simp only [List.append_assoc,List.singleton_append] at m
  exact m.trans (e _ _ _ _ g k.2.2)

lemma Invariant.kills (k : Invariant f (b::l) a b c) (h : Insertion a b l) :
    splitSpace a c l ≤ LinearMap.ker (f.comp (j a b)) := by
  rw [splitSpace,map_le_iff_le_comap]
  apply adj_le
  intro s t q
  have e := (List.Perm.swap c a t).append_left s |>.symm
  have r : (s++[c]++a::t).Perm l := by simpa using e.trans q
  have p := h.target q
  rw [h.expand_at q] at p
  rw [mem_comap,LinearMap.mem_ker,LinearMap.comp_apply,diff_adj (q.nodup_iff.mpr h.nd),
    map_add (j _ _),map_add,j_wt,j_wt,h.expand_at q,
    show s++c::a::t=s++[c]++a::t by simp,h.expand_at r,List.append_assoc,List.singleton_append,
    add_zero_iff]
  exact k.cycle h.pair.nd p

def fromTwo (f : Test I) (a b x y : I) := (f.comp (j a b)).comp (j x y)

lemma from_symm (g : Remote a b x y) (f : Test I) :
    fromTwo f a b x y = fromTwo f x y a b := by
  apply LinearMap.ext
  intro v
  simp only [fromTwo,LinearMap.comp_apply,g.jj]

lemma kill_first (h : Insertion a b (y::l)) (k : Insertion x y l) (g : Remote x y a c)
    (t : Invariant f (b::y::l) a b c) :
    splitSpace a c l ≤ LinearMap.ker (fromTwo f a b x y) := by
  intro v m
  exact t.kills h (g.insert_split k m)

lemma remote_cover (k : plus (b::y::l) ≤ LinearMap.ker f) (p : Insertion a b (y::l))
    (q : Insertion x y l) (g : Remote a b x y)
    (h : Respects f (b::y::l) a b) (r : Respects f (b::y::l) x y) :
    plus l ≤ LinearMap.ker (fromTwo f a b x y) ∧
    ∀ v ∈ Q (b::y::l), ∃ u ∈ Q l, f v = fromTwo f a b x y u := by
  have e := h.descend p k
  have t := r.insert p g
  refine ⟨t.descend q e,?_⟩
  intro v m
  obtain ⟨s,g₁,g₂⟩ := h.reduce p k m
  obtain ⟨u,d,w⟩ := t.reduce q e g₁
  exact ⟨u,d,g₂.trans w⟩

end
end Br4.Triples
