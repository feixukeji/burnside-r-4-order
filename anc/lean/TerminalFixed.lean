import AlternatingStep

/-! From actor symmetry to symmetry in all terminals. We require
alternating symmetry of the ambient kernel and invariance of just
one vector under actor transpositions. -/
namespace Br4.LV
noncomputable section
variable {I : Type} [DecidableEq I] {l : List I} {x y : I} {u v : V I}
set_option maxHeartbeats 950000

lemma equal_rel (nd : l.Nodup) (m : u ∈ words l) (n : v ∈ words l) :
    op u = op v ↔ u+v ∈ rel l := by
  rw [←rel_op nd (show u+v ∈ words l from add_mem m n),op_add,add_zero_iff]

lemma rot_congr (nd : l.Nodup) (h : x ∈ l) (m : u ∈ words l) (n : v ∈ words l)
    (e : op u=op v) : op (rot x u)=op (rot x v) := by
  have k := op_rel (rot_rel nd h ((equal_rel nd m n).mp e))
  rwa [map_add,op_add,add_zero_iff] at k

lemma rev_congr (nd : l.Nodup) (m : u ∈ words l) (n : v ∈ words l)
    (e : op u=op v) : op (rev u)=op (rev v) := by
  have k := op_rel (rev_rel ((equal_rel nd m n).mp e))
  rwa [map_add,op_add,add_zero_iff] at k

def Symmetric (l : List I) (u : V I) := ∀ a b, Pair a b l → op (tau a b u)=op u

lemma Fixed.symmetric (h : Fixed l) (m : u ∈ Q l) : Symmetric l u := by
  intro a b p
  have k := op_rel (h a b p _ m)
  rw [diff_eq,op_add,add_zero_iff] at k
  exact k.symm

lemma Fixed.alt (h : Fixed l) : Alt l := by
  intro a b c p s v m
  refine (equal_rel p.nd (p.tau_mem (Q_sub _ m)) (s.tau_mem (Q_sub _ m))).mp ?_
  exact (h.symmetric m _ _ p).trans (h.symmetric m _ _ s).symm

lemma Alt.upgrade (h : Alt l) (p : Pair x y l) (m : u ∈ Q l)
    (e : op (tau x y u)=op u) : Symmetric l u :=
  fun _ _ q => (h.equal q p m).trans e

lemma Symmetric.rotated (h : Symmetric l u) (g : Alt l) (nd : l.Nodup) (big : 3 ≤ l.length)
    (m : u ∈ Q l) (i : x ∈ l) : Symmetric l (rot x u) := by
  obtain ⟨a,b,p,z,_⟩ := spare nd [x] big
  have t : b≠x := by
    rename_i other
    exact fun e => other (by simp [e])
  have k : x ≠ a := fun e => z (by simp [e])
  have n := Q_sub _ m
  apply g.upgrade p (rot_Q nd i m)
  rw [tau_rot a b n nd i,Equiv.swap_apply_of_ne_of_ne k t.symm]
  exact rot_congr nd i (p.tau_mem n) n (h _ _ p)

lemma Symmetric.reversed (h : Symmetric l u) (m : u ∈ words l) : Symmetric l (rev u) := by
  intro a b p
  rw [tau_rev]
  exact rev_congr p.nd (p.tau_mem m) m (h _ _ p)

theorem Symmetric.root (h : Symmetric l u) (g : Alt l) (nd : l.Nodup) (big : 3 ≤ l.length)
    (m : u ∈ Q l) (i : x ∈ l) : op (rot x u)=op u := by
  obtain ⟨y,_,p,a,_⟩ := spare nd [x] big
  have k : Pair y x l := ⟨nd,p.left,i,fun e => a (by simp [e])⟩
  have z := h.rotated g nd big m k.left
  have t := rot_words (Q_sub _ m) y
  have r := rot_congr nd k.left (k.tau_mem t) t (z y x k)
  rwa [k.conjugate (Q_sub _ m),rot_sq nd k.left (Q_sub _ m)] at r

theorem Symmetric.reverse (h : Symmetric l u) (g : Alt l) (nd : l.Nodup)
    (big : 3 ≤ l.length) (m : u ∈ Q l) : op (rev u)=op u := by
  obtain ⟨x,_,p⟩ := choose_pair nd (by omega)
  have i : x∈l := p.left
  have v := Q_sub _ m
  have a := h.root g nd big m i
  have b := (h.reversed v).root g nd big (rev_Q m) i
  have k := rev_congr nd (rot_words v x) v a
  have r := rot_congr nd i (rev_mem (rot_words v _)) (rev_mem v) k
  have d := rev_congr nd (rot_words (rev_mem v) x) (rev_mem v) b
  rw [rot_rev nd i v] at r
  rw [rev_rev] at d
  exact (b.symm.trans r.symm).trans d

end
end Br4.LV
