import SmallPath
import SplitKernel

/-! The two shorter terms of the induction give containment in J
and pointwise invariance of the common kernel under actor transpositions. -/
namespace Br4.LV
open Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {x y : I} {l s w : List I} {v : V I} {n : ℕ}
set_option maxHeartbeats 900000

lemma Pair.previous (p : Pair x y l) : Insertion x y (l.erase y) := by
  have g := (List.perm_cons_erase p.right).symm
  have h := List.nodup_cons.mp (g.nodup_iff.mpr p.nd)
  exact ⟨h.2,(List.mem_erase_of_ne p.ne).mpr p.left,h.1⟩

lemma Pair.prev_length (p : Pair x y l) :
    (l.erase y).length+1=l.length :=
  (List.perm_cons_erase p.right).length_eq.symm

omit [DecidableEq I] in
lemma frame_both (x y : I) (v : V I) :
    frame [x] [] (frame [] [y] v) = frame [x] [y] v := by
  rw [frame_eq,frame_eq,nil_mul,mul_nil,frame_eq,LV.mul_assoc]

lemma TwoNew.previous (p : TwoNew x y l) (h : Stable l) : Previous x y l := by
  refine ⟨h.cyclic,?_⟩
  intro u g
  have k := (h.killed y p.fresh.right _ g).2.1
  rw [mem_comap,←frame_both]
  exact plus_rel _ (frame_outer k x).1

lemma Pair.join_from (p : Pair x y l) (len : 3 ≤ l.length)
    (ih : ∀ w : List I, w.Nodup → w.length+2=l.length → Stable w) :
    Q l ≤ floorJ x y l := by
  obtain ⟨w,q,_,_,nd⟩ := p.expose
  have e : w.length+2=l.length := q.length_eq
  have k : TwoNew x y w := ⟨q.nodup_iff.mpr p.nd⟩
  have a := k.previous (ih w nd e)
  rw [←Q_perm q,←floorJ_perm _ _ q]
  exact a.Q_in_J k (by rintro rfl;simp at e;omega)

lemma Pair.fixed_from (p : Pair x y l) (big : 4 ≤ l.length)
    (ih : Kills (l.erase y)) (m : v ∈ Q l) : diff x y v ∈ rel l := by
  have k := p.delta_zero big (Q_sub _ m) (p.end_zero m)
  obtain ⟨a,ha,b,hb,e⟩ := mem_sup.mp k
  have g : b ∈ Q l := (aff_eq (plus_Q p.nd) (show diff x y v+b ∈ plus l by
    rw [←e,_root_.add_assoc,two,add_zero];exact ha)).mp (p.diff_Q m)
  obtain ⟨u,hu,rfl⟩ := p.split_invisible hb g
  have r := (ih y p.previous.fresh u hu).2.2 x p.previous.old
  rw [rel_perm (List.perm_cons_erase p.right).symm] at r
  rw [←e]
  exact add_mem (plus_rel _ ha) r

def FixedAt (I : Type) [DecidableEq I] (n : ℕ) :=
  ∀ w : List I, w.Nodup → w.length=n → Fixed w

def Below (I : Type) [DecidableEq I] (n : ℕ) :=
  ∀ w : List I, w.Nodup → 1 ≤ w.length → w.length<n → Stable w

lemma Below.joined (ih : Below I n) (_nd : l.Nodup) (len : 3 ≤ l.length) (le : l.length ≤ n+1) :
    InJ l := by
  intro x y p
  exact p.join_from len (fun w g _ => ih w g (by omega) (by omega))

lemma Below.fixed (ih : Below I n) (big : 4 ≤ n) : FixedAt I n := by
  intro l _ e a b p v m
  have k := p.prev_length
  exact p.fixed_from (by omega) (ih _ p.previous.nd (by omega) (by omega)).killed m

lemma Pair.hidden_adj (p : Pair x y l) (h : InJ l) (m : v ∈ Q l) :
    ∃ u ∈ Q (l.erase y), v + j x y u ∈ rel l ⊔ S x y l := by
  have order := (List.perm_cons_erase p.right).symm
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp (h _ _ p m)
  obtain ⟨t,ht,c,hc,rfl⟩ := mem_sup.mp hb
  rw [←adj_perm _ _ order,←p.previous.j_range] at hc
  obtain ⟨u,hu,rfl⟩ := hc
  have d := p.diff_Q m
  rw [map_add,map_add] at d
  have z : diff x y t=0 := by
    obtain ⟨v,_,rfl⟩ := ht
    exact diff_sq _ _ _
  rw [z,zero_add] at d
  have eq := (Q l).add_mem_iff_right (y:=diff x y (j x y u)) (plus_Q p.nd (p.rel_diff ha))
  have k : phi x y u ∈ Q (y::l.erase y) := by rw [Q_perm order];exact eq.mp d
  refine ⟨u,p.previous.detect hu k,?_⟩
  rw [_root_.add_assoc,_root_.add_assoc,two,add_zero]
  exact mem_sup.mpr ⟨_,ha,_,ht,rfl⟩

end
end Br4.LV
