import ListDual
import EndCriterion

/-! Pair operators in the ambient word space. All four filtration
terms here are taken before imposing any cubic relation. -/
namespace Br4.LV
open Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {x y : I} {l w : List I} {v : V I}
set_option maxHeartbeats 1000000

structure Pair (x y : I) (l : List I) : Prop where
  nd : l.Nodup
  left : x ∈ l
  right : y ∈ l
  ne : x≠y

omit [DecidableEq I] in
lemma Pair.swap (p : Pair x y l) : Pair y x l := ⟨p.nd,p.right,p.left,p.ne.symm⟩

omit [DecidableEq I] in
lemma Pair.order (p : Pair x y l) (q : w.Perm l) : Pair x y w :=
  ⟨q.nodup_iff.mpr p.nd,q.mem_iff.mpr p.left,q.mem_iff.mpr p.right,p.ne⟩

lemma Pair.perm (p : Pair x y l) : (l.map (Equiv.swap x y)).Perm l :=
  EndTest.swap_perm p.nd p.left p.right

lemma Pair.reorder (p : Pair x y l) (g : w.Perm l) : (w.map (Equiv.swap x y)).Perm l :=
  (g.map _).trans p.perm

lemma Pair.expose (p : Pair x y l) :
    ∃ r, (x::y::r).Perm l ∧ x ∉ r ∧ y ∉ r ∧ r.Nodup := by
  let r := (l.erase x).erase y
  have q : (x::y::r).Perm l := List.cons_perm_iff_perm_erase.mpr ⟨p.left,
    List.cons_perm_iff_perm_erase.mpr
      ⟨(List.mem_erase_of_ne p.ne.symm).mpr p.right,.refl _⟩⟩
  have k := q.nodup_iff.mpr p.nd
  simp only [List.nodup_cons,List.mem_cons,not_or] at k
  exact ⟨r,q,k.1.2,k.2.1,k.2.2⟩

def tau (x y : I) : End I := rename (Equiv.swap x y)
def diff (x y : I) : End I := LinearMap.id + tau x y
lemma tau_wt (x y : I) (w : List I) :
    tau x y (wt w) = wt (w.map (Equiv.swap x y)) := rename_wt _ _
lemma diff_eq (x y : I) (v : V I) : diff x y v = v + tau x y v := rfl
lemma diff_wt (x y : I) (w : List I) :
    diff x y (wt w) = wt w + wt (w.map (Equiv.swap x y)) := by rw [diff_eq,tau_wt]
@[simp] lemma tau_sq (x y : I) (u : V I) : tau x y (tau x y u) = u := by
  rw [tau,rename_comp,show ((⇑(Equiv.swap x y)) ∘ ⇑(Equiv.swap x y))=id from
    funext (Equiv.swap_apply_self _ _),rename_id]
@[simp] lemma diff_sq (x y : I) (u : V I) : diff x y (diff x y u) = 0 := by
  simp only [diff_eq,map_add,tau_sq]
  rw [add_comm (tau x y u) u,two]

def S (x y : I) (l : List I) := (words l).map (diff x y)
def adj (x y : I) (l : List I) : Submodule F (V I) :=
  span F {u | ∃ a b, (a++x::y::b).Perm l ∧ u=wt (a++x::y::b)}
def separated (x y : I) (l : List I) : Submodule F (V I) :=
  span F {u | ∃ a z b, (a++x::z::y::b).Perm l ∧ u=wt (a++x::z::y::b)}
def J (x y : I) (l : List I) := S x y l ⊔ adj x y l
def K (x y : I) (l : List I) := J x y l ⊔ separated x y l
def splitSpace (x y : I) (l : List I) := (adj x y l).map (diff x y)

lemma S_le {A : Submodule F (V I)} (h : ∀ w, w.Perm l → diff x y (wt w) ∈ A) : S x y l ≤ A :=
  map_le_iff_le_comap.mpr (words_le h)
omit [DecidableEq I] in
lemma adj_le {A : Submodule F (V I)} (h : ∀ a b, (a++x::y::b).Perm l → wt (a++x::y::b) ∈ A) :
    adj x y l ≤ A := by
  rw [adj,span_le];rintro _ ⟨a,b,m,rfl⟩;exact h a b m
omit [DecidableEq I] in
lemma sep_le {A : Submodule F (V I)} (h : ∀ a z b, (a++x::z::y::b).Perm l →
    wt (a++x::z::y::b) ∈ A) : separated x y l ≤ A := by
  rw [separated,span_le];rintro _ ⟨a,z,b,m,rfl⟩;exact h a z b m

lemma Pair.tau_mem (p : Pair x y l) (h : v ∈ words l) : tau x y v ∈ words l :=
  maps_to h fun _ q => by rw [tau_wt];exact atom (p.reorder q)
lemma Pair.diff_mem (p : Pair x y l) (h : v ∈ words l) : diff x y v ∈ words l :=
  (words l).add_mem h (p.tau_mem h)
lemma Pair.S_sub (p : Pair x y l) : S x y l ≤ words l :=
  S_le (fun _ q => p.diff_mem (atom q))
lemma Pair.J_sub (p : Pair x y l) : J x y l ≤ words l :=
  sup_le p.S_sub (adj_le (fun _ _ q => atom q))
lemma Pair.K_sub (p : Pair x y l) : K x y l ≤ words l :=
  sup_le p.J_sub (sep_le (fun _ _ _ q => atom q))

lemma S_mem (x y : I) (h : v ∈ words l) : diff x y v ∈ S x y l := mem_map_of_mem h

lemma Pair.plus_diff (p : Pair x y l) (h : v ∈ plus l) : diff x y v ∈ plus l := by
  have r := rename_plus p.nd (p.perm.nodup_iff.mpr p.nd) h
  rw [plus_perm p.perm] at r
  exact (plus l).add_mem h r

lemma Pair.rel_diff (p : Pair x y l) (h : v ∈ rel l) : diff x y v ∈ plus l := by
  have k : rel l ≤ (plus l).comap (diff x y) := by
    apply rel_of_plus
    · intro _ m;exact p.plus_diff m
    rw [mem_comap,diff_eq,tau,rename_cubic _ p.nd (p.perm.nodup_iff.mpr p.nd)]
    exact diff_mem' (.refl _) p.perm
  exact k h

end
end Br4.LV
