import FaceRoot
import CubicProjection

/-! Binary action of the normal closure of the first letter in the
one-mark quotient, following OddPlane at arbitrary rank. -/
namespace Br4.Face.Root
open Burnside Subgroup Finset
variable {r : ℕ} [NeZero r]
set_option maxHeartbeats 1300000

abbrev Q (r : ℕ) [NeZero r] := B r ⧸ bad ∅
abbrev π := QuotientGroup.mk' (bad (∅ : Finset (Fin r)))
abbrev W (r : ℕ) := List (Fin r)
def y (i : Fin r) := π (x i)
def comb (w : W r) := Marks.act x root w
def col (w : W r) := Marks.act y (y 0) w
lemma read_comb (w : W r) : π (comb w) = col w := Marks.act_map π x root w

omit [NeZero r] in
lemma exact_act {s : Finset (Fin r)} {z : (B r)} (hz : Marks.Exact s z) (w : W r) :
    Marks.Exact (s ∪ w.toFinset) (Marks.act x z w) := by
  induction w generalizing s z with
  | nil => simpa
  | cons i w ih =>
    have e : s ∪ (i::w).toFinset = s ∪ {i} ∪ w.toFinset := by ext; simp
    rw [e,Marks.act_cons]
    exact ih (hz.br (Marks.gen i))

omit [NeZero r] in
def lifted (j : Fin (r+1)) (w : W r) := Marks.act (fun i : Fin r => x i.succ) (x j) w
lemma lifted_back (j : Fin (r+1)) (h : dbl (x j) = root) (w : W r) :
    dbl (lifted j w) = comb w := by
  rw [lifted,Marks.act_map,h]
  have e : ⇑dbl ∘ (fun i : Fin r => x i.succ) = x := funext dbl_succ
  rw [e];rfl

omit [NeZero r] in
lemma kill_start (j : Fin (r+1)) (w : W r) :
    Br4.erase (r+1) j.val (lifted j w) = 1 := by
  rw [lifted,Marks.act_map,show Br4.erase (r+1) j.val (x j) = 1 by simp [Br4.erase],Marks.act_one]

omit [NeZero r] in
lemma kill_at (j : Fin (r+1)) (w : W r) (i : Fin r) (hi : i ∈ w) :
    Br4.erase (r+1) i.succ.val (lifted j w) = 1 := by
  rw [←MonoidHom.mem_ker]
  exact Marks.act_mem_letter _ _ _ hi (MonoidHom.mem_ker.mpr (by simp [Br4.erase]))

lemma cols_comm (s t : W r) : Commute (col s) (col t) := by
  rw [←read_comb,←read_comb,←br_one,←br_map,←MonoidHom.mem_ker,QuotientGroup.ker_mk']
  have ex := (exact_act (Marks.gen 0) s).br (exact_act (Marks.gen 0) t)
  apply Subgroup.subset_closure
  refine ⟨_,empty_subset _,ex,Or.inr (Or.inr ?_)⟩
  refine ⟨bracket (lifted 0 s) (lifted (0:Fin r).succ t),?_,?_,?_,?_⟩
  · rw [br_map,lifted_back _ dbl_zero,lifted_back _ (show dbl (x (0:Fin r).succ)=root from dbl_succ (0:Fin r))]
  · rw [br_map,show Br4.erase (r+1) 0 (lifted 0 s) = 1 from kill_start 0 s,br_one]
    exact Commute.one_left _
  · rw [br_map,show Br4.erase (r+1) (0:Fin r).succ.val (lifted (0:Fin r).succ t) = 1 from kill_start (0:Fin r).succ t,br_one]
    exact Commute.one_right _
  intro i hi
  rw [br_map,br_one]
  simp only [mem_union,mem_singleton,List.mem_toFinset] at hi
  rcases hi with (rfl|h)|(rfl|h)
  · rw [show Br4.erase (r+1) (0:Fin r).succ.val (lifted (0:Fin r).succ t) = 1 from kill_start (0:Fin r).succ t]
    exact Commute.one_right _
  · rw [kill_at _ _ _ h];exact Commute.one_left _
  · rw [show Br4.erase (r+1) (0:Fin r).succ.val (lifted (0:Fin r).succ t) = 1 from kill_start (0:Fin r).succ t]
    exact Commute.one_right _
  · rw [kill_at _ _ _ h];exact Commute.one_right _

lemma cols_two (w : W r) : col w ^ 2 = 1 := by
  induction w using List.reverseRecOn with
  | nil =>
    change π root ^ 2 = 1
    rw [←map_pow,←MonoidHom.mem_ker,QuotientGroup.ker_mk']
    exact Subgroup.subset_closure ⟨_,empty_subset _,(Marks.gen 0).sq,Or.inl ⟨rfl,rfl⟩⟩
  | append_singleton w j ih =>
    have h : col w * col (w++[j]) = (y j)⁻¹ * col w * y j := by
      unfold col
      rw [Marks.act_append,Marks.act_cons,show ∀ a : Q r, Marks.act y a [] = a from fun _ => rfl]
      unfold bracket
      group
    have e := congrArg (fun g => g^2) h
    dsimp only at e
    rw [(cols_comm _ _).mul_pow,ih,one_mul] at e
    rw [e,show (y j)⁻¹ * col w * y j = MulAut.conj (y j)⁻¹ (col w) by simp,
        ←map_pow,ih,map_one]

def base := closure (Set.range (comb (r:=r)))
instance base_normal : (base (r:=r)).Normal := by
  apply normal_from_letters
  rintro _ ⟨w,rfl⟩ i
  apply Subgroup.subset_closure
  refine ⟨w++[i],?_⟩
  rw [comb,Marks.act_append];rfl

abbrev N (r : ℕ) [NeZero r] := (base (r:=r)).map π
instance normalN : (N r).Normal := Normal.map base_normal _ (QuotientGroup.mk'_surjective _)
lemma member (w : W r) : col w ∈ N r :=
  ⟨comb w,Subgroup.subset_closure ⟨w,rfl⟩,read_comb w⟩

theorem elementary : Marks.BinaryNormal (N r) := by
  have comm {a b : (B r)} (ha : a ∈ base) (hb : b ∈ base) : Commute (π a) (π b) := by
    induction ha using Subgroup.closure_induction with
    | mem a ha =>
      obtain ⟨s,rfl⟩ := ha
      induction hb using Subgroup.closure_induction with
      | mem b hb =>
        obtain ⟨t,rfl⟩ := hb
        rw [read_comb,read_comb];exact cols_comm _ _
      | one => simp
      | mul b c _ _ p q => rw [map_mul];exact p.mul_right q
      | inv b _ p => rw [map_inv];exact p.inv_right
    | one => simp
    | mul b c _ _ p q => rw [map_mul];exact p.mul_left q
    | inv b _ p => rw [map_inv];exact p.inv_left
  rintro _ ⟨a,ha,rfl⟩
  induction ha using Subgroup.closure_induction with
  | mem b hb =>
    obtain ⟨w,rfl⟩ := hb
    rw [read_comb];exact cols_two _
  | one => simp
  | mul b c hb hc p q => rw [map_mul,(comm hb hc).mul_pow,p,q,one_mul]
  | inv b _ p => rw [map_inv,inv_pow,p,inv_one]

end Br4.Face.Root
