import Proposition12
import ProbeBound

/-! Section 5. A map from new letters to old ones specifies disjoint
ordered blocks. The substitution takes each old generator to the
ordered product of its block. We expand in the graded layer before
projecting to full support. -/
namespace Br4.Polar
open Burnside Subgroup Lists
variable {s n i : ℕ} {A : Type*} [Group A]
set_option maxHeartbeats 900000

abbrev Letters (s : ℕ) := List (Fin s)

def fiber (p : Fin n → Fin s) (i : Fin s) : Letters n :=
  (List.finRange n).filter (fun j => decide (p j = i))
def expand (p : Fin n → Fin s) : B s →* B n :=
  lift (law n) (fun i => ((fiber p i).map x).prod)

def variants (p : Fin n → Fin s) : (k : ℕ) → Inputs s k → List (Letters n)
  | 0, a => (fiber p a).map (fun j => [j])
  | k+1, z => (variants p k z.1).flatMap fun l =>
      (fiber p z.2).map (fun j => l++[j])

lemma fiber_iff (p : Fin n → Fin s) (i : Fin s) (j : Fin n) :
    j ∈ fiber p i ↔ p j = i := by simp [fiber,List.mem_finRange]

lemma mapped (p : Fin n → Fin s) (z : Inputs s i) (l : Letters n) :
    l ∈ variants p i z ↔ l.map p = inputsList s i z := by
  induction i generalizing l with
  | zero =>
    change Fin s at z
    rw [variants,inputsList,List.mem_map,List.map_eq_singleton_iff]
    simp only [fiber_iff]
    grind
  | succ i ih =>
    change Inputs s i × Fin s at z
    rw [variants,inputsList,List.mem_flatMap]
    constructor
    · rintro ⟨w,hw,h⟩
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      rw [List.map_append,(ih _ _).mp hw,List.map_singleton,(fiber_iff _ _ _).mp ha]
    · intro e
      obtain ⟨w,u,rfl,hw,hu⟩ := List.map_eq_append_iff.mp e
      obtain ⟨a,rfl,ha⟩ := List.map_eq_singleton_iff.mp hu
      exact ⟨w,(ih _ _).mpr hw,List.mem_map.mpr ⟨a,(fiber_iff _ _ _).mpr ha,rfl⟩⟩

lemma variants_nodup (p : Fin n → Fin s) (z : Inputs s i) :
    (variants p i z).Nodup := by
  have nd (a : Fin s) : (fiber p a).Nodup := (List.nodup_finRange _).filter _
  induction i with
  | zero => exact (nd z).map (by intro a b h;simpa using h)
  | succ i ih =>
    change Inputs s i × Fin s at z
    rw [variants,List.nodup_flatMap]
    constructor
    · intro w _
      exact (nd _).map (by intro a b h;simpa using h)
    · refine (ih _).imp ?_
      intro a b ne
      apply List.disjoint_iff_ne.mpr
      intro u hu v hv h
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hv
      exact ne (List.append_inj_left' h rfl)

lemma vlen {p : Fin n → Fin s} {z : Inputs s i} {l : Letters n}
    (h : l ∈ variants p i z) : l.length=i+1 := by
  have eq := congrArg List.length ((mapped _ _ _).mp h)
  simpa only [List.length_map,inputs_len] using eq

lemma split_right (e : ExpFour A) {a : A} (ha : a ∈ L A i)
    (l : List A) : q (i+2) (bracket a l.prod) =
    q (i+2) (l.map (bracket a)).prod := by
  induction l with
  | nil => simp [bracket]
  | cons b l ih =>
    rw [List.prod_cons,List.map_cons,List.prod_cons,map_mul,
      Graded.add_right e (L_le_D _ _ ha) (Graded.zero _) (Graded.zero _) le_rfl,ih]

lemma expand_step (p : Fin n → Fin s) (j : Fin s) (ws : List (Letters n))
    (len : ∀ v ∈ ws, v.length=i+1) :
    q (i+2) (bracket (ws.map evalList).prod ((fiber p j).map x).prod) =
    q (i+2) (((ws.flatMap fun l => (fiber p j).map (fun a => l++[a])).map evalList).prod) := by
  induction ws with
  | nil => simp [bracket]
  | cons v l ih =>
    have h := len v List.mem_cons_self
    have k (w) (hw : w ∈ l) := len w (List.mem_cons_of_mem _ hw)
    have sub : (l.map evalList).prod ∈ L (B n) i := by
      apply Subgroup.list_prod_mem
      intro y hy
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hy
      exact Probes.eval_mem (k _ hu)
    have hv := Probes.eval_mem h
    rw [List.map_cons,List.prod_cons,Graded.add_left (law n)
      (L_le_D _ _ hv) (L_le_D _ _ sub) (Graded.zero _) le_rfl,ih k,
      split_right (law n) hv,List.flatMap_cons,List.map_append,List.prod_append,map_mul,
      List.map_map,List.map_map]
    have ne : v ≠ [] := by intro f;rw [f,List.length_nil] at h;omega
    simp only [Function.comp_def,evalList_append v ne]

theorem expansion (p : Fin n → Fin s) (z : Inputs s i) :
    q (i+1) (expand p (word s i z)) = q (i+1) ((variants p i z).map evalList).prod := by
  induction i with
  | zero =>
    rw [word,expand,lift_x,variants,List.map_map]
    rfl
  | succ i ih =>
    change Inputs s i × Fin s at z
    rw [word,br_map,q_br_left (k:=i+2) (ih z.1) (all_zero _) le_rfl,
      show expand p (x z.2) = ((fiber p z.2).map x).prod from lift_x (law n) _ _]
    exact expand_step p _ _ (fun _ h => vlen h)

end Br4.Polar
