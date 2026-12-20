import Burnside.Variation
import Burnside.Third

/-! Unipotent substitutions that preserve a predicate on words.  The predicate
used for the affine lower bound will be the cubic identity. -/
namespace Burnside
open Subgroup

variable {G : Type*} [Group G] {a b z : G} {i j k : ℕ} {P : G → Prop}

structure Good (P : G → Prop) (f : G ≃* G) : Prop where
  pred : ∀ v, P (f v) ↔ P v
  fixed : Fixed (f : G →* G) 0

lemma Good.fix {f : G ≃* G} (hf : Good P f) (ha : a ∈ L G i) :
    q (i+1) a = q (i+1) (f a) := fixed_all hf.fixed i ha

lemma Good.trans {f g : G ≃* G} (hf : Good P f) (hg : Good P g) : Good P (f.trans g) :=
  ⟨fun v => (hg.pred _).trans (hf.pred v),
    fun {_} hx => (hf.fix hx).trans (hg.fix (all_zero _))⟩

lemma Good.symm {f : G ≃* G} (hf : Good P f) : Good P f.symm := by
  constructor
  · intro z
    simpa using (hf.pred (f.symm z)).symm
  · intro z _
    simpa using (hf.fix (all_zero (f.symm z))).symm

def reach (P : G → Prop) (z : G) (i : ℕ) : Subgroup G where
  carrier := {u | u ∈ L G i ∧ ∃ f : G ≃* G, Good P f ∧ q (i+1) (f z) = q (i+1) (z*u)}
  one_mem' := by
    refine ⟨one_mem _,MulEquiv.refl G,⟨fun _ => Iff.rfl,fun {_} _ => rfl⟩,?_⟩
    simp
  mul_mem' := by
    rintro a b ⟨ha,f,hf,hfz⟩ ⟨hb,g,hg,hgz⟩
    refine ⟨(L G i).mul_mem ha hb, g.trans f, hg.trans hf, ?_⟩
    apply (preserve (f : G →* G) hgz).trans
    change q (i+1) (f (z*b)) = q (i+1) (z*(a*b))
    rw [map_mul f,map_mul,hfz,← hf.fix hb,map_mul,map_mul (q _) z (a*b),map_mul,mul_assoc]
  inv_mem' := by
    rintro a ⟨ha,f,hf,hfz⟩
    refine ⟨(L G i).inv_mem ha, f.symm,hf.symm, ?_⟩
    have h := preserve (f.symm : G →* G) hfz
    change q (i+1) (f.symm (f z)) = q (i+1) (f.symm (z*a)) at h
    simp only [MulEquiv.symm_apply_apply,map_mul,← hf.symm.fix ha] at h
    rw [map_mul,map_inv,h]
    group

lemma reach_deep : L G (i+1) ≤ reach P z i := by
  intro u hu
  refine ⟨down hu (by omega), MulEquiv.refl G,⟨fun _ => Iff.rfl,fun {_} _ => rfl⟩,?_⟩
  rw [map_mul,q_kill.mpr hu,mul_one];rfl

lemma transport {T : Subgroup G} (le : L G i ≤ T)
    (e : q i a = q i b) (ha : a ∈ T) : b ∈ T := by
  simpa using T.mul_mem ha (le (q_eq.mp e))

lemma reachable_diff (ha : a ∈ reach P z i) {g : G ≃* G} (hg : Good P g)
    (hz : g z = z) : delta (g : G →* G) a ∈ reach P z (i+1) := by
  obtain ⟨ha,f,hf,he⟩ := ha
  let u := z⁻¹*f z
  have eu : q (i+1) u = q (i+1) a := by
    simp only [u,map_mul,map_inv,he,inv_mul_cancel_left]
  have hu : u ∈ L G i := transport (lowerCentralSeries_antitone (Nat.le_succ i)) eu.symm ha
  have e := delta_congr (fixed_all hg.fixed i) (fixed_all hg.fixed (i+1)) hu eu
  refine ⟨fixed_mem (fixed_all hg.fixed i) ha, (f.trans g).trans f.symm,
    (hf.trans hg).trans hf.symm, ?_⟩
  let t := delta (g : G →* G) u
  have ht : t ∈ L G (i+1) := fixed_mem (fixed_all hg.fixed i) hu
  have ee : g (f z) = f z * t := by simp [t,delta,u,hz,mul_assoc]
  change q (i+2) (f.symm (g (f z))) = _
  rw [ee,map_mul,MulEquiv.symm_apply_apply,map_mul,← hf.symm.fix ht,
    map_mul,e]

lemma delta_inv {f : G →* G} (hf : Fixed f i) (ha : a ∈ L G i) :
    q (i+2) (delta f a⁻¹) = (q (i+2) (delta f a))⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← delta_mul hf ((L G i).inv_mem ha) ha (by omega)]
  simp [delta]

lemma delta_next {f : G →* G} (hf : Fixed f 0) (ha : a ∈ L G i) (hb : b ∈ L G j)
    (fix : f a = a) (w : k ≤ i+j+3) :
    q k (delta f (bracket a b)) = q k (bracket a (delta f b)) := by
  have h := delta_inv (fixed_all hf (j+i+1)) (br_weight hb ha)
  rw [br_swap] at h
  have h' := q_down (a:=delta f (bracket a b)) (b:=(delta f (bracket b a))⁻¹)
    (i:=j+i+1+2) (j:=k) (by rw [map_inv];exact h) (by omega)
  rw [h',map_inv,delta_lower hf hb ha fix (by omega),← map_inv,br_swap]

abbrev Letter := Fin 6

def comb (xs : Letter → G) (u : G) (l : List Letter) :=
  l.foldl (fun a i => bracket a (xs i)) u

variable {xs : Letter → G} {l : List Letter}

lemma comb_append (xs : Letter → G) (u : G) (l m : List Letter) :
    comb xs u (l ++ m) = comb xs (comb xs u l) m := List.foldl_append

lemma comb_mem (xs : Letter → G) (l : List Letter) (ha : a ∈ L G i) :
    comb xs a l ∈ L G (i+l.length) := by
  induction l generalizing i a with
  | nil => exact ha
  | cons x l ih =>
    rw [List.length_cons,show i+(l.length+1)=i+1+l.length by omega]
    exact ih (next_mem ha (xs x))

lemma comb_congr (xs : Letter → G) (l : List Letter) (e : q i a = q i b) :
    q (i+l.length) (comb xs a l) = q (i+l.length) (comb xs b l) := by
  induction l generalizing a b i with
  | nil => exact e
  | cons j l ih =>
    rw [List.length_cons,show i+(l.length+1)=i+1+l.length by omega]
    exact ih (q_br_left e (all_zero (xs j)) le_rfl)

lemma comb_fix {f : G →* G} (ha : f a = a)
    (h : ∀ j ∈ l, f (xs j) = xs j) : f (comb xs a l) = comb xs a l := by
  induction l generalizing a with
  | nil => exact ha
  | cons j l ih =>
    apply ih (a:=bracket a (xs j))
    · rw [br_map,ha,h j (by simp)]
    · exact fun t ht => h t (by simp [ht])

lemma comb_delta {f : G →* G} (hf : Fixed f 0) (ha : a ∈ L G i)
    (h : ∀ j ∈ l, f (xs j) = xs j) :
    q (i+l.length+2) (delta f (comb xs a l)) =
    q (i+l.length+2) (comb xs (delta f a) l) := by
  induction l generalizing a i with
  | nil => rfl
  | cons j l ih =>
    rw [List.length_cons,show i+(l.length+1)+2=i+1+l.length+2 by omega]
    apply (ih (next_mem ha (xs j)) (fun t ht => h t (by simp [ht]))).trans
    rw [show i+1+l.length+2=i+3+l.length by omega]
    exact comb_congr xs l (delta_lower hf ha (all_zero _) (h j (by simp)) le_rfl)


lemma comb_one (xs : Letter → G) (l : List Letter) : comb xs 1 l = 1 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change comb xs (bracket 1 (xs x)) l = _
    rwa [show bracket 1 (xs x) = 1 by simp [bracket]]

lemma comb_mul (xs : Letter → G) (l : List Letter)
    (ha : a ∈ L G i) (hb : b ∈ L G i) {n : ℕ} (hn : n = i+l.length+1) :
    q n (comb xs (a*b) l) = q n (comb xs a l)*q n (comb xs b l) := by
  induction l generalizing i a b with
  | nil => exact map_mul (q n) a b
  | cons x l ih =>
    rw [List.length_cons] at hn
    have h : q (i+2) (bracket (a*b) (xs x)) =
        q (i+2) (bracket a (xs x)*bracket b (xs x)) := by
      rw [br_mul,map_mul,map_mul,map_mul,map_inv,
          (q_comm hb (next_mem ha (xs x)) (by omega)).inv_mul_cancel,map_mul]
    apply Eq.trans _ (ih (next_mem ha (xs x)) (next_mem hb (xs x)) (by omega))
    rw [show n=i+2+l.length by omega]
    exact comb_congr xs l h

lemma comb_inv (xs : Letter → G) (l : List Letter)
    (ha : a ∈ L G i) {n : ℕ} (hn : n = i+l.length+1) :
    q n (comb xs a⁻¹ l) = (q n (comb xs a l))⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← comb_mul xs l ((L G i).inv_mem ha) ha hn,inv_mul_cancel,comb_one,map_one]

lemma comb_flip {S : Subgroup G} (hS : L G (i+j+1+l.length+1) ≤ S)
    (ha : a ∈ L G i) (hb : b ∈ L G j)
    (h : comb xs (bracket a b) l ∈ S) : comb xs (bracket b a) l ∈ S := by
  rw [← br_swap]
  apply transport hS _ (S.inv_mem h)
  rw [map_inv,comb_inv xs l (br_weight ha hb) rfl]

lemma comb_jac {S : Subgroup G} (x y : G)
    (hz : z ∈ L G i) (hS : L G (i+2+l.length+1) ≤ S)
    (u : comb xs (bracket (bracket x z) y) l ∈ S)
    (v : comb xs (bracket (bracket y x) z) l ∈ S) :
    comb xs (bracket (bracket z y) x) l ∈ S := by
  have a := br_weight (br_base y x) hz
  rw [show 1+i+1=i+2 by omega] at a
  have b := next_mem (next_mem hz y) x
  have c := next_mem (br_weight (all_zero x) hz) y
  rw [Nat.zero_add] at c
  have e := jacobi_mod (all_zero x) (all_zero y) hz (t:=i+3) (by omega)
  rw [← map_mul,← map_mul,← map_one (q (i+3) (G:=G))] at e
  have eq := comb_congr xs l e
  rw [comb_one,map_one,comb_mul xs l ((L G (i+2)).mul_mem a b) c (by omega),
      comb_mul xs l a b (by omega)] at eq
  rw [show i+2+l.length+1=i+3+l.length by omega] at hS
  apply transport hS _ (S.mul_mem (S.inv_mem v) (S.inv_mem u))
  rw [map_mul,map_inv,map_inv]
  exact (show ∀ {p r t : G ⧸ L G (i+3+l.length)}, p*r*t=1 → p⁻¹*t⁻¹=r by
    intro p r t h
    rw [← eq_inv_of_mul_eq_one_left h]
    group) eq

end Burnside
