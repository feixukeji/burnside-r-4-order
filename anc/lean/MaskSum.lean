import ScalarLocal
import Mathlib.Tactic.IntervalCases

/-! Sum over all choices of marked letters. A nonzero local contribution
has no selected positions in either context. In the middle block the
parity is computed by a finite recurrence with period four from 3 on. -/
namespace Br4.Scalar
abbrev Bits := List Bool

def masks : ℕ → (Bits → F) → F
  | 0, f => f []
  | n+1, f => masks n (fun w => f (true::w)) + masks n (fun w => f (false::w))

lemma masks_zero (n : ℕ) : masks n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [masks,ih,add_zero]

lemma masks_all (n : ℕ) (f : Bits → F) :
    (∑ g : Fin n → Bool, f (List.ofFn g)) = masks n f := by
  induction n generalizing f with
  | zero => simp [masks]
  | succ n ih =>
    let E := Fin.consEquiv (n:=n) (fun _ => Bool)
    rw [←Equiv.sum_comp E,Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [E,List.ofFn_succ,Fin.consEquiv,Equiv.coe_fn_mk,Fin.cons_zero,Fin.cons_succ]
    rw [ih (fun w => f (true::w)),ih (fun w => f (false::w)),masks]

lemma surjective_get {r : ℕ} {l : List (Fin r)} (p : l.Perm (List.finRange r)) :
    Function.Bijective l.get := by
  refine ⟨?_,fun j => List.mem_iff_get.mp (p.mem_iff.mpr (List.mem_finRange j))⟩
  exact List.nodup_iff_injective_get.mp (p.nodup_iff.mpr (List.nodup_finRange r))

lemma sum_masks {r : ℕ} {l : List (Fin r)} (p : l.Perm (List.finRange r)) (f : Bits → F) :
    (∑ g : Fin r → Bool, f (l.map g)) = masks l.length f := by
  let E := Equiv.ofBijective l.get (surjective_get p)
  rw [←masks_all]
  apply Fintype.sum_equiv (E.symm.arrowCongr (Equiv.refl Bool))
  intro g
  have e := List.map_ofFn l.get g
  rw [List.ofFn_get] at e
  rw [e]
  rfl

def run : ℕ → State → F
  | 0, s => finish s
  | n+1, s => run n (step s true) + run n (step s false)

lemma run_masks (n : ℕ) (s : State) :
    masks n (fun w => finish (w.foldl step s)) = run n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [masks,List.foldl_cons,ih,run]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
lemma cycle_start : ∀ s : State, run 7 s = run 3 s := by decide

lemma cycle (n : ℕ) (h : 3 ≤ n) (s : State) : run (n+4) s = run n s := by
  induction h generalizing s with
  | refl => exact cycle_start s
  | step h ih =>
    rw [show _+1+4=_+4+1 from Nat.add_right_comm _ _ _]
    rw [run,ih,ih,run]

def parity (n : ℕ) : F := if 3 ≤ n then (n : F) else 0

lemma run_eq (n : ℕ) : run n init = parity n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 6
    · interval_cases n <;> decide
    obtain ⟨k,rfl⟩ : ∃ k, n = k+4 := ⟨n-4,by omega⟩
    rw [cycle _ (by omega),ih k (by omega),parity,parity,if_pos (by omega),
      if_pos (by omega),Nat.cast_add,show ((4 : ℕ) : F) = 0 by decide,add_zero]

def noneSet (a : Bits) : Bool := a.all (!·)
def block (i j : ℕ) (w : Bits) : F :=
  if noneSet (w.take i) && noneSet (w.drop (i+j)) then
    response ((w.drop i).take j) else 0

lemma masks_congr {n : ℕ} {f g : Bits → F} (h : ∀ w, w.length=n → f w = g w) :
    masks n f = masks n g := by
  rw [←masks_all,←masks_all]
  exact Finset.sum_congr rfl (fun _ _ => h _ List.length_ofFn)

lemma block_initial (i j k : ℕ) :
    masks (i+j+k) (block i j) = masks (j+k) (block 0 j) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show i+1+j+k=i+j+k+1 by omega,masks]
    have z : (fun w => block (i+1) j (true::w)) = (fun _ => 0) := by
      funext w; simp [block,noneSet]
    have a : (fun w => block (i+1) j (false::w)) = block i j := by
      funext w; simp [block,noneSet,show i+1+j=i+j+1 by omega]
    rw [z,a,masks_zero,zero_add,ih]

lemma block_rest (j k : ℕ) (f : Bits → F) :
    masks (j+k) (fun w => if noneSet (w.drop j) then f (w.take j) else 0) = masks j f := by
  induction j generalizing f with
  | zero =>
    simp only [zero_add,List.drop_zero,List.take_zero,masks]
    induction k with
    | zero => simp [masks,noneSet]
    | succ k ih => simp [masks,noneSet,List.all_cons,masks_zero] at ih ⊢; exact ih
  | succ j ih =>
    rw [show j+1+k=j+k+1 by omega,masks]
    simp only [List.drop_succ_cons,List.take_succ_cons]
    rw [ih (fun w => f (true::w)),ih (fun w => f (false::w)),masks]

lemma sum_block (i j k : ℕ) : masks (i+j+k) (block i j) = parity j := by
  rw [block_initial]
  have h : block 0 j = fun w => if noneSet (w.drop j) then response (w.take j) else 0 := by
    funext w
    simp [block,noneSet]
  rw [h]
  exact (block_rest j k response).trans ((run_masks j init).trans (run_eq j))

end Br4.Scalar
