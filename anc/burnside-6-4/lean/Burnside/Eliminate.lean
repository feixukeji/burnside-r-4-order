import Burnside.Binary

/-! Exact Gaussian elimination on binary natural-number masks. Rows in the
kernel of an elementary abelian group evaluation stay in the kernel. -/
namespace Burnside.Binary

abbrev Vec := Array Nat
def get (a : Vec) (i : Nat) := a.getD i 0

lemma get_at {a : Vec} {i : ℕ} (h : i < a.size) : get a i = a[i] := by simp [get,h]
lemma get_out {a : Vec} {i : ℕ} (h : a.size ≤ i) : get a i = 0 := by
  simp [get, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none_iff.mpr h]

def reduce (piv : Vec) : ℕ → ℕ → ℕ
  | 0, x => x
  | n+1, x =>
    if x == 0 then 0 else
    let r := get piv x.log2
    if r == 0 then x else reduce piv n (x ^^^ r)

structure System where
  piv : Vec
  queue : Vec
  deriving Inhabited

def empty (n : ℕ) : System := ⟨Array.replicate n 0,#[]⟩

def addRow (s : System) (x : ℕ) : System :=
  let y := reduce s.piv s.piv.size x
  if y == 0 then s else
  ⟨s.piv.setIfInBounds y.log2 y, s.queue.push y⟩

/-- Generic iteration over n indices. -/
def run {A : Type*} (n : ℕ) (T : ℕ → A → A) (s : A) : A :=
  (List.range n).foldl (fun x i => T i x) s

lemma run_inv {A : Type*} (n : ℕ) (T : ℕ → A → A) (s : A)
    (P : A → Prop) (init : P s)
    (step : ∀ i < n, ∀ x, P x → P (T i x)) : P (run n T s) := by
  suffices aux : ∀ (l : List ℕ), (∀ i ∈ l, i < n) → ∀ y, P y →
      P (l.foldl (fun x i => T i x) y) from
    aux (List.range n) (fun _ => List.mem_range.mp) _ init
  intro l
  induction l with
  | nil => exact fun _ _ h => h
  | cons a l ih =>
    intro h y hy
    exact ih (fun i hi => h i (by simp [hi])) _ (step _ (h a (by simp)) y hy)

def allBelow (n : ℕ) (p : ℕ → Bool) := (List.range n).all p

lemma allBelow_spec {n : ℕ} {p : ℕ → Bool} (h : allBelow n p = true) :
    ∀ i < n, p i = true := fun i hi => List.all_eq_true.mp h i (List.mem_range.mpr hi)

variable {A : Type*} [Group A] {f : Nat → A}

def Sound (f : Nat → A) (s : System) :=
  (∀ i, eval f (get s.piv i) = 1) ∧ (∀ i, eval f (get s.queue i) = 1)

lemma empty_sound (f : Nat → A) (n) : Sound f (empty n) := by
  constructor
  · intro i
    simp [empty,get,Array.getD_eq_getD_getElem?,Array.getElem?_replicate]
    split <;> simp
  · intro i
    simp [empty,get,Array.getD_eq_getD_getElem?]

lemma eval_reduce (hf : BinaryFamily f) {s : System} (hs : Sound f s)
    (n x : Nat) : eval f (reduce s.piv n x) = eval f x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [reduce]
    split
    · rename_i h;rw [beq_iff_eq.mp h]
    · dsimp only
      split
      · rfl
      · rw [ih,eval_xor hf,hs.1,mul_one]

lemma add_sound (hf : BinaryFamily f) {s : System} (hs : Sound f s)
    {x : Nat} (hx : eval f x = 1) : Sound f (addRow s x) := by
  have e := (eval_reduce hf hs s.piv.size x).trans hx
  unfold addRow
  dsimp only
  split
  · exact hs
  constructor
  · intro i
    simp only [get, Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds]
    split
    · split <;> simp [e]
    · simpa only [get,Array.getD_eq_getD_getElem?] using hs.1 i
  · intro i
    simp only [get,Array.getD_eq_getD_getElem?,Array.getElem?_push]
    split
    · simp [e]
    · simpa only [get,Array.getD_eq_getD_getElem?] using hs.2 i

lemma eval_agree {g : Nat → A} {n v : ℕ} (size : v < bit n)
    (h : ∀ i < n, f i = g i) : eval f v = eval g v := by
  unfold eval
  congr 1
  exact List.map_congr_left (fun i hi => h i (bit_bound hi size))

/-- A proposed reduction of all columns onto retained columns. -/
structure Reduction where
  M : Vec
  names : Vec
  deriving Inhabited

def finish (s : System) : Reduction :=
  run s.piv.size (fun j r =>
    let v := get s.piv j
    if v == 0 then ⟨r.M.push (bit r.names.size), r.names.push j⟩
    else ⟨r.M.push (act (get r.M) (strip v)), r.names⟩) (⟨#[],#[]⟩ : Reduction)

/-- Checking triangularity independently of the order that supplied the rows. -/
def confirm (s : System) (r : Reduction) (n : ℕ) : Bool :=
  n == r.M.size && allBelow n (fun i =>
    let v := get s.piv i
    let m := get r.M i
    if v == 0 then m == bit m.log2 && m.log2 < r.names.size && get r.names m.log2 == i
    else v.log2 == i && m == act (get r.M) (strip v))

lemma confirms {s : System} {r : Reduction} {n : ℕ} (hf : BinaryFamily f)
    (hs : Sound f s) (h : confirm s r n = true)
    (g : Nat → A) (hg : BinaryFamily g) (hnames : ∀ j < r.names.size, g j = f (get r.names j))
    (i : ℕ) (hi : i < n) : eval g (get r.M i) = f i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have eq := allBelow_spec (Bool.and_eq_true_iff.mp h).2 i hi
    dsimp only at eq
    by_cases zero : get s.piv i = 0
    · simp [zero] at eq
      obtain ⟨⟨m,limit⟩,e⟩ := eq
      rw [m,eval_bit,hnames _ limit,e]
    · simp [zero] at eq
      obtain ⟨lead,temp⟩ := eq
      have rel := hs.1 i
      rw [eval_strip f zero,lead] at rel
      have bnd := strip_lt zero
      rw [lead] at bnd
      rw [temp,eval_act hg,eval_agree (n:=i) (g:=f) bnd
        (fun j hj => ih j hj (hj.trans hi))]
      exact (inv_eq_of_mul_eq_one_right rel).symm.trans
        (inv_eq_of_mul_eq_one_right (hf.two i))

lemma zero_of_full {s : System} (hs : Sound f s) {n : ℕ}
    (h : allBelow n (fun i => get s.piv i != 0 && (get s.piv i).log2 == i) = true)
    (i : ℕ) (hi : i < n) : f i = 1 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have e := allBelow_spec h i hi
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at e
    have rel := hs.1 i
    have lt := strip_lt e.1
    rw [e.2] at lt
    rw [eval_strip f e.1,e.2,eval_agree lt (g:=fun _ => (1:A))
      (fun j hj => ih j hj (hj.trans hi))] at rel
    simpa [eval] using rel

end Burnside.Binary
