import Burnside.Semantics

namespace Burnside.High
open Binary

inductive Op | cycle | delete | shear
  deriving Inhabited, DecidableEq
abbrev Y := Fin 2
def byYIndex (j : Y) : Letter := j.castLE (by decide)
def byY (j : Y) : G := x (byYIndex j)
def move (op : Op) (i : Letter) : G :=
  match op with
  | .cycle => x (i+1)
  | .delete => if i=0 then 1 else x i
  | .shear => if i=0 then x 0*x 1 else x i
def substOp (op : Op) := subst (move op)

def tab (n : Nat) (f : Nat → Nat) : Vec := Array.ofFn (fun i : Fin n => f i.val)

@[simp] lemma tab_size (f : Nat → Nat) (n : ℕ) : (tab n f).size = n := by simp [tab]
lemma get_tab {n i : Nat} (a : Nat → Nat) (hi : i<n) : get (tab n a) i = a i := by
  rw [get_at (by simpa using hi)]
  simp [tab]

structure Layer where
  deep : Nat
  names : Vec
  M : Vec
  inner : Letter → Vec
  T : Op → Vec
  delta : Y → Vec

def Layer.size (s : Layer) := s.names.size

def initial (z : Labels) (t : Nat) (i : Fin t) := z i.val

structure Valid (k : Nat) (s : Layer) (v w : Labels) : Prop where
  hv : InL (k+2) v
  hw : InL (k+3) w
  pad : Padded s.size w
  deep_le : s.deep ≤ s.size
  span : Spans (k+4) (initial w s.deep)
  M : ∀ i, Represents (k+5) w (get s.M i) (raw v i)
  lift : ∀ i < s.size, q (k+5) (raw v (get s.names i)) = q (k+5) (w i)
  inner : ∀ t i, Represents (k+5) w (get (s.inner t) i) (bracket (w i) (x t))
  T : ∀ op i, Represents (k+5) w (get (s.T op) i) (substOp op (w i))
  delta : ∀ y i, Represents (k+5) w (get (s.delta y) i) (Burnside.delta (beta (byY y)) (v i))

def Layer.diff (s : Layer) (y : Y) (j : Nat) :=
  let v := get (s.delta y) (j/6)
  let u := app v (letter j)
  if letter j = 0 then
    let a := get s.M (col (j/6) (byYIndex y))
    let b := get s.M (col (j/6) 0)
    u ^^^ app (a ^^^ act (get (s.inner (byYIndex y))) (a ^^^ v ^^^ b)) (byYIndex y)
  else u

def Layer.trans (s : Layer) (op : Op) (j : Nat) :=
  let t := letter j
  let u := get (s.T op) (j/6)
  match op with
  | .cycle => app u (t+1)
  | .delete => if t = 0 then 0 else app u t
  | .shear =>
    if t = 0 then app u 0 ^^^ app (u ^^^ act (get (s.inner 0)) u) 1
    else app u t

variable {s : Layer} {k : ℕ} {v w : Labels}

lemma Valid.internal (h : Valid k s v w) (t : Letter) (a : Nat) {u : G}
    (e : Represents (k+5) w a u) :
    Represents (k+5) w (act (get (s.inner t)) a) (bracket u (x t)) := by
  have op : Operator (k+3) (k+5) (k+5) (fun u : G => bracket u (x t)) := by
    obtain ⟨a,b,c⟩ := brOp (k+2) (x (d:=6) t)
    refine ⟨by simp [bracket],fun hx eq => q_down (b hx eq) (Nat.le_succ _),?_⟩
    intro x y hx hy
    apply Eq.trans (b:=q (k+5) (bracket x _ * bracket y _)) _ (map_mul _ _ _)
    apply q_down (i:=k+6) _ (by omega)
    rw [map_mul, c hx hy]
  exact op.push h.hw (binary h.hw) (h.inner t) e

lemma Valid.trans (h : Valid k s v w) (op : Op) (i : Nat) :
    Represents (k+6) (raw w) (s.trans op i) (substOp op (raw w i)) := by
  have H := h.T op (i/6)
  unfold raw
  rw [br_map]
  change Represents _ _ _ (bracket _ (subst (move op) (x (letter i))))
  rw [subst_x]
  cases op with
  | cycle => exact H.app h.hw _
  | delete =>
    by_cases e : letter i=0
    · simp [e,Represents,Layer.trans,move,bracket]
    · simp only [Layer.trans,move,if_neg e]
      exact H.app h.hw _
  | shear =>
    by_cases e : letter i=0
    · simp only [Layer.trans,move,e,if_true]
      rw [br_shear]
      have B := h.hw.raw
      have W := map_L (substOp Op.shear) (h.hw (i/6))
      have aux := H.mul h.hw (h.internal 0 _ H)
      have X := (H.app h.hw 0).mul B (aux.app h.hw 1)
      apply X.change
      generalize substOp Op.shear (w (i/6)) = z at *
      rw [br_mul]
      have hz := q_comm (k:=k+6) (next_mem W (x 0)) (next_mem W (x 1)) (by omega)
      simp only [map_mul,map_inv,hz.inv_mul_cancel]
      rw [hz.left_comm]
    · simp only [Layer.trans,move,if_neg e]
      exact H.app h.hw _

lemma Valid.diff (h : Valid k s v w) (y : Y) (i : Nat) :
    Represents (k+6) (raw w) (s.diff y i) (Burnside.delta (beta (byY y)) (raw v i)) := by
  let a := v (i/6)
  let t := byYIndex y
  let u := Burnside.delta (beta (byY y)) a
  have ha : a ∈ L G (k+2) := h.hv _
  have hu : u ∈ L G (k+3) := fixed_mem (beta_fixed _ (k+1)) ha
  have D := h.delta y (i/6)
  have main := D.app h.hw (letter i)
  have ea : beta (byY y) a = a*u := by simp [u,Burnside.delta]
  change Represents _ _ _ ((bracket a (x (letter i)))⁻¹ *
    beta (byY y) (bracket a (x (letter i))))
  rw [br_map,ea]
  have bx : beta (byY y) (x (letter i)) =
      if letter i = 0 then x (letter i)*byY y^2 else x (letter i) := by simp [beta]
  rw [bx]
  by_cases ee : letter i = 0
  · rw [if_pos ee,ee]
    simp only [Layer.diff,ee,if_true]
    rw [ee] at main
    have A := h.M (col (i/6) t)
    have B := h.M (col (i/6) 0)
    rw [raw_col] at A B
    have U := ((A.mul h.hw D).mul h.hw B)
    have N := h.internal t _ U
    have Z := (A.mul h.hw N).app h.hw t
    apply (main.mul h.hw.raw Z).change
    rw [diff_changed (law 6) ha hu]
    have J {a b : G} (ha : a ∈ L G (k+3)) (hb : b ∈ L G (k+3)) := 
      (brOp (k+2) (byY y)).mul ha hb
    have R {a b : G} (ha : a ∈ L G (k+4)) (hb : b ∈ L G (k+4)) :=
      J (down ha (by omega)) (down hb (by omega))
    have s1 := next_mem ha (byY y)
    have s2 := next_mem ha (x 0)
    have ss := (L G (k+3)).mul_mem ((L G _).mul_mem s1 hu) s2
    have H1 := J ((L G _).mul_mem s1 hu) s2
    have H2 := J s1 hu
    change q (k+6) (bracket u (x 0) *
      bracket (bracket a (byY y) * bracket (bracket a (byY y) * u * bracket a (x 0))
        (byY y)) (byY y)) = _
    have pre := J s1 (down (next_mem ss (byY y)) (by omega))
    have split := q_br_left (k:=k+6)
      (H1.trans (by rw [H2,←map_mul,←map_mul] : _ = q (k+6) (_ * _ * _))) (all_zero (byY y)) (by omega)
    rw [map_mul,pre,split]
    have A1 := next_mem s1 (byY y)
    have B1 := next_mem hu (byY y)
    have C1 := next_mem s2 (byY y)
    rw [R ((L G _).mul_mem A1 B1) C1, R A1 B1]
    simp only [map_mul]
    have dc := next_mem hu (x 0)
    have comm {g g' : G} (hg : g ∈ L G (k+4)) (hg' : g' ∈ L G (k+4)) :=
      q_comm (k:=k+6) hg hg' (by omega)
    have A2 := down (next_mem A1 (byY y)) (show k+4 ≤ k+5 by omega)
    have B2 := down (next_mem B1 (byY y)) (show k+4 ≤ k+5 by omega)
    have C2 := down (next_mem C1 (byY y)) (show k+4 ≤ k+5 by omega)
    simp only [mul_assoc]
    rw [(comm dc A1).left_comm,(comm dc A2).left_comm,(comm dc B2).left_comm,
        (comm dc C2).eq,(comm A1 A2).left_comm,(comm B2 C2).left_comm]
  · rw [if_neg ee]
    simp only [Layer.diff,if_neg ee]
    exact main.change (diff_fixed ha hu _ (by omega)).symm

end Burnside.High
