import Burnside.High

/-! Generate only valid rows. Closure is allowed to stop early. -/
namespace Burnside.High
open Binary

@[noinline] def recall {n : Nat} (a : Array Vec) (i : Fin n) := a.getD i.val #[]

def memo {n : Nat} (f : Fin n → Vec) : Array Vec := Array.ofFn f

@[simp] lemma memo_eq {n : Nat} (f : Fin n → Vec) (i : Fin n) :
    recall (memo f) i = f i := by
  simp [memo,recall,Array.getD_eq_getD_getElem?]

@[noinline] def readOp (p : Vec × Vec × Vec) (op : Op) : Vec :=
  match op with | .cycle => p.1 | .delete => p.2.1 | .shear => p.2.2

def cached (f : Op → Vec) := (f .cycle, f .delete, f .shear)

@[simp] lemma cached_eq (f : Op → Vec) (op) : readOp (cached f) op = f op := by
  cases op <;> rfl

lemma get_tab_out {n i : Nat} (a : Nat → Nat) (hi : n ≤ i) :
    get (tab n a) i = 0 := get_out (by simpa using hi)

def Layer.images (s : Layer) (y : Y) := tab s.size (fun i => s.diff y (get s.names i))
def Layer.relations (s : Layer) (y : Y) (z : System) : System :=
  let retained := s.images y
  run s.M.size (fun i u => addRow u (s.diff y i ^^^ act (get retained) (get s.M i))) z

def Layer.maps (s : Layer) (op : Op) := tab (s.size*6) (s.trans op)
def closeRow (tables : Op → Vec) (i : Nat) (z : System) :=
  let r := get z.queue i
  let a := addRow z (act (get (tables .cycle)) r)
  let b := addRow a (act (get (tables .delete)) r)
  addRow b (act (get (tables .shear)) r)

def Layer.system (s : Layer) : System :=
  let init := s.relations 1 (s.relations 0 (empty (s.size*6)))
  run (s.size*6) (closeRow (readOp (cached s.maps))) init

variable {k : Nat} {s : Layer} {v w : Labels}

lemma Valid.images (h : Valid k s v w) (y : Y) (i : Nat) :
    Represents (k+6) (raw w) (get (s.images y) i) (Burnside.delta (beta (byY y)) (w i)) := by
  by_cases hi : i < s.size
  · rw [Layer.images,get_tab _ hi]
    apply (h.diff y _).change
    exact (diffOp (k+2) (byY y)).respects (h.hv.raw _) (h.lift i hi)
  · rw [Layer.images,get_tab_out _ (by omega),h.pad _ (by omega)]
    simp [Burnside.delta,Represents]

lemma Valid.relations (h : Valid k s v w) (y : Y)
    {z : System} (hz : Sound (Q (k+6) (raw w)) z) :
    Sound (Q (k+6) (raw w)) (s.relations y z) := by
  apply run_inv _ _ _ _ hz
  intro i _ a ha
  have b := binary h.hw.raw
  apply add_sound b ha
  have hh := (diffOp (k+2) (byY y)).push h.hw b (h.images y) (h.M i)
  have e : eval (Q (k+6) (raw w)) (s.diff y i) =
      eval (Q (k+6) (raw w)) (act (get (s.images y)) (get s.M i)) :=
    Eq.trans (h.diff y i) (Eq.symm hh)
  rw [eval_xor b,← e,←eval_xor b,Nat.xor_self,eval_zero]

lemma Valid.maps (h : Valid k s v w) (op : Op) (i : Nat) :
    Represents (k+6) (raw w) (get (s.maps op) i) (substOp op (raw w i)) := by
  by_cases hi : i < s.size*6
  · rw [Layer.maps,get_tab _ hi]
    exact h.trans _ _
  · rw [Layer.maps,get_tab_out _ (by omega),h.pad.raw _ (by omega)]
    simp [Represents]

lemma Valid.sound (h : Valid k s v w) :
    Sound (Q (k+6) (raw w)) s.system := by
  apply run_inv _ _ _ _ (h.relations _ (h.relations _ (empty_sound _ _)))
  intro i _ z hz
  have b := binary h.hw.raw
  have ok (op : Op) :
      eval (Q (k+6) (raw w)) (act (get (readOp (cached s.maps) op)) (get z.queue i)) = 1 := by
    rw [cached_eq]
    have e : Represents (k+6) (raw w) (get z.queue i) 1 := by
      rw [Represents,hz.2,map_one]
    simpa only [Represents,map_one] using
      (endOp (k+4) (k+6) (substOp op)).push h.hw.raw b (h.maps op) e
  exact add_sound b (add_sound b (add_sound b hz (ok .cycle)) (ok .delete)) (ok .shear)

end Burnside.High
