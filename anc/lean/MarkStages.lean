import ResolvedReading

/-! Resolve disjoint double and triple occurrences successively. Each unresolved pair contributes two slot positions and a list of distinct marks. -/
namespace Br4.NextMark
open Burnside Forms Plane
noncomputable section
variable {I : Type} {r : ℕ}
set_option maxHeartbeats 1100000

inductive PairInput (r : ℕ)
  | twice (x y : Fin r)
  | thrice (x y z : Fin r)

abbrev Stages (I : Type) (r : ℕ) := List (I × I × PairInput r)

def indices (p : Stages I r) := p.map fun (a,b,_) => (a,b)

def PairInput.leaves : PairInput r → List (Fin r)
  | .twice x y => [x,y]
  | .thrice x y z => [x,y,z]
def inputMarks (p : Stages I r) := p.flatMap fun d => d.2.2.leaves

def PairInput.first : PairInput r → S r
  | .twice a b => letter (x a*x b)
  | .thrice a b c => square (tri a b c)
def PairInput.second : PairInput r → S r
  | .twice a b => letter (x a*x b)
  | .thrice a b c => letter (tri a b c)

def PairInput.run (g : Fin r → Tone) (R : Tone → Tone → F) : PairInput r → F
  | .twice x y => R (g x) (g y) + R (g y) (g x)
  | .thrice x y z => R (Plane.bracket (g x) (g y)) (g z) +
      R (Plane.bracket (g x) (g z)) (g y) + R (Plane.bracket (g y) (g z)) (g x)

def covered (f : I → List (Tile r)) (i : I) := (f i).flatMap Tile.marks
def slots (f : I → List (Tile r)) (i : I) := (f i).map Tile.slot
def shades (f : I → List (Tile r)) (g : Fin r → Tone) (i : I) := (f i).map (Tile.tone g)

variable [DecidableEq I] {x y z : I} {p : Stages I r} {w t : List I}
def patch {A : Type} (f : I → List A) (a b : I) (u v : A) (i : I) :=
  if i=a then [u] else if i=b then [v] else f i

@[simp] lemma patch_left {A : Type} (f : I → List A) (a b : I) (u v : A) :
    patch f a b u v a=[u] := if_pos rfl
@[simp] lemma patch_right {A : Type} (f : I → List A) (h : x≠y) (u v : A) :
    patch f x y u v y=[v] := by simp [patch,h.symm]
lemma patch_away {A : Type} (f : I → List A) (h : z≠x) (k : z≠y) (u v : A) :
    patch f x y u v z=f z := by simp [patch,h,k]

def enter : Stages I r → (I → Slots r) → I → Slots r
  | [], f => f
  | (x,y,d)::p, f => enter p (patch f x y d.first d.second)

abbrev Palette (I : Type) := I → List Tone
def vary (g : Fin r → Tone) : Stages I r → Palette I → (Palette I → F) → F
  | [], f, R => R f
  | (x,y,d)::p, f, R => d.run g (fun a b => vary g p (patch f x y a b) R)

def stageReading (g : Fin r → Tone) (out : Tone) (p : Stages I r) (w : List I) (f : Palette I) :=
  vary g p f fun h => played out (w.flatMap h)

lemma patch_slots (f : I → List (Tile r)) (x y : I) (u v : Tile r) :
    slots (patch f x y u v)=patch (slots f) x y u.slot v.slot := by
  funext i;simp only [slots,patch];split_ifs <;> rfl
lemma patch_shades (g : Fin r → Tone) (f : I → List (Tile r)) (x y : I) (u v : Tile r) :
    shades (patch f x y u v) g=patch (shades f g) x y (u.tone g) (v.tone g) := by
  funext i;simp only [shades,patch];split_ifs <;> rfl

end
end Br4.NextMark
