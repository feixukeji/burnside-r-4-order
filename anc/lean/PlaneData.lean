import SpreadShuffles

/-! The line and alternating plane in Section 3. The four states
are the zero vector, v and the two vectors p,t of the plane. -/
namespace Br4.Plane
inductive Tone
  | zero | axis | p | t
  deriving DecidableEq, Inhabited, Repr
open Tone
abbrev W := List Tone
abbrev F := Scalar.F
def bracket : Tone → Tone → Tone
  | zero,_ | _,zero | axis,axis | p,p | t,t => zero
  | axis,y => y
  | x,axis => x
  | _,_ => axis

def dot : Tone → Tone → F
  | axis,axis | p,t | t,p => 1
  | _,_ => 0

def comb (x y : Tone) (w : W) := dot (w.foldl bracket x) y
def law (x y : Tone) (w : W) := Scalar.spread w (Scalar.onto (comb x y))
def alive := [axis,p,t]

def shortCheck : Bool := alive.all fun x => alive.all fun y => alive.all fun a =>
    alive.all fun b => alive.all fun c => alive.all fun d => alive.all fun e =>
    law x y [] == 0 && law x y [a] == 0 && law x y [a,b] == 0 &&
    law x y [a,b,c] == 0 && law x y [a,b,c,d] == 0 &&
    law x y [a,b,c,d,e] == (if (x::y::[a,b,c,d,e]).Perm [axis,p,p,p,t,t,t] then 1 else 0)

end Br4.Plane
