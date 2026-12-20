import Laws

namespace Br4.Star
open Burnside Br4.Laws

/-- The symbols 0,1,2,3 denote c,b,l,u respectively. -/
def correction : List (Letter × List Letter) :=
  [(1,[0,3,0,2,3]), (2,[0,1,3,2,0]), (2,[0,2,1,3,0]), (2,[1,3,2,1,0]),
   (3,[0,1,2,0,3]), (3,[0,2,1,1,3]), (3,[1,0,2,2,1]), (3,[2,3,1,1,0])]

def edgeProduct :=
  triple 2 1 0 [3] ++ triple 3 1 0 [2] ++ correction.flatMap (fun z => chain z.1 z.2)

def edgeCheck := Laws.acceptsFor 150000000 PC.input.1 6 edgeProduct

end Br4.Star
