import StrongData
import StarInsertion
import EngelLink

namespace Br4.Eight
open Burnside Burnside.Binary
attribute [local irreducible] number words hashIndex echelon folded
set_option maxHeartbeats 1300000
abbrev G7 := B 7
abbrev Q8 := G7 ⧸ L G7 8
def v (j : Fin 7) (i : Fin 8) := x (identify j i)
def readWord (j : Fin 7) (w : W) := q 8 (Marks.act (v j) (v j 7) w)
def product (j : Fin 7) (l : Row) := (l.map (readWord j)).prod

lemma companion (j : Fin 7) : v j 1 = v j 0 := by
  have p : identify j 1 = identify j 0 := symmetric j 0
  exact congrArg x p

variable {A : Type*} [Group A]
lemma jac (lawA : ExpFour A) {i : ℕ} {u : A} (hu : u ∈ L A i) (d e : A) (tail : List A)
    (h : i+3+tail.length = 8) :
    q 8 (Star.append (bracket u (bracket d e)) tail) =
    q 8 (Star.append (bracket (bracket u d) e) tail) *
    q 8 (Star.append (bracket (bracket u e) d) tail) := by
  have z := Marks.jacobi_tail lawA hu (all_zero d) (all_zero e) id tail
  rw [Nat.add_zero,Nat.add_zero,h] at z
  exact z

lemma tailCase (lawA : ExpFour A) (r a b c d e l : A) :
    q 8 (bracket (bracket (bracket (bracket (bracket (bracket (bracket r a) b) c) d) l) l) e) *
    q 8 (bracket (bracket (bracket (bracket (bracket (bracket (bracket r a) b) d) c) l) l) e) *
    q 8 (bracket (bracket (bracket (bracket (bracket (bracket (bracket r a) b) l) c) d) l) e) *
    q 8 (bracket (bracket (bracket (bracket (bracket (bracket (bracket r a) b) l) d) c) l) e) *
    q 8 (bracket (bracket (bracket (bracket (bracket (bracket (bracket r a) b) l) l) c) d) e) *
    q 8 (bracket (bracket (bracket (bracket (bracket (bracket (bracket r a) b) l) l) d) c) e) = 1 := by
  let P := bracket (bracket r a) b
  have hP : P ∈ L A 2 := next_mem (br_base _ _) _
  let u := l
  have h := Star.insertion_with_tail lawA (all_zero r) a b u
    c d [e]
  dsimp only at h
  have k := q_kill.mpr (down h (by decide : 8 ≤ 9))
  rw [map_mul,map_mul] at k
  have z := jac lawA hP c d [u,u,e] rfl
  have y := jac lawA (next_mem hP u) c d [u,e] rfl
  have x := jac lawA (next_mem (next_mem hP u) u) c d [e] rfl
  change q 8 (Star.append (bracket P (bracket c d)) [u,u,e]) *
    q 8 (Star.append (bracket (bracket P u) (bracket c d)) [u,e]) *
    q 8 (Star.append (bracket (bracket (bracket P u) u) (bracket c d)) [e]) = 1 at k
  rw [z,y,x] at k
  simp only [Star.append,List.foldl_cons,List.foldl_nil] at k
  simp only [mul_assoc] at k ⊢
  exact k

lemma endCase (lawA : ExpFour A) (r a b c d e l : A) :
    q 8 (bracket (bracket (bracket (bracket (bracket (bracket (bracket r a) b) c) d) e) l) l) *
    q 8 (bracket (bracket (bracket (bracket (bracket (bracket (bracket r a) b) c) e) d) l) l) *
    q 8 (bracket (bracket (bracket (bracket (bracket (bracket (bracket r a) b) c) l) d) e) l) *
    q 8 (bracket (bracket (bracket (bracket (bracket (bracket (bracket r a) b) c) l) e) d) l) *
    q 8 (bracket (bracket (bracket (bracket (bracket (bracket (bracket r a) b) c) l) l) d) e) *
    q 8 (bracket (bracket (bracket (bracket (bracket (bracket (bracket r a) b) c) l) l) e) d) = 1 := by
  let R := bracket r a
  let P := bracket (bracket R b) c
  have hA : R ∈ L A 1 := br_base _ _
  have hP : P ∈ L A 3 := next_mem (next_mem hA _) _
  let u := l
  have h := Star.insertion lawA hA b c u d e
  have k := q_kill.mpr (down h (by decide : 8 ≤ 8+1))
  rw [Star.expression,map_mul,map_mul] at k
  have z := jac lawA hP d e [u,u] rfl
  have y := jac lawA (next_mem hP u) d e [u] rfl
  have x := jac lawA (next_mem (next_mem hP u) u) d e [] rfl
  change q 8 (Star.append (bracket P (bracket d e)) [u,u]) *
    q 8 (Star.append (bracket (bracket P u) (bracket d e)) [u]) *
    q 8 (Star.append (bracket (bracket (bracket P u) u) (bracket d e)) []) = 1 at k
  rw [z,y,x] at k
  simp only [Star.append,List.foldl_cons,List.foldl_nil] at k
  simp only [mul_assoc] at k ⊢
  exact k

lemma tail_zero (j : Fin 7) (a b c d e : Fin 8) :
    product j (bracketTail a b c d e) = 1 := by
  have k := tailCase (law 7) (v j 7) (v j a) (v j b) (v j c) (v j d) (v j e) (v j 0)
  simp only [product,bracketTail,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,readWord,Marks.act,List.foldl_cons,List.foldl_nil,companion]
  simp only [mul_assoc] at k
  exact k

lemma end_zero (j : Fin 7) (a b c d e : Fin 8) :
    product j (bracketEnd a b c d e) = 1 := by
  have k := endCase (law 7) (v j 7) (v j a) (v j b) (v j c) (v j d) (v j e) (v j 0)
  simp only [product,bracketEnd,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,readWord,Marks.act,List.foldl_cons,List.foldl_nil,companion]
  simp only [mul_assoc] at k
  exact k

end Br4.Eight
