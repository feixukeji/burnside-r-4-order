import PatchRun
import PatchWords
import EnlargedEnd

/-! Checking the hypotheses needed to use the three certificates.
The discarded words either repeat a squarefree mark, contain
the cube of an increment or have a forbidden adjacency. -/
namespace Br4.Patch
open Marks
noncomputable section
variable {I : Type} [DecidableEq I] {x y z a : I} {s l : List I}
variable {b : Tag → List I} {f : Marks.E I B} {m : W} {d : Bool}
set_option maxHeartbeats 1000000

structure Valid (b : Tag → List I) (f : Marks.E I B) (x y : I) (m : W) (d : Bool) : Prop where
  ex : b X=[x]
  ey : b Y=[y]
  simple : ∀ i ∈ m, ∃ a : I, b i=[a]
  ren : ∀ i, b (flip i)=(b i).map (Equiv.swap x y)
  sym : ∀ w, f.val (w.map (Equiv.swap x y))=f.val w
  adj : d=true → ∀ s t, f.val (s++x::y::t)=1

lemma Valid.symmetry (h : Valid b f x y m d) (w : W) : val b f (w.map flip) = val b f w :=
  flipped b f _ h.ren h.sym _

lemma Valid.invalid (h : Valid b f x y m d) (w : W) (k : discard m d w=true) :
    val b f w=0 := by
  simp only [discard,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at k
  rcases k with (k|⟨s,t,rfl⟩)|⟨rfl,(⟨s,t,rfl⟩|⟨s,t,rfl⟩)⟩
  · obtain ⟨i,hi,n⟩ := List.any_eq_true.mp k
    obtain ⟨u,e⟩ := h.simple i hi
    exact repeat_val b f e (of_decide_eq_true n)
  · exact val_nil b f _ _
  · exact val_xy b f h.ex h.ey (h.adj rfl) _ _
  · rw [←h.symmetry,List.map_append,List.map_append]
    exact val_xy b f h.ex h.ey (h.adj rfl) _ _

lemma Valid.verified (h : Valid b f x y m d) {c : List Cut} {v : Row}
    (ok : check m d c v=true) : (v.map (val b f)).sum=0 :=
  sound b f h.invalid h.symmetry ok

def code (x y z : I) (last w : List I) (i : Tag) :=
  if i=X then [x] else if i=Y then [y] else if i=Z then [z] else if i=T then last else w

lemma code_swap (e : z ≠ x) (g : z ≠ y) {last w : List I}
    (u : Block.Apart x y w) (v : Block.Apart x y last) (i : Tag) :
    code x y z last w (flip i) = (code x y z last w i).map (Equiv.swap x y) := by
  fin_cases i
  · exact u.fixed.symm
  · change [y]=[Equiv.swap x y x];simp
  · change [x]=[Equiv.swap x y y];simp
  · change [z]=[Equiv.swap x y z];rw [Equiv.swap_apply_of_ne_of_ne e g]
  · exact v.fixed.symm


/-- These are the only extra conditions on readings used in the
local identities. No restriction to one support is needed. -/
structure Policy (x y : I) (d : Bool) (f : Marks.E I B) : Prop where
  sym : ∀ w, f.val (w.map (Equiv.swap x y))=f.val w
  adj : d=true → ∀ s t, f.val (s++x::y::t)=1

lemma install (p : LV.Pair x y l) {g : LV.Test I} (r : LV.rel l ≤ LinearMap.ker g)
    (t : LV.S x y l ≤ LinearMap.ker g) (o : d=true → LV.adj x y l ≤ LinearMap.ker g) :
    Policy x y d (LV.reader p.nd r) := by
  refine ⟨fun v => congrArg Multiplicative.ofAdd (p.invariant t v),?_⟩
  · intro hd a c
    change Multiplicative.ofAdd (LV.trim l g _) = 1
    rw [LV.trim]
    split
    · rename_i k
      rw [LinearMap.mem_ker.mp (o hd (Submodule.subset_span (show ∃ u v,
        (u++x::y::v).Perm l ∧ LV.wt (a++x::y::c) = LV.wt (u++x::y::v) from ⟨a,c,k,rfl⟩))),
        ofAdd_zero]
    · rfl

lemma Policy.three (h : Policy x y d f) {w : List I}
    (e : z≠x) (g : z≠y) (u : Block.Apart x y w) :
    Valid (code x y z [] w) f x y [X,Y,Z] d := by
  refine ⟨rfl,rfl,?_,code_swap e g u (by simp [Block.Apart]),h.sym,h.adj⟩
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl
  · exact ⟨x,rfl⟩
  · exact ⟨y,rfl⟩
  · exact ⟨z,rfl⟩

lemma Policy.four (h : Policy x y d f) {w : List I}
    (e : z≠x) (g : z≠y) (u : Block.Apart x y w) (a : I) (ax : a≠x) (ay : a≠y) :
    Valid (code x y z [a] w) f x y [X,Y,Z,T] d := by
  refine ⟨rfl,rfl,?_,code_swap e g u (by simp [Block.Apart,ax,ay]),h.sym,h.adj⟩
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact ⟨x,rfl⟩
  · exact ⟨y,rfl⟩
  · exact ⟨z,rfl⟩
  · exact ⟨a,rfl⟩

lemma Policy.context (h : Policy x y d f) {s t : List I}
    (u : Block.Apart x y s) (v : Block.Apart x y t) :
    Policy x y d (Block.frame s t f) := by
  constructor
  · intro w
    have e := h.sym (s++w++t)
    rw [List.map_append,List.map_append,u.fixed,v.fixed] at e
    exact e
  · intro g a b
    change f.val (s++(a++x::y::b)++t)=1
    simpa only [List.append_assoc,List.cons_append] using h.adj g (s++a) (b++t)

end
end Br4.Patch
