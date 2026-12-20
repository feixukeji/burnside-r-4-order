import FrontSplit

/-! Three-index blocks. The narrow list has the square and the single input, while the wide list has three distinct occurrences. -/
namespace Br4.LV
open Submodule Triples
noncomputable section
variable {I : Type} [DecidableEq I] {l w s t : List I} {x y z : I} {v : V I}
set_option maxHeartbeats 1100000

abbrev Blocks (I : Type) := List (I × I × I)
def pairs (p : Blocks I) := p.map fun (a,_,c) => (a,c)
def copies (p : Blocks I) := p.map fun (a,b,_) => (a,b)
def extras (p : Blocks I) := p.map fun (_,_,c) => c
def narrow (p : Blocks I) (l : List I) := pack (pairs p) l
def wide (p : Blocks I) (l : List I) := (p.flatMap fun (a,b,c) => [a,b,c])++l
def smallList (p : Blocks I) (l : List I) := (p.flatMap fun (a,_,c) => [a,c])++l

variable {p : Blocks I} {a b c : I}
omit [DecidableEq I] in
lemma wide_cons (p : Blocks I) (a b c : I) (l : List I) :
    wide ((a,b,c)::p) l=a::b::c::wide p l := rfl
omit [DecidableEq I] in
lemma narrow_cons (p : Blocks I) (a b c : I) (l : List I) :
    narrow ((a,b,c)::p) l=a::c::narrow p l := rfl

omit [DecidableEq I] in
lemma narrow_layout (p : Blocks I) (l : List I) : narrow p l=smallList p l := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    rcases i with ⟨a,b,c⟩
    rw [narrow_cons,ih];rfl
omit [DecidableEq I] in
lemma wide_layout (p : Blocks I) (l : List I) : (wide p l).Perm (pack (copies p) (extras p++l)) := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    rcases i with ⟨a,b,c⟩
    exact (((ih.cons c).trans (pack_before (copies p) c _)).cons b).cons a

omit [DecidableEq I] in
lemma wide_len (p : Blocks I) (l : List I) : (wide p l).length=l.length+3*p.length := by
  rw [(wide_layout p l).length_eq,pack_len,extras,copies,List.length_append,List.length_map,List.length_map]
  omega

omit [DecidableEq I] in
lemma narrow_len (p : Blocks I) (l : List I) : (narrow p l).length=l.length+2*p.length := by
  simp only [narrow,pack_len,pairs,List.length_map]

omit [DecidableEq I] in
lemma wide_sub (p : Blocks I) (l : List I) : (narrow p l).Sublist (wide p l) := by
  induction p with
  | nil => exact List.Sublist.refl _
  | cons i p ih =>
    rcases i with ⟨a,b,c⟩
    exact ((ih.cons₂ c).cons b).cons₂ a

omit [DecidableEq I] in
lemma wide_third (h : (wide ((a,b,c)::p) l).Nodup) :
    Third a b c (a::c::wide p l) := by
  have n := (List.Perm.swap _ _ _).nodup_iff.mpr h
  have d := List.nodup_cons.mp (show (b::a::c::wide p l).Nodup from n)
  have z : TwoNew a c (wide p l) := ⟨d.2⟩
  exact ⟨⟨d.2,List.mem_cons_self,d.1⟩,z.pair⟩

omit [DecidableEq I] in
lemma remote_copies (h : (wide ((a,b,c)::p) l).Nodup) (m : (x,y)∈copies p) :
    Remote x y a b ∧ Remote x y a c := by
  have d := wide_third h
  have o : TwoNew a b (c::wide p l) := ⟨h⟩
  have nd := (wide_layout p l).nodup_iff.mp o.nd.tail
  have k := (pack_pair nd m).order (wide_layout p l)
  have g := (show TwoNew a c (wide p l) from ⟨d.ins.nd⟩).remote_pair k
  have r := o.remote_pair ⟨o.nd,List.mem_cons_of_mem _ k.left,List.mem_cons_of_mem _ k.right,k.ne⟩
  exact ⟨r.transpose,g.transpose⟩

end
end Br4.LV
