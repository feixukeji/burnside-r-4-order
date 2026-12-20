import TwoSmallest

/-! In the full cubic whose first two entries are x,y, the part
starting at x and ending at y has odd size. -/
namespace Br4.Compare
open LV Scalar
noncomputable section
variable {I : Type} [DecidableEq I] {a b c w : List I} {x y : I}
set_option maxHeartbeats 1100000

lemma onto_direct (x y : I) (a b c : List I) :
    onto (directed x y) a b c =
      if a.head?=some x ∧ b≠[] ∧ c.getLast?=some y then 1 else 0 := by
  cases a with
  | nil => simp [onto]
  | cons d a =>
    by_cases g : b=[]
    · simp [onto,g]
    by_cases h : c=[]
    · simp [onto,h]
    obtain ⟨r,z,rfl⟩ : ∃ r z, c=r++[z] := ⟨_,_,(List.dropLast_append_getLast h).symm⟩
    rw [onto,if_neg (by simp [g]),←List.append_assoc,directed,List.getLast?_append,
      List.getLast?_append]
    simp [g]

lemma directed_start (h : TwoNew x y w) (p : (a++b++c).Perm w) :
    branch y (branch x (onto (directed x y))) a b c =
    if b≠[] ∧ c=[] then 1 else 0 := by
  have ax : a.head?≠some x := fun e => h.fresh.left (p.mem_iff.mp
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_head? e))))
  have cy : y∉c := fun m => h.fresh.right (p.mem_iff.mp (List.mem_append_right _ m))
  have cy' : c.getLast?≠some y := fun e => cy (List.mem_of_getLast? e)
  have xc : (x::c).getLast?≠some y := fun e => by
    have m := List.mem_of_getLast? e
    simp [h.pair.ne.symm,cy] at m
  have yc : (y::c).getLast?=some y ↔ c=[] := by
    induction c using List.reverseRecOn with
    | nil => simp
    | append_singleton c i _ =>
      have z : i≠y := fun e => cy (by simp [e])
      rw [←List.cons_append,List.getLast?_append]
      simp [z]
  simp only [branch,onto_direct,ax,cy',xc,yc,List.head?_cons,Option.some.injEq,h.pair.ne.symm]
  simp

def flag (I : Type) [DecidableEq I] : Scalar.Test I :=
  fun _ b c => if b=[] ∧ c=[] then 1 else 0

lemma flag_eq (i : I) : branch i (flag I) = flag I := by
  funext a b c;simp [flag,branch]

lemma flag_once (w : List I) : spread w (flag I) = 1 := by
  induction w with
  | nil => simp [spread,flag]
  | cons a w ih => rw [spread,flag_eq,ih]

lemma flagged (ne : w≠[]) : spread w (fun _ b c => if b≠[] ∧ c=[] then 1 else 0)=1 := by
  obtain ⟨i,s,rfl⟩ := List.exists_cons_of_ne_nil ne
  have k : branch i (fun _ b c => if b≠[] ∧ c=[] then 1 else 0)=flag I := by
    funext a b c
    by_cases h : b=[]
    · simp [branch,flag,h]
    simp only [branch,flag]
    split_ifs <;> first | rfl | decide | tauto
  rw [spread,k,flag_once]

theorem direct_cube (h : TwoNew x y w) (ne : w≠[]) :
    direct x y (cubic (x::y::w))=1 := by
  rw [read_cubic _ h.clean]
  simp only [direct_read]
  rw [spread,spread]
  exact (spread_congr _ _ _ (fun _ _ _ p => directed_start h p)).trans (flagged ne)

end
end Br4.Compare
