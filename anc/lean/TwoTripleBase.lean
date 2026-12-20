import TraceColor

/-! With no unpaired actors the surviving alternating word on two pairs has zero path polarization, for every input and output color. -/
namespace Br4.LV
open Submodule Triples
noncomputable section
variable {I : Type} [DecidableEq I] {l w s t : List I} {x y z : I} {v : V I}
set_option maxHeartbeats 1100000

open Plane
variable {a b c d e f : I}

lemma sweep_crossed (h : [a,b,c,d,e,f].Nodup) (r o : Tone) (g : I → Tone) :
    see r o g (complete a b c (complete d e f (wt [a,d,c,f])))=0 := by
  have x := wide_third (a:=a) (b:=b) (c:=c) (p:=[(d,e,f)]) (l:=[]) h
  have n : [e,a,c,d,f].Nodup := (List.perm_middle (a:=e) (l₁:=[a,c,d]) (l₂:=[f])).nodup_iff.mp
    x.ins.nd
  have y : Third d e f [a,c,d,f] :=
    ⟨⟨n.tail,by simp,(List.nodup_cons.mp n).1⟩,⟨n.tail,by simp,by simp,by
      simp only [List.nodup_cons,List.mem_cons,not_or] at n;tauto⟩⟩
  have q : [a,d,c,f].Perm [a,c,d,f] := (List.Perm.swap _ _ _).cons _
  have p := (words_perm (List.perm_middle (a:=e) (l₁:=[a,c,d]) (l₂:=[f]))).ge (y.all_words (atom q))
  have all : see r o g (complete a b c (complete d e f (wt [a,d,c,f]))) =
      dot (bracket (g a) (g b)) (g c) *
        sweep (fun i j => dot (bracket (g d) (g e)) (g f) *
          sweep (fun k m => comb r o [i,k,j,m])) := by
    rw [x.sweep_color p]
    congr 2
    funext i j
    rw [y.sweep_color (atom q)]
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,not_or,and_true] at h
    rcases h with ⟨⟨_,_,ad,ae,af⟩,_,⟨cd,ce,cf⟩,⟨_,df⟩,_⟩
    simp [sweep,see_wt,insertColors,ad,Ne.symm ad,Ne.symm ae,af,Ne.symm af,cd,Ne.symm cd,Ne.symm ce,cf,
      Ne.symm cf,Ne.symm df,x.both.ne.symm]
  rw [all,sweep_scale,crossed_zero];simp

theorem two_triples (h : [a,b,c,d,e,f].Nodup) :
    sumAll [(a,b,c),(d,e,f)] (wt [a,d,c,f]) ∈ Q [a,b,c,d,e,f] := by
  have q : [a,d,c,f].Perm [a,c,d,f] := (List.Perm.swap _ _ _).cons _
  have m := (chain_mem (p:=[(a,b,c),(d,e,f)]) (l:=[]) h (atom q)).2
  refine mem_Q.mpr ⟨m,?_⟩
  intro P _
  rw [listen_total]
  apply Finset.sum_eq_zero
  intro i _
  rw [paint,sumAll,LinearMap.comp_apply,sumAll,LinearMap.comp_apply,sumAll,
    LinearMap.id_apply,sweep_crossed h]

end
end Br4.LV
