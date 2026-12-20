import TripleDetector

/-! An alternating two-pair word has value one at top weight. Inserting the remaining pairs around its first actor preserves the value. -/
namespace Br4.NextMark
open Burnside Forms Plane
noncomputable section
variable {I : Type} {r i : ℕ} [DecidableEq I] {x y z : I} {w t s : List I}
set_option maxHeartbeats 1100000

open LV Plane.Tone
variable {p : List (I×I)} {a b c d : I}

lemma top_core (h : [a,b,c,d,z].Nodup) (f : I→Bool) (u : f a=true) (v : f c=true) :
    normal f [(a,b),(c,d)] [a,d,z,c,b] (solo z)=1 := by
  simp only [List.nodup_cons,List.mem_cons,not_or,List.not_mem_nil,not_false_eq_true,
    and_true,List.nodup_nil] at h
  rcases h with ⟨⟨ab,ac,ad,az⟩,⟨bc,bd,bz⟩,⟨cd,cz⟩,dz⟩
  simp only [normal,contractAll,summed,u,v,if_true,LV.sweep,List.flatMap_cons,List.flatMap_nil,
    patch,if_neg ac,if_neg ad,if_neg bc,if_neg bd,if_neg (Ne.symm az),if_neg (Ne.symm bz),
    if_neg (Ne.symm cd),if_neg (Ne.symm cz),if_neg (Ne.symm dz),solo,if_neg (Ne.symm ab),
    if_true,List.cons_append,List.nil_append]
  decide +kernel

theorem top_detect (f : I→Bool) (sq : ∀ a b, (a,b)∈p → f a=true)
    (nd : (pack p [z]).Nodup) (big : 2≤p.length) :
    ∃ (a b : I) (w : List I), (a::b::w).Perm (pack p [z]) ∧ a≠z ∧ b≠z ∧
      normal f p (a::b::w) (solo z)=1 := by
  induction p with
  | nil => contradiction
  | cons i p ih =>
    rcases i with ⟨x,y⟩
    have fresh : TwoNew x y (pack p [z]) := ⟨nd⟩
    have eq := sq x y List.mem_cons_self
    by_cases h : 2≤p.length
    · obtain ⟨a,b,r,q,n,m,u⟩ := ih
        (fun _ _ k => sq _ _ (List.mem_cons_of_mem _ k)) fresh.nd h
      have d := fresh.order q
      have outside (i j : I) (k : (i,j)∈p) := fresh.remote_pair (pack_pair fresh.nd k)
      have g : FirstTwo p a b (solo z) :=
        ⟨axis,by simp [solo,n],.inl ⟨axis,by simp [solo,m]⟩⟩
      have k := fresh.apart z (pack_mem _ List.mem_cons_self)
      exact ⟨a,x,b::y::r,(List.Perm.swap x a (b::y::r)).trans
        (((List.perm_middle (l₁:=[a,b])).cons x).trans ((q.cons y).cons x)),
        n,k.1.symm,(g.peel d outside f eq).trans u⟩
    have e : p.length=1 := by rw [List.length_cons] at big;omega
    obtain ⟨⟨a,b⟩,rfl⟩ := List.length_eq_one_iff.mp e
    have ne := (List.nodup_cons.mp nd).1
    have q : [x,b,z,a,y].Perm [x,y,a,b,z] := by
      apply List.Perm.cons
      exact (List.perm_middle (l₁:=[b,z,a])).trans
        ((List.perm_middle (l₁:=[b,z])).cons _)
    refine ⟨x,b,[z,a,y],q,?_,?_,top_core nd f eq (sq a b (by simp))⟩
    · exact fun e => ne (by simp [e,pack])
    exact fun e => (List.nodup_cons.mp nd.tail.tail.tail).1 (by simp [e,pack])

end
end Br4.NextMark
