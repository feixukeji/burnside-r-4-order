import ChainReduce

/-! The end contribution drops out when the distinguished value is killed. This gives the sharp bound in odd terminal arity. -/
namespace Br4.Fold
open LV Forms
noncomputable section
variable {I A C : Type} [Group A] [AddCommGroup C] [Module F C]
variable {l w s t : List I} {x y z : I} {v : V I} {a : A} {f : I → Slot A} {u : Slot A}
variable (e : Burnside.ExpFour A) (G : Reading A C)
set_option maxHeartbeats 1100000

open Module Submodule
variable {L : List (Slot A)}

lemma through_Q {W : Submodule F C} {t : V I →ₗ[F] C} [DecidableEq I]
    (d : l.Nodup) (n : 1≤l.length) (m : W ≤ (words l).map t) (k : Q l ≤ LinearMap.ker t) :
    finrank F W ≤ Br4.b (l.length+1) := by
  have b := rank_null (words l) t
  have r := rank_sub l
  rw [exact_image d n] at r
  have z := finrank_mono (le_inf (Q_sub _) k)
  have q := finrank_mono m
  omega

theorem modulo_last (a : A) (u : Slot A) (h : 3≤L.length) (even : (u::L).length%2=0)
    (k : hval e G a (u::L)=0) :
    finrank F ↥(family e G (u::letter a::letter a::L)) ≤ Br4.b (L.length+2) := by
  classical
  have e₀ := line_spec e G a (L:=u::L) (by simp;omega) even
  rw [k] at e₀
  obtain ⟨I,x,y,l,f,p,q,g,rfl⟩ := tag_pair (letter a) (letter a) L
  obtain ⟨v,m,c,_,d⟩ := e₀.put p g q (.refl _)
  have r : (y::x::l).map f=letter a::letter a::l.map f := by simp [q,g]
  have b : 4≤(x::l).length := by simp at h ⊢;omega
  rw [←r,family_image,List.length_map]
  refine through_Q (t:=(read e G u f).comp (j x y)) p.insert.nd (by simp) ?_
    (fun _ k => by rw [LinearMap.mem_ker,LinearMap.comp_apply];exact join_hidden e G u p.insert g q b k)
  rintro _ ⟨w,mw,rfl⟩
  obtain ⟨v',t',b'⟩ := shift e G (u:=u) p.insert g q (by omega) mw
    ((words_perm (List.Perm.swap y x l)).le m) c
  rw [d,smul_zero,zero_add] at b'
  exact ⟨_,t',b'.symm⟩

theorem modulo_twins (a : A) (K : List A) (u : Slot A)
    (big : 4≤L.length+2*(a::K).length) (even : L.length%2=0)
    (z : hval e G a (u::(K.map square++((a::K).map letter++L)))=0) :
    finrank F ↥(family e G (u::(twins (a::K)++L))) ≤ Br4.b (L.length+1) := by
  classical
  obtain ⟨I,p,l,f,d,rfl,h,r⟩ := tag_blocks (a::K) L
  obtain ⟨g,t,b⟩ := read_all e G u d h
  have n := names_len f p
  rw [r] at t n
  have len : 4≤l.length+2*p.length := by rwa [List.length_map,n] at big
  have m := vanishing e G d h len r z b
  rw [←t,family_image,List.length_map]
  have ne : p≠[] := by intro k;rw [k] at n;contradiction
  have k := narrow_pairs e G (u:=u) d t n len
  exact m.rank d k (by omega) ne (by simpa using even)

end
end Br4.Fold
