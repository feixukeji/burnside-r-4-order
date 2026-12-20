import AllPairs

/-! Pairing up all triples after the ordinary merges gives an upper bound independent of their number. -/
namespace Br4.Fold
open LV Forms
noncomputable section
variable {I A C : Type} [Group A] [AddCommGroup C] [Module F C]
variable {l w s t : List I} {x y z : I} {v : V I} {a : A} {f : I → Slot A} {u : Slot A}
variable (e : Burnside.ExpFour A) (G : Reading A C)
set_option maxHeartbeats 1100000

def twins : List A → List (Slot A)
  | [] => []
  | a::t => square a::letter a::twins t

lemma twins_length (t : List A) : (twins t).length=t.length*2 := by
  induction t with
  | nil => rfl
  | cons a t ih => simp [twins,ih];omega

lemma tag_twins {T : List A} {L : List (Slot A)}
    (k : l.map f=twins T++L) :
    ∃ p r, l=pack p r ∧ r.map f=L ∧ p.length=T.length ∧
      ∀ x y, (x,y)∈p → ∃ a, f x=square a ∧ f y=letter a := by
  induction T generalizing l with
  | nil => exact ⟨[],l,rfl,k,rfl,by simp⟩
  | cons a T ih =>
    rw [twins,List.cons_append,List.cons_append] at k
    obtain ⟨x,t,rfl,m,b⟩ := List.map_eq_cons_iff.mp k
    obtain ⟨y,l,rfl,n,c⟩ := List.map_eq_cons_iff.mp b
    obtain ⟨p,r,rfl,g,h,d⟩ := ih c
    refine ⟨(x,y)::p,r,rfl,g,by simp [h],?_⟩
    intro i j q
    rcases List.mem_cons.mp q with e|e
    · cases e;exact ⟨a,m,n⟩
    exact d _ _ e

theorem twins_bound (u : Slot A) (T : List A) (L : List (Slot A))
    (ne : T≠[]) (big : 4≤T.length*2+L.length) :
    Module.finrank F ↥(family e G (u::(twins T++L))) ≤ capacity (L.length+1) := by
  let W := twins T++L
  have t := List.map_get_finRange W
  obtain ⟨p,r,k,m,n,v⟩ := tag_twins (T:=T) (L:=L) t
  have nd := List.nodup_finRange W.length
  have len : 4≤(List.finRange W.length).length := by simpa [W,twins_length]
  generalize h : W.get = f at t m v
  change Module.finrank F ↥(family e G (u::W)) ≤ _
  rw [←t,family_image,k]
  rw [k] at len nd
  have d : Cancels (read e G u f) p r := by
    intro x y h
    obtain ⟨a,m,n⟩ := v x y h
    have b := pack_pair nd h
    exact ⟨b,sup_le (kills_rel e G u f nd) (sup_le (triple_swap e G b m n len)
      (le_trans le_sup_left (triple_adj e G u m n _)))⟩
  have rlen := congrArg List.length m
  rw [List.length_map] at rlen
  rw [←rlen]
  exact d.bound (by intro j;rw [j] at n;exact ne (List.length_eq_zero_iff.mp n.symm))

end
end Br4.Fold
