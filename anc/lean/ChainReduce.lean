import ChainRead

/-! If the designated hidden candidate is zero, every fully invisible lift evaluates to zero. This is valid also for repeated slots outside the distinguished pairs. -/
namespace Br4.Fold
open LV Forms
noncomputable section
variable {I A C : Type} [Group A] [AddCommGroup C] [Module F C]
variable {l w s t : List I} {x y z : I} {v : V I} {a : A} {f : I → Slot A} {u : Slot A}
variable (e : Burnside.ExpFour A) (G : Reading A C)
set_option maxHeartbeats 1100000

variable {p : Blocks I} {K : List A} {L : List (Slot A)} {g : I → Slot A}

lemma narrow_pairs (e : Burnside.ExpFour A) (G : Reading A C)
    (d : (wide p l).Nodup) (m : (narrow p l).map g=twins K++L)
    (n : K.length=p.length) (b : 4≤l.length+2*p.length) [DecidableEq I] :
    Cancels (read e G u g) (pairs p) l := by
  have nd : (pack (pairs p) l).Nodup := d.sublist (wide_sub p l)
  have h : ∀ x y, (x,y) ∈ pairs p → ∃ a, g x=square a ∧ g y=letter a := by
    clear d b
    induction p generalizing K with
    | nil => simp [pairs]
    | cons i p ih =>
      rcases i with ⟨i,j,k⟩
      cases K with
      | nil => simp at n
      | cons a K =>
        rw [narrow_cons,List.map_cons,List.map_cons,twins,List.cons_append,List.cons_append,
          List.cons.injEq,List.cons.injEq] at m
        intro x y q
        rcases List.mem_cons.mp q with h|h
        · cases h;exact ⟨a,m.1,m.2.1⟩
        exact ih m.2.2 (by simpa using n) nd.tail.tail _ _ h
  intro x y q
  obtain ⟨a,r,t⟩ := h _ _ q
  have z := pack_pair nd q
  exact ⟨z,sup_le (kills_rel e G _ _ nd)
    (sup_le (triple_swap e G z r t (by rw [pack_len,pairs,List.length_map];exact b))
      (le_trans le_sup_left (triple_adj e G u r t _)))⟩

variable [DecidableEq I]

theorem vanishing (d : (wide p l).Nodup) (s : Same f p)
    (b : 4≤l.length+2*p.length) (h : names f p=a::K)
    (t : hval e G a (u::(K.map square++((a::K).map letter++l.map f)))=0)
    (r : ∀ v ∈ words (narrow p l), read e G u f (unfoldAll p v)=read e G u g v) :
    Vanishes (read e G u g) p l := by
  intro v m z
  rw [←r _ m]
  have n := (chain_mem d m).1
  rw [←all_difference d] at z
  have q := wide_layout p l
  rw [words_perm q] at n
  rw [Q_perm q] at z
  have nd := q.nodup_iff.mp d
  cases p with
  | nil => simp [names] at h
  | cons i p =>
    rcases i with ⟨x,y,z'⟩
    obtain ⟨b',g₁,g₂,g₃⟩ := s.first
    rw [show names f ((x,y,z')::p)=b'::names f p from by simp [names,g₁,letter],
      List.cons.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    let L := extras ((x,y,z')::p)++l
    have group : TwoNew x y (pack (copies p) L) := ⟨nd⟩
    have big : 3≤(copies p).length+L.length := by
      simp only [L,List.length_append,extras,copies,List.length_map,List.length_cons] at b ⊢
      omega
    have k := many e G u (μ:=fun i => (f i).val) group g₁ g₂ s.tail.copies big n z
    have e₁ := s.extras
    rw [show names f ((x,y,z')::p)=b'::names f p from by simp [names,g₁,letter]] at e₁
    have e₂ : L.map f = (b'::names f p).map letter++l.map f := by rw [←e₁,←List.map_append]
    rw [names_copies,e₂,t] at k
    exact k.elim id id

end
end Br4.Fold
