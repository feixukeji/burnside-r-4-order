import ReduceMany

/-! Independence of the distinguished double follows by splitting the second square and reducing the two independent differences in the other order. -/
namespace Br4.Fold
open LV Forms
noncomputable section
variable {I A C : Type} [Group A] [AddCommGroup C] [Module F C]
variable {l w s t : List I} {x y z : I} {v : V I} {a : A} {f : I → Slot A} {u : Slot A}
variable (e : Burnside.ExpFour A) (G : Reading A C)
set_option maxHeartbeats 1100000

variable {L : List (Slot A)} {b : A} {c : C}

lemma move_double (h : OneLine e G a (u::square b::L) c) (big : 2≤L.length) :
    c=0 ∨ c=hval e G b (u::square a::L) := by
  classical
  obtain ⟨I,i,k,w,f,t,q,r,o⟩ := tag_pair (letter b) (letter b) (letter a::letter a::L)
  obtain ⟨x,w,rfl,p,q₀⟩ := List.map_eq_cons_iff.mp o
  obtain ⟨y,l,rfl,n,rfl⟩ := List.map_eq_cons_iff.mp q₀
  have d : TwoNew x y l := ⟨t.nd⟩
  have z := t.remote_pair d.pair
  have o₁ : (x::y::i::l).Perm (i::x::y::l) := List.perm_middle (l₁:=[x,y])
  have p₁ : TwoNew x y (i::l) := ⟨o₁.nodup_iff.mpr t.insert.nd⟩
  let g := assign f i (square b)
  have l₁ : g x=letter a := by simp [g,assign,z.xa.symm,p]
  have l₂ : g y=letter a := by simp [g,assign,z.xb.symm,n]
  have l₃ : (i::l).map g = square b::l.map f := by
    rw [List.map_cons,show g i=square b from assign_self ..,assign_off _ _ _
      (show i∉l from fun e => t.fresh.left (by simp [e]))]
  obtain ⟨v,m,e₀,z₀,rfl⟩ := h.put p₁ l₁ l₂ (List.Perm.of_eq l₃)
  have h₁ := (words_perm o₁).le m
  have h₂ := (Q_perm o₁).le z₀
  have a₁ : (k::i::x::y::l).Perm (i::k::x::y::l) := .swap _ _ _
  have n₁ := (words_perm a₁).le (t.insert.j_mem h₁)
  have n₂ : differences [(x,y)] (diff i k (j i k v)) ∈ Q (i::k::x::y::l) := by
    rw [differences_cons,differences_nil,z.swap,z.join]
    exact (Q_perm a₁).le (t.insert.split_Q h₂)
  have ok : ∀ i j, (i,j)∈[(x,y)] → f i=letter ((fun _ : I => a) i) ∧ f j=letter a := by
    intro i j e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp e)
    exact ⟨p,n⟩
  have k₁ := many e G u (p:=[(x,y)]) (l:=l) (μ:=fun _ => a) t r q ok
    (by simp at big ⊢;omega) n₁ n₂
  rw [join_read e G u t.insert r q h₁] at k₁
  exact k₁

theorem exchange (a b : A) (h : 3≤L.length) (odd : L.length%2=1) :
    hval e G a (square b::L)=hval e G b (square a::L) := by
  cases L with
  | nil => contradiction
  | cons u L =>
    have big : 2≤L.length := by simp at h;omega
    have t := line_spec e G a (L:=square b::u::L) (by simp;omega) (by simp at odd ⊢;omega)
    have r := line_spec e G b (L:=square a::u::L) (by simp;omega) (by simp at odd ⊢;omega)
    have z := move_double e G (t.order (.swap _ _ _)) big
    have w := move_double e G (r.order (.swap _ _ _)) big
    rw [hval_perm e G b (List.Perm.swap (square a) u L) (by simp;omega)] at z
    rw [hval_perm e G a (List.Perm.swap (square b) u L) (by simp;omega)] at w
    exact z.elim (fun k => w.elim (fun m => k.trans m.symm) Eq.symm) id

end
end Br4.Fold
