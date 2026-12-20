import FoldEnds

/-! The two ways to correct an end coefficient without changing the value, using a third occurrence or a second ordinary pair. -/
namespace Br4.Fold
open LV Forms
noncomputable section
variable {I A C : Type} [Group A] [AddCommGroup C] [Module F C]
variable {l w s t : List I} {x y z : I} {v : V I} {a : A} {f : I → Slot A} {u : Slot A}
variable (e : Burnside.ExpFour A) (G : Reading A C)
set_option maxHeartbeats 1100000

variable [DecidableEq I]

def Correction (u : Slot A) (f : I → Slot A) (x y : I) (l : List I) :=
  ∃ v ∈ words l, ends x y v=1 ∧ read e G u f v=0

lemma third (u : Slot A) (p : TwoNew x y (z::l)) (eq : f y=f z) :
    Correction e G u f x y (y::x::z::l) := by
  let b := x::(z::l++[y])
  let c := x::y::(l++[z])
  have qb : b.Perm (y::x::z::l) :=
    ((List.perm_append_singleton y (z::l)).cons x).trans (.swap _ _ _)
  have qc : c.Perm (y::x::z::l) :=
    (((List.perm_append_singleton z l).cons y).cons x).trans (.swap _ _ _)
  have nd := p.insert.pair.nd
  have tb : ends x y (wt b)=1 :=
    ends_pair (w:=z::l) (qb.nodup_iff.mpr nd)
  have tc : ends x y (wt c)=0 :=
    ends_early (s:=[]) (t:=l++[z]) (qc.nodup_iff.mpr nd) (by simp)
  refine ⟨wt b + wt c,Submodule.add_mem _ (atom qb) (atom qc),?_,?_⟩
  · rw [map_add,tb,tc,add_zero]
  rw [map_add,read_wt,read_wt,LV.add_zero_iff]
  simp [b,c,eq]

lemma extra_strong (u : Slot A) {i j : I} (p : TwoNew x y (i::j::z::l))
    (a₁ : f i=letter a) (a₂ : f j=letter a) :
    ∃ v ∈ words (y::x::i::j::z::l), ends x y v=1 ∧ read e G u f v=0 ∧
      diff i j v ∈ rel (y::x::i::j::z::l) := by
  let r := z::l++[y]
  have o : r.Perm (y::z::l) := List.perm_append_singleton _ _
  have d := p.insert.pair.nd
  have nd : (x::r).Nodup := by
    refine (o.cons x).nodup_iff.mpr ?_
    exact (List.Perm.swap _ _ _).nodup_iff.mpr (by
      simp only [List.nodup_cons,List.mem_cons,not_or] at d ⊢;tauto)
  have ok : (i::j::x::r).Perm (y::x::i::j::z::l) := by
    apply ((o.cons x).cons j |>.cons i).trans
    exact (List.perm_middle (l₁:=[i,j,x])).trans
      ((List.perm_middle (l₁:=[i,j])).cons _)
  have m : z∈x::r := by simp [r]
  have left : z∉[x] := (lone (s:=[x]) (z:=z) (t:=l++[y]) nd).1
  have right := (lone (s:=[x]) (z:=z) (t:=l++[y]) nd).2
  let h : TwoNew i j (x::r) := ⟨ok.nodup_iff.mpr d⟩
  have g := h.modified_adj m (LV.word _)
  have k := h.pair.J_sub (le_sup_right (a:=S i j (i::j::x::r)) g)
  have b := sep_mem nd m i j (LV.word _)
  have n := (words _).add_mem k b
  rw [_root_.add_assoc,LV.two,add_zero,words_perm ok] at n
  refine ⟨_,n,?_,modified_at e G u (s:=[x]) (t:=l++[y]) (z:=z) a₁ a₂
    (by simp [r]) nd (.refl _),(rel_perm ok).le (h.modified_zero m (LV.word _))⟩
  change ends x y (LV.modify i j z (wt ([x]++z::(l++[y]))))=1
  rw [mod_at _ _ left right,map_add,map_add]
  have u₁ := sep_order i j (s:=[x]) (z:=z) (t:=l++[y]) (l:=x::r) (.refl _)
  have u₂ := ((List.Perm.cons i (.swap z j _)).append_left [x]).trans u₁
  have u₃ := ((List.Perm.swap i z _).append_left [x]).trans u₁
  erw [ends_pair (w:=i::z::j::l) (u₁.nodup_iff.mpr h.clean),
    ends_pair (w:=i::j::z::l) (u₂.nodup_iff.mpr h.clean),
    ends_pair (w:=z::i::j::l) (u₃.nodup_iff.mpr h.clean),LV.two,zero_add]

lemma extra (u : Slot A) {i j : I} (p : TwoNew x y (i::j::z::l))
    (a₁ : f i=letter a) (a₂ : f j=letter a) :
    Correction e G u f x y (y::x::i::j::z::l) := by
  obtain ⟨v,m,b,g,_⟩ := extra_strong e G u p a₁ a₂
  exact ⟨v,m,b,g⟩

end
end Br4.Fold
