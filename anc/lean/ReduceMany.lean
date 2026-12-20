import ProductDiff

/-! The lift from the product of all double differences to a single prescribed last double. The remaining slots can already have non-unit weights. -/
namespace Br4.Fold
open LV Forms
noncomputable section
variable {I A C : Type} [Group A] [AddCommGroup C] [Module F C]
variable {l w s t : List I} {x y z : I} {v : V I} {a : A} {f : I → Slot A} {u : Slot A}
variable (e : Burnside.ExpFour A) (G : Reading A C)
set_option maxHeartbeats 1100000

variable [DecidableEq I] {p : List (I×I)} {μ : I → A}

def doubled (μ : I → A) (p : List (I×I)) :=
  p.map fun r => square (μ r.1)

theorem many (u : Slot A)
    (t : TwoNew x y (pack p l))
    (r : f x=letter a) (s : f y=letter a)
    (b : ∀ i j, (i,j)∈p → f i=letter (μ i) ∧ f j=letter (μ i))
    (len : 3≤p.length+l.length)
    (m : v ∈ words (x::y::pack p l))
    (d : differences p (diff x y v) ∈ Q (x::y::pack p l)) :
    read e G u f v=0 ∨
      read e G u f v=hval e G a (u::(doubled μ p++l.map f)) := by
  induction p generalizing f l v with
  | nil =>
    rw [differences_nil] at d
    have k := read_named e G t r s (u:=u) (.refl _) (by simp [pack];simp at len;exact len) m d
    rw [k]
    rcases LV.cases₂ (ends x y v) with h|h
    · left;rw [h,zero_smul]
    · right;rw [h,one_smul];rfl
  | cons h p ih =>
    rcases h with ⟨i,j⟩
    have o : (j::i::x::y::pack p l).Perm (x::y::pack ((i,j)::p) l) :=
      (List.Perm.swap _ _ _).trans (Plane.insert_pair i j (List.Perm.refl ([x,y]++pack p l))).symm
    have h : TwoNew i j (x::y::pack p l) := ⟨(List.Perm.swap _ _ _).nodup_iff.mpr
      (o.nodup_iff.mpr t.clean)⟩
    obtain ⟨p₁,p₂⟩ := b i j List.mem_cons_self
    rw [List.length_cons] at len
    have pos : pack p l ≠ [] := by
      intro q
      have n := pack_len p l;rw [q,List.length_nil] at n;omega
    obtain ⟨w,mw,g,k⟩ := both_merge e G u h pos p₁ p₂ r s ((words_perm o).ge m)
    have z (i j) (m : (i,j)∈p) : Pair i j (x::y::pack p l) := by
      have hit := pack_pair (show TwoNew x y (pack p l) from ⟨h.nd⟩).nd m
      exact ⟨h.nd,by simp [hit.left],by simp [hit.right],hit.ne⟩
    have mk := (show Pair x y (x::y::pack p l) from (show TwoNew x y (pack p l) from ⟨h.nd⟩).pair)
    have tr : (i::x::y::pack p l).Perm (x::y::pack p (i::l)) :=
      (List.perm_middle (l₁:=[x,y])).symm.trans (((pack_before p i l).cons y).cons x)
    have nd : TwoNew x y (pack p (i::l)) := ⟨tr.nodup_iff.mp h.insert.nd⟩
    have mac : Pair x y (i::x::y::pack p l) := nd.pair.order tr
    rw [differences_cons,←Q_perm o] at d
    have dd := cancel_first h z (mac.diff_mem mw) k d
    have eq (a) (m : a∈x::y::pack p l) : assign f i (square (μ i)) a=f a :=
      if_neg (h.apart _ m).1
    have du : ∀ a b, (a,b)∈p → assign f i (square (μ i)) a=letter (μ a) ∧
        assign f i (square (μ i)) b=letter (μ a) := by
      intro a b' q
      rw [eq _ (z _ _ q).left,eq _ (z _ _ q).right]
      exact b _ _ (List.mem_cons_of_mem _ q)
    have im := ih nd ((eq x mk.left).trans r) ((eq y mk.right).trans s)
      du (by simp;omega) ((words_perm tr).le mw) ((Q_perm tr).le dd)
    have off : i∉l := fun m => h.fresh.left (by simp [pack_mem p m])
    rw [g]
    rcases im with im|im
    · exact .inl im
    right
    have q : (doubled μ p++(i::l).map (assign f i (square (μ i)))).Perm
        (doubled μ ((i,j)::p)++l.map f) := by
      rw [List.map_cons,assign_self,assign_off _ _ _ off]
      exact List.perm_middle
    exact im.trans (hval_perm e G a (q.cons u) (by simp [doubled];omega))

end
end Br4.Fold
