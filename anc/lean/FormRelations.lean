import HomogeneousForms

namespace Br4.Forms
open Burnside Graded Engel
variable {A C : Type*} [Group A] [CommGroup C]
variable (e : ExpFour A) (F : Form A C)

def cost (t : List (Slot A)) := (t.map (fun x => x.idx+1)).sum
lemma cost_cons (a : Slot A) (t : List (Slot A)) :
    cost (a::t) = a.idx+1+cost t := by simp [cost]
lemma cost_perm {s t : List (Slot A)} (h : s.Perm t) : cost s = cost t := (h.map _).sum_eq

lemma app_idx (u : Slot A) (l : List (Slot A)) :
    (applyList e u l).idx = u.idx + cost l := by
  induction l generalizing u with
  | nil => simp [applyList,cost]
  | cons a l ih =>
    change (applyList e (join e u a) l).idx = _
    rw [ih,cost_cons]
    change u.idx+a.idx+1+cost l = _
    omega

lemma app_value (u : Slot A) (l : List (Slot A)) :
    (applyList e u l).val = Marks.act Slot.val u.val l := by
  induction l generalizing u with
  | nil => rfl
  | cons a l ih => exact ih (join e u a)

lemma read_idx (u : Slot A) (l : List (Slot A)) {n : ℕ} (h : u.idx+cost l=n) :
    F.read e u l = F.run n (Marks.act Slot.val u.val l) := by
  have eq := F.read_append e u l []
  rw [List.append_nil,Form.read_nil,app_idx,app_value,h] at eq
  exact eq

lemma read_letters (u : Slot A) (l : List A) :
    F.read e u (l.map letter) = F.run (u.idx+l.length) (Marks.act id u.val l) := by
  rw [read_idx e F u _ (n:=u.idx+l.length)]
  · simp only [Marks.act,List.foldl_map,id_eq,letter]
  · induction l generalizing u with
    | nil => simp [cost]
    | cons a t ih =>
      have b : cost (t.map letter) = t.length := Nat.add_left_cancel (ih u)
      rw [List.map_cons,cost_cons,b,List.length_cons]
      simp [letter,add_comm]

lemma jac (u a b : Slot A) (s : List (Slot A)) :
    F.read e u (join e a b :: s) =
      F.read e u (a::b::s) * F.read e u (b::a::s) := by
  let f := F.follow e s
  let n := u.idx+a.idx+b.idx+2
  have h₁ : (join e u (join e a b)).idx=n := by simp [join,n];omega
  have h₂ : (join e (join e u a) b).idx=n := by simp [join,n];omega
  have h₃ : (join e (join e u b) a).idx=n := by simp [join,n];omega
  have m {x : Slot A} (h : x.idx=n) : x.val ∈ D A n := h ▸ x.mem
  have h := Graded.jacobi e u.mem a.mem b.mem
  change f.run (join e u (join e a b)).idx (join e u (join e a b)).val =
    f.run (join e (join e u a) b).idx (join e (join e u a) b).val *
    f.run (join e (join e u b) a).idx (join e (join e u b) a).val
  rw [h₁,h₂,h₃,←f.mul (m h₂) (m h₃)]
  exact f.congr (m h₁) h

lemma sq (u : Slot A) (x : A) (s : List (Slot A)) :
    F.read e u (square x::s) = F.read e u (letter x::letter x::s) :=
  (F.follow e s).congr (D_br e u.mem (square_mem x)) (adjoint_square e u.mem x)

lemma cube_zero (u : Slot A) (x : A) (s : List (Slot A)) :
    F.read e u (letter x::letter x::letter x::s) = 1 :=
  (F.follow e s).kill (Engel.all_cubes e u.mem x)

lemma three_zero (u a : Slot A) (x : A) (s : List (Slot A))
    (ok : s ≠ [] ∨ ∃ i, u.idx=i+1 ∧ u.val ∈ L A (i+1)) :
    F.read e u (letter x::letter x::a::s) * F.read e u (letter x::a::letter x::s) *
    F.read e u (a::letter x::letter x::s) = 1 := by
  let X := letter x
  let p := join e (join e (join e u X) X) a
  let q := join e (join e (join e u X) a) X
  let r := join e (join e (join e u a) X) X
  let n := u.idx+a.idx+3
  let f := F.follow e s
  have hp : p.idx=n := by simp [p,X,join,n,letter];omega
  have hq : q.idx=n := by simp [q,X,join,n,letter];omega
  have hr : r.idx=n := by simp [r,X,join,n,letter]
  have m {b : Slot A} (h : b.idx=n) : b.val ∈ D A n := h ▸ b.mem
  change f.run p.idx p.val * f.run q.idx q.val * f.run r.idx r.val = 1
  rw [hp,hq,hr,←f.mul (m hp) (m hq),←f.mul ((D _ _).mul_mem (m hp) (m hq)) (m hr)]
  change f.run n (triple x u.val a.val) = 1
  cases s with
  | nil =>
    obtain ⟨i,h,g⟩ := ok.resolve_left (by simp)
    unfold n
    rw [h]
    exact F.kill (Slide.final_pair e g a.mem x)
  | cons b t =>
    change (F.follow e t).run (n+b.idx+1) (bracket (triple x u.val a.val) b.val) = 1
    rw [show n+b.idx+1=u.idx+a.idx+b.idx+4 by unfold n;omega]
    exact (F.follow e t).kill (Slide.followed_pair e u.mem a.mem b.mem x)

end Br4.Forms
