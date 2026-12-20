import SeedCyclicData
import CubicNorm

/-! Interpret the signed commutators and transfer an exact affine check
through the faithful representation of B(6,4). -/
namespace Br4.Cyclic
open Burnside Burnside.Model
variable {G : Type*} [Group G]
set_option maxHeartbeats 1500000
attribute [local irreducible] Model.data Binary.bit topBit

def lit (f : Letter → G) (j : Letter × Bool) := if j.2 then (f j.1)⁻¹ else f j.1
def eval (f : Letter → G) (w : Signed) := (w.map (lit f)).prod

lemma app (f : Letter → G) (s t : Signed) : eval f (s++t)=eval f s*eval f t := by
  rw [eval,List.map_append,List.prod_append];rfl

lemma gen (f : Letter → G) (j : Letter) : eval f (pos j)=f j := by simp [eval,pos,lit]

lemma opposite (f : Letter → G) (w : Signed) : eval f (neg w)=(eval f w)⁻¹ := by
  induction w with
  | nil => simp [eval,neg]
  | cons p w ih =>
    obtain ⟨a,b⟩ := p
    unfold neg at ih
    rw [neg,List.reverse_cons,List.map_append,app,ih]
    cases b <;> simp [eval,lit]

lemma bracket_eval (f : Letter → G) (s t : Signed) :
    eval f (comm s t)=bracket (eval f s) (eval f t) := by
  simp only [comm,app,opposite,bracket]

lemma chain_eval (f : Letter → G) (a : Letter) (l : List Letter) :
    eval f (chain a l) = Marks.act f (f a) l := by
  have k (w : Signed) (t : List Letter) :
      eval f (t.foldl (fun v j => comm v (pos j)) w) = Marks.act f (eval f w) t := by
    induction t generalizing w with
    | nil => rfl
    | cons j t ih => rw [List.foldl_cons,ih,bracket_eval,gen,Marks.act_cons]
  rw [chain,k,gen]

def mixed (l b i a : G) :=
  Marks.act id l [i^2,a,b,a,a] * Marks.act id l [a,b,i^2,a,a]

lemma piece_eval (f : Letter → G) (l b i : Letter) :
    eval f (piece l b i)=mixed (f l) (f b) (f i) (f 3) := by
  simp only [piece,app,bracket_eval,Marks.act,List.foldl_cons,List.foldl_nil,gen,id_eq,mixed,pow_two]

lemma errors_eval (f : Letter → G) :
    eval f errors=(tails.map (Marks.act f (f 0))).prod := by
  suffices k : ∀ t : List (List Letter),
      eval f (t.flatMap (chain 0))=(t.map (Marks.act f (f 0))).prod from k _
  intro t
  induction t with
  | nil => rfl
  | cons a t ih => rw [List.flatMap_cons,app,chain_eval,ih,List.map_cons,List.prod_cons]

lemma checked (w : Signed) :
    Exact (state w) (realize data (eval x w)) := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [show eval (x (d:=6)) []=1 from rfl,map_one]
    exact exact_one _
  | append_singleton w p ih =>
    obtain ⟨j,b⟩ := p
    rw [state,List.foldl_append,List.foldl_cons,List.foldl_nil,app,map_mul]
    cases b
    · rw [show eval (x (d:=6)) [(j,false)]=x j from gen ..,gen_image];exact ih.plus _
    rw [show eval (x (d:=6)) [(j,true)]=(x j)⁻¹ by simp [eval,lit],map_inv,gen_image]
    exact ih.minus _

lemma verified {w : Signed} (h : check (state w)=true) :
    eval (x (d:=6)) w = 1 := by
  apply faithful_affine
  have a := checked w
  rw [map_one]
  rw [check,Bool.and_eq_true_iff] at h
  apply Aff.ext
  · intro j
    have k := beq_iff_eq.mp (List.all_eq_true.mp h.2 j (letter_mem j))
    apply Model.V.ext
    exact (a.trans j).symm.trans k
  · apply faithful data
    rw [Aff.one_g,map_one]
    apply Model.V.ext
    rw [←a.actor,beq_iff_eq.mp h.1];rfl

theorem transfer (h : correct=true) (e : ExpFour G) (f : Letter → G) :
    mixed (f 1) (f 2) (f 0) (f 3) * mixed (f 2) (f 0) (f 1) (f 3) *
      mixed (f 0) (f 1) (f 2) (f 3) = (tails.map (Marks.act f (f 0))).prod := by
  have base := verified (w:=main ++ neg errors) h
  have hom (w : Signed) : lift e f (eval x w) = eval f w := by
    rw [eval,eval,map_list_prod,List.map_map]
    apply congrArg List.prod;apply List.map_congr_left
    rintro ⟨j,b⟩ _
    cases b <;> simp [lit,lift_x]
  have k := congrArg (lift e f) base
  rw [hom,map_one,app,opposite,mul_inv_eq_one,main,app,app,piece_eval,piece_eval,
      piece_eval,errors_eval] at k
  exact k

end Br4.Cyclic
