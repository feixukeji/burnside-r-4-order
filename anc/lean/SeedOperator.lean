import SeedMarked
import SeedThree

/-! Passing the cyclic identity to the universal list representation.
One of the three letters now acts as a pure translation. -/
namespace Br4.Cyclic
open Burnside LV
noncomputable section
variable {I : Type} [DecidableEq I]
set_option maxHeartbeats 1400000

abbrev GroupOf (I : Type) [DecidableEq I] := Marks.H I Patch.B

def Acts (g : GroupOf I) (a : V I) :=
  ∀ f : LV.Reading I, ∃ h : LV.Reading I, bracket (Marks.slide f) g=Marks.slide h ∧
    ∀ v, LV.evaluate h v = LV.evaluate f (a⊙v)

variable {g h : GroupOf I} {a b : V I}

lemma acts_key (x : I) : Acts (Marks.key x) (wt [x]) := by
  intro f
  refine ⟨Marks.shift [x] f,Marks.slide_br f _,fun v => ?_⟩
  induction v using all_ind with
  | z => simp
  | a _ _ p q => rw [map_add,LV.mul_add,map_add,p,q]
  | m w => rw [wt_wt,eval_wt,eval_wt];rfl

lemma eval_prod (f g : LV.Reading I) (v : V I) :
    LV.evaluate (f*g) v=LV.evaluate f v+LV.evaluate g v := by
  induction v using all_ind with
  | z => simp
  | m w => rw [eval_wt,eval_wt,eval_wt];rfl
  | a _ _ p q => rw [map_add,p,q,add_add_add_comm,map_add,map_add]

lemma Acts.prod (p : Acts g a) (q : Acts h b) : Acts (g*h) (a+b+a⊙b) := by
  intro f
  obtain ⟨u,t,j⟩ := p f
  obtain ⟨v,z,k⟩ := q f
  obtain ⟨w,r,m⟩ := q u
  refine ⟨v*(u*w),?_,fun s => ?_⟩
  · rw [br_shear,t,z,r]
    exact (map_mul Marks.sliding v (u*w) |>.trans
      (congrArg (fun c => Marks.sliding v*c) (map_mul Marks.sliding u w))).symm
  rw [eval_prod,eval_prod,m,k,j,j,LV.add_mul,LV.add_mul,map_add,map_add,LV.mul_assoc]
  ac_rfl

lemma acts_word (l : List I) : Acts ((l.map Marks.key).prod) (inc l) := by
  induction l with
  | nil =>
    intro f
    refine ⟨1,?_,fun v => ?_⟩
    · rw [List.map_nil,List.prod_nil,show bracket (Marks.slide f) 1=1 by simp [bracket]]
      exact (map_one Marks.sliding).symm
    have eq : LV.evaluate (1 : LV.Reading I) = 0 := by
      apply lin_ext;intro w;rw [eval_wt];rfl
    rw [eq,inc_nil,LV.zero_mul,map_zero];rfl
  | cons x l ih =>
    rw [List.map_cons,List.prod_cons,inc_cons,add_comm (inc l)]
    exact (acts_key x).prod ih

lemma Acts.congr (p : Acts g a) (k : op a = op b) : Acts g b := by
  intro f
  obtain ⟨u,t,q⟩ := p f
  exact ⟨u,t,fun v => (q v).trans (((op_eq.mp k).right v) f)⟩

lemma acts_square (x y : I) :
    Acts ((Marks.key x * Marks.key y)^2) (wt [x,y]+wt [y,x]) := by
  have p := (acts_key x).prod (acts_key y)
  rw [pow_two]
  apply (p.prod p).congr
  have u := has (LV.word [x]) List.mem_cons_self
  have v := has (LV.word [y]) List.mem_cons_self
  have xy := mul_has_left u (wt [y])
  have yx := mul_has_right v (wt [x])
  have eq (m n : V I) {z : I} (k : m ∈ LV.marked z) (l : n ∈ LV.marked z) : op (m⊙n)=0 := by
    rw [op_mul];exact op_nil k l
  have l : wt [x,y]=wt [x]⊙wt [y] := by rw [wt_wt];rfl
  have t : wt [y,x]=wt [y]⊙wt [x] := by rw [wt_wt];rfl
  rw [two,zero_add,l,t]
  simp only [LV.add_mul,LV.mul_add,op_add,eq _ _ u u,eq _ _ v v,eq _ _ u xy,
    eq _ _ v yx,eq _ _ xy u,eq _ _ yx v,eq _ _ xy xy,zero_add,add_zero]
  rw [add_comm]

def pairPoly (n b a : V I) := n⊙a⊙b⊙a⊙a + a⊙b⊙n⊙a⊙a

theorem mixed_op (x y b : I) (s : List I) :
    op (pairPoly (wt [x,y]+wt [y,x]) (wt [b]) (inc s)) = 0 := by
  apply op_zero_iff.mpr
  intro f
  let d : GroupOf I := (s.map Marks.key).prod
  have bin (i : Option I) : Marks.BinaryNormal (Marks.flats (A:=Patch.B) i) :=
    fun _ m => Marks.flat_sq m
  have k := marked (Marks.four _ _) (bin none) (bin (some b)) (bin (some x)) (bin (some y))
    (Marks.slide_flat f) (Marks.key_flat b) (Marks.key_flat x) (Marks.key_flat y) d
  obtain ⟨u1,e1,p1⟩ := acts_square x y f
  obtain ⟨u2,e2,p2⟩ := acts_word s u1
  obtain ⟨u3,e3,p3⟩ := acts_key b u2
  obtain ⟨u4,e4,p4⟩ := acts_word s u3
  obtain ⟨u5,e5,p5⟩ := acts_word s u4
  obtain ⟨v1,g1,q1⟩ := acts_word s f
  obtain ⟨v2,g2,q2⟩ := acts_key b v1
  obtain ⟨v3,g3,q3⟩ := acts_square x y v2
  obtain ⟨v4,g4,q4⟩ := acts_word s v3
  obtain ⟨v5,g5,q5⟩ := acts_word s v4
  simp only [d,mixed,Marks.act,List.foldl_cons,List.foldl_nil,id_eq,
    e1,e2,e3,e4,e5,g1,g2,g3,g4,g5] at k
  have a : u5*v5=1 := Marks.slide_inj (by rw [map_mul,map_one];exact k)
  have t := congrArg (fun z : LV.Reading I => LV.evaluate z (wt [])) a
  dsimp only at t
  rw [eval_prod,p5,p4,p3,p2,p1,q5,q4,q3,q2,q1,eval_wt] at t
  rw [pairPoly,map_add,map_zero]
  simp only [LV.mul_assoc]
  simpa only [mul_nil] using t

end
end Br4.Cyclic
