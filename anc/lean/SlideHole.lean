import SeparatedNorm

/-! Sliding the intervening actor. Both for the modified insertion
modulo interchange and for the separated insertion modulo J. -/
namespace Br4.Patch
open LV
noncomputable section
variable {I : Type} [DecidableEq I] {x y a b : I} {f : Reading I} {d : Bool}
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

lemma Policy.local_slide (h : Policy x y d f)
    (ax : a≠x) (ay : a≠y) (bx : b≠x) (by' : b≠y) :
    evaluate f (wt [x,a,y,b]) + evaluate f (wt [a,x,b,y]) +
    (evaluate f (wt [x,y,a,b]) + evaluate f (wt [a,b,x,y])) = 0 := by
  have g : Policy x y false f := ⟨h.sym,fun e => False.elim (by contradiction)⟩
  have e := (g.four ax ay (w:=[]) (by simp [Block.Apart]) b bx by').verified tiny
  have rx : code x y a [b] [] X=[x] := rfl
  have ry : code x y a [b] [] Y=[y] := rfl
  have rz : code x y a [b] [] Z=[a] := rfl
  have rt : code x y a [b] [] T=[b] := rfl
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,val_poly,poly_cons,
    poly_nil,mul_nil,rx,ry,rz,rt,inc_one,wt_wt,List.singleton_append] at e
  rwa [_root_.add_assoc]

lemma Policy.slide (h : Policy x y true f) {s t : List I}
    (g : Block.Apart x y (s++a::b::t)) :
    evaluate f (wt (s++x::a::y::b::t))=evaluate f (wt (s++a::x::b::y::t)) := by
  have u := g a (by simp)
  have v := g b (by simp)
  have p : Block.Apart x y s := fun i hi => g i (List.mem_append_left _ hi)
  have q : Block.Apart x y t := fun i hi => g i (by simp [hi])
  have k := (h.context p q).local_slide u.1 u.2 v.1 v.2
  have z (r m : List I) : evaluate f (wt (r++x::y::m))=0 := by
    rw [eval_wt,h.adj rfl,toAdd_one]
  simp only [eval_frame,frame_wt,List.append_assoc,List.cons_append,List.nil_append] at k
  have last := z (s++[a,b]) t
  rw [List.append_assoc,List.cons_append,List.cons_append,List.nil_append] at last
  rw [z,last,add_zero,add_zero,LV.add_zero_iff] at k
  exact k

def putFirst (x y : I) : List I → List I
  | [] => []
  | a::s => x::a::y::s

lemma Policy.slide_to_front (h : Policy x y true f) {s t : List I}
    (k : Block.Apart x y (s++a::t)) :
    evaluate f (wt (s++x::a::y::t)) = evaluate f (wt (putFirst x y (s++a::t))) := by
  induction s using List.reverseRecOn generalizing a t with
  | nil => rfl
  | append_singleton s b ih =>
    rw [List.append_assoc,List.singleton_append] at k
    rw [List.append_assoc,List.singleton_append,List.append_assoc,List.singleton_append,
      ←h.slide (s:=s) (a:=b) k]
    exact ih k

end
end Br4.Patch
