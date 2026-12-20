import PatchSound

/-! Expanding symbolic letters into augmentation increments and
transporting interchange, squarefree and adjacency conditions. -/
namespace Br4.Patch
open Marks
noncomputable section
variable {I : Type} [DecidableEq I] {i : Tag} {x y : I} {s t w : W}
variable (b : Tag → List I) (f : Marks.E I B)
set_option maxHeartbeats 1000000

def choices : W → List (List I)
  | [] => [[]]
  | i::l => Marks.concat (Marks.subs (b i)) (choices l)

lemma run_choices (w : W) : Block.run b w f = Marks.multiple (choices b w) f := by
  induction w generalizing f with
  | nil => change f = Marks.shift [] f * 1;rw [mul_one];rfl
  | cons i l ih => rw [Block.run_cons,ih,choices,←Marks.multiple_concat];rfl

lemma val_eq (w : W) : val b f w = ((choices b w).map (fun u => (f.val u).toAdd)).sum := by
  rw [val,Block.read,run_choices]
  change (Marks.atWord [] (((choices b w).map (fun l => Marks.shift l f)).prod)).toAdd = _
  rw [map_list_prod,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z _
  change (f.val (z++[])).toAdd = _
  rw [List.append_nil]

omit [DecidableEq I] in
lemma split {v : List I} (m : v ∈ choices b (s++t)) :
    ∃ a ∈ choices b s, ∃ c ∈ choices b t, v=a++c := by
  induction s generalizing v with
  | nil => exact ⟨[],List.mem_singleton_self _,_,m,rfl⟩
  | cons i s ih =>
    rw [List.cons_append,choices,Marks.concat] at m
    obtain ⟨l,hl,hq⟩ := List.mem_flatMap.mp m
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hq
    obtain ⟨a,ha,c,hc,rfl⟩ := ih hu
    exact ⟨l++a,List.mem_flatMap.mpr ⟨l,hl,List.mem_map.mpr ⟨a,ha,rfl⟩⟩,c,hc,
      (List.append_assoc _ _ _).symm⟩

omit [DecidableEq I] in
lemma singular {v : List I} (e : b i=[x]) (h : v ∈ choices b (i::s)) :
    ∃ t ∈ choices b s, v=x::t := by
  simp only [choices,e,Marks.subs,List.map_nil,List.nil_append,List.append_nil,Marks.concat,
    List.flatMap_cons,List.flatMap_nil,List.singleton_append] at h
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
  exact ⟨l,hl,rfl⟩

omit [DecidableEq I] in
lemma origin {v : List I} (h : v ∈ choices b s) (m : x ∈ v) :
    ∃ a ∈ s, x ∈ b a := by
  induction s generalizing v with
  | nil => simp [choices] at h;subst v;simp at m
  | cons a s ih =>
    obtain ⟨l,hl,k⟩ := List.mem_flatMap.mp (show v ∈ Marks.concat (Marks.subs (b a))
      (choices b s) from h)
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp k
    rcases List.mem_append.mp m with u|u
    · exact ⟨a,List.mem_cons_self,Marks.subs_subset hl u⟩
    obtain ⟨d,g,p⟩ := ih ht u
    exact ⟨d,List.mem_cons_of_mem _ g,p⟩

lemma repeat_val (e : b i=[x]) (m : 1 < w.count i) : val b f w = 0 := by
  obtain ⟨p,q,r,rfl⟩ := Forms.extract_two i w m
  rw [val_eq]
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ha
  obtain ⟨v,_,u,hu,rfl⟩ := split b hl
  obtain ⟨t,ht,rfl⟩ := singular b e hu
  obtain ⟨j,_,k,hk,rfl⟩ := split b ht
  obtain ⟨_,_,rfl⟩ := singular b e hk
  refine congrArg Multiplicative.toAdd (f.property.2.1 _ ?_)
  intro nd
  exact (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1 (List.mem_append_right _ List.mem_cons_self)

lemma val_nil (s t : W) : val b f (s++[A,A,A]++t) = 0 := by
  rw [val,Block.read,Block.run_append,Block.run_append]
  simp only [Block.run_cons]
  change (atWord [] (Block.run b t (diff (b A) (diff (b A) (diff (b A) (Block.run b s f)))))).toAdd = 0
  rw [operator_cube,map_one,map_one,toAdd_one]

lemma val_xy (e : b X=[x]) (g : b Y=[y]) (h : ∀ s t, f.val (s++x::y::t)=1)
    (s t : W) : val b f (s++[X,Y]++t) = 0 := by
  rw [val_eq]
  apply List.sum_eq_zero
  intro a m
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp m
  rw [List.append_assoc] at hl
  obtain ⟨p,_,q,hq,rfl⟩ := split b hl
  obtain ⟨u,hu,rfl⟩ := singular b e (s:=Y::t) hq
  obtain ⟨v,_,rfl⟩ := singular b g hu
  exact congrArg Multiplicative.toAdd (h p v)

omit [DecidableEq I] in
lemma map_choices (p : I → I) (h : ∀ i, b (flip i)=(b i).map p) (w : W) :
    choices b (w.map flip) = (choices b w).map (List.map p) := by
  induction w with
  | nil => rfl
  | cons i s ih => rw [List.map_cons,choices,choices,ih,h,subs_map,concat_map]

lemma flipped (p : I → I) (h : ∀ i, b (flip i)=(b i).map p)
    (k : ∀ v, f.val (v.map p)=f.val v) (w : W) :
    val b f (w.map flip) = val b f w := by
  rw [val_eq,val_eq,map_choices b p h,List.map_map]
  simp only [Function.comp_def,k]

end
end Br4.Patch
