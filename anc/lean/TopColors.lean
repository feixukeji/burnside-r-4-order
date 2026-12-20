import LetterLinearity

/-! A path coordinate at any ordered list of single marks is either the pulled-back probe or zero if the list misses full support. -/
namespace Br4.NextMark
open Burnside Lists Forms Plane
noncomputable section
variable {i s : ℕ} {I : Type} {l w : List I} {v : LV.V I}
set_option maxHeartbeats 1100000

variable (hi : 4≤ i) (P : Chart i)
def pullPanel (P : Chart i) (a : Mark i) (f : I → Mark i) : Probe I :=
  ⟨P.val.vars,tokenOf P a,P.val.output,tokenOf P ∘ f⟩

lemma token_list (P : Chart i) :
    (List.finRange (i+1)).map (tokenOf P)=P.val.input::(Cubic.letters i).map P.val.label := by
  rw [←Cubic.root,List.map_cons]
  have h : (Cubic.letters i).map (tokenOf P)=(Cubic.letters i).map P.val.label := by
    apply List.map_congr_left
    intro a m
    have d : a≠0 := fun k => (List.nodup_cons.mp (Cubic.nod i)).1 (k ▸ m)
    simp [tokenOf,d]
  simp [tokenOf] at h ⊢
  exact h

lemma pull_valid {a : Mark i} {f : I → Mark i}
    (q : (a::l.map f).Perm (List.finRange (i+1))) : (pullPanel P a f).valid l := by
  have k := q.map (tokenOf P)
  rw [token_list,List.map_cons,List.map_map] at k
  have t := (List.Perm.swap _ _ _).trans ((k.cons P.val.output).trans (List.Perm.swap _ _ _))
  exact P.property.perm t

lemma at_colors (P : Chart i) (a : Mark i) (f : I → Mark i) (w : List I) :
    measure (pullPanel P a f) w = total P.val.vars (fun c => combValue P c (a::w.map f)) := by
  have r (c : Paint) : colorOf P c=c ∘ tokenOf P := funext (color_token _ _)
  simp only [pullPanel,Plane.measure,combValue,state,List.map_map,r,Function.comp_assoc,Plane.comb,Function.comp_apply]

lemma onTop_base (a : Mark i) (f : I → Mark i) (w : List I) :
    Fold.value (law _) (Polar.onTop hi (read hi P)) (letter (x a))
      (w.map (letter ∘ x ∘ f)) =
      if (a::w.map f).Perm (List.finRange (i+1)) then measure (pullPanel P a f) w else 0 := by
  have e : w.map (letter ∘ x ∘ f)=((w.map f).map x).map letter := by simp
  rw [e,Fold.value,read_letters,List.length_map,List.length_map,show (letter (x a)).idx=0 from rfl,
    zero_add,show Marks.act id (letter (x a)).val ((w.map f).map x)=evalList (a::w.map f) by rfl]
  by_cases n : w.length=i
  · have len : (a::w.map f).length=i+1 := by simp [n]
    rw [n,Polar.top_eq hi _ (Probes.eval_mem len)]
    have h : read hi P (Polar.projectFull i (projectLayer _ _ ⟨_,Probes.eval_mem len⟩)) =
        Polar.reading hi (a::w.map f) P := by
      rw [Polar.reading,Polar.coord,dif_pos len]
      rfl
    split
    · rename_i p
      rw [h,any_word hi P p,at_colors]
    rename_i p
    have z : Polar.projectFull i (projectLayer _ _ ⟨_,Probes.eval_mem len⟩)=1 := by
      apply Subtype.ext
      have y := Polar.keep_coord _ len
      rw [Polar.coord,dif_pos len,if_neg p] at y
      exact y
    rw [z,map_one (read hi P),toAdd_one]
  have b : ¬(a::w.map f).Perm (List.finRange (i+1)) := by
    intro q;exact n (by simpa using q.length_eq)
  rw [if_neg b]
  change (Polar.topRead hi _ (if w.length=i then _ else 1)).toAdd=0
  rw [if_neg n,map_one (Polar.topRead hi _),toAdd_one]

theorem onTop_Q (a : Mark i) (f : I → Mark i) (h : v∈LV.Q l) :
    Fold.read (law _) (Polar.onTop hi (read hi P)) (letter (x a)) (letter ∘ x ∘ f) v=0 := by
  by_cases g : (a::l.map f).Perm (List.finRange (i+1))
  · refine Eq.trans (LV.eq_on h.1 (g:=LV.listen (pullPanel P a f)) ?_)
      ((LV.mem_Q.mp h).2 _ (pull_valid P g))
    intro w q
    rw [Fold.read_wt,onTop_base,if_pos (((q.map f).cons a).trans g),LV.listen_wt]
  refine LV.zero_on h.1 ?_
  intro w q
  rw [Fold.read_wt,onTop_base,if_neg (fun m => g (((q.symm.map f).cons a).trans m))]

end
end Br4.NextMark
