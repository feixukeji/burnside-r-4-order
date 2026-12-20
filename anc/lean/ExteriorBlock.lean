import BlockRules

namespace Br4.Block
open Symbol Marks
variable {I D : Type*} [DecidableEq I] [CommGroup D]
variable {x y z : I} {w : List I} {f : Marks.E I D}
set_option maxHeartbeats 800000

omit [DecidableEq I] in
lemma proper (l : List I) (hl : l ≠ []) :
    ∃ r, subs l = r++[l] ∧ ∀ u ∈ r, u.length < l.length := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases h : l=[]
    · subst l;exact ⟨[],by simp [subs]⟩
    obtain ⟨r,t,m⟩ := ih h
    refine ⟨(r++[l]++[[a]]) ++ r.map (a :: ·),?_,?_⟩
    · rw [subs,t,List.map_append,List.map_singleton,List.append_assoc _ _ [a::l]]
    · intro v hv
      simp only [List.mem_append,List.mem_map,List.mem_singleton] at hv
      rcases hv with ((b|rfl)|rfl)|⟨u,hu,rfl⟩
      · exact (m _ b).trans (Nat.lt_succ_self _)
      · simp
      · simp [List.length_pos_iff,h]
      · simpa using m _ hu

omit [DecidableEq I] in
lemma recover (k : List I → D) (nil : k [] = 1)
    (h : ∀ s, Apart x y s → ((subs s).map k).prod = 1) (a : Apart x y w) : k w = 1 := by
  suffices aux : ∀ n, ∀ t : List I, t.length=n → Apart x y t → k t = 1 from aux _ w rfl a
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t l p
    by_cases e : t=[]
    · rwa [e]
    obtain ⟨r,m,q⟩ := proper t e
    have z : (r.map k).prod = 1 := by
      apply List.prod_eq_one
      intro v hv
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
      have sub : u ⊆ t := subs_subset (by rw [m];exact List.mem_append_left _ hu)
      exact ih u.length ((q _ hu).trans_eq l) _ rfl (fun i hi => p _ (sub hi))
    have b := h _ p
    rwa [m,List.map_append,List.prod_append,z,one_mul,List.map_singleton,List.prod_singleton] at b

lemma diff_one (i : I) (f : Marks.E I D) : diff [i] f = shift [i] f := by
  simp [diff,subs,multiple]

lemma adjacent_right (g : Gate x y f) (a : z ≠ x) (b : z ≠ y) (w : List I) (h : Apart x y w) :
    f.val (x::(w++[y,z])) = 1 := by
  apply recover (x:=x) (y:=y) (fun w => f.val (x::(w++[y,z]))) (g.zero [] [z]) _ h
  intro s hs
  have eq := checked_zero _ f (discarded g hs a b) (symmetry g hs a b) _ _ checked.1
  simp only [read,run_cons,code,diff_one,show ∀ v : Marks.E I D, run (code x y z s) [] v = v
    from fun _ => rfl] at eq
  change Marks.atWord [] (shift [z] (shift [y]
    (((subs s).map (fun v => shift v (shift [x] f))).prod))) = 1 at eq
  rw [map_list_prod,map_list_prod,map_list_prod] at eq
  simp only [List.map_map,Function.comp_def,shift_comp] at eq
  refine Eq.trans (congrArg List.prod (List.map_congr_left ?_)) eq
  intro v _
  change f.val _ = f.val (_ ++ [])
  simp

lemma adjacent_left (g : Gate x y f) (a : z ≠ x) (b : z ≠ y) (w : List I) (h : Apart x y w) :
    f.val (z::x::(w++[y])) = 1 := by
  apply recover (x:=x) (y:=y) (fun w => f.val (z::x::(w++[y]))) (g.zero [z] []) _ h
  intro s hs
  have eq := checked_zero _ f (discarded g hs a b) (symmetry g hs a b) _ _ checked.2
  simp only [read,run_cons,code,diff_one,show ∀ v : Marks.E I D, run (code x y z s) [] v = v
    from fun _ => rfl] at eq
  change Marks.atWord [] (shift [y]
    (((subs s).map (fun v => shift v (shift [x] (shift [z] f)))).prod)) = 1 at eq
  rw [map_list_prod,map_list_prod] at eq
  simp only [List.map_map,Function.comp_def,shift_comp] at eq
  refine Eq.trans (congrArg List.prod (List.map_congr_left ?_)) eq
  intro v _
  change f.val _ = f.val (_ ++ [])
  simp

end Br4.Block
