import SeedResolve
import FaceSingleton

/-! Read the long lists in the actual full-support group quotient. -/
namespace Br4.Face.Root
open Burnside Forms Polar LV Finset
noncomputable section
variable {r : ℕ} [NeZero r] {l : W r} {i : Fin r}
set_option maxHeartbeats 1600000

def asLine (h : 4 ≤ r) :=
  Fold.read (law r) (Polar.evaluate r (i:=r) (by omega)) (letter root) (letter ∘ x)

lemma line_act (h : 4≤ r) (w : W r) (len : w.length=r) :
    asLine h (wt w) = ((Polar.evaluate r (i:=r) (by omega)).run r (comb w)).toAdd := by
  rw [asLine,Fold.read_wt,Fold.value,←List.map_map,read_letters,List.length_map,len,
    show (letter (root : B r)).idx=0 from rfl,zero_add]
  simp only [comb,Marks.act,List.foldl_map,id_eq,letter]

lemma eval_lists (h : 4≤ r) (L : List (W r)) (len : ∀ w∈L, w.length=r) :
    asLine h (LV.total L) = ((Polar.evaluate r (i:=r) (by omega)).run r (L.map comb).prod).toAdd := by
  have m (a) (b : a ∈ L.map comb) : a ∈ D (B r) r := by
    obtain ⟨w,m,rfl⟩ := List.mem_map.mp b
    have p := Marks.act_weight x w (all_zero root)
    rw [zero_add,len _ m] at p
    exact L_le_D _ _ p
  rw [Form.product _ _ m,LV.total,map_list_sum]
  clear m
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,List.map_cons,List.sum_cons,List.prod_cons,
      toAdd_mul,line_act h _ (len _ List.mem_cons_self),ih (fun w a => len w (List.mem_cons_of_mem _ a))]

lemma line_value (h : 4≤ r) (hr : 5≤r) (nd : (0::l).Nodup)
    (all : ∀ j, j=0 ∨ j∈l) (m : i∈l) (v : V (Fin r))
    (a : v∈words (0::l)) (b : diff 0 i v ∈ LV.Q (0::l)) (z : ends 0 i v=1) :
    asLine h (rename (fuse i) v) = single h i := by
  have p : (0::i::l.erase i).Perm (0::l) := (List.perm_cons_erase m).symm.cons _
  have d : TwoNew (0:Fin r) i (l.erase i) := ⟨p.nodup_iff.mpr nd⟩
  have ne := d.pair.ne.symm
  have q : (0::l.erase i).Perm (univ.erase i).toList := by
    have clean := (List.Perm.swap _ _ _ |>.nodup_iff.mpr d.clean)
    apply (List.perm_ext_iff_of_nodup (List.nodup_cons.mp clean).2 (nodup_toList _)).mpr
    intro j
    rw [mem_toList,mem_erase]
    by_cases e : j=i
    · subst j
      exact ⟨fun hit => (List.nodup_cons.mp clean).1 hit |>.elim,by simp⟩
    rw [List.mem_cons,List.mem_erase_of_ne e]
    exact ⟨fun _ => ⟨e,mem_univ _⟩,fun _ => all j⟩
  let f := (letter ∘ x) ∘ fuse i
  have fp : (l.erase i).map f = (l.erase i).map (letter ∘ x) := by
    apply List.map_congr_left
    intro j g
    simp only [f,Function.comp_apply,fuse,if_neg (d.apart j g).1]
  have layout : (letter root::(l.erase i).map f).Perm (((univ.erase i).toList.map x).map letter) := by
    rw [fp,List.map_map];exact q.map (letter ∘ x)
  have t := Fold.read_named (law r) (Polar.evaluate r (i:=r) (by omega)) d
    (a:=x i) (f:=f) (by simp [f,fuse]) (by simp [f,fuse,ne]) layout
    (by simp only [List.length_map,length_toList,card_erase_of_mem (mem_univ i),card_univ,
        Fintype.card_fin];omega)
    ((words_perm p).ge a) ((Q_perm p).ge b)
  rw [z,one_smul] at t
  rw [asLine,Fold.read_rename]
  exact t

theorem eval_excess (h : 4 ≤ r) (big : 5 ≤ r) (nd : (0::l).Nodup)
    (len : l.length+1=r) (all : ∀ j, j=0 ∨ j∈l)
    (a : List (Cut l)) (full : (a.map Cut.full).sum=1) (z : (a.map Cut.first).sum=0) :
    ((Polar.evaluate r (i:=r) (by omega)).run r ((excess a).map comb).prod).toAdd =
      ∑ i ∈ univ.erase 0, single h i := by
  obtain ⟨f,q,p⟩ := resolved nd len (by omega) a full z
  have s : l.toFinset=univ.erase 0 := by
    ext j
    rw [List.mem_toFinset,mem_erase]
    exact ⟨fun m => ⟨fun e => (List.nodup_cons.mp nd).1 (e ▸ m),mem_univ _⟩,
      fun g => (all j).resolve_left g.1⟩
  rw [←eval_lists h _ (fun w m => (excess_support (List.nodup_cons.mp nd).2 len m).2),←q,
    map_sum,←s]
  apply sum_congr rfl
  intro i b
  have m := List.mem_toFinset.mp b
  exact line_value h big nd all m _ (p i m).1 (p i m).2.1 (p i m).2.2

end
end Br4.Face.Root
