import SeedProject
import SeedSpecialize

/-! Interpret the mixed polynomial at unsquared inputs. The only errors
left before specialization have doubles in the three distinguished positions. -/
namespace Br4.Cyclic
open Burnside Face Face.Root LV Polar Finset
noncomputable section
variable {r : ℕ} [NeZero r] {l w s : W r} {i b k : Fin r} {C : SetOf r}
variable {σ : Equiv.Perm (Fin r)}
set_option maxHeartbeats 1700000

omit [NeZero r] in
lemma single_allowed (hr : 5≤r) (odd : r%2=1) (h : 4≤r) (c : C.card=3) (a : σ i∈C) (b : σ k∈C) :
    single h k ∈ allowedSpace h σ i C := by
  obtain ⟨p,m,n,d,e⟩ := single_profile h k
  rw [←e]
  exact correct_allowed h c a b m n d (Polar.point_mem (by omega) _ m
    (by rw [n,card_univ,Fintype.card_fin];omega))

lemma merged_allowed (h : 4≤r) (c : C.card=3) (a : σ i∈C) (b : σ k∈C)
    (nd : (0::l).Nodup) (all : ∀ j, j=0 ∨ j∈l) {v : V (Fin r)} (t : v∈words (0::l)) :
    asLine h (rename (fuse k) v) ∈ allowedSpace h σ i C := by
  have p : (0::l).Perm univ.toList := by
    apply (List.perm_ext_iff_of_nodup nd (nodup_toList _)).mpr
    intro j;simpa using all j
  have e : l.map (fuse k)=l := by
    refine (List.map_congr_left (g:=id) ?_).trans (List.map_id _)
    intro j m
    unfold fuse;exact if_neg (fun g : j=0 => (List.nodup_cons.mp nd).1 (g ▸ m))
  have m := Fold.read_mem (law r) (Polar.evaluate r (i:=r) (by omega))
    (Forms.letter Face.Root.root) (Forms.letter ∘ x) (rename_mem (fuse k) t)
  rw [List.map_cons,e,show fuse k 0=k by simp [fuse]] at m
  apply double_allowed h c a b
  have q := (List.Perm.swap k (0:Fin r) l).trans (p.cons k)
  exact (Fold.family_perm _ _ (q.map (Forms.letter ∘ x))).le m

lemma residual_value (odd : r%2=1) (h : 4≤r) (hr : 9≤r) (c : C.card=3)
    (ci : σ i∈C) (cb : σ b∈C) (cz : σ 0∈C)
    (nd : (0::i::b::w).Nodup) (len : (i::b::w).length+1=r)
    (all : ∀ j, j=0 ∨ j∈i::b::w) (a : List (Cut (i::b::w)))
    (lead' : (a.map Cut.first).sum=lead i b w) (z : (a.map Cut.full).sum=0) :
    asLine h (LV.total (residual a)) + (∑ j, single h j) ∈ allowedSpace h σ i C := by
  let l := i::b::w
  obtain ⟨f,k,m⟩ := residual_resolves nd len a
  have L : l.toFinset=univ.erase 0 := by
    ext j
    rw [List.mem_toFinset,mem_erase]
    exact ⟨fun t => ⟨fun g => (List.nodup_cons.mp nd).1 (g ▸ t),mem_univ _⟩,
      fun g => (all j).resolve_left g.1⟩
  rw [←k,map_sum,←add_sum_erase _ (single h) (mem_univ 0),←L,add_left_comm,
    ←Finset.sum_add_distrib]
  apply Submodule.add_mem _ (single_allowed (by omega) odd h c ci cz)
  apply Submodule.sum_mem
  intro j u
  have y : j∈l := List.mem_toFinset.mp u
  obtain ⟨n,g,t⟩ := m j y
  have spec (b : σ j∈C) := (allowedSpace h σ i C).add_mem (merged_allowed h c ci b nd all n)
    (single_allowed (by omega) odd h c ci b)
  rcases List.mem_cons.mp y with rfl|v
  · exact spec ci
  rcases List.mem_cons.mp v with rfl|v
  · exact spec cb
  have d := probe_component nd len a lead' v
  rw [g] at d
  have x := end_component (List.nodup_cons.mp nd).2 len (by omega) a lead' z v
  rw [t] at x
  rw [line_value h (by omega) nd all y _ n d x,two];exact Submodule.zero_mem _

lemma ordinary (odd : r%2=1) (h : 4≤r) (hr : 9≤r) (c : C.card=3)
    (ci : σ i∈C) (cb : σ b∈C) (cz : σ 0∈C)
    (nd : (0::i::b::w).Nodup) (len : (i::b::w).length+1=r)
    (all : ∀ j, j=0 ∨ j∈i::b::w) (p : s.Perm (0::i::b::w))
    (q : lead i b w ∈ plus (i::b::w)) :
    let g := remove s (front i b w)
    g∈joint r ∧ g∈L (B r) r ∧
      ((Polar.evaluate r (i:=r) (by omega)).run r g).toAdd + (∑ j, single h j) ∈ allowedSpace h σ i C := by
  obtain ⟨a,f,z⟩ := contains_plus _ q
  let g := remove s (front i b w)
  let t := ((residual a).map Face.Root.comb).prod
  obtain ⟨gm,tm,tk,u⟩ := relative nd len all p a f
  have j := (joint r).mul_mem gm ((joint r).inv_mem tm)
  obtain ⟨y,hy,b⟩ := Face.Root.correction (by omega) u j
  have l : g*t⁻¹∈L (B r) r := by
    have n := map_L dbl (NextMark.joint_high _ hy)
    exact transport (show L (B r) (r+1) ≤ L (B r) r from lowerCentralSeries_antitone (by omega))
      b n
  have gk : g∈L (B r) r := by simpa using (L (B r) r).mul_mem l (show t ∈ L (B r) r from tk)
  obtain ⟨p',m,d,k,_⟩ := single_profile h 0
  have ent := fold_profile h (fold_marks m d k) hy l b
  have left : Additive.ofMul (evalLayer r r ⟨_,l⟩) ∈ allowedSpace h σ i C :=
    correct_allowed h c ci cz m d k ent
  have right := residual_value odd h hr c ci cb cz nd len all a f z
  rw [eval_lists h _ (fun w v => (residual_shape (List.nodup_cons.mp nd).2 len a v).2.2)] at right
  change Additive.ofMul (if r=r then output r r t else 1) + _ ∈ _ at right
  rw [if_pos rfl,output_at tk] at right
  refine ⟨gm,gk,?_⟩
  change Additive.ofMul (if r=r then output r r g else 1) + _ ∈ _
  rw [if_pos rfl,output_at gk]
  have sum := (allowedSpace h σ i C).add_mem left right
  rw [←add_assoc,←ofMul_mul,←map_mul] at sum
  have eq : (⟨g*t⁻¹,l⟩ : L (B r) r)*⟨t,tk⟩=⟨g,gk⟩ := Subtype.ext (inv_mul_cancel_right g t)
  rwa [eq] at sum

end
end Br4.Cyclic
