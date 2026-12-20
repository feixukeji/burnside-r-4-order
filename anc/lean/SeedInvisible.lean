import SeedOperator

/-! The mixed expression vanishes on the path quotient in every
squarefree arity. This also applies to a split ordinary actor. -/
namespace Br4.Cyclic
open LV
noncomputable section
variable {I : Type} [DecidableEq I] {l w : List I} {x y b : I}
set_option maxHeartbeats 1600000

def poly (x b : I) (w : List I) := pairPoly (wt [x]) (wt [b]) (inc w)

lemma split_poly (h : Insertion x y l) (e : x≠b) (d : y≠b)
    (a : x∉w) (c : y∉w) :
    phi x y (select l (poly x b w)) =
    select (y::l) (pairPoly (wt [x,y]+wt [y,x]) (wt [b]) (inc w)) := by
  have jj : j x y (wt [x]) = wt [x,y] := by rw [j_wt,expand_cons];rfl
  have kb : j x y (wt [b])=wt [b] := j_away (by simp [e]) y (LV.word _)
  have sw : w.map (Equiv.swap x y) = w :=
    Block.Apart.fixed (fun i m => ⟨fun t => a (t ▸ m),fun t => c (t ▸ m)⟩)
  have eq : (Equiv.swap x y) b=b := Equiv.swap_apply_of_ne_of_ne e.symm d.symm
  rw [phi,LinearMap.comp_apply,h.select_j,diff_eq,tau,
    rename_select (Equiv.swap x y) (fun z => Equiv.swap_apply_self _ _ z),select_perm h.pair.perm,←map_add]
  apply congrArg (select (y::l))
  simp only [poly,pairPoly,map_add (j x y),j_mul,jj,kb,j_inc y a,map_add (rename _),
    rename_mul,rename_wt,List.map_cons,List.map_nil,Equiv.swap_apply_left,Equiv.swap_apply_right,
    eq,rename_inc,sw,LV.mul_add,LV.add_mul]
  ac_rfl

theorem poly_Q (nd : l.Nodup) (m : x∈l) (e : x≠b) (a : x∉w) :
    select l (poly x b w) ∈ LV.Q l := by
  let f : I → Option I := some
  let r : Option I → I := fun i => i.getD x
  have inv : Function.LeftInverse r f := fun _ => rfl
  have h : Insertion (f x) none (l.map f) :=
    ⟨nd.map inv.injective,List.mem_map_of_mem m,by simp [f]⟩
  have g : select (l.map f) (poly (f x) (f b) (w.map f)) ∈ LV.Q (l.map f) := by
    apply (h.iff_Q (select_mem _ _)).mp
    rw [split_poly h (inv.injective.ne e) (by simp [f]) (by simpa [f]) (by simp [f])]
    exact rel_Q h.pair.nd (select_rel (mixed_op _ _ _ _) h.pair.nd)
  have p : rename f (select l (poly x b w)) = select (l.map f) (poly (f x) (f b) (w.map f)) := by
    rw [rename_projection f r inv]
    simp only [poly,pairPoly,map_add (rename f),rename_mul,rename_wt,List.map_cons,List.map_nil,rename_inc]
  rw [←p] at g
  have t := rename_Q g r
  simpa only [rename_comp,show r ∘ f=id from funext inv,rename_id,List.map_map,List.map_id] using t

theorem poly_relation (nd : l.Nodup) (m : x∈l) (e : x≠b) (a : x∉w)
    (big : 4≤l.length) (o : l.length%4=0) : select l (poly x b w) ∈ rel l := by
  rw [←Q_one_mod_four nd big o]
  exact poly_Q nd m e a

variable {n : ℕ} [NeZero n] {L W : List (Fin n)} {i j k : Fin n}

lemma poly_probe (nd : (0::L).Nodup) (m : i∈L)
    (e : i≠j) (a : i∉W) (p : i≠k) (q : j≠k) :
    Face.Root.probe L k (poly i j W) ∈ LV.Q (0::L) := by
  have f : i≠0 := fun g => (List.nodup_cons.mp nd).1 (g ▸ m)
  have h : i∉W.flatMap (Face.Root.splitAt k) := by
    intro h
    obtain ⟨v,b,d⟩ := List.mem_flatMap.mp h
    by_cases t : v=k
    · simp [Face.Root.splitAt,t,f,p] at d
    simp [Face.Root.splitAt,t] at d
    exact a (d.symm ▸ b)
  have u (x : Fin n) (g : x≠k) :
      insertUnits (Face.Root.splitAt k) (wt [x])=wt [x] := by
    rw [sub_unit,mon_one,Face.Root.splitAt,if_neg g,inc_one]
  have r : insertUnits (Face.Root.splitAt k) (poly i j W) =
      poly i j (W.flatMap (Face.Root.splitAt k)) := by
    simp only [poly,pairPoly,map_add (insertUnits _),sub_prod,u i p,u j q,sub_increment]
  rw [Face.Root.probe,LinearMap.comp_apply,r]
  exact poly_Q nd (List.mem_cons_of_mem _ m) e h

end
end Br4.Cyclic
