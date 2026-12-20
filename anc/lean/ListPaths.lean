import GapCyclic
import OddCorrection

/-! The common kernel in the formal list space. The subspaces Q,
rel and plus are taken before quotienting. -/
namespace Br4.LV
open Submodule Plane Finset
noncomputable section
variable {I : Type} [DecidableEq I] {x y : I} {l w : List I} {v : V I}
set_option maxHeartbeats 1100000

def listen (P : Probe I) := applyTo (Plane.measure P)
def path (l : List I) := applyTo (fun w => fun P : Panel l => Plane.measure P.val w)
def Q (l : List I) := words l ⊓ LinearMap.ker (path l)
def col (l : List I) (v : V I) : Plane.Vector l := fun P => Multiplicative.ofAdd (path l v P)

omit [DecidableEq I] in
lemma path_apply (v : V I) (P : Panel l) : path l v P = listen P.val v := by
  induction v using all_ind with
  | z => simp
  | a _ _ h k => rw [map_add,map_add,Pi.add_apply,h,k]
  | m _ => simp [path,listen]

omit [DecidableEq I] in
lemma mem_Q : v ∈ Q l ↔ v ∈ words l ∧ ∀ P : Probe I, P.valid l → listen P v=0 := by
  constructor
  · rintro ⟨h,k⟩
    exact ⟨h,fun p m => (path_apply v ⟨p,m⟩).symm.trans (congrFun (LinearMap.mem_ker.mp k) ⟨p,m⟩)⟩
  · rintro ⟨h,k⟩
    exact ⟨h,LinearMap.mem_ker.mpr (funext fun p => (path_apply v p).trans (k _ p.property))⟩

omit [DecidableEq I] in
lemma Q_perm (q : w.Perm l) : Q w = Q l := by
  ext u
  rw [mem_Q,mem_Q,words_perm q]
  exact and_congr_right fun _ => ⟨fun h P p => h P (valid_perm p q),
    fun h P p => h P (valid_perm p q.symm)⟩

omit [DecidableEq I] in
lemma Q_sub (l : List I) : Q l ≤ words l := inf_le_left

omit [DecidableEq I] in
lemma mem_col : v ∈ Q l ↔ v ∈ words l ∧ col l v = 1 :=
  ⟨fun h => ⟨h.1,funext fun p => congrArg Multiplicative.ofAdd
    (congrFun (LinearMap.mem_ker.mp h.2) p)⟩,fun h =>
    ⟨h.1,LinearMap.mem_ker.mpr (funext fun p => congrArg Multiplicative.toAdd (congrFun h.2 p))⟩⟩

omit [DecidableEq I] in
@[simp] lemma path_wt (l w : List I) (p : Panel l) : path l (wt w) p = Plane.measure p.val w := by
  rw [path,app_wt]
omit [DecidableEq I] in
@[simp] lemma listen_wt (P : Probe I) (w : List I) : listen P (wt w)=Plane.measure P w := app_wt ..
omit [DecidableEq I] in
@[simp] lemma col_wt (l w : List I) : col l (wt w)=column l w := funext fun p =>
  congrArg Multiplicative.ofAdd (path_wt _ _ p)
omit [DecidableEq I] in
@[simp] lemma col_zero (l : List I) : col l 0=1 := by funext p;simp [col]
omit [DecidableEq I] in
@[simp] lemma col_add (l : List I) (v u : V I) : col l (v+u)=col l v * col l u := by
  funext p;simp [col]

lemma col_mem (m : v ∈ words l) : col l v ∈ Plane.span l := by
  refine induction (p:=fun w => col l w ∈ Plane.span l) m ?_ ?_ ?_
  · simp
  · intro w q;rw [col_wt];exact word_of q
  · intro a b _ _ h k;rw [col_add];exact Subgroup.mul_mem _ h k

lemma listen_row {P : Probe I} (h : P.valid l) (nd : l.Nodup) {s w t : List I}
    (q : (s++w++t).Perm l) : listen P (row s w t)=0 := by
  have g := h.perm (((q.map P.label).cons P.output).cons P.input)
  rw [List.map_append,List.map_append] at g
  have e := context_zero g
  let f := fun i : Env => Scalar.onto (fun z => comb (color i P.input) (color i P.output)
    ((s++z++t).map (color i ∘ P.label)))
  rw [read_row _ s t (nodup_inner (q.nodup_iff.mpr nd))]
  have eq : Scalar.onto (fun z => listen P (wt (s++z++t))) =
      (fun l m r => ∑ i ∈ P.vars.powerset, f i l m r) := by
    funext l m r
    simp only [listen_wt,f,Scalar.onto,Plane.measure,Plane.total]
    split <;> simp
  rw [eq,Scalar.spread_sum]
  refine Eq.trans (sum_congr rfl ?_) e
  intro i _
  dsimp only [Plane.context]
  rw [Scalar.spread_map,Scalar.spread_map]
  apply congrArg (Scalar.spread _)
  funext l m r
  simp [f,Scalar.onto,List.map_map,Function.comp_def]

theorem rel_Q (nd : l.Nodup) : rel l ≤ Q l := by
  apply rel_le
  intro s w t q
  exact mem_Q.mpr ⟨rel_words _ (row_mem q),fun _ p => listen_row p nd q⟩
lemma plus_Q (nd : l.Nodup) : plus l ≤ Q l := (plus_rel _).trans (rel_Q nd)

omit [DecidableEq I] in
lemma rename_Q {J : Type} (m : v ∈ Q l) (f : I → J) : rename f v ∈ Q (l.map f) := by
  rw [mem_Q] at m ⊢
  refine ⟨rename_mem f m.1,?_⟩
  intro p h
  let P : Probe I := ⟨p.vars,p.input,p.output,p.label ∘ f⟩
  have ok : P.valid l := by simpa only [Probe.valid,List.map_map,P] using h
  refine Eq.trans ?_ (m.2 P ok)
  apply eq_on (f:=(listen p).comp (rename f)) m.1
  intro w _;simp [P,Plane.measure,Function.comp_def]

lemma Pair.tau_Q (p : Pair x y l) (m : v ∈ Q l) : tau x y v ∈ Q l := by
  rw [←Q_perm p.perm];exact rename_Q m _
lemma Pair.diff_Q (p : Pair x y l) (m : v ∈ Q l) : diff x y v ∈ Q l :=
  add_mem m (p.tau_Q m)

omit [DecidableEq I] in
lemma TwoNew.fresh (h : TwoNew x y l) : Fresh x y l :=
  ⟨h.pair.ne,fun m => (h.apart x m).1 rfl,fun m => (h.apart y m).2 rfl,h.nd⟩

end
end Br4.LV
