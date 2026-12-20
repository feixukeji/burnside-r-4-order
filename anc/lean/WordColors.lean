import SplitDetect

/-! A reading with specified terminal colors before summing over
orientations. We may contract at any specified label. -/
namespace Br4.LV
open Plane Finset
open Plane.Tone (zero axis)
noncomputable section
variable {I : Type} {l w : List I} {u : V I}
set_option maxHeartbeats 1000000

def see (r out : Tone) (g : I → Tone) := applyTo (fun w => comb r out (w.map g))
lemma see_wt (r out : Tone) (g : I → Tone) (w : List I) :
    see r out g (wt w) = comb r out (w.map g) := app_wt ..
def paint (P : Probe I) (v : V I) (c : Paint) :=
  see (c P.input) (c P.output) (c ∘ P.label) v

lemma listen_total (P : Probe I) (v : V I) :
    listen P v = Plane.total P.vars (paint P v) := by
  induction v using all_ind with
  | z => simp [paint,Plane.total]
  | m w => simp only [paint,listen_wt,Plane.measure,Plane.total,see_wt]
  | a _ _ h k =>
    rw [map_add,h,k,←total_add]
    simp only [Plane.total,paint,map_add]

lemma see_eq (m : u ∈ words l) (r out : Tone) {g f : I → Tone}
    (e : ∀ i ∈ l, g i = f i) : see r out g u=see r out f u := by
  apply eq_on m
  intro w p
  rw [see_wt,see_wt,List.map_congr_left (f:=g) (g:=f) (fun i h => e i (p.mem_iff.mp h))]

lemma see_dead (m : u ∈ words l) (r out : Tone) (g : I → Tone) {a : I} (ha : a ∈ l) (e : g a=zero) :
    see r out g u=0 := by
  apply zero_on m
  intro w p
  obtain ⟨s,v,rfl⟩ := List.mem_iff_append.mp (p.mem_iff.mpr ha)
  rw [see_wt,List.map_append,List.map_cons,e,comb,List.foldl_append]
  exact comb_zero _ _ _

lemma see_origin (r : Tone) (g : I → Tone) (v : V I) :
    see zero r g v = 0 := by
  induction v using all_ind with
  | z => simp
  | m w => rw [see_wt];exact comb_zero zero _ _
  | a _ _ h k => rw [map_add,h,k,add_zero]

lemma see_head (a : I) (r out : Tone) (g : I → Tone) (v : V I) :
    see r out g (frame [a] [] v) = see (bracket r (g a)) out g v := by
  induction v using all_ind with
  | z => simp
  | m w => rw [frame_wt,see_wt,List.append_nil,List.singleton_append,List.map_cons,see_wt];rfl
  | a _ _ h k => rw [map_add,map_add,h,k,map_add]

variable [DecidableEq I] {x y : I}
lemma Insertion.see_split (h : Insertion x y l) (m : u ∈ words l)
    (r out : Tone) (g : I → Tone) :
    see r out g (phi x y u) =
    see r out (fun i => if i=x then bracket (g x) (g y) else g i) u := by
  refine eq_on m (f:=(see r out g).comp (phi x y)) ?_
  intro w q
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp (q.mem_iff.mpr h.old)
  have e (v : List I) (off : x ∉ v) : v.map (fun i => if i=x then bracket (g x) (g y) else g i) =
      v.map g := List.map_congr_left (fun i k => if_neg (fun m : i=x => off (m ▸ k)))
  obtain ⟨p,k,_⟩ := h.avoids q
  simp only [LinearMap.comp_apply,h.phi_at q,map_add,see_wt,List.map_append,List.map_cons,e a p,e b k,
    if_true]
  simp only [comb,List.foldl_append]
  exact comb_pair _ _ _ _ _

omit [DecidableEq I] in
lemma pre_Q (a : I) (m : u ∈ Q l) : frame [a] [] u ∈ Q (a::l) := by
  refine mem_Q.mpr ⟨by simpa using frame_mem [a] [] (Q_sub _ m),?_⟩
  intro P h
  let G := fun (r : Tone) (c : Paint) =>
    see r (c P.output) (c ∘ P.label) u
  have k : Good P.vars (P.input :: P.label a :: P.output :: l.map P.label) :=
    h.perm ((List.Perm.swap _ _ _).cons _)
  have d : Depends (P.output::l.map P.label) (G axis) := by
    intro f g eq
    unfold G
    rw [eq _ List.mem_cons_self]
    exact see_eq (Q_sub _ m) _ _ fun i hi => eq _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hi))
  have close : Reduced (P.output::l.map P.label) G := by
    intro v ρ i hv
    let R : Probe I := ⟨v,i,ρ P.output,ρ ∘ P.label⟩
    have g : R.valid l := by simpa only [Probe.valid,R,List.map_cons,List.map_map] using hv
    have z := (mem_Q.mp m).2 R g
    rw [listen_total] at z
    exact z
  rw [listen_total]
  refine Eq.trans ?_ (contract d (fun _ => see_origin _ _ _) close k)
  apply sum_congr rfl
  intro _ _
  exact see_head _ _ _ _ _

omit [DecidableEq I] in
lemma post_Q (a : I) (m : u ∈ Q l) : frame [] [a] u ∈ Q (a::l) := by
  have e := rev_Q (pre_Q a (rev_Q m))
  rwa [rev_frame,List.reverse_singleton,List.reverse_nil,rev_rev] at e

end
end Br4.LV
