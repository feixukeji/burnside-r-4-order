import PairCount

/-! All terminals, including the basePoint and the output. -/
namespace Br4.Plane
open Tone Finset
noncomputable section

inductive Port (I : Type)
  | basePoint | tip | actor (i : I)
  deriving DecidableEq

open Port
variable {I J : Type} [DecidableEq I] [DecidableEq J] {x y : I} {l w : List I}
set_option maxHeartbeats 950000

def ports (l : List I) : List (Port I) := basePoint :: tip :: l.map actor
def event (w : List I) (c : Port I → Tone) :=
  comb (c basePoint) (c tip) (w.map (c ∘ actor))

omit [DecidableEq I] in
lemma ports_nd (nd : l.Nodup) : (ports l).Nodup := by
  have h := nd.map (f:=@actor I) (by intro a b e;exact actor.inj e)
  simp [ports,h]

omit [DecidableEq I] in
lemma ports_perm (g : w.Perm l) : (ports w).Perm (ports l) :=
  ((g.map actor).cons _).cons _

omit [DecidableEq I] in
lemma Fresh.on_ports (h : Fresh x y l) : Fresh (actor x) (actor y) (ports l) :=
  ⟨fun e => h.diff (actor.inj e),by simp [ports,h.left],by simp [ports,h.right],ports_nd h.nd⟩

omit [DecidableEq I] in
lemma ports_order (x y : I) (l : List I) :
    (actor x::actor y::ports l).Perm (ports (x::y::l)) :=
  ((List.perm_middle (l₁:=[basePoint,tip])).trans
    (List.perm_middle.cons (actor x))).symm

def put (x y : J) {A : Type} (u v : A) (f : J → A) (i : J) :=
  if i=x then u else if i=y then v else f i

lemma Fresh.put_map {u v : Tone} (h : Fresh x y l) (f : I → Tone) (q : w ⊆ l) :
    w.map (put x y u v f) = w.map f := by
  apply List.map_congr_left
  intro i hi
  simp [put,(h.apart _ q i hi).1,(h.apart _ q i hi).2]

lemma Fresh.selection (h : Fresh x y l) (f : I → Token) (u v : Token) :
    (x::y::l).map (put x y u v f) = u :: v :: l.map f := by
  have k : l.map (put x y u v f) = l.map f := by
    apply List.map_congr_left
    intro i hi
    have p := h.apart l (List.Subset.refl _) i hi
    simp [put,p.1,p.2]
  rw [List.map_cons,List.map_cons,k];simp [put,h.diff.symm]

omit [DecidableEq J] in
lemma blank (l : List J) : Good ∅ (l.map (fun _ => none)) := by
  induction l with
  | nil => exact ⟨by simp [selected],by simp,by simp,by simp⟩
  | cons _ _ ih => exact none_ok.mpr ih

def fixed (x y : J) := put x y (some (0,false) : Token) (some (0,true)) (fun _ => none)

lemma Fresh.two (h : Fresh x y l) : Good ∅ ((x::y::l).map (fixed x y)) := by
  rw [fixed,h.selection]
  exact (blank l).add_pair (0,false) (by simp) (Finset.Subset.refl _) (by simp) (by simp)

def usePorts {s : Env} {f : Port I → Token} (g : Good s ((ports l).map f)) : Panel l :=
  ⟨⟨s,f basePoint,f tip,f ∘ actor⟩,by simpa only [ports,List.map_cons,List.map_map,Probe.valid] using g⟩

def coord {s : Env} {f : Port I → Token} (g : Good s ((ports l).map f)) : Vector l →* Bit where
  toFun v := v (usePorts g)
  map_one' := rfl
  map_mul' _ _ := rfl

omit [DecidableEq I] in
lemma coord_col {s : Env} {f : Port I → Token} (g : Good s ((ports l).map f)) (w : List I) :
    coord g (column _ w) = Multiplicative.ofAdd (total s (fun c => event w (c ∘ f))) := rfl

def Fresh.ends (h : Fresh x y l) : Vector (x::y::l) →* Bit :=
  coord (h.on_ports.two.perm ((ports_order x y l).symm.map _))

def polar (x y : I) (g : Port I → Tone) := put (actor x) (actor y) p t g
def simple (x y : I) := polar x y (fun _ => axis)

lemma Fresh.ends_col (h : Fresh x y l) (w : List I) :
    h.ends (column _ w) = Multiplicative.ofAdd (event w (simple x y)) := by
  rw [ends,coord_col]
  have z : color ∅ ∘ fixed (actor x) (actor y) = simple x y := by
    funext i
    simp only [simple,polar,fixed,Function.comp_apply,put]
    split_ifs <;> rfl
  simp [total,z]

def switch : Tone → Tone
 | p => t
 | t => p
 | a => a

omit [DecidableEq I] in
lemma event_switch (w : List I) (c : Port I → Tone) : event w (switch ∘ c) = event w c := by
  have a (u v : Tone) : bracket (switch u) (switch v) = switch (bracket u v) := by
    cases u <;> cases v <;> rfl
  have d (u v : Tone) : dot (switch u) (switch v) = dot u v := by
    cases u <;> cases v <;> rfl
  have go (v : List I) (r : Tone) : (v.map ((switch ∘ c) ∘ actor)).foldl bracket (switch r) =
      switch ((v.map (c ∘ actor)).foldl bracket r) := by
    induction v generalizing r with
    | nil => rfl
    | cons i v ih => simp only [List.map_cons,List.foldl_cons,Function.comp_apply,a,ih]
  exact (congrArg (fun u => dot u (switch (c tip))) (go w (c basePoint))).trans (d _ _)

lemma Fresh.event_swap (h : Fresh x y l) (w : List I) (f : Port I → Tone) (u v : Tone) :
    event (w.map (Equiv.swap x y)) (put (actor x) (actor y) u v f) =
    event w (put (actor x) (actor y) v u f) := by
  have a : put (actor x) (actor y) u v f ∘ actor ∘ Equiv.swap x y =
      put (actor x) (actor y) v u f ∘ actor := by
    funext i
    by_cases g : i=x
    · subst i;simp [put,h.diff.symm]
    by_cases k : i=y
    · subst i;simp [put,g]
    simp [put,Equiv.swap_apply_of_ne_of_ne g k,g,k]
  simp only [event,List.map_map,Function.comp_assoc,a]
  rfl

theorem Fresh.ends_D (h : Fresh x y l) :
    span (x::y::l) ≤ (h.ends.comp h.D).ker := by
  have z : put (actor x) (actor y) t p (fun _ => axis) = switch ∘ simple x y := by
    funext i;simp only [simple,polar,put,Function.comp_apply];split_ifs <;> rfl
  apply span_le
  intro w _
  rw [MonoidHom.mem_ker,MonoidHom.comp_apply,apply_D,tau_col,map_mul,ends_col,ends_col,
    simple,polar,h.event_swap,z,event_switch,simple,polar,←ofAdd_add,CharTwo.add_self_eq_zero,ofAdd_zero]

end
end Br4.Plane
