import PairSum

/-! Four-terminal tests. Symmetrizing the matching xd | ye in x,y
gives the sum of the two orientations of de, with x,y fixed. -/
namespace Br4.Plane
open Tone Port Finset
noncomputable section
variable {I J : Type} [DecidableEq I] [DecidableEq J] {x y : I} {l w : List I}
set_option maxHeartbeats 1000000

def extra (d e : J) (u v : Tone) := put d e u v (fun _ => axis)
def paint4 (x y d e : J) := put x y (some (0,false) : Token) (some (1,false))
  (put d e (some (0,true)) (some (1,true)) (fun _ => none))

lemma Fresh.four (h : Fresh x y l) {d e : I} (hd : d ∈ l) (he : e ∈ l) (ne : d ≠ e) :
    Good {1} ((x::y::l).map (paint4 x y d e)) := by
  obtain ⟨s,q⟩ : ∃ s, (d::e::s).Perm l :=
    ⟨_,List.cons_perm_iff_perm_erase.mpr ⟨hd,List.cons_perm_iff_perm_erase.mpr
      ⟨(List.mem_erase_of_ne ne.symm).mpr he,List.Perm.refl _⟩⟩⟩
  have nd := q.nodup_iff.mpr h.nd
  simp only [List.nodup_cons,List.mem_cons,not_or] at nd
  have a : Fresh d e s := ⟨ne,nd.1.2,nd.2.1,nd.2.2⟩
  rw [paint4,h.selection]
  refine Good.perm ?_ (((q.symm.map _).cons _).cons _)
  rw [a.selection]
  have b : Good ∅ (some (0,false) :: some (0,true) :: s.map (fun _ => none)) :=
    (blank s).add_pair (0,false) (by simp) (Finset.Subset.refl _) (by simp) (by simp)
  have g := b.augment 1 (by decide) (by simp)
  exact g.perm (((List.Perm.swap _ _ _).cons (some (0,false))).trans
    (move_two [some (1,false),some (1,true)] _ _ _).symm)

def term (x y : I) (w : List I) (d e : Port I) := event w (polar x y (extra d e t p))

def Fresh.fourCoord (h : Fresh x y l) (d e : Port I) : Vector (x::y::l) →* Bit :=
  if m : d ∈ ports l ∧ e ∈ ports l ∧ d ≠ e then
    coord ((h.on_ports.four m.1 m.2.1 m.2.2).perm ((ports_order _ _ _).symm.map _))
  else 1

lemma color4 (x y d e : J) :
    color ∅ ∘ paint4 x y d e = put x y p p (extra d e t t) ∧
    color {1} ∘ paint4 x y d e = put x y p t (extra d e t p) := by
  constructor <;> funext i <;> simp only [paint4,extra,put,Function.comp_apply] <;>
    split_ifs <;> rfl

lemma Fresh.four_read (h : Fresh x y l) (w : List I) {d e : Port I} (hd : d ∈ ports l)
    (he : e ∈ ports l) (ne : d ≠ e) :
    (h.fourCoord d e (column _ w)).toAdd =
    event w (put (actor x) (actor y) p p (extra d e t t)) + term x y w d e := by
  have g : ({1} : Env).powerset = {∅,{1}} := by decide
  rw [fourCoord,dif_pos (And.intro hd (And.intro he ne)),coord_col,toAdd_ofAdd,total,g,
    sum_insert (by simp),sum_singleton,(color4 ..).1,(color4 ..).2]
  rfl

lemma exchange4 (x y d e : J) (ne : d ≠ e) :
    put x y t p (extra d e t p) = switch ∘ put x y p t (extra e d t p) := by
  funext i
  simp only [extra,put,Function.comp_apply]
  split_ifs <;> first | rfl | grind

lemma Fresh.four_diff (h : Fresh x y l) (w : List I) {d e : Port I} (hd : d ∈ ports l)
    (he : e ∈ ports l) (ne : d ≠ e) :
    (h.fourCoord d e (h.D (column _ w))).toAdd = sym (term x y w) d e := by
  rw [apply_D,tau_col,map_mul,toAdd_mul,h.four_read _ hd he ne,h.four_read _ hd he ne,
    h.event_swap,term,term,polar,h.event_swap,exchange4 _ _ _ _ ne,event_switch,
    add_add_add_comm,CharTwo.add_self_eq_zero,zero_add]
  rfl

def Fresh.psi (h : Fresh x y l) : Vector (x::y::l) →* Bit where
  toFun v := Multiplicative.ofAdd (wedge (ports l) (fun d e => (h.fourCoord d e v).toAdd))
  map_one' := by simp [wedge_zero]
  map_mul' _ _ := by simp only [map_mul,toAdd_mul,wedge_add,ofAdd_add]

lemma Fresh.psi_col (h : Fresh x y l) (w : List I) :
    h.psi (h.D (column _ w)) = Multiplicative.ofAdd (both (ports l) (term x y w)) :=
  congrArg Multiplicative.ofAdd (wedge_eq (ports_nd h.nd) (fun _ a _ b => h.four_diff w a b))

end
end Br4.Plane
