import PlaneSpread
import PlaneRun

/-! A pair has endpoints (i,false) and (i,true). Pair 0 is
distinguished. The other pairs are summed over the two orientations.
Unselected positions carry the vector v. -/
namespace Br4.Plane
open Tone Finset
abbrev Mark := ℕ × Bool
abbrev Token := Option Mark
abbrev Seq := List Token
abbrev Env := Finset ℕ
abbrev Paint := Token → Tone

def mate (a : Mark) : Mark := (a.1,!a.2)
@[simp] lemma mate_mate (a : Mark) : mate (mate a) = a := by simp [mate]
@[simp] lemma mate_ne (a : Mark) : mate a ≠ a := by obtain ⟨i,b⟩ := a; cases b <;> simp [mate]

def plane (b : Bool) : Tone := if b then t else p
def shade (s : Env) (a : Mark) := xor a.2 (decide (a.1 ∈ s))
def color (s : Env) : Paint
  | none => axis
  | some a => plane (shade s a)
@[simp] lemma color_axis (u : Env) : color u none = axis := rfl
@[simp] lemma color_mark (u : Env) (a : Mark) : color u (some a) = plane (shade u a) := rfl
@[simp] lemma shade_mate (s : Env) (a : Mark) : shade s (mate a) = !shade s a := by
  simp only [mate,shade]
  cases a.2 <;> simp

lemma live (s : Env) (x : Token) : color s x ∈ alive := by
  cases x with
  | none => rw [color_axis];decide
  | some a => rw [color_mark];cases shade s a <;> decide

lemma not_dead (s : Env) (x : Token) : color s x ≠ zero := by
  have h := live s x
  intro e
  rw [e] at h
  exact absurd h (by decide)

def selected (l : Seq) := l.filterMap id

structure Good (s : Env) (l : Seq) : Prop where
  distinct : (selected l).Nodup
  both : ∀ a : Mark, some a ∈ l → some (mate a) ∈ l
  active : ∀ a : Mark, some a ∈ l → a.1 ≠ 0 → a.1 ∈ s
  fixed : 0 ∉ s

variable {s u : Env} {l r : Seq} {a b : Mark}

lemma Good.perm (h : Good s l) (p : r.Perm l) : Good s r :=
  ⟨(p.filterMap id).nodup_iff.mpr h.distinct,
    fun _ ha => p.mem_iff.mpr (h.both _ (p.mem_iff.mp ha)),
    fun _ ha => h.active _ (p.mem_iff.mp ha),h.fixed⟩

lemma none_ok : Good s (none::l) ↔ Good s l := by
  constructor
  · intro h
    exact ⟨h.distinct,fun a ha => by simpa using h.both a (List.mem_cons_of_mem _ ha),
      fun a ha => h.active a (List.mem_cons_of_mem _ ha),h.fixed⟩
  · intro h
    exact ⟨h.distinct,fun a ha => List.mem_cons_of_mem _ (h.both _ (by simpa using ha)),
      fun a ha => h.active _ (by simpa using ha),h.fixed⟩

lemma selected_iff : a ∈ selected l ↔ some a ∈ l := by simp [selected]

lemma Good.fresh (h : Good s (some a::l)) : some a ∉ l :=
  fun g => (List.nodup_cons.mp h.distinct).1 (selected_iff.mpr g)

lemma Good.fresh₂ (h : Good s (some a::some b::l)) : some b ∉ l :=
  fun g => (List.nodup_cons.mp (List.nodup_cons.mp h.distinct).2).1 (selected_iff.mpr g)

lemma Good.partners (h : Good s (some a::some b::l)) (e : a.1=b.1) : b = mate a := by
  have n : a ≠ b := by intro eq;exact h.fresh (by simp [eq])
  obtain ⟨i,x⟩ := a
  obtain ⟨j,y⟩ := b
  change i=j at e
  subst j
  cases x <;> cases y <;> first | rfl | exact absurd rfl n

lemma Good.remove_pair (h : Good s (some a::some (mate a)::l)) : Good s l := by
  have m := h.distinct
  refine ⟨(List.nodup_cons.mp (List.nodup_cons.mp m).2).2,?_,
    fun c hc => h.active c (by simp [hc]),h.fixed⟩
  intro c hc
  have t := h.both c (by simp [hc])
  rcases List.mem_cons.mp t with e|t
  · have z := congrArg mate (Option.some.inj e)
    rw [mate_mate] at z
    exact (h.fresh₂ (z ▸ hc)).elim
  rcases List.mem_cons.mp t with e|t
  · have z := congrArg mate (Option.some.inj e)
    rw [mate_mate,mate_mate] at z
    exact (h.fresh (by rw [z] at hc; simp [hc])).elim
  exact t

def total (s : Env) (f : Paint → F) : F := ∑ r ∈ s.powerset, f (color r)
lemma total_add (s : Env) (f g : Paint → F) :
    total s (fun c => f c+g c) = total s f+total s g := by simp [total,sum_add_distrib]

lemma split_env (hi : i ∈ s) (f : Env → F) :
    (∑ r ∈ s.powerset, f r) = ∑ r ∈ (s.erase i).powerset, (f r + f (insert i r)) := by
  have h : s.powerset = (s.erase i).powerset ∪ ((s.erase i).powerset.image (insert i)) := by
    rw [←powerset_insert,insert_erase hi]
  have outside {r : Env} (hr : r ∈ (s.erase i).powerset) : i ∉ r :=
    fun m => notMem_erase _ _ ((mem_powerset.mp hr) m)
  rw [h,sum_union,sum_image,sum_add_distrib]
  · intro r hr t ht eq
    have z := congrArg (fun w : Env => w.erase i) eq
    simpa [outside hr,outside ht] using z
  · rw [disjoint_left]
    rintro r hr ht
    obtain ⟨u,_,rfl⟩ := mem_image.mp ht
    exact outside hr (mem_insert_self _ _)

end Br4.Plane
