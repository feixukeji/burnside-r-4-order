import SplitRoot

/-! Reindex the fiber of the initial pattern X A X by the two
orientations of the root and the fiber of the shortened word A ... . -/
namespace Br4.Plane
open Finset
variable {I J A : Type} [DecidableEq I] [DecidableEq J] [CommMonoid A] {x y : I}
  {l : List I} {f : I → J} {a : J} {b : List J}
set_option maxHeartbeats 1000000

def exchange23 {T : Type} : List T → List T
  | i::j::k::w => i::k::j::w
  | w => w

lemma exchangeTwice {T : Type} (u : List T) : exchange23 (exchange23 u) = u := by
  match u with
  | [] | [_] | [_,_] | _::_::_::_ => rfl

lemma exchange_fiber (l : List I) (f : I → J) (v w : List J) (e : exchange23 v=w)
    (u : List I) (m : u ∈ lifts l f v) : exchange23 u ∈ lifts l f w := by
  obtain ⟨q,rfl⟩ := lifts_iff.mp m
  rw [←e,lifts_iff]
  match u with
  | [] | [_] | [_,_] => exact ⟨q,rfl⟩
  | _::_::_::_ => exact ⟨((List.Perm.swap _ _ _).cons _).trans q,rfl⟩

def between (x y : I) (v : List I) (o : Bool) :=
  exchange23 (if o then x::y::v else y::x::v)

lemma Double.prefix (h : Double x y l f) (G : List I → A) (a : J) (b : List J) :
    (∏ u ∈ lifts (x::y::l) f (f x::a::f x::b), G u) =
    ∏ v ∈ lifts l f (a::b), G (between x y v true) * G (between x y v false) := by
  let S := lifts (x::y::l) f (f x::f x::a::b)
  have eq : (∏ u ∈ S, G (exchange23 u)) =
      ∏ u ∈ lifts (x::y::l) f (f x::a::f x::b), G u := by
    apply prod_bij' (fun v _ => exchange23 v) (fun v _ => exchange23 v)
    · exact exchange_fiber _ _ _ _ rfl
    · exact exchange_fiber _ _ _ _ rfl
    · exact fun v _ => exchangeTwice v
    · exact fun v _ => exchangeTwice v
    · intros;rfl
  have short (v : List I) (m : v ∈ lifts l f (a::b)) : x::v ∈ lifts (x::l) f (f x::a::b) :=
    lifts_iff.mpr ⟨(lifts_iff.mp m).1.cons _,by rw [List.map_cons,(lifts_iff.mp m).2]⟩
  rw [←eq]
  let T := lifts l f (a::b)
  let g := fun t : List I × Bool => G (between x y t.1 t.2)
  refine Eq.trans ?_ ((prod_product T univ g).trans ?_)
  · symm
    apply prod_bij (fun u _ => if u.2 then x::y::u.1 else y::x::u.1)
    · intro u m
      exact h.to_long (a:=[]) (short _ (mem_product.mp m).1) _
    · rintro ⟨v,r⟩ _ ⟨u,s⟩ _ e
      have ne := h.diff
      cases r <;> cases s <;> simp [ne,ne.symm] at e ⊢ <;> exact e
    · intro w hw
      obtain ⟨r,m,o,e⟩ := h.from_long (a:=[]) (b:=a::b) hw
      obtain ⟨s,t,rfl,g,hs,ht⟩ := h.short (a:=[]) (b:=a::b) m
      have z := List.map_eq_nil_iff.mp hs
      subst s
      exact ⟨(t,o),mem_product.mpr ⟨lifts_iff.mpr ⟨g,ht⟩,mem_univ _⟩,e⟩
    · intros;rfl
  · exact prod_congr rfl (fun _ _ => Fintype.prod_bool _)

end Br4.Plane
