import ProfileSum

/-! Apply the product and kernel identities to full multiplicity profiles
in the actual layer modulo the Engel ideal. A profile uses a multiset
of old labels, and the chosen new-to-old map realizes its multiplicities. -/
namespace Br4.Polar
open Burnside Subgroup Finset Lists
noncomputable section
variable {s i : ℕ} {H : Type*} [CommGroup H]
set_option maxHeartbeats 900000

def marks (p : Fin (i+1) → Fin s) : Multiset (Fin s) := (List.finRange (i+1)).map p

def profiles (s i : ℕ) := (univ.image (marks (s:=s) (i:=i))).filter
  (fun m => ∀ j : Fin s, j ∈ m)
abbrev Profile (s i : ℕ) := ↥(profiles s i)

lemma realizes (a : Profile s i) : ∃ p, marks (i:=i) p = a.val := by
  obtain ⟨p,_,h⟩ := mem_image.mp (mem_filter.mp a.property).1
  exact ⟨p,h⟩

lemma marks_of_list (l : Letters s) (h : l.length=i+1) :
    ∃ p : Fin (i+1) → Fin s, marks p = (l : Multiset (Fin s)) := by
  have g : ∀ n : ℕ, l.length=n → ∃ p : Fin n → Fin s, (List.finRange n).map p = l := by
    intro n e
    subst n
    exact ⟨l.get,by rw [←List.ofFn_eq_map,List.ofFn_get]⟩
  obtain ⟨p,e⟩ := g _ h
  exact ⟨p,congrArg (fun w : Letters s => (w : Multiset (Fin s))) e⟩

/-- Choose a least frequent old label for the initial mark. In particular
it is a singleton whenever any singleton is available. -/
lemma rooted_plan (a : Profile s i) :
    ∃ f : Fin (i+1) → Fin s, marks f = a.val ∧ ∀ j, a.val.count (f 0) ≤ a.val.count j := by
  obtain ⟨g,hg⟩ := realizes a
  obtain ⟨x,_,hx⟩ := Finset.exists_min_image (univ : Finset (Fin s))
    (fun j => a.val.count j) ⟨g 0,mem_univ _⟩
  have k : x ∈ (List.finRange (i+1)).map g := by
    change x ∈ marks g
    rw [hg];exact (mem_filter.mp a.property).2 x
  obtain ⟨u,v,e⟩ := List.mem_iff_append.mp k
  have m : ((x :: (u++v) : List (Fin s)) : Multiset (Fin s)) = a.val := by
    rw [←hg,marks,e];exact Multiset.coe_eq_coe.mpr List.perm_middle.symm
  have make (w : List (Fin s)) (n : ℕ) (len : w.length=n) :
      ∃ f : Fin n → Fin s, (List.finRange n).map f = w := by
    subst n
    exact ⟨w.get,by rw [←List.ofFn_eq_map,List.ofFn_get]⟩
  obtain ⟨f,hf⟩ := make (x::(u++v)) (i+1) (by
    have r := congrArg List.length e
    simp at r ⊢;omega)
  have first : f 0 = x := by rw [List.finRange_succ,List.map_cons] at hf;exact (List.cons.inj hf).1
  refine ⟨f,?_,fun j => by rw [first];exact hx j (mem_univ j)⟩
  rw [marks,hf,m]

def plan (a : Profile s i) := Classical.choose (rooted_plan a)
lemma plan_eq (a : Profile s i) : marks (plan a) = a.val := (Classical.choose_spec (rooted_plan a)).1
lemma least_root (a : Profile s i) (j : Fin s) : a.val.count (plan a 0) ≤ a.val.count j :=
  (Classical.choose_spec (rooted_plan a)).2 j

def FullInput (s i : ℕ) := {z : Inputs s i // range s ⊆ letters s i z}
def label (z : FullInput s i) : Profile s i := by
  refine ⟨inputsList s i z.val,mem_filter.mpr ⟨?_,?_⟩⟩
  · obtain ⟨p,h⟩ := marks_of_list _ (inputs_len _ _ z.val)
    exact mem_image.mpr ⟨p,mem_univ _,h⟩
  · intro j
    exact (inputs_mem _ _ _ _).mp (z.property (mem_range.mpr j.isLt))

def raw (z : FullInput s i) : K s i := by
  refine ⟨entry s i z.val,?_⟩
  rw [K,kernel_eq_span]
  exact Subgroup.subset_closure ⟨_,z.property,rfl⟩

def generator (z : FullInput s i) : Space s i := project s i (raw z)
def profile (a : Profile s i) : Subgroup (Space s i) :=
  closure {v | ∃ z, label z = a ∧ v = generator z}

theorem profiles_span (s i : ℕ) : iSup (profile (s:=s) (i:=i)) = ⊤ := by
  let V := iSup (profile (s:=s) (i:=i))
  let T := V.comap (project s i)
  have le : K s i ≤ T.map (K s i).subtype := by
    conv_lhs => rw [K,kernel_eq_span]
    rw [closure_le]
    rintro _ ⟨z,hz,rfl⟩
    let b : FullInput s i := ⟨z,hz⟩
    have m : generator b ∈ profile (label b) :=
      Subgroup.subset_closure ⟨_,rfl,rfl⟩
    exact ⟨raw b,mem_iSup_of_mem (label b) m,rfl⟩
  rw [eq_top_iff]
  intro v _
  obtain ⟨w,rfl⟩ := QuotientGroup.mk'_surjective (relations s i) v
  obtain ⟨u,hu,h⟩ := le w.property
  have eq : u=w := Subtype.ext h
  subst u
  exact hu

/-- A postcomposition can be any target homomorphism, for example
a chosen projection onto a quotient of the multilinear group. -/
def test (hi : 4 ≤ i) (p : Marks.multilinear (i+1) →* H) (a : Profile s i) :=
  p.comp (onQuotient hi (plan a))

theorem cross_zero (hi : 4 ≤ i) (p : Marks.multilinear (i+1) →* H)
    (a b : Profile s i) (ne : a ≠ b) : profile b ≤ (test hi p a).ker := by
  rw [profile,closure_le]
  rintro _ ⟨z,rfl,rfl⟩
  rw [SetLike.mem_coe,MonoidHom.mem_ker]
  change p (polar (plan a) (entry s i z.val)) = 1
  have mismatch : ¬(inputsList s i z.val).Perm ((List.finRange (i+1)).map (plan a)) := by
    intro eq
    exact ne (Subtype.ext ((plan_eq a).symm.trans (Multiset.coe_eq_coe.mpr eq.symm)))
  rw [other _ _ mismatch,map_one]

local instance ab : CommGroup (Space s i) := {
  inferInstanceAs (Group (Space s i)) with
  mul_comm := by
    intro u v
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (relations s i) u
    obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective (relations s i) v
    rw [←map_mul,←map_mul,show a*b=b*a from Subtype.ext (layer_comm _ _ _ _)] }

theorem kernel (hi : 4 ≤ i) (p : Marks.multilinear (i+1) →* H) :
    (collect (test (s:=s) hi p)).ker = ⨆ a, (profile a ⊓ (test hi p a).ker) :=
  kernel_join _ _ (profiles_span s i) (cross_zero hi p)

theorem ranks (hi : 4 ≤ i) (p : Marks.multilinear (i+1) →* H) :
    Nat.card (collect (test (s:=s) hi p)).range =
      ∏ a : Profile s i, Nat.card ((profile a).map (test hi p a)) :=
  product_range _ _ (profiles_span s i) (cross_zero hi p)

theorem reduced_product (hi : 4 ≤ i) (p : Marks.multilinear (i+1) →* H) :
    Engel.reduced s i =
      (∏ a : Profile s i, Nat.card ((profile a).map (test hi p a))) *
      Nat.card (⨆ a : Profile s i, (profile a ⊓ (test hi p a).ker) : Subgroup (Space s i)) := by
  rw [←kernel hi p,←ranks hi p,←index_ker,index_mul_card,cardinal]

end
end Br4.Polar
