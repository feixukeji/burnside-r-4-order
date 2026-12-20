import ReadBundles

/-! If the initial label occurs once, the ordinary fibers are
exactly the rooted fibers after adjoining the first mark. -/
namespace Br4.Plane
open Finset
variable {I J : Type} [DecidableEq I] [DecidableEq J] {x : I} {l : List I}
  {f : I → J} {v : List J}

lemma single_root {A : Type} [CommMonoid A] (G : List I → A) (m : f x ∉ l.map f) :
    (∏ w ∈ lifts (x::l) f (f x::v), G w) = ∏ w ∈ lifts l f v, G (x::w) := by
  symm
  apply prod_bij (fun w _ => x::w)
  · intro w h
    obtain ⟨q,e⟩ := lifts_iff.mp h
    exact lifts_iff.mpr ⟨q.cons _,by rw [List.map_cons,e]⟩
  · intro a _ b _ h;exact (List.cons.inj h).2
  · intro w hw
    obtain ⟨q,e⟩ := lifts_iff.mp hw
    obtain ⟨i,t,rfl,hi,r⟩ := List.map_eq_cons_iff.mp e
    have ix : i=x := (List.mem_cons.mp (q.mem_iff.mp List.mem_cons_self)).resolve_right
      (fun p => m (List.mem_map.mpr ⟨_,p,hi⟩))
    subst i
    exact ⟨t,lifts_iff.mpr ⟨q.cons_inv,r⟩,rfl⟩
  · intros;rfl

end Br4.Plane
namespace Br4.Polar
open Subgroup Finset
noncomputable section
variable {s i : ℕ}
set_option maxHeartbeats 1000000

def initial (p : Profile s i) := plan p 0
def actors (p : Profile s i) := (Cubic.letters i).map (plan p)

lemma all_labels (p : Profile s i) :
    (↑(initial p::actors p) : Multiset (Fin s)) = p.val := by
  rw [←plan_eq,marks,←Cubic.root,List.map_cons];rfl

lemma counts (p : Profile s i) (j : Fin s) :
    (initial p::actors p).count j = p.val.count j := by
  rw [←Multiset.coe_count,all_labels]

lemma no_other {p : Profile s i} (one : p.val.count (initial p) = 1) :
    initial p ∉ actors p := by
  rw [←counts,List.count_cons_self] at one
  exact List.count_eq_zero.mp (by omega)

lemma classes (p : Profile s i) :
    Plane.light (initial p::actors p) = ordinary p := by
  ext j
  rw [Plane.light_mem,counts,ordinary_iff,and_iff_right (show 0 < _ from supported p j)]

lemma under_three {p : Profile s i} (h : admissible p) :
    Plane.bounded (initial p::actors p) := fun j => (counts p j).trans_le (h j)

lemma remove_initial {u : List (Fin s)} {x : Fin s} (m : x ∉ u) :
    Plane.light (x::u) = insert x (Plane.light u) := by
  ext j
  rw [mem_insert,Plane.light_mem,Plane.light_mem]
  by_cases h : x=j
  · subst j;rw [List.count_cons_self,List.count_eq_zero.mpr m];simp
  rw [List.count_cons_of_ne h];simp [Ne.symm h]

lemma light_size {u : List (Fin s)} {x : Fin s} (m : x ∉ u) :
    (Plane.light (x::u)).card = (Plane.light u).card + 1 := by
  rw [remove_initial m,card_insert_of_notMem (by simp [Plane.light,m])]

theorem single_in (hi : 4 ≤ i) {p : Profile s i} (one : p.val.count (initial p) = 1) :
    Plane.bundles (Cubic.letters i) (plan p) ≤ (profile p).map (inspect hi p) := by
  apply Plane.bundles_le
  intro v q
  have r := read_in hi p (initial p::v) (by rw [←Cubic.root,List.map_cons];exact q.cons _)
  rw [←Cubic.root,initial,Plane.single_root _ (show plan p 0 ∉ (Cubic.letters i).map (plan p) from
    no_other one)] at r
  have eq : (∏ w ∈ Plane.lifts (Cubic.letters i) (plan p) v, reading hi (0::w)) =
      Plane.bundle (Cubic.letters i) (plan p) v :=
    prod_congr rfl fun _ h => at_atom hi (Plane.lifts_iff.mp h).1
  rwa [eq] at r

theorem single_bound (hi : 4 ≤ i) {p : Profile s i} (h : admissible p)
    (one : p.val.count (initial p) = 1) (m : 2 ≤ (ordinary p).card) :
    2^b (ordinary p).card ≤ viewSize hi p := by
  have eq : (ordinary p).card = (Plane.light (actors p)).card+1 := by
    rw [←classes];exact light_size (no_other one)
  have k := Plane.bundles_lower _ (plan p) (List.nodup_cons.mp (Cubic.nod i)).2
    (Plane.bounded_tail (under_three h)) (by change 0 < (Plane.light (actors p)).card;omega)
  rw [eq]
  haveI : Finite ((profile p).map (inspect hi p)) :=
    Finite.of_surjective _ ((inspect hi p).subgroupMap_surjective (profile p))
  exact k.trans (card_le_of_le (single_in hi one))

end
end Br4.Polar
