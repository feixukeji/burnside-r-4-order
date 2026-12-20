import SeedIntersect

/-! Three cyclic relations give a single star modulo a four-letter
correction. Two choices of the four letters then remove the correction. -/
namespace Br4.Cyclic
open Burnside Finset Subgroup Polar
noncomputable section
variable {r : ℕ} {C D : Finset (Fin r)} {v : Space r (r+1)}
set_option maxHeartbeats 1600000

def spoke (h : 4≤r+1) (i : Fin r) :=
  ∏ j ∈ univ \ ({i} : Finset (Fin r)), faceValue h univ (insert j {i})

lemma spoke_silent (hr : 7≤r) (odd : r%2=1) (h : 4≤r+1) (i : Fin r) :
    silent h (spoke h i) := by
  intro p
  rw [spoke,map_prod]
  apply prod_eq_one
  intro j m
  have ne := (mem_sdiff.mp m).2
  obtain ⟨q,w,g⟩ := make_profile (i:=r+1) (subset_univ (insert j {i})) (by
    rw [card_univ,Fintype.card_fin,card_insert_of_notMem ne,card_singleton];omega)
  have a : ordinary q=univ := congrArg Sigma.fst g
  have b : doubles q=insert j {i} := congrArg (fun t : Shape r => t.2) g
  have t : (ordinary q).card%2=1 := by rw [a,card_univ,Fintype.card_fin];exact odd
  have z : faceValue h univ (insert j {i})=(pointAt (by omega) q).toMul := by
    rw [pointAt,a,b];rfl
  rw [z]
  by_cases e : p=q
  · subst p;exact point_unseen (by omega) _ _ t
  exact MonoidHom.mem_ker.mp (cross_zero h (paths h) p q e
    (point_mem (by omega) _ ((in_bounded _).mp w) t))

lemma spoke_seed (hr : 9≤r) (o : r%4=1) (h : 4≤r+1) (i : Fin r) (z : spoke h i=1) :
    Face.Seed r := by
  refine ⟨{i},by simp [o],?_⟩
  rw [card_singleton]
  intro k
  have a := congrArg Additive.ofMul z
  rw [spoke,ofMul_prod,ofMul_one] at a
  apply Eq.trans _ a
  unfold Face.atSet Face.star Face.rest
  apply sum_congr rfl
  intro j m
  have t := Face.vertex_face h (subset_univ ({i} : Finset (Fin r))) (by omega)
    (by rw [card_univ,Fintype.card_fin];omega) j m
  simpa [Face.rest] using t

def TripleRule (r : ℕ) [NeZero r] (h : 4 ≤ r+1) :=
  ∀ i j k : Fin r, (0:Fin r)∉({i,j,k} : Finset (Fin r)) →
    ({i,j,k} : Finset (Fin r)).card=3 →
    spoke h i * spoke h j * spoke h k ∈ wall {i,j,k}

variable [NeZero r] {h : 4≤r+1}

lemma triangle (z : TripleRule r h) (i : Fin r) (C : Finset (Fin r))
    (size : C.card=4) (out : (0:Fin r)∉C) (m : i∈C) : spoke h i ∈ localProfiles C := by
  have aux (a b : Fin r) (sub : ({i,a,b} : Finset (Fin r)) ⊆ C)
      (sz : ({i,a,b} : Finset (Fin r)).card=3) :
      spoke h i * spoke h a * spoke h b ∈ localProfiles C :=
    wall_mono sz sub (z i a b (fun m => out (sub m)) sz)
  have len : (C.erase i).card=3 := by rw [card_erase_of_mem m,size]
  obtain ⟨a,b,c,ab,ac,bc,t⟩ := card_eq_three.mp len
  have eq : C=({i,a,b,c} : Finset (Fin r)) := by rw [←t,insert_erase m]
  have e : i∉({a,b,c} : Finset (Fin r)) := by rw [←t];exact notMem_erase _ _
  simp only [mem_insert,mem_singleton,not_or] at e
  have T (a b : Fin r) (p : i≠a) (q : i≠b) (u : a≠b) : ({i,a,b} : Finset (Fin r)).card=3 := by
    rw [card_insert_of_notMem (by simp [p,q]),card_insert_of_notMem (by simp [u]),card_singleton]
  have x := aux a b (by rw [eq];simp) (T a b e.1 e.2.1 ab)
  have y := aux a c (by rw [eq];simp) (T a c e.1 e.2.2 ac)
  have w := aux b c (by rw [eq];simp) (T b c e.2.1 e.2.2 bc)
  have d := (localProfiles C).mul_mem ((localProfiles C).mul_mem x y) w
  have cancel (u v w t : Space r (r+1)) : u*v*w*(u*v*t)*(u*w*t)=u := by
    calc
      _ = u*((u*u)*((v*v)*((w*w)*(t*t)))) := by ac_rfl
      _ = u := by simp only [result_two,mul_one]
  rwa [cancel] at d

theorem seed_of_triples (hr : 9≤r) (o : r%4=1) (z : TripleRule r h) : Face.Seed r := by
  let i : Fin r := ⟨1,by omega⟩
  have ne : (0:Fin r)≠i := by intro e;have := congrArg Fin.val e;simp [i] at this
  let U := (univ.erase (0:Fin r)).erase i
  have inU : i ∈ univ.erase (0:Fin r) := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
  have len : U.card=r-2 := by
    rw [show U=(univ.erase (0:Fin r)).erase i from rfl,card_erase_of_mem inU,
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin];omega
  obtain ⟨A,sub,sa⟩ := exists_subset_card_eq (show 3≤U.card by omega)
  obtain ⟨B,t,sb⟩ := exists_subset_card_eq (show 3≤(U \ A).card by rw [card_sdiff_of_subset sub];omega)
  have make (D : Finset (Fin r)) (k : D ⊆ U) (n : D.card=3) :
      (0:Fin r)∉insert i D ∧ spoke h i ∈ localProfiles (insert i D) := by
    have v : i∉D := fun m => (mem_erase.mp (k m)).1 rfl
    have out : (0:Fin r)∉insert i D := fun m =>
      (mem_insert.mp m).elim ne (fun a => (mem_erase.mp (mem_erase.mp (k a)).2).1 rfl)
    exact ⟨out,triangle z _ _ (by rw [card_insert_of_notMem v,n]) out (mem_insert_self ..)⟩
  obtain ⟨x,a⟩ := make _ sub sa
  obtain ⟨y,b⟩ := make _ (t.trans sdiff_subset) sb
  have small : insert i A ∩ insert i B ⊆ ({i} : Finset (Fin r)) := by
    intro j m
    obtain ⟨c,d⟩ := mem_inter.mp m
    exact mem_singleton.mpr ((mem_insert.mp d).elim id
      (fun g => (mem_insert.mp c).resolve_right (mem_sdiff.mp (t g)).2))
  exact spoke_seed hr o h i (intersect (by omega) (by omega) h
    (spoke_silent (by omega) (by omega) h i) x y
    ((card_le_card small).trans (card_singleton i).le) a b)

end
end Br4.Cyclic
