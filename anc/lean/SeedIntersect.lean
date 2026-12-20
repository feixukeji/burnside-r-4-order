import SeedWall
import SeedThree

/-! Intersect two spans of profiles after imposing the path readings.
Both sets omit zero, so the already verified separating characters apply. -/
namespace Br4.Cyclic
open Burnside Finset Subgroup Polar
noncomputable section
variable {r : ℕ} {C D : Finset (Fin r)} {p : Profile r (r+1)} {v : Space r (r+1)}
set_option maxHeartbeats 1500000

lemma wall_mono (c : C.card=3) (sub : C ⊆ D) :
    wall C ≤ ⨆ p : {p : Profile r (r+1) // ∀ i∉D, p.val.count i=1}, profile p.val := by
  apply iSup_le
  rintro ⟨p,h⟩
  exact le_iSup (fun p : {p : Profile r (r+1) // ∀ i∉D, p.val.count i=1} => profile p.val)
    ⟨p,fun _ out => outside c h (fun m => out (sub m))⟩

def localProfiles (C : Finset (Fin r)) : Subgroup (Space r (r+1)) :=
  ⨆ p : {p : Profile r (r+1) // ∀ i∉C, p.val.count i=1}, profile p.val

lemma split_local (C : Finset (Fin r)) (h : v∈localProfiles C) :
    ∃ f : Profile r (r+1) → Space r (r+1), (∏ p, f p)=v ∧
      ∀ p, f p∈profile p ∧ (f p≠1 → ∀ i∉C, p.val.count i=1) := by
  classical
  let V (p : Profile r (r+1)) := if ∀ i∉C, p.val.count i=1 then profile p else ⊥
  have sub : localProfiles C ≤ (assemble V).range := by
    apply iSup_le
    rintro ⟨p,k⟩ y hy
    have m : y ∈ V p := by unfold V;rw [if_pos k];exact hy
    refine ⟨Pi.mulSingle p (⟨y,m⟩ : V p),?_⟩
    change (∏ j, (Pi.mulSingle (M:=fun j => ↥(V j)) p (⟨y,m⟩ : V p) j).val) = y
    rw [prod_eq_single_of_mem p (mem_univ p),Pi.mulSingle_eq_same]
    intro j _ ne;rw [Pi.mulSingle_eq_of_ne ne];rfl
  obtain ⟨f,k⟩ := sub h
  refine ⟨fun p => (f p).val,k,fun p => ?_⟩
  have m := (f p).property
  unfold V at m
  split at m
  · exact ⟨m,fun _ => by assumption⟩
  rw [mem_bot] at m
  exact ⟨by dsimp only;rw [m];exact one_mem _,fun u => (u m).elim⟩

def silent (h : 4 ≤ r+1) (v : Space r (r+1)) :=
  ∀ p : Profile r (r+1), inspect h p v = 1

lemma term_silent (h : 4 ≤ r+1) (z : silent h v)
    (f : Profile r (r+1) → Space r (r+1)) (k : (∏ p, f p)=v)
    (m : ∀ p, f p ∈ profile p) (p : Profile r (r+1)) :
    f p ∈ remainder h p := by
  classical
  have b := z p
  rw [←k,map_prod,prod_eq_single_of_mem p (mem_univ _)] at b
  · exact ⟨m _,MonoidHom.mem_ker.mpr b⟩
  intro q _ ne
  exact MonoidHom.mem_ker.mp (cross_zero h (paths h) p q ne.symm (m q))

lemma local_choice [NeZero r] (hr : 7 ≤ r) (odd : r%2=1) (h : 4 ≤ r+1)
    (m : v ∈ remainder h p) (nz : v≠1) (o : (0:Fin r)∉C)
    (locality : ∀ i∉C, p.val.count i=1) :
    p ∈ chosen r (r+1) ∧ v=(pointAt (by omega) p).toMul ∧ (ordinary p)=univ ∧
      (doubles p).card=2 := by
  have a : Polar.admissible p := by
    by_contra bad
    have b : v ∈ profile p := m.1
    rw [bad_zero p bad,mem_bot] at b;exact nz b
  have l : (ordinary p).card%2=1 := by
    by_contra t
    rw [even_injective (s:=r) (i:=r+1) (by omega) (by omega) (by omega) h a (by omega),mem_bot] at m
    exact nz m
  have d := profile_degree a
  have u := ordinary_bound p
  have full : ordinary p=univ := eq_univ_of_card _ (by rw [Fintype.card_fin];omega)
  have count : (doubles p).card=2 := by omega
  have ext : doubles p ⊆ omitOne (ordinary p) := by
    have pos : (univ : Finset (Fin r)).Nonempty := ⟨0,mem_univ _⟩
    have g : (univ : Finset (Fin r)).min' pos = 0 :=
      le_antisymm (min'_le _ _ (mem_univ _)) (Fin.zero_le _)
    rw [full,omitOne,dif_pos pos,g,subset_erase]
    exact ⟨subset_univ _,fun b => by have := (doubles_iff _ _).mp b;rw [locality _ o] at this;omega⟩
  exact ⟨(chosen_iff _).mpr ⟨a,l,Or.inr ext⟩,
    ((point_generates (by omega) (by omega) (by omega) h a l).mp m).resolve_left nz,full,count⟩

lemma local_read [NeZero r] (hr : 7 ≤ r) (odd : r%2=1) (h : 4 ≤ r+1)
    (z : silent h v) (o : (0:Fin r)∉C)
    (f : Profile r (r+1) → Space r (r+1)) (k : (∏ p, f p)=v)
    (m : ∀ p, f p∈profile p ∧ (f p≠1 → ∀ i∉C, p.val.count i=1))
    (a : Chosen r (r+1)) (ψ : Space r (r+1) →* Multiplicative LV.F)
    (test : ∀ b : Chosen r (r+1), (ψ (basisValue h b)).toAdd=if b=a then 1 else 0) :
    ψ v=ψ (f a.val) := by
  classical
  rw [←k,map_prod]
  apply prod_eq_single_of_mem a.val (mem_univ _)
  intro q _ ne
  by_cases e : f q=1
  · rw [e,map_one]
  obtain ⟨b,d,_,_⟩ := local_choice hr odd h (term_silent h z f k (fun p => (m p).1) q)
    e o ((m q).2 e)
  rw [d]
  have t := test ⟨q,b⟩
  rw [if_neg (fun r => ne (congrArg Subtype.val r))] at t
  exact congrArg Multiplicative.ofAdd t

theorem intersect [NeZero r] (hr : 7 ≤ r) (odd : r%2=1) (h : 4 ≤ r+1)
    (z : silent h v) (o : (0:Fin r)∉C) (o' : (0:Fin r)∉D)
    (small : (C ∩ D).card ≤ 1) (c : v∈localProfiles C) (d : v∈localProfiles D) : v=1 := by
  classical
  obtain ⟨f,k,m⟩ := split_local _ c
  obtain ⟨g,l,n⟩ := split_local _ d
  by_contra bad
  obtain ⟨p,e⟩ : ∃ p, f p ≠ 1 := by
    by_contra! t;exact bad (k.symm.trans (prod_eq_one (fun p _ => t p)))
  obtain ⟨b,u,_,sz⟩ := local_choice hr odd h (term_silent h z f k (fun p => (m p).1) p)
    e o ((m p).2 e)
  have zero : g p=1 := by
    by_contra ne
    have sub : doubles p ⊆ C ∩ D := by
      intro j y
      have x := (doubles_iff _ _).mp y
      exact mem_inter.mpr ⟨by by_contra t;rw [(m p).2 e _ t] at x;omega,
        by by_contra t;rw [(n p).2 ne _ t] at x;omega⟩
    have := card_le_card sub;omega
  let a : Chosen r (r+1) := ⟨p,b⟩
  obtain ⟨ψ,t⟩ := NextMark.all_signals (by omega) (by omega) h a
  have X := local_read hr odd h z o f k m a ψ t
  have Y := local_read hr odd h z o' g l n a ψ t
  have w : ψ (f p)=ψ (g p) := X.symm.trans Y
  rw [u,zero,map_one] at w
  have t' := t a
  rw [if_pos rfl,show ψ (basisValue h a)=1 from w,toAdd_one] at t'
  exact zero_ne_one t'

end
end Br4.Cyclic
