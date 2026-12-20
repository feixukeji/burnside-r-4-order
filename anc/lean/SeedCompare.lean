import SeedDelete

/-! The sole scalar calculation needed by the two-term cyclic method.
The list w has length r-3, with no repetitions. -/
namespace Br4.Cyclic
open Burnside Face Face.Root Finset
noncomputable section
variable {r : ℕ} [NeZero r] {w : W r} {i j b : Fin r} {C : SetOf r}
set_option maxHeartbeats 1800000

def ScalarRule (r : ℕ) [NeZero r] :=
  ∀ (i b : Fin r) (w : W r), (0::i::b::w).Nodup → (i::b::w).length+1=r →
    Compare.L (i::b::w) (lead i b w)=0

lemma plus_mixed (hr : 9 ≤ r) (o : r%4=1) (k : ScalarRule r) (n : (0::i::b::w).Nodup)
    (len : (i::b::w).length+1=r) : lead i b w ∈ LV.plus (i::b::w) := by
  have t := (List.nodup_cons.mp n).2
  have a := (List.nodup_cons.mp t).1
  simp only [List.mem_cons,not_or] at a
  have q := poly_Q t List.mem_cons_self a.1 a.2
  exact (LV.odd_scalar t (by omega) (by omega) q).2 (k i b w n len)

lemma read_front (hr : 9 ≤ r) (o : r%4=1) (k : ScalarRule r) (h : 4≤r+1)
    (σ : Equiv.Perm (Fin r)) (n : (0::i::b::w).Nodup) (len : (i::b::w).length+1=r)
    (c : C.card=3) (a : σ i∈C) (d : σ b∈C) (g : σ 0∈C) :
    matchesStar h C (σ i) (σ 0) (σ b) (w.map (x ∘ σ)).prod := by
  have all (z : Fin r) : z∈0::i::b::w := by
    have f : (0::i::b::w).toFinset=univ := eq_univ_of_card _ (by
      rw [List.toFinset_card_of_nodup n,List.length_cons,len,Fintype.card_fin])
    rw [←List.mem_toFinset,f];exact mem_univ _
  have p : (order σ r).Perm (0::i::b::w) := by
    refine (order_all σ).trans ?_
    apply (List.perm_ext_iff_of_nodup (List.nodup_finRange _) n).mpr
    exact fun z => ⟨fun _ => all z,fun _ => List.mem_finRange z⟩
  have odd : r%2=1 := by omega
  have lo : 4≤r := by omega
  obtain ⟨m,u,v⟩ := ordinary odd lo hr c a d g n len
    (fun j => List.mem_cons.mp (all j)) p (plus_mixed hr o k n len)
  have t := transfer_read (by omega) odd lo σ i _ m u v
  rw [remove_promote σ i _ _ le_rfl,front_promote σ n] at t
  exact t

lemma read_three (hr : 9 ≤ r) (o : r%4=1) (k : ScalarRule r) (h : 4≤r+1)
    (c : C.card=3) (out : (0:Fin r)∉C) (eq : C={i,j,b}) :
    matchesStar h C i j b (((univ \ C).toList.map x).prod) := by
  have nd : [j,i,b].Nodup := by
    have e : j≠i ∧ j≠b ∧ i≠b := by
      by_contra! t
      have g : j=i ∨ j=b ∨ i=b := by tauto
      subst C
      rcases g with e|e|e <;> rw [e] at c <;>
        simp [Finset.card_insert_eq_ite] at c <;> split_ifs at c <;> omega
    simpa [and_assoc] using e
  let σ := Equiv.swap (0:Fin r) j
  let l := (univ \ C).toList
  have di : σ i=i := Equiv.swap_apply_of_ne_of_ne
    (by intro p;apply out;rw [eq,←p];simp) (by intro p;subst i;simp at nd)
  have db : σ b=b := by
    apply Equiv.swap_apply_of_ne_of_ne
    · intro p;apply out;rw [eq,←p];simp
    · intro p;subst b;simp at nd
  have dj : σ j=0 := Equiv.swap_apply_right _ _
  have dg : σ 0=j := Equiv.swap_apply_left _ _
  have nd' : ([j,i,b]++l).Nodup := by
    refine List.nodup_append.mpr ⟨nd,nodup_toList _,?_⟩
    intro a m _ n e
    subst a
    have off := (mem_sdiff.mp (mem_toList.mp n)).2
    rw [eq] at off
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    simp only [mem_insert,mem_singleton] at off;tauto
  have clean : (0::i::b::l.map σ).Nodup := by
    simpa only [List.map_append,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
      dj,di,db] using nd'.map σ.injective
  have len : (i::b::l.map σ).length+1=r := by
    simp only [l,List.length_cons,List.length_map,length_toList,card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin,c];omega
  have a := read_front hr o k h σ clean len c (by rw [di,eq];simp) (by rw [db,eq];simp)
    (by rw [dg,eq];simp)
  rw [di,db,dg,List.map_map,show (x ∘ σ) ∘ σ=x from funext (fun a => congrArg x
    (Equiv.swap_apply_self _ _ a))] at a
  exact a

theorem readings (hr : 9 ≤ r) (o : r%4=1) (k : ScalarRule r) (h : 4≤r+1) :
    ThreeReadings r h := by
  intro i j b out c
  refine ⟨_,read_three hr o k h c out rfl,read_three hr o k h c out ?_,
    read_three hr o k h c out ?_⟩ <;> ext <;> simp <;> tauto

theorem seed_one (hr : 9 ≤ r) (o : r%4=1) (k : ScalarRule r) : Seed r :=
  seed_of_readings hr o (readings hr o k (by omega))

theorem universal (k : ∀ r [NeZero r], 9 ≤ r → r%4=1 → ScalarRule r) :
    ∀ q, 9≤q → q%2=1 → Face.Seed q := by
  intro q h o
  by_cases e : q%4=1
  · letI : NeZero q := ⟨by omega⟩
    exact seed_one h e (k q h e)
  exact seed_three (by omega) (by omega)

end
end Br4.Cyclic
