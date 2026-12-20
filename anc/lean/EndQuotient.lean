import PairSpaces

/-! The first quotient of the pair filtration in Proposition 8. -/
namespace Br4.PairSpaces
open Subgroup EndTest Block
noncomputable section
variable {n : ℕ} {x y : Fin (n+1)} {D : Type*} [CommGroup D]
set_option maxHeartbeats 800000

def functional (φ : T n →* D) : Marks.E (Fin (n+1)) D := by
  have a : Marks.allowed (Cubic.letters n) (fun l => φ (atom l)) := by
    refine ⟨fun l _ => by rw [←map_mul,atom_two,map_one],?_⟩
    intro s w t h
    have m := congrArg φ (Cubic.test.2 s w t h)
    rw [map_list_prod,map_one,List.map_map] at m
    exact m
  have ok := Marks.complete_test (List.nodup_cons.mp (Cubic.nod n)).2 a
  have eq : Marks.pad (Cubic.letters n) (fun l => φ (atom l)) = fun l => φ (atom l) := by
    funext l
    unfold Marks.pad
    split
    · rfl
    · rename_i h
      rw [atom_zero h,map_one]
  rw [eq] at ok
  exact ⟨_,ok⟩

lemma eval_functional (φ : T n →* D) (l : W n) :
    (functional φ).val l = φ (atom l) := rfl

lemma kills (φ : T n →* D) (h : K x y ≤ φ.ker) : Gate x y (functional φ) := by
  have s : S x y ≤ K x y := le_sup_left.trans le_sup_left
  constructor
  · intro w
    have m := MonoidHom.mem_ker.mp (h (s (Subgroup.subset_closure (Set.mem_range_self w))))
    rw [change,map_mul,map_inv,mul_inv_eq_one] at m
    exact m
  · intro u t
    have sub : closure {v : T n | ∃ s t, v=atom (s++x::y::t)} ≤ K x y :=
      (show _ ≤ J x y from le_sup_right).trans le_sup_left
    exact MonoidHom.mem_ker.mp (h (sub (Subgroup.subset_closure ⟨u,t,rfl⟩)))
  · intro u z t
    have sub : closure {v : T n | ∃ s z t, v=atom (s++x::z::y::t)} ≤ K x y := le_sup_right
    exact MonoidHom.mem_ker.mp (h (sub (Subgroup.subset_closure ⟨u,z,t,rfl⟩)))

lemma split_order {l : W n} (hx : x ∈ l) (hy : y ∈ l) (ne : x ≠ y) :
    ∃ w, (x::y::w).Perm l :=
  ⟨_,List.cons_perm_iff_perm_erase.mpr ⟨hx,List.cons_perm_iff_perm_erase.mpr
    ⟨(List.mem_erase_of_ne ne.symm).mpr hy,List.Perm.refl _⟩⟩⟩

def detect (d : D) (two : d*d=1) : B →* D where
  toFun a := if a=1 then 1 else d
  map_one' := if_pos rfl
  map_mul' a b := by
    have dichotomy : ∀ t : B, t=1 ∨ t=Multiplicative.ofAdd 1 := by decide
    rcases dichotomy a with rfl|rfl <;> rcases dichotomy b with rfl|rfl <;>
      simp (config:={decide:=true}) only [if_true,if_false,one_mul,mul_one,two]

/-- Any homomorphism killing K factors through the end reading. -/
theorem factor (hx : x ∈ Cubic.letters n) (hy : y ∈ Cubic.letters n) (ne : x ≠ y)
    (φ : T n →* D) (h : K x y ≤ φ.ker) :
    ∃ g : B →* D, φ = g.comp (read x y) := by
  obtain ⟨m,p⟩ := ordered hx hy ne
  let d := φ (atom (x::m++[y]))
  have d2 : d*d=1 := by unfold d;rw [←map_mul,atom_two,map_one]
  let g := detect d d2
  have eq (w : W n) (hw : w.Perm (Cubic.letters n)) : φ (atom w) = g (read x y (atom w)) := by
    rw [read_atom x y hw]
    exact classify (kills φ h) (hw.nodup_iff.mpr (List.nodup_cons.mp (Cubic.nod n)).2)
      (hw.mem_iff.mpr hx) (hw.mem_iff.mpr hy) ne m (p.trans hw.symm)
  refine ⟨g,MonoidHom.ext ?_⟩
  intro v
  obtain ⟨l,hl,rfl⟩ := onto_words v
  rw [MonoidHom.comp_apply,map_list_prod,map_list_prod,map_list_prod,List.map_map,
      List.map_map,List.map_map]
  exact congrArg List.prod (List.map_congr_left (fun w hw => eq w (hl w hw)))

lemma universal_kernel {G H : Type} [CommGroup G] [CommGroup H]
    (U : Subgroup G) (r : G →* H) (le : U ≤ r.ker)
    (h : ∀ (Z : Type) [CommGroup Z] (φ : G →* Z), U ≤ φ.ker → ∃ g : H →* Z, φ = g.comp r) :
    r.ker = U := by
  obtain ⟨g,hg⟩ := h _ (QuotientGroup.mk' U) (by rw [QuotientGroup.ker_mk'])
  refine le_antisymm ?_ le
  intro v hv
  apply (QuotientGroup.eq_one_iff _).mp
  change QuotientGroup.mk' U v = 1
  rw [hg,MonoidHom.comp_apply,MonoidHom.mem_ker.mp hv,map_one]

theorem kernel_eq (hn : 4 ≤ n) (hx : x ∈ Cubic.letters n) (hy : y ∈ Cubic.letters n)
    (ne : x ≠ y) : (read x y).ker = K x y := by
  exact universal_kernel _ _ (le_ker hn hx hy) (fun _ _ φ h => factor hx hy ne φ h)

def endEquiv (hn : 4 ≤ n) (hx : x ∈ Cubic.letters n) (hy : y ∈ Cubic.letters n)
    (ne : x ≠ y) : (T n ⧸ K x y) ≃* B :=
  (QuotientGroup.quotientMulEquivOfEq (kernel_eq hn hx hy ne).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (onto hx hy ne))

theorem end_index (hn : 4 ≤ n) (hx : x ∈ Cubic.letters n) (hy : y ∈ Cubic.letters n)
    (ne : x ≠ y) : (K x y).index = 2 := by
  rw [index_eq_card,Nat.card_congr (endEquiv hn hx hy ne).toEquiv,
    Nat.card_congr Multiplicative.toAdd,Nat.card_eq_fintype_card,ZMod.card]

end
end Br4.PairSpaces
