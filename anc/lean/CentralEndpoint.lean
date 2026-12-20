import PolarCube

/-! A central degree-five cubic has no five-letter multilinear part.
Use retention in the universal marked quotient at this boundary. -/
namespace Br4.Engel
open Burnside Subgroup Graded
abbrev G5 := B 5
abbrev m5 := Marks.mark 5

lemma mark_transport {u v : G5} (h : q 5 u = q 5 v) : m5 u = m5 v :=
  congrArg (Marks.toMarked 5) h

lemma central_product {a b : G5} (ha : a ∈ D G5 1) (hb : b ∈ D G5 1) (v : G5) :
    m5 (cube (a*b) v) = m5 (cube a v) * m5 (cube b v) := by
  rw [←map_mul]
  apply mark_transport
  rw [map_mul]
  exact term0 (t:=5) (law _) ha hb (zero v) (zero v) (zero v) le_rfl

lemma mark_kills {i : Fin 5} {a : G5} (h : a ∈ Marks.normalGen i) (v : G5) :
    m5 (cube a v) = 1 := by
  have sub : Marks.normalGen i ≤ (Marks.plane i).comap m5 := by
    apply normalClosure_le_normal
    rintro _ (rfl : _ = x i)
    exact Marks.plane_mem _
  simp only [cube,Marks.term,br_map]
  exact Marks.cubic_norm (Marks.lawM _) (Marks.elementary i) (sub h) _

lemma extend_sq {a b : G5} {i : Fin 5} (hb : b ∈ Marks.normalGen i)
    (v : G5) (h : m5 (cube (a^2) v) = 1) : m5 (cube ((a*b)^2) v) = 1 := by
  have t : b⁻¹ * bracket b a * b ∈ Marks.normalGen i :=
    Subgroup.Normal.conj_mem' inferInstance _ (Marks.bracket_left hb a) _
  have k : b⁻¹ * bracket b a * b ∈ D G5 1 := L_le_D _ _
    (Subgroup.Normal.conj_mem' inferInstance _ (br_base b a) _)
  rw [show (a*b)^2 = a^2*b^2*(b⁻¹ * bracket b a * b) by unfold bracket; rw [pow_two,pow_two,pow_two];group,
      central_product ((D _ _).mul_mem (square_mem a) (square_mem b)) k,
      central_product (square_mem a) (square_mem b),h,mark_kills t,
      mark_kills ((Marks.normalGen i).pow_mem hb 2),one_mul,one_mul]

lemma mark_square_cube (a v : G5) : m5 (cube (a^2) v) = 1 := by
  have ha : a ∈ closure (Set.range (x (d:=5))) := by rw [generated];exact mem_top _
  induction ha using Subgroup.closure_induction_right with
  | one =>
    rw [one_pow]
    exact mark_kills ((Marks.normalGen (0:Fin 5)).one_mem) v
  | mul_right a b _ h p =>
    obtain ⟨j,rfl⟩ := h
    exact extend_sq (i:=j) (subset_normalClosure (Set.mem_singleton _)) _ p
  | mul_inv_cancel a b _ h p =>
    obtain ⟨j,rfl⟩ := h
    exact extend_sq ((Marks.normalGen j).inv_mem
      (subset_normalClosure (Set.mem_singleton _))) _ p

theorem central_endpoint {u : G5} (h : u ∈ D G5 1) (v : G5) :
    m5 (cube u v) = 1 := by
  induction h using Subgroup.closure_induction with
  | mem a h =>
    obtain ⟨a,rfl⟩ := h
    exact mark_square_cube _ _
  | one => exact mark_kills ((Marks.normalGen (0:Fin 5)).one_mem) v
  | mul a b ha hb p q => rw [central_product ha hb,p,q,one_mul]
  | inv a ha p =>
    have e := central_product ha ((D G5 1).inv_mem ha) v
    rw [mul_inv_cancel,mark_kills ((Marks.normalGen (0:Fin 5)).one_mem),p,one_mul] at e
    exact e.symm

end Br4.Engel
