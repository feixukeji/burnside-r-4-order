import Rooted
import CubicPresentation

/-! Full multilinear generation for every arity. A fixed root suffices.
We use Jacobi only in the indicated lower central quotient. -/
namespace Br4.Marks
open Burnside Subgroup
variable {G I : Type*} [Group G] {a b : G} {i : ℕ}

lemma act_weight (xs : I → G) (l : List I) (ha : a ∈ L G i) :
    act xs a l ∈ L G (i+l.length) := by
  induction l generalizing i a with
  | nil => exact ha
  | cons x l ih =>
    rw [List.length_cons,show i+(l.length+1)=i+1+l.length by omega]
    exact ih (next_mem ha (xs x))

lemma act_congr (xs : I → G) (l : List I) (e : q i a = q i b) :
    q (i+l.length) (act xs a l) = q (i+l.length) (act xs b l) := by
  induction l generalizing a b i with
  | nil => exact e
  | cons j l ih =>
    rw [List.length_cons,show i+(l.length+1)=i+1+l.length by omega]
    exact ih (q_br_left e (all_zero (xs j)) le_rfl)

lemma act_mul_mod (xs : I → G) (l : List I)
    (ha : a ∈ L G i) (hb : b ∈ L G i) {n : ℕ} (hn : n = i+l.length+1) :
    q n (act xs (a*b) l) = q n (act xs a l)*q n (act xs b l) := by
  induction l generalizing i a b with
  | nil => exact map_mul (q n) a b
  | cons x l ih =>
    rw [List.length_cons] at hn
    have h : q (i+2) (bracket (a*b) (xs x)) =
        q (i+2) (bracket a (xs x)*bracket b (xs x)) := by
      rw [br_mul,map_mul,map_mul,map_mul,map_inv,
          (q_comm hb (next_mem ha (xs x)) (by omega)).inv_mul_cancel,map_mul]
    apply Eq.trans _ (ih (next_mem ha (xs x)) (next_mem hb (xs x)) (by omega))
    rw [show n=i+2+l.length by omega]
    exact act_congr xs l h

variable {A : Type*} [Group A] {j k : ℕ} {u v z : A}

/-- Same identity with a tail of extra actors. -/
lemma jacobi_tail (e : ExpFour A) (hu : u ∈ L A i) (hv : v ∈ L A j) (hz : z ∈ L A k)
    (xs : I → A) (t : List I) :
    q (i+j+k+3+t.length) (act xs (bracket u (bracket v z)) t) =
      q (i+j+k+3+t.length) (act xs (bracket (bracket u v) z) t) *
      q (i+j+k+3+t.length) (act xs (bracket (bracket u z) v) t) := by
  rw [act_congr _ _ (Lists.jacobi e hu hv hz)]
  have m := br_weight (br_weight hu hv) hz
  have n := br_weight (br_weight hu hz) hv
  rw [show i+k+1+j+1=i+j+1+k+1 by omega] at n
  exact act_mul_mod _ _ m n (by omega)

variable {S : Subgroup A}

lemma expand_right (lawA : ExpFour A) (xs : I → A) (a : I) (l t : List I)
    (hu : u ∈ L A i) (deep : L A (i+l.length+t.length+2) ≤ S)
    (h : ∀ w : List I, w.Perm (a::l) → act xs u (w++t) ∈ S) :
    act xs (bracket u (act xs (xs a) l)) t ∈ S := by
  induction l using List.reverseRecOn generalizing u i t with
  | nil => exact h [a] (List.Perm.refl _)
  | append_singleton l b ih =>
    have hv : act xs (xs a) l ∈ L A l.length := by
      simpa using act_weight xs l (all_zero (xs a))
    have left : act xs (bracket (bracket u (act xs (xs a) l)) (xs b)) t ∈ S := by
      apply ih (b::t) hu
      · simpa [add_assoc,add_left_comm,add_comm] using deep
      · intro w hw
        have hw' : (w ++ [b]).Perm (a::(l++[b])) := hw.append_right _
        simpa using h _ hw'
    have right : act xs (bracket (bracket u (xs b)) (act xs (xs a) l)) t ∈ S := by
      apply ih t (next_mem hu (xs b))
      · simpa [add_assoc,add_left_comm,add_comm] using deep
      · intro w hw
        have hw' : (b::w).Perm (a::(l++[b])) := by
          apply (hw.cons b).trans
          exact List.perm_append_comm (l₁:=[b]) (l₂:=a::l)
        exact h _ hw'
    have le : L A (i+l.length+0+3+t.length) ≤ S := by
      rw [List.length_append,List.length_singleton] at deep
      rw [show i+l.length+0+3+t.length=i+(l.length+1)+t.length+2 by omega]
      exact deep
    rw [act_append]
    exact transport le (by
      rw [map_mul]
      exact (jacobi_tail lawA hu hv (all_zero (xs b)) xs t).symm) (S.mul_mem left right)

variable {n : ℕ}

theorem root_span (l : Fin (n+1)) (actors : Actors (n+1)) (nd : (l::actors).Nodup)
    (len : actors.length = n)
    (S : Subgroup (B (n+1))) (le : L (B (n+1)) (n+1) ≤ S)
    (gen : ∀ w, w.Perm actors → act x (x l) w ∈ S)
    (z : Inputs (n+1) n) (hz : Finset.range (n+1) ⊆ letters (n+1) n z) :
    word (n+1) n z ∈ S := by
  have hit (j : Fin (n+1)) : j ∈ Lists.inputsList (n+1) n z :=
    (Lists.inputs_mem _ _ _ _).mp (hz (Finset.mem_range.mpr j.isLt))
  obtain ⟨a,b,e⟩ := List.mem_iff_append.mp (hit l)
  have p : (Lists.inputsList (n+1) n z).Perm (l::actors) := by
    apply List.Perm.symm
    apply (nd.subperm (fun j _ => hit j)).perm_of_length_le
    rw [Lists.inputs_len,List.length_cons,len]
  rw [e] at p
  have p' : (a++b).Perm actors := (List.perm_middle.symm.trans p).cons_inv
  rw [←Lists.list_spec,e]
  cases a with
  | nil =>
    simpa only [List.nil_append,Lists.evalList,List.foldl_map,act] using gen b p'
  | cons j a =>
    have eq := p'.length_eq
    rw [List.length_append,List.length_cons,len] at eq
    have ha : act x (x j) a ∈ L (B (n+1)) a.length := by
      simpa using act_weight x a (all_zero (x j))
    have h : act x (bracket (x l) (act x (x j) a)) b ∈ S := by
      apply expand_right (law _) x j a b (all_zero (x l))
      · rw [show 0+a.length+b.length+2=n+1 by omega]; exact le
      · intro w hw
        exact gen _ ((hw.append_right b).trans p')
    have c := act_congr x b (Lists.swap_at (law _) (all_zero (x l)) ha).symm
    have d : L (B (n+1)) (0+a.length+2+b.length) ≤ S := by
      rw [show 0+a.length+2+b.length=n+1 by omega]; exact le
    simpa only [List.cons_append,Lists.evalList,List.map_append,List.foldl_append,
      List.map_cons,List.foldl_cons,List.foldl_map,act] using transport d c h

theorem span_marked (l : Fin (n+1)) (actors : Actors (n+1)) (nd : (l::actors).Nodup)
    (len : actors.length = n)
    (S : Subgroup (M (n+1))) (gen : ∀ w, w.Perm actors → act (Marks.b _) (Marks.b _ l) w ∈ S) :
    (evaluate n).range ≤ S := by
  have h : killed (n+1) n (n+1) ≤
      (S.comap (toMarked (n+1))).comap (layer (n+1) n).subtype := by
    rw [kernel_eq_span,closure_le]
    rintro _ ⟨z,hz,rfl⟩
    change word (n+1) n z ∈ S.comap (mark (n+1))
    apply root_span l actors nd len _ _ _ z hz
    · intro u hu
      have e : mark _ u = 1 := (QuotientGroup.eq_one_iff _).mpr (deep _ hu)
      rw [mem_comap,e]
      exact S.one_mem
    · intro w hw
      rw [mem_comap,act_map]
      exact gen _ hw
  rintro _ ⟨z,rfl⟩
  exact h z.property

theorem in_range (l : Fin (n+1)) (w : Actors (n+1)) (len : w.length=n)
    (all : ∀ i, i ∈ l::w) :
    act (Marks.b _) (Marks.b _ l) w ∈ (evaluate n).range := by
  have m : act x (x l) w ∈ L (B (n+1)) n := by
    simpa [len] using act_weight x w (all_zero (x l))
  have h : act x (x l) w ∈ joint (n+1) := by
    simpa only [listProduct,combine,List.map_singleton,List.prod_singleton] using
      in_joint l [w] (fun v hv i => by
        obtain rfl := List.mem_singleton.mp hv
        exact List.mem_cons.mp (all i))
  refine ⟨Lists.onFull _ m h,?_⟩
  exact act_map (mark _) x (x l) w

end Br4.Marks
