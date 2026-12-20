import TailIdentities

/-! Control which argument occupies the head of a permutable list.
At least two tail letters are available whenever the support has size ≥ 5. -/
namespace Br4.Engel
open Burnside Subgroup
variable {r n : ℕ} {a b c d : Fin r} {s t : W r}

lemma move_first (b c : Fin r) (h : (a::t).Perm (d::s)) (eq : 3+t.length=n) :
    value n a b c t = value n d b c s := by
  by_cases e : d = a
  · subst d; exact value_perm _ _ _ h.cons_inv eq
  have hd := h.mem_iff.mpr (List.mem_cons_self (a:=d))
  have mem := (List.mem_cons.mp hd).resolve_left e
  have p := List.perm_cons_erase mem
  have len := p.length_eq
  have q : (a::t.erase d).Perm s :=
    ((List.Perm.swap d a _).symm.trans ((p.cons a).symm.trans h)).cons_inv
  rw [value_perm a b c p eq,switch_first a b c d (by omega)]
  exact value_perm _ _ _ q (by simp_all only [List.length_cons])

lemma move_last (a : Fin r) (h : (c::t).Perm (d::s)) (ht : 2 ≤ t.length)
    (eq : 3+t.length=n) :
    value n a a c t = value n a a d s := by
  by_cases e : d = c
  · subst d;exact value_perm _ _ _ h.cons_inv eq
  have hd := h.mem_iff.mpr (List.mem_cons_self (a:=d))
  have mem := (List.mem_cons.mp hd).resolve_left e
  have p := List.perm_cons_erase mem
  have q : (c::t.erase d).Perm s :=
    ((List.Perm.swap d c _).symm.trans ((p.cons c).symm.trans h)).cons_inv
  rw [value_perm a a c p eq]
  have len := p.length_eq
  cases g : t.erase d with
  | nil => rw [g,List.length_cons,List.length_nil] at len;omega
  | cons b l =>
    rw [g] at q len
    rw [switch_last a d c b (by omega)]
    exact value_perm _ _ _ q (by simp only [List.length_cons] at *;omega)

lemma first_inside (b c : Fin r) (mem : a ∈ t) (ht : 2 ≤ t.length)
    (eq : 3+t.length=n) : value n a b c t = 1 := by
  have p := List.perm_cons_erase mem
  have len := p.length_eq
  rw [value_perm _ _ _ p eq]
  cases g : t.erase a with
  | nil => rw [g,List.length_cons,List.length_nil] at len;omega
  | cons d l =>
    rw [g] at len
    exact kill_first _ _ _ _ (by omega)

lemma last_inside (a : Fin r) (mem : c ∈ t) (ht : 2 ≤ t.length)
    (eq : 3+t.length=n) : value n a a c t = 1 := by
  have p := List.perm_cons_erase mem
  have len := p.length_eq
  rw [value_perm _ _ _ p eq]
  cases g : t.erase c with
  | nil => rw [g,List.length_cons,List.length_nil] at len;omega
  | cons d l =>
    rw [g] at len
    exact kill_last _ _ _ (by omega)

def covers (w : W r) := ∀ j, j ∈ w
lemma covers_perm {l : W r} (h : covers l) (nd : l.Nodup) :
    l.Perm (List.finRange r) :=
  (List.perm_ext_iff_of_nodup nd (List.nodup_finRange _)).mpr
    fun i => ⟨fun _ => List.mem_finRange i,fun _ => h i⟩

lemma long_enough (h : covers (a::b::c::t)) (hr : 5 ≤ r) : 2 ≤ t.length := by
  have z := ((List.nodup_finRange r).subperm
    (show List.finRange r ⊆ a::b::c::t from fun i _ => h i)).length_le
  simp only [List.length_finRange,List.length_cons] at z
  omega
end Br4.Engel
