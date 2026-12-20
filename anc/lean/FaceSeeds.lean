import FaceStars
import FaceIndex

/-! It suffices to prove one identity at each odd arity. In arity 1 mod 4
the distinguished vertex can be fixed in advance. -/
namespace Br4.Face
open Burnside Forms Polar LV Fold Finset
noncomputable section
variable {A C : Type} [Group A] [AddCommGroup C] [Module F C] {r s : ℕ}
set_option maxHeartbeats 1400000

/-- There are no triples here. In the second case only one letter is fixed. -/
def Seed (r : ℕ) : Prop :=
  ∃ U : SetOf r, U.card = (if r%4=1 then 1 else 0) ∧
    ∀ h : 2 ≤ r+U.card, atSet (law r) (evaluate r h) x U = 0

variable (e : ExpFour A) (G : Reading A C) (f : Fin s → A)

theorem reindex_star {g : Fin r → Fin s} {H : SetOf r} {D R : SetOf s}
    (p : Match g H D) (q : Match g (rest H) R)
    (big : 5 ≤ D.card+R.card) (odd : (D.card+R.card)%2=1) :
    atSet e G (f ∘ g) H = star e G f (D.toList.map f) R := by
  unfold atSet star
  apply sum_bij (fun j _ => g j) q.into q.inj (by
    intro b m;obtain ⟨j,v,g⟩ := q.onto b m;exact ⟨j,v,g⟩)
  intro j m
  have pos := card_pos.mpr (show R.Nonempty from ⟨g j,q.into j m⟩)
  have dh := p.perm.length_eq
  have rh := (q.erase m).perm.length_eq
  simp only [List.length_map,length_toList,card_erase_of_mem (q.into j m)] at dh rh
  unfold vertex
  rw [←List.map_map,←List.map_map]
  exact point_order e G ((p.perm.map f).cons _) ((q.erase m).perm.map f)
    (by simp only [List.length_map,List.length_cons,length_toList];omega)
    (by simp only [List.length_map,List.length_cons,length_toList];omega)

theorem Seed.specialize {D R : SetOf s} (z : Seed r) (big : 7 ≤ r) (odd : r%2=1)
    (len : D.card + R.card = r) (non : r%4=1 → 0 < D.card) :
    star e G f (D.toList.map f) R = 0 := by
  obtain ⟨U,k,a⟩ := z
  have u : U.card ≤ D.card := by split at k <;> omega
  obtain ⟨W,g,uw,p,q⟩ := split_labels D R len U u
  rw [←reindex_star e G f p q (by omega) (by omega)]
  exact enlarge e G (f ∘ g) (by omega) odd uw (a _)

end
end Br4.Face
