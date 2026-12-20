import Mathlib.Tactic.IntervalCases
import Project
import Run

namespace Br4
open Burnside Burnside.Seed Burnside.High Burnside.PC Burnside.Binary Subgroup Finset
attribute [local irreducible] input

def SmallLayer (n : ℕ) : Prop :=
  ∀ r ≤ 6, Nat.card (layer r (n+2)) = 2^predicted r (n+3)

lemma of_agreed {m n : ℕ} {w t} (hn : n ≤ 13) (a : agreed n m t = true)
    (h : Works w t) (c : Spans (n+2) (initial w m)) : SmallLayer n := by
  simp only [agreed,Bool.and_eq_true_iff,beq_iff_eq] at a
  intro r hr
  have sz : Nat.card (layer 6 (n+2)) = 2^m := by
    rw [←layer_card, factors_B64 _ hn,a.1]
  rw [projected h c sz hr, beq_iff_eq.mp (allBelow_spec a.2 r (by omega))]

lemma all_high {v w t} {s : Layer} {k l : ℕ}
    (h : Valid k s v w) (ok : iterate k s (l+1) = true) (work : Works w t)
    (counted : walk k s t l = true) (hl : k+2+l ≤ 13) :
    ∀ n, k+2 ≤ n → n ≤ k+2+l → SmallLayer n := by
  induction l generalizing k s v w t with
  | zero =>
    intro n lo hi
    rw [show n = k+2 by omega]
    exact of_agreed (by omega) counted work h.span
  | succ l ih =>
    rw [iterate] at ok
    rw [walk] at counted
    simp only [Bool.and_eq_true_iff] at ok counted
    intro n lo hi
    by_cases en : n=k+2
    · rw [en]
      exact of_agreed (by omega) counted.1 work h.span
    exact ih (h.advance (h.checked ok.1.2)) ok.2 (works_shift work _) counted.2
      (by omega) n (by omega) (by omega)

lemma names_exact (n : ℕ) (hn : n ≤ 13) : SmallLayer n := by
  have hc := recounted
  simp only [census,Bool.and_eq_true_iff] at hc
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := hc
  rcases n with _|_|_|n
  · exact of_agreed hn a (works_window _ _) baseData.cover3
  · exact of_agreed hn b (works_window _ _) baseData.cover4
  · exact of_agreed hn c (works_window _ _) baseData.cover5
  · exact all_high (valid_start baseData) propagated (works_window _ _) d (by decide)
      _ (by omega) hn

lemma tiny (r i : ℕ) (hr : r ≤ 6) (hi : i < 16) :
    Nat.card (layer r i) = 2^predicted r (i+1) := by
  rcases i with _|_|i
  · rw [←layer_card,show L (B r) 0 = ⊤ from rfl,relIndex_top_right,ab_index]
    interval_cases r <;> decide
  · rw [←layer_card,pairs_index]
    have a : Nat.card (PairIndex r) = predicted r 2 := by
      unfold PairIndex
      rw [Nat.card_eq_fintype_card]
      interval_cases r <;> decide
    rw [a]
  · exact names_exact i (by omega) r hr

lemma tiny_end (r : ℕ) (hr : r ≤ 6) : L (B r) 16 = ⊥ := by
  apply eq_bot_iff.mpr
  intro u hu
  have h := map_L (embed r hr) hu
  rw [terminates,mem_bot] at h
  have e := by_generators ((restrict r).comp (embed r hr)) (MonoidHom.id _) (restrict_embed hr)
  rw [mem_bot,←MonoidHom.id_apply (B r) u,←e,MonoidHom.comp_apply,h,map_one]

lemma row_high (s n : ℕ) (hn : 3*s < n) : row s n = 0 := by
  rcases s with _|_|_|_|s
  · rfl
  · simp [row,show n ≠ 1 by omega]
  · have h : [0,0,1,2,3,2].length ≤ n := by simp; omega
    simp [row,List.getElem?_eq_none h]
  · have h : [0,0,0,2,8,15,8,6].length ≤ n := by simp; omega
    simp [row,List.getElem?_eq_none h]
  · simp [row,show n ≠ s+4+1 by omega,show n ≠ s+4+2 by omega]
    intro i hi
    right
    intro j hj he
    omega

lemma row_small_high (s n : ℕ) (hs : s ≤ 6) (hn : 16 < n) : row s n = 0 := by
  by_cases he : 3*s < n
  · exact row_high _ _ he
  have : s = 6 := by omega
  subst s
  have : n = 17 ∨ n = 18 := by omega
  rcases this with rfl|rfl <;> decide

theorem small_layers (r i : ℕ) (hr : r ≤ 6) :
    Nat.card (layer r i) = 2^predicted r (i+1) := by
  by_cases hi : i < 16
  · exact tiny r i hr hi
  have zero : predicted r (i+1) = 0 := by
    unfold predicted binom
    apply sum_eq_zero
    intro s hs
    rw [mem_range] at hs
    dsimp only
    rw [row_small_high s (i+1) (by omega) (by omega),mul_zero]
  rw [zero,pow_zero,←layer_card,relIndex_eq_one]
  have e : L (B r) i ≤ L (B r) 16 := lowerCentralSeries_antitone (by omega)
  rw [tiny_end _ hr] at e
  exact e.trans bot_le

/-- Lemma 31 including all the trailing zeroes, for the ordinary series. -/
theorem small_full (s i : ℕ) (hs : s ≤ 6) :
    full s i = 2^row s (i+1) :=
  recover (fun s => row s (i+1)) i 6 (fun r hr => small_layers r i hr) s hs

end Br4
