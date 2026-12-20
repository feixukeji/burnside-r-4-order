import Burnside.InitialSpans

namespace Burnside.Seed
open PC

def basics (d : Data) : Bool :=
  decide (∀ i : Letter, name d i.val = Name.chain i []) &&
  decide (∀ i j : Letter, i<j → ∃ t : Fin pairs.size, name d (pairs.loc t.val) = Name.chain j [i]) &&
  decide (∀ t : Fin pairs.size, ∃ i j, name d (pairs.loc t) = Name.chain j [i]) &&
  complete pairs w3 d 1 && complete w3 w4 d 2 && complete w4 w5 d 3 && complete w5 w6 d 4 &&
  three.weights d three.size 2 && four.weights d four.size 3 && five.weights d five.size 4

theorem mk_base {d : Data} (h : basics d = true) (hv : valid d = true)
    (hc : Correct d 6) (hi : inspect d = true) : BaseData d := by
  simp only [basics,Bool.and_eq_true_iff,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨l,p⟩,q⟩,e⟩,f⟩,g⟩,t⟩,u⟩,v⟩,w⟩ := h
  exact ⟨l,hv,hc,cover_pair p q,e,f,g,t,u,v,w,hi⟩

def basicCheck := basics input.1
def inspected := inspect input.1
def allSteps := iterate 1 (start input.1) 11

end Burnside.Seed
