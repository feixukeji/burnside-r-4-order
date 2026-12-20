import ScalarData

/-! Compression within arbitrary contexts. In the three-way expansion,
two neighboring fillers going to different columns pair off. If they
go to the same column, one filler carries exactly the same information. -/
namespace Br4.Scalar
variable {a b c d v w : W}

def Same (a b : W) :=
  a.isEmpty=b.isEmpty ∧ flags a=flags b ∧
  ∀ s : State, (shape a).foldl step s = (shape b).foldl step s

lemma same (a : W) : Same a a := ⟨rfl,rfl,fun _ => rfl⟩
lemma Same.cons (h : Same a b) (i : Color) : Same (i::a) (i::b) := by
  refine ⟨rfl,?_,fun s => h.2.2 (step s i.isSome)⟩
  cases i <;> simp [flags] at h ⊢ <;> exact h.2.1

lemma Same.append (h : Same a b) (k : Same c d) : Same (a++c) (b++d) := by
  refine ⟨?_,?_,?_⟩
  · have z (x y : W) : (x++y).isEmpty = (x.isEmpty && y.isEmpty) := by cases x <;> rfl
    rw [z,z,h.1,k.1]
  · unfold flags
    rw [List.filterMap_append,List.filterMap_append]
    exact congrArg₂ List.append h.2.1 k.2.1
  · intro s
    simp only [shape,List.map_append,List.foldl_append]
    exact (congrArg (fun z => (shape c).foldl step z) (h.2.2 s)).trans (k.2.2 _)

lemma Same.drop (h : Same a (none::b)) : Same (none::a) (none::b) := by
  refine ⟨rfl,?_,?_⟩
  · simpa [flags] using h.2.1
  intro s
  change (shape a).foldl step (step s false) = (shape b).foldl step (step s false)
  rw [h.2.2]
  change (shape b).foldl step (step (step s false) false) = _
  rw [show step (step s false) false = step s false by
    obtain ⟨k,e,o⟩ := s; simp only [step]; split <;> simp [*]]

lemma Same.score_eq (h : Same a b) : score a = score b := by rw [score,score,h.2.1,h.2.2]

def Stable (f : Test Color) :=
  ∀ {a b c d v w}, Same a b → Same c d → Same v w → f a c v = f b d w

lemma start (s t : W) : Stable (onto fun z => score (s++z++t)) := by
  intro a b c d v w h k l
  unfold onto
  simp only [h.1,k.1,l.1,(((same s).append ((h.append k).append l)).append (same t)).score_eq]

lemma Stable.push {f : Test Color} (h : Stable f) (i : Color) : Stable (branch i f) := by
  intro a b c d v w e z g
  unfold branch
  rw [h (e.cons _) z g,h e (z.cons _) g,h e z (g.cons _)]

lemma Stable.twice {f : Test Color} (h : Stable f) :
    branch none (branch none f) = branch none f := by
  funext a b c
  have aa := (same (none::a)).drop
  have bb := (same (none::b)).drop
  have cc := (same (none::c)).drop
  simp only [branch]
  rw [h aa (same b) (same c),h (same a) bb (same c),h (same a) (same b) cc]
  have cancel (a b c d e g : F) :
      a+b+c+(b+d+e)+(c+e+g)=a+d+g := by
    calc
      _ = a+d+g+(b+b)+(c+c)+(e+e) := by ac_rfl
      _ = _ := by simp [CharTwo.add_self_eq_zero]
  exact cancel _ _ _ _ _ _

lemma compress (s : W) :
    ∃ t ∈ patterns (occ s), Same s t ∧ ∀ f, Stable f → spread s f = spread t f := by
  induction s with
  | nil => exact ⟨[],by simp [occ,flags,patterns],same _,fun _ _ => rfl⟩
  | cons i s ih =>
    obtain ⟨t,mem,h,ih⟩ := ih
    cases i with
    | some x =>
      refine ⟨some x :: t,?_,h.cons _,fun f hf => ih _ (hf.push _)⟩
      rw [show occ (some x::s) = occ s + 1 by simp [occ,flags],patterns]
      exact List.mem_flatMap.mpr ⟨t,mem,by cases x <;> simp⟩
    | none =>
      rw [show occ (none::s) = occ s by simp [occ,flags]]
      have cases' : (none::t) ∈ patterns (occ s) ∨ ∃ v, t=none::v := by
        generalize occ s = n at *
        cases n with
        | zero =>
          simp [patterns] at mem
          rcases mem with rfl|rfl <;> simp [patterns]
        | succ n =>
          rw [patterns] at mem ⊢
          obtain ⟨u,hu,eq⟩ := List.mem_flatMap.mp mem
          simp only [List.mem_cons,List.not_mem_nil,or_false] at eq
          rcases eq with rfl|rfl|rfl|rfl
          · exact Or.inl (List.mem_flatMap.mpr ⟨u,hu,by simp⟩)
          · exact Or.inl (List.mem_flatMap.mpr ⟨u,hu,by simp⟩)
          · exact Or.inr ⟨_,rfl⟩
          · exact Or.inr ⟨_,rfl⟩
      rcases cases' with m|⟨u,rfl⟩
      · exact ⟨_,m,h.cons _,fun f hf => ih _ (hf.push _)⟩
      · refine ⟨_,mem,h.drop,?_⟩
        intro f hf
        rw [spread,ih _ (hf.push _),spread,spread,hf.twice]

end Br4.Scalar
