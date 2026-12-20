import OddTripleRank

/-! Tagging all occurrences of the triples by distinct indices, including a separate index for the second occurrence in each square. -/
namespace Br4.Fold
open LV Forms
noncomputable section
variable {I A C : Type} [Group A] [AddCommGroup C] [Module F C]
variable {l w s t : List I} {x y z : I} {v : V I} {a : A} {f : I → Slot A} {u : Slot A}
variable (e : Burnside.ExpFour A) (G : Reading A C)
set_option maxHeartbeats 1100000

def Same (f : I → Slot A) (p : Blocks I) :=
  ∀ i j k, (i,j,k) ∈ p → ∃ a, f i=letter a ∧ f j=letter a ∧ f k=letter a
def names (f : I → Slot A) (p : Blocks I) := p.map fun z => (f z.1).val
variable {p : Blocks I} {i j k : I}

lemma names_len (f : I → Slot A) (p : Blocks I) : (names f p).length=p.length := by simp [names]

lemma Same.first (h : Same f ((i,j,k)::p)) :
    ∃ a, f i=letter a ∧ f j=letter a ∧ f k=letter a := h _ _ _ List.mem_cons_self
lemma Same.tail (h : Same f ((i,j,k)::p)) : Same f p :=
  fun _ _ _ m => h _ _ _ (List.mem_cons_of_mem _ m)

lemma Same.copies (h : Same f p) : ∀ a b, (a,b)∈LV.copies p →
    f a=letter (f a).val ∧ f b=letter (f a).val := by
  intro a b m
  obtain ⟨⟨x,y,z⟩,g,e⟩ := List.mem_map.mp m
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  obtain ⟨r,u,v,_⟩ := h x y z g
  simp [u,v,letter]

lemma Same.extras (h : Same f p) : (LV.extras p).map f = (names f p).map letter := by
  rw [LV.extras,names,List.map_map,List.map_map]
  apply List.map_congr_left
  rintro ⟨x,y,z⟩ m
  obtain ⟨a,u,_,v⟩ := h x y z m
  simp [u,v,letter]

lemma names_copies (f : I → Slot A) (p : Blocks I) :
    doubled (fun i => (f i).val) (copies p)=(names f p).map square := by
  rw [doubled,copies,names,List.map_map,List.map_map]
  rfl

lemma tag_raw {T : List A} {L : List (Slot A)} (m : w.map f=triple T++L) :
    ∃ (p : Blocks I) (l : List I), w=wide p l ∧ l.map f=L ∧ Same f p ∧ names f p=T := by
  induction T generalizing w with
  | nil => exact ⟨[],w,rfl,m,by simp [Same],rfl⟩
  | cons a T ih =>
    rw [triple_cons,List.cons_append,List.cons_append,List.cons_append] at m
    obtain ⟨x,w,rfl,h,m⟩ := List.map_eq_cons_iff.mp m
    obtain ⟨y,w,rfl,k,m⟩ := List.map_eq_cons_iff.mp m
    obtain ⟨z,w,rfl,n,m⟩ := List.map_eq_cons_iff.mp m
    obtain ⟨p,l,rfl,g,q,rfl⟩ := ih m
    refine ⟨(x,y,z)::p,l,rfl,g,?_,by simp [names,h,letter]⟩
    intro i j k' d
    rcases List.mem_cons.mp d with b|b
    · cases b;exact ⟨a,h,k,n⟩
    exact q _ _ _ b

lemma tag_blocks (T : List A) (L : List (Slot A)) :
    ∃ (I : Type) (p : Blocks I) (l : List I) (f : I → Slot A),
      (wide p l).Nodup ∧ l.map f=L ∧ Same f p ∧ names f p=T := by
  let W := triple T++L
  obtain ⟨p,l,h,k,m,b⟩ := tag_raw (T:=T) (L:=L) (List.map_get_finRange W)
  exact ⟨_,p,l,W.get,by rw [←h];exact List.nodup_finRange _,k,m,b⟩

end
end Br4.Fold
