import NextDescent

/-! Re-root the actual scalar reading. This is necessary in Section 6
since block permutations can move the initial letter. -/
namespace Br4.NextMark
open Burnside Subgroup Finset Lists
noncomputable section
open Plane
open scoped Classical
variable {i : ℕ}
set_option maxHeartbeats 1200000

abbrev Mark (i : ℕ) := Fin (i+1)
abbrev Word (i : ℕ) := List (Mark i)
abbrev Chart (i : ℕ) := Panel (Cubic.letters i)
def colorOf (P : Chart i) (c : Paint) (a : Mark i) :=
  if a=0 then c P.val.input else c (P.val.label a)
def state (P : Chart i) (c : Paint) (a : Mark i) (u : Word i) :=
  (u.map (colorOf P c)).foldl Plane.bracket (colorOf P c a)

def combValue (P : Chart i) (c : Paint) : Word i → F
  | [] => 0
  | a::u => dot (state P c a u) (c P.val.output)

def evalLayer (hi : 4 ≤ i) (P : Chart i) : layer (i+1) i →* Bit where
  toFun u := Polar.scan hi u P
  map_one' := congrFun (map_one _) _
  map_mul' a b := congrFun (map_mul (Polar.scan hi) a b) _

def result (hi : 4 ≤ i) (P : Chart i) (u : B (i+1)) : F :=
  if m : u ∈ L (B (i+1)) i then
    (evalLayer hi P (projectLayer _ _ ⟨u,m⟩)).toAdd else 0

lemma at_word (hi : 4 ≤ i) (P : Chart i) {w : Word i} (h : w.length=i+1) :
    result hi P (evalList w) = (Polar.reading hi w P).toAdd := by
  rw [result,dif_pos (Probes.eval_mem h),Polar.reading,Polar.coord,dif_pos h]
  rfl

lemma combine (hi : 4 ≤ i) (P : Chart i) {a u v : B (i+1)} (m : u ∈ L (B (i+1)) i)
    (n : v ∈ L (B (i+1)) i) (eq : q (i+1) a = q (i+1) u * q (i+1) v) :
    result hi P a = result hi P u + result hi P v := by
  have k := q_eq.mp (eq.trans (map_mul _ _ _).symm)
  have ma : a ∈ L (B (i+1)) i := by
    have z := (L (B (i+1)) i).mul_mem (mul_mem m n) (inv_mem (down k (by omega)))
    simpa [mul_assoc] using z
  have e : projectLayer _ _ ⟨a,ma⟩ = projectLayer _ _ ⟨u,m⟩ * projectLayer _ _ ⟨v,n⟩ :=
    Subtype.ext eq
  rw [result,result,result,dif_pos ma,dif_pos m,dif_pos n,e,map_mul,toAdd_mul]

lemma at_base (hi : 4 ≤ i) (P : Chart i) {w : Word i} (h : w.Perm (Cubic.letters i)) :
    result hi P (Marks.act x (x 0) w) =
    total P.val.vars (fun c => combValue P c (0::w)) := by
  have m := at_word hi P (w:=0::w) (by rw [List.length_cons,h.length_eq,Cubic.len])
  rw [Polar.at_atom hi h,evalList,List.foldl_map] at m
  refine m.trans ?_
  apply sum_congr rfl
  intro r _
  have eq : w.map (colorOf P (color r)) = w.map (color r ∘ P.val.label) := by
    apply List.map_congr_left
    intro a ha
    have off : a≠0 := fun e => (List.nodup_cons.mp (Cubic.nod i)).1 (e ▸ h.mem_iff.mp ha)
    simp [colorOf,off]
  simp only [combValue,state,eq]
  simp [colorOf,Plane.comb]

def termG (s : Word i) (a : Mark i) (l t : Word i) :=
  Marks.act x (Burnside.bracket (Marks.act x (x 0) s) (Marks.act x (x a) l)) t

def termC (P : Chart i) (s : Word i) (a : Mark i) (l t : Word i) (c : Paint) :=
  Plane.comb (state P c 0 s) (c P.val.output) (state P c a l :: t.map (colorOf P c))

lemma term_weight {s l t : Word i} {a : Mark i}
    (h : (s++a::l++t).Perm (Cubic.letters i)) :
    termG s a l t ∈ L (B (i+1)) i := by
  have m := Marks.act_weight x t (br_weight (Marks.act_weight x s (all_zero (x 0)))
    (Marks.act_weight x l (all_zero (x a))))
  have e := h.length_eq.trans (Cubic.len _)
  simp only [List.length_append,List.length_cons] at e
  exact down m (by omega)

lemma action_eq (s l t : Word i) (a b : Mark i) :
    termG s a (l++[b]) t =
      Marks.act x (Burnside.bracket (Marks.act x (x 0) s)
        (Burnside.bracket (Marks.act x (x a) l) (x b))) t := by
  simp [termG,Marks.act,List.foldl_append]

lemma step_color (P : Chart i) (s l t : Word i) (a b : Mark i) (c : Paint) :
    termC P s a (l++[b]) t c =
    termC P s a l (b::t) c + termC P (s++[b]) a l t c := by
  have e (r : Word i) (z : Mark i) :
      state P c z (r++[b]) = Plane.bracket (state P c z r) (colorOf P c b) := by
    simp [state,List.foldl_append]
  simp only [termC,e,List.map_cons]
  exact (comb_pair _ _ _ _ _).symm

end
end Br4.NextMark
