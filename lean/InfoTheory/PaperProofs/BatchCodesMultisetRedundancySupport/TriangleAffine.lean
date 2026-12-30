import Mathlib.Tactic.Ring
import InfoTheory.PaperProofs.BatchCodesMultisetRedundancySupport.Triangle
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

namespace InfoTheory.PaperProofs.BatchCodesMultisetRedundancy.Triangle

variable {F : Type*} [Field F]

/-- A vertical direction is encoded by none. -/
def intercept : Option F → F × F → F
  | none, p => p.1
  | some s, p => p.2 - s * p.1

theorem affinePlane {D : Type*} {s : D → Option F} (hs : Function.Injective s) :
    Plane (fun d => intercept (s d)) := by
  intro i j hij u v
  have h := hs.ne hij
  cases hi : s i <;> cases hj : s j <;> simp [hi,hj] at h
  · rename_i b
    refine ⟨(u,v+b*u), by simp [hi,hj,intercept], ?_⟩
    rintro ⟨x,y⟩ ⟨ex,ey⟩
    simp only [hi,hj,intercept] at ex ey
    exact Prod.ext ex (by change y = v+b*u; rw [←ex, ←ey]; ring)
  · rename_i a
    refine ⟨(v,u+a*v), by simp [hi,hj,intercept], ?_⟩
    rintro ⟨x,y⟩ ⟨ey,ex⟩
    simp only [hi,hj,intercept] at ex ey
    exact Prod.ext ex (by change y = u+a*v; rw [←ex, ←ey]; ring)
  · rename_i a b
    have hn := sub_ne_zero.mpr (Ne.symm h)
    refine ⟨((u-v)/(b-a), u+a*((u-v)/(b-a))), ⟨by simp [hi,intercept], ?_⟩, ?_⟩
    · simp only [hj,intercept]
      field_simp
      ring
    · rintro ⟨x,y⟩ ⟨e,g⟩
      simp only [hi,hj,intercept] at e g
      have ex : x = (u-v)/(b-a) := by
        apply (eq_div_iff hn).mpr
        linear_combination e - g
      exact Prod.ext ex (by change y = u+a*((u-v)/(b-a)); rw [←ex, ←e]; ring)

/-- Case B. For fixed first side, a vertex can block at most one
other direction. Four candidate directions cannot block all six pairs. -/
theorem freePair {D : Type*} (bad : D → D → Prop)
    (one : ∀ i j k, bad i j → bad i k → j = k)
    {a b c d : D} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    ∃ i ∈ [a,b,c,d], ∃ j ∈ [a,b,c,d], i ≠ j ∧ ¬bad i j ∧ ¬bad j i := by
  by_contra! h
  have hab := h a (by simp) b (by simp) ab
  have hac := h a (by simp) c (by simp) ac
  have had := h a (by simp) d (by simp) ad
  have hbc := h b (by simp) c (by simp) bc
  have hbd := h b (by simp) d (by simp) bd
  have hcd := h c (by simp) d (by simp) cd
  clear h
  by_cases e : bad a b <;> by_cases g : bad a c <;> grind

/-- The collision with the third point on the vertical axis, after
clearing the denominator of the cross-ratio. -/
def hit (r a b c : F) : Prop := r * (a - b) = c - b

private theorem pairSum {r a d b c : F} (hr : r ≠ 0) (had : a ≠ d)
    (p : hit r a b c ∨ hit r a c b) (q : hit r d b c ∨ hit r d c b) :
    a + d = b + c := by
  unfold hit at p q
  rcases p with p | p <;> rcases q with q | q
  · exact (had (sub_left_inj.mp (mul_left_cancel₀ hr (p.trans q.symm)))).elim
  · apply mul_left_cancel₀ hr
    linear_combination p + q
  · apply mul_left_cancel₀ hr
    linear_combination p + q
  · exact (had (sub_left_inj.mp (mul_left_cancel₀ hr (p.trans q.symm)))).elim

/-- Case C. Even the four configurations associated with the pairs
(a,b) and (a,c) cannot all collide. -/
theorem freeSlope {r a b c d : F} (odd : (2 : F) ≠ 0) (hr : r ≠ 0)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    (¬hit r c a b ∧ ¬hit r c b a) ∨ (¬hit r d a b ∧ ¬hit r d b a) ∨
    (¬hit r b a c ∧ ¬hit r b c a) ∨ (¬hit r d a c ∧ ¬hit r d c a) := by
  by_contra! h
  have p : c+d = a+b := pairSum hr cd (by tauto) (by tauto)
  have q : b+d = a+c := pairSum hr bd (by tauto) (by tauto)
  apply bc
  apply mul_left_cancel₀ odd
  linear_combination q - p


/-- Collision test for the intersection of the a-line through (0,1)
and the b-line through (0,0). -/
theorem collision {a b c r : F} (ab : a ≠ b) {v : F × F}
    (ha : intercept (some a) v = intercept (some a) (0,1))
    (hb : intercept (some b) v = intercept (some b) (0,0)) :
    intercept (some c) (0,r) = intercept (some c) v ↔ hit r a b c := by
  simp [intercept, hit] at ha hb ⊢
  have e : v.1 * (a-b) = -1 := by linear_combination hb - ha
  have g : (v.2 - c * v.1) * (a-b) = c - b := by
    linear_combination (a-b) * hb + (b-c) * e
  rw [← g]
  exact (mul_left_inj' (sub_ne_zero.mpr ab)).symm

/-- In case B, for each candidate u the vertex V u is on the
chosen first side while R is not, so the collision graph is functional. -/
theorem avoidVertex {D X B : Type*} {f : D → X → B} (h : Plane f)
    {a b c d : D} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    {V : D → X} {R : X} (off : ∀ i ∈ [a,b,c,d], V i ≠ R) :
    ∃ i ∈ [a,b,c,d], ∃ j ∈ [a,b,c,d], i ≠ j ∧
      f j (V i) ≠ f j R ∧ f i (V j) ≠ f i R := by
  let bad := fun i j => i ∈ [a,b,c,d] ∧ f j (V i) = f j R
  have one : ∀ i j k, bad i j → bad i k → j = k := by
    intro i j k e g
    by_contra ne
    exact off i e.1 (unique f h ne e.2 g.2)
  obtain ⟨i,hi,j,hj,ij,e,g⟩ := freePair bad one ab ac ad bc bd cd
  exact ⟨i,hi,j,hj,ij,fun p => e ⟨hi,p⟩,fun p => g ⟨hj,p⟩⟩

end InfoTheory.PaperProofs.BatchCodesMultisetRedundancy.Triangle

open Lean InfoTheory.PaperProofs.BatchCodesMultisetRedundancy.Triangle in
run_cmd do
  for decl in [``affinePlane, ``freePair, ``freeSlope, ``collision, ``avoidVertex] do
    let axs ← collectAxioms decl
    unless axs.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Untrusted axioms for {decl}: {axs}"
