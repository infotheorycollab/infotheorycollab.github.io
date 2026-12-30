module

public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.SmallTwo

/-! The two-dimensional exception kernel and the repeated-column obstruction. -/
@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.LinearFccStructuralGaps
open Finset

variable {K : Type} [Field K] [DecidableEq K] [Fintype K] {k l r t : ℕ}

def mask (K : Type) [Field K] (a : ℕ) : V K 6 :=
  fun i => if a.testBit i.val then 1 else 0

def exceptional (x : V K 6) : Prop :=
  x = 0 ∨ x = mask K 15 ∨ x = mask K 51 ∨ x = mask K 60

def QuotientA (A : V K 6 →ₗ[K] V K 4) :=
  Function.Surjective A ∧ ∀ x, A x = 0 ↔ exceptional x

def NoSeven (K : Type) [Field K] [DecidableEq K] :=
  ∀ p : V K 6 →ₗ[K] V K 7, ∃ x, ¬exceptional x ∧ hammingNorm x + hammingNorm (p x) < 5

def ShortNR (K : Type) [Field K] [DecidableEq K] :=
  ∀ k : ℕ, 5 ≤ k → k ≤ 8 → Feasible (identity K k) 2 7 .unrestricted

def Distinct (F : V K k →ₗ[K] V K l) :=
  (∀ i, F (axis i) ≠ 0) ∧ Function.Injective fun i => F (axis i)

omit [Fintype K] in
theorem mask_weight {a : ℕ} :
    hammingNorm (mask K a) = (univ.filter (fun i : Fin 6 => a.testBit i.val)).card := by
  unfold hammingNorm
  congr 1
  ext i
  by_cases h : a.testBit i.val <;> simp [mask,h]

omit [Fintype K] in
theorem exceptional_weight {x : V K 6} (hx : exceptional x) (hn : x ≠ 0) :
    hammingNorm x = 4 := by
  rcases hx with h|rfl|rfl|rfl
  · contradiction
  all_goals rw [mask_weight];decide

omit [Fintype K] in
theorem weight_axis (i : Fin k) : hammingNorm (axis i : V K k) = 1 := by
  simpa using (axis_weight i (1 : K) one_ne_zero)

omit [Fintype K] in
theorem distinct_kernel {F : V K k →ₗ[K] V K l}
    (h : ∀ x, F x = 0 → x ≠ 0 → 3 ≤ hammingNorm x) : Distinct F := by
  constructor
  · intro i hi
    have hw := weight_axis (K := K) i
    have he := h _ hi (fun hh => by simp [hh] at hw)
    omega
  intro i j hij
  by_contra hne
  have hs : (axis i : V K k) ≠ axis j := by
    intro he
    have hh := congrFun he i
    simp [axis,Ne.symm hne] at hh
  have hw := h (axis i-axis j) (by rw [map_sub,sub_eq_zero];exact hij) (sub_ne_zero.mpr hs)
  have hh := wt_of_sub (axis i : V K k) (axis j)
  rw [weight_axis,weight_axis] at hh
  omega

omit [Fintype K] in
theorem quotient_distinct {A : V K 6 →ₗ[K] V K 4} (ha : QuotientA A) : Distinct A :=
  distinct_kernel fun x hx hn => by rw [exceptional_weight ((ha.2 x).mp hx) hn];decide

omit [Fintype K] in
theorem parity_pad {F : V K k →ₗ[K] V K l} (h : red F t .linear ≤ r) :
    Feasible F t r .linear := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨p,hp⟩ := attained F t .linear
  refine ⟨join p (0 : V K k →ₗ[K] V K a),fun x y hxy => ?_⟩
  simpa [join_dist] using hp x y hxy

omit [Fintype K] in
theorem quotient_lower {A : V K 6 →ₗ[K] V K 4} (ha : QuotientA A)
    (h₇ : NoSeven K) : 8 ≤ red A 2 .linear := by
  by_contra! hh
  obtain ⟨p,hp⟩ := parity_pad (show red A 2 .linear ≤ 7 by omega)
  obtain ⟨x,hx,hw⟩ := h₇ p
  have he := hp x 0 (by rw [map_zero];exact mt (ha.2 x).mp hx)
  rw [map_zero,hammingDist_zero_right,hammingDist_zero_right] at he
  omega

theorem quotient_gap (hq : Fintype.card K = 2) {A : V K 6 →ₗ[K] V K 4}
    (ha : QuotientA A) (h₇ : NoSeven K) (h₈ : ShortNR K) (h₄ : LinearAt K 11 4 5) :
    red A 2 .unrestricted = 7 ∧ red A 2 .linear = 8 ∧ red A 2 .free = 7 := by
  obtain ⟨h₁,_,h₂⟩ := four_optimal hq h₄
  have h₃ := unrestricted_class_lower (t := 2) ha.1
  have h₅ := free_length (t := 2) ha.1
  have h₆ := unrestricted_fcc_bound (F := A) (h₈ 6 (by decide) (by decide))
  have h₉ := quotient_lower ha h₇
  have h₁₀ := (max_le_iff.mp (basic_order A 2).2.2).1.trans
    ((coset_linear_bound A).trans (linear_at_le (hamming_four hq)))
  omega

theorem repeated_gap (hq : Fintype.card K = 2) {A : V K 6 →ₗ[K] V K 4}
    (ha : QuotientA A) (h₇ : NoSeven K) (h₈ : ShortNR K) (h₄ : LinearAt K 11 4 5)
    (a : Fin k → Fin 6) (hs : Function.Surjective a) :
    Function.Surjective (columns A a) ∧ (∀ i, columns A a (axis i) ≠ 0) ∧
    red (columns A a) 2 .unrestricted = 7 ∧ red (columns A a) 2 .linear = 8 ∧
    red (columns A a) 2 .free = 7 := by
  have hp : points (columns A a) = points A := by
    ext u
    rw [mem_points,mem_points]
    simp only [columns_axis]
    constructor
    · rintro ⟨i,hi,he⟩;exact ⟨a i,hi,he⟩
    · rintro ⟨i,hi,he⟩
      obtain ⟨j,rfl⟩ := hs i
      exact ⟨j,hi,he⟩
  obtain ⟨hf,he,_⟩ := duplicate_column_invariance (by decide) ha.1 hp 2
  refine ⟨hf,fun i => by rw [columns_axis];exact (quotient_distinct ha).1 _,?_⟩
  simpa only [he] using quotient_gap hq ha h₇ h₈ h₄

end InfoTheory.PaperProofs.LinearFccStructuralGaps
