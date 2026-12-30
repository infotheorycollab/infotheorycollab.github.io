import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.OuterCount
import Lean.Util.CollectAxioms

/-! The weighted two-sided Markov and union step for multiplier laws. -/

open Finset
open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- The mass of multiplier outcomes with a codeword in either bad tail. -/
noncomputable def outerFailureMass {Ω F : Type*} [Fintype Ω] [Field F] [Fintype F] [DecidableEq F]
    {n K g m : ℕ} (C : AbstractAGCode F n K g) (μ : Ω → ℝ) (W : Ω → (Fin n → F) → ℕ)
    (δ : ℝ) : ℝ :=
  let N := (n : ℝ) * (m : ℝ)
  ∑ a : Ω, if ∃ f ∈ C.code, f ≠ 0 ∧ ((W a f : ℝ) ≤ δ * N ∨ (1 - δ) * N ≤ (W a f : ℝ))
    then μ a else 0

/-- The mass of words outside the closed target weight interval. -/
noncomputable def strictOuterFailureMass {Ω F : Type*} [Fintype Ω] [Field F] [Fintype F] [DecidableEq F]
    {n K g m : ℕ} (C : AbstractAGCode F n K g) (μ : Ω → ℝ) (W : Ω → (Fin n → F) → ℕ)
    (δ : ℝ) : ℝ :=
  let N := (n : ℝ) * (m : ℝ)
  ∑ a : Ω, if ∃ f ∈ C.code, f ≠ 0 ∧ ((W a f : ℝ) < δ * N ∨ (1 - δ) * N < (W a f : ℝ))
    then μ a else 0

/-- Including both boundary weights can only increase the failure mass. -/
theorem strictOuterFailureMass_le {Ω F : Type*} [Fintype Ω] [Field F] [Fintype F] [DecidableEq F]
    {n K g m : ℕ} (C : AbstractAGCode F n K g) (μ : Ω → ℝ) (W : Ω → (Fin n → F) → ℕ)
    (δ : ℝ) (hμ : ∀ a, 0 ≤ μ a) :
    strictOuterFailureMass (m := m) C μ W δ ≤ outerFailureMass (m := m) C μ W δ := by
  let N := (n : ℝ) * (m : ℝ)
  unfold strictOuterFailureMass outerFailureMass
  refine sum_le_sum fun a _ => ?_
  by_cases h : ∃ f ∈ C.code, f ≠ 0 ∧ ((W a f : ℝ) < δ * N ∨ (1 - δ) * N < (W a f : ℝ))
  · have hClosed : ∃ f ∈ C.code, f ≠ 0 ∧ ((W a f : ℝ) ≤ δ * N ∨ (1 - δ) * N ≤ (W a f : ℝ)) := by
      obtain ⟨f, hf, hf0, hWeight⟩ := h
      exact ⟨f, hf, hf0, hWeight.imp (fun hLo => hLo.le) (fun hHi => hHi.le)⟩
    rw [ite_eq_left h, ite_eq_left hClosed]
  · rw [ite_eq_right h]
    split
    · exact hμ a
    · exact le_rfl

/-- A common domination of both tilted moments gives the outer zero-set bound
for an arbitrary nonnegative multiplier law. -/
theorem outerFailureMass_le_of_tiltedMoments {Ω F : Type*} [Fintype Ω]
    [Field F] [Fintype F] [DecidableEq F] {n K g m : ℕ}
    (C : AbstractAGCode F n K g) (μ : Ω → ℝ) (W : Ω → (Fin n → F) → ℕ)
    (hμ : ∀ a, 0 ≤ μ a) (hW : ∀ a f, W a f ≤ n * m)
    {z δ β : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hLow : ∀ f ∈ C.code, f ≠ 0 → (∑ a : Ω, μ a * z ^ W a f) ≤ β ^ hammingWt f)
    (hHigh : ∀ f ∈ C.code, f ≠ 0 → (∑ a : Ω, μ a * z ^ (n * m - W a f)) ≤ β ^ hammingWt f) :
    let Q := Fintype.card F
    let N := (n : ℝ) * (m : ℝ)
    outerFailureMass (m := m) C μ W δ ≤
      2 * z ^ (-(δ * N)) * (Q : ℝ) ^ K * (Ztilde Q β) ^ n *
        (1 + (Q : ℝ) ^ g * binTailGt n (q0Param Q β) (K - g)) := by
  intro Q N
  let nz := univ.filter (fun f : Fin n → F => f ∈ C.code ∧ f ≠ 0)
  let bad := fun a : Ω => ∃ f ∈ C.code, f ≠ 0 ∧
    ((W a f : ℝ) ≤ δ * N ∨ (1 - δ) * N ≤ (W a f : ℝ))
  let R := fun a : Ω => if bad a then μ a else 0
  let T := fun a f => μ a * (z ^ W a f + z ^ (n * m - W a f))
  have hT0 (a : Ω) (f : Fin n → F) : 0 ≤ T a f :=
    mul_nonneg (hμ a) (add_nonneg (pow_nonneg hz0.le _) (pow_nonneg hz0.le _))
  have hPoint (a : Ω) : R a * z ^ (δ * N) ≤ ∑ f ∈ nz, T a f := by
    by_cases ha : bad a
    · have hExists := ha
      obtain ⟨f, hfC, hf0, htail⟩ := hExists
      have hf : f ∈ nz := mem_filter.mpr ⟨mem_univ _, hfC, hf0⟩
      have hsum : z ^ (δ * N) ≤ z ^ W a f + z ^ (n * m - W a f) := by
        rcases htail with hLow | hHigh
        · have hzPow : z ^ (δ * N) ≤ z ^ W a f := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_ge hz0 hz1.le hLow
          exact hzPow.trans (le_add_of_nonneg_right (pow_nonneg hz0.le _))
        · have hSub : ((n * m - W a f : ℕ) : ℝ) ≤ δ * N := by
            rw [Nat.cast_sub (hW a f), Nat.cast_mul]
            change (1 - δ) * ((n : ℝ) * (m : ℝ)) ≤ W a f at hHigh
            dsimp only [N]
            linarith only [hHigh]
          have hzPow : z ^ (δ * N) ≤ z ^ (n * m - W a f) := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_ge hz0 hz1.le hSub
          exact hzPow.trans (le_add_of_nonneg_left (pow_nonneg hz0.le _))
      change (if bad a then μ a else 0) * z ^ (δ * N) ≤ _
      rw [if_pos ha]
      exact (mul_le_mul_of_nonneg_left hsum (hμ a)).trans (single_le_sum (fun f _ => hT0 a f) hf)
    · change (if bad a then μ a else 0) * z ^ (δ * N) ≤ _
      rw [if_neg ha, zero_mul]
      exact sum_nonneg fun f _ => hT0 a f
  have hSum := sum_le_sum (s := univ) fun a _ => hPoint a
  rw [← sum_mul, sum_comm] at hSum
  have hMoment : outerFailureMass (m := m) C μ W δ * z ^ (δ * N) ≤ 2 * ∑ f ∈ nz, β ^ hammingWt f := by
    calc
      _ ≤ ∑ f ∈ nz, ∑ a : Ω, T a f := hSum
      _ ≤ ∑ f ∈ nz, 2 * β ^ hammingWt f := by
        apply sum_le_sum
        intro f hf
        obtain ⟨hfC, hf0⟩ := (mem_filter.mp hf).2
        simp_rw [T, mul_add]
        rw [sum_add_distrib, two_mul]
        exact add_le_add (hLow f hfC hf0) (hHigh f hfC hf0)
      _ = _ := by rw [mul_sum]
  have hQ2 : 2 ≤ Q := Fintype.one_lt_card
  have hQ0 : (0 : ℝ) < Q := Nat.cast_pos.mpr (zero_lt_two.trans_le hQ2)
  have hZ := Ztilde_pos hQ2 hβ0 hβ1
  have hDen : 0 < (Q : ℝ) ^ K * (Ztilde Q β) ^ n := mul_pos (pow_pos hQ0 _) (pow_pos hZ _)
  have hOuter := (lemma2_outer_count C hβ0 hβ1 (j₁ := 0) (Nat.zero_le _)).2
  have hOuter := (div_le_iff₀ hDen).mp hOuter
  have hzPow := Real.rpow_pos_of_pos hz0 (δ * N)
  calc
    _ ≤ (2 * ((Q : ℝ) ^ K * (Ztilde Q β) ^ n) *
        (1 + (Q : ℝ) ^ g * binTailGt n (q0Param Q β) (K - g))) / (z ^ (δ * N)) := by
      apply (le_div_iff₀ hzPow).mpr
      refine hMoment.trans (le_trans (mul_le_mul_of_nonneg_left hOuter (by norm_num)) ?_)
      apply le_of_eq
      ring
    _ = _ := by rw [div_eq_mul_inv, ← Real.rpow_neg hz0.le]; ring

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``outerFailureMass, ``strictOuterFailureMass, ``strictOuterFailureMass_le,
      ``outerFailureMass_le_of_tiltedMoments] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
