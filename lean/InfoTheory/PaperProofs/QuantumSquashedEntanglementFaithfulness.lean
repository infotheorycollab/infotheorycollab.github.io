import InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness

/-!
# Squashed-entanglement faithfulness with the explicit constant `1 / (6 ln 2)`

The solution module `InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness` proves the
frozen existential statement (`∃ c > 0, …`); inside that proof the constant is
`c = 1 / (6 * Real.log 2)`. This module exports the paper's results with the constant kept:

* `theorem1_main_bound` (Theorem 1): for all `dA, dB ≥ 1` and every state `ρ`, some separable
  `σ` satisfies `T(ρ, σ)^2 / (6 · min(dA, dB) · ln 2) ≤ E_sq(ρ)`.
* `lemma1_fullRank_reduction` (Lemma 1(2)): a full-rank bound with constant `2c/a` gives the
  bound with constant `c / min(dA, dB)`, for the same `c`.
* `lemma3_tilt` (Lemma 3): the quadratic score tilt under scalar second-moment hypotheses,
  with `k` defined as the supremum over separable states, `k ≥ 1/2`, and the gain `Δ² / (4M)`.

Nothing here is assumed: every result reuses the proved lemmas of the solution module. The
two private helpers `sum_on_support` and `gain_for_protocol` of that module are restated
here word for word, because private declarations are not visible across modules.
-/

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder BigOperators

namespace InfoTheory.PaperProofs.QuantumSquashedEntanglementFaithfulness

open InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness

/-- The faithfulness bound with a fixed constant `c`: the body of the frozen `Statement`. -/
def BoundWith (c : ℝ) : Prop :=
  ∀ (dA dB : ℕ) (ρ : DensityMatrix (dA * dB)), 0 < dA → 0 < dB →
    ∃ σ : DensityMatrix (dA * dB), @IsSeparable dA dB σ ∧
      (c / ((min dA dB : ℕ) : ℝ)) * (traceDistance ρ σ) ^ 2 ≤ @squashedEntanglement dA dB ρ

/-- A bound with a positive constant gives the frozen statement. -/
theorem statement_of_boundWith {c : ℝ} (hc : 0 < c) (h : BoundWith c) :
    InfoTheory.Problems.QuantumSquashedEntanglementFaithfulness.Statement :=
  ⟨c, hc, h⟩

/-- Party symmetry, keeping the constant. -/
theorem boundWith_of_smaller_left (c : ℝ)
    (h : ∀ a b : ℕ, 0 < a → a ≤ b → ∀ ρ : DensityMatrix (a*b),
      ∃ σ : DensityMatrix (a*b), IsSeparable σ ∧
        (c / (a : ℝ)) * traceDistance ρ σ ^ 2 ≤ squashedEntanglement ρ) :
    BoundWith c := by
  intro a b ρ ha hb
  rcases le_total a b with hab | hba
  · simpa only [min_eq_left hab] using h a b ha hab ρ
  · obtain ⟨σ, hσ, hbound⟩ := h b a hb hba (swapState ρ)
    refine ⟨swapState σ, isSeparable_swap hσ, ?_⟩
    rw [min_eq_right hba, ← traceDistance_swap ρ (swapState σ), swap_twice]
    simpa only [squashedEntanglement_swap] using hbound

/-- **Lemma 1(2)** (reduction to full-rank extensions with `1 < a ≤ b`), keeping `c`.
`extensionCMI` is the conditional mutual information in bits, `Regularize.marginal τ` is
`Tr_E τ`, and `Regularize.sepDistance` is `T(·, SEP)`. -/
theorem lemma1_fullRank_reduction {c : ℝ} (_hc : 0 < c)
    (h : ∀ (a b e : ℕ) (τ : DensityMatrix (a*b*e)), 1 < a → a ≤ b → τ.mat.PosDef →
      (2 * (c / (a:ℝ))) * Regularize.sepDistance (Regularize.marginal τ)^2 ≤ extensionCMI τ) :
    BoundWith c := by
  apply boundWith_of_smaller_left c
  intro a b ha hab ρ
  by_cases ha1 : a = 1
  · simpa [min_eq_left hab] using faithfulness_min_one c a b ρ ((min_eq_left hab).trans ha1)
  obtain ⟨σ, hs, hm⟩ :=
    InfoTheory.QuantumFaithfulness.exists_traceDistance_eq_sepInf ha (ha.trans_le hab) ρ
  change traceDistance ρ σ = Regularize.sepDistance ρ at hm
  refine ⟨σ, hs, le_squashed_of_le_extensions ρ _ ?_⟩
  intro e τ hτ
  rw [hm, ← mul_assoc]
  exact Regularize.sepDistance_bound_of_fullRank _
    (fun τ' hp => h a b e τ' (by omega) hab hp) ρ τ hτ

/-- Restatement of the private helper of the same name in the solution module. -/
private theorem sum_on_support {ι M : Type*} [Fintype ι] [AddCommMonoid M]
    (p : ι → Prop) [DecidablePred p] (f : ι → M) (h : ∀ i, ¬p i → f i = 0) :
    (∑ i : {i // p i}, f i) = ∑ i, f i := by
  have he := Fintype.sum_subtype_add_sum_subtype p f
  have hz : (∑ i : {i // ¬p i}, f i) = 0 := Finset.sum_eq_zero fun i _ => h i i.property
  simpa only [hz, add_zero] using he

/-- Restatement of the private helper of the same name in the solution module. -/
private theorem gain_for_protocol (gain : EntropyGainBound) {a b e : ℕ}
    (τ : DensityMatrix (a*b*e)) (ha : 1 < a) (hab : a ≤ b) (hτ : τ.mat.PosDef)
    {ι : Type} [Fintype ι] (P : Readout.Protocol ι a b) (G : ι → Matrix (Fin b) (Fin b) ℂ)
    (hG : ∀ i, (G i).PosDef) {k : ℝ} (hk : 0 < k)
    (hcap : ∀ σ : DensityMatrix (a*b), @IsSeparable a b σ →
      (σ.mat * ∑ i, kronMat (P.alice i) (G i)).trace.re ≤ k) :
    ((Regularize.marginal τ).mat * ∑ i, kronMat (P.alice i) (CFC.log (G i))).trace.re -
      Real.log k ≤ extensionCMI τ * Real.log 2 := by
  classical
  let I := {i : ι // P.alice i ≠ 0}
  letI : NeZero a := ⟨by omega⟩
  haveI : Nonempty I := by
    by_contra hn
    have hz (i : ι) : P.alice i = 0 := by
      by_contra h
      exact hn ⟨⟨i,h⟩⟩
    have he := P.alice_sum
    simp only [hz, Finset.sum_const_zero] at he
    exact zero_ne_one he
  have hsum : (∑ i : I, P.alice i.val) = 1 :=
    (sum_on_support (fun i => P.alice i ≠ 0) P.alice (fun i h => not_not.mp h)).trans P.alice_sum
  have htest (G' : ι → Matrix (Fin b) (Fin b) ℂ) :
      (∑ i : I, kronMat (P.alice i.val) (G' i.val)) = ∑ i, kronMat (P.alice i) (G' i) := by
    apply sum_on_support (fun i => P.alice i ≠ 0) (fun i => kronMat (P.alice i) (G' i))
    intro i hi
    rw [not_not.mp hi]
    ext u v
    simp [kronMat]
  have h := gain a b e τ ha hab hτ I (fun i => P.alice i.val) (fun i => G i.val)
    (fun i => P.alice_pos i.val) (fun i => i.property) hsum (fun i => hG i.val) k hk
    (by intro σ hs; rw [htest G]; exact hcap σ hs)
  simpa only [htest (fun i => CFC.log (G i))] using h

/-- The bound with the explicit constant `c = 1 / (6 ln 2)`. The proof is that of
`statement_of_gain_bound` in the solution module, with the constant kept. -/
theorem boundWith_six_log_two : BoundWith (1 / (6 * Real.log 2)) := by
  classical
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply lemma1_fullRank_reduction (c := 1/(6*Real.log 2)) (by positivity)
  intro a b e τ ha hab hτ
  let ρ := Regularize.marginal τ
  have ha' : 0 < a := by omega
  have har : 1 ≤ (a : ℝ) := by exact_mod_cast ha'
  have hap : 0 < (a : ℝ) := by positivity
  obtain ⟨σ, hs, hmin, H, hh, hcontract, hsep⟩ :=
    exists_uniform_separating_witness ha' (ha'.trans_le hab) ρ
  have hdist : Regularize.sepDistance ρ = traceDistance ρ σ :=
    IsLeast.csInf_eq ⟨⟨σ,hs,rfl⟩, fun _ ⟨σ',hs',he⟩ => he ▸ hmin σ' hs'⟩
  obtain ⟨P, hmean, hsecond⟩ := Readout.gaussian_protocol_moments H hh hcontract
  let D := traceDistance ρ σ
  let M : ℝ := 2*(a:ℝ)+1
  have hM : 0 < M := by dsimp [M]; positivity
  have hD : 0 ≤ D := by
    unfold D traceDistance
    split <;> positivity
  have hgap (σ' : DensityMatrix (a*b)) (hs' : @IsSeparable a b σ') :
      2*D ≤ (∑ x, (P.distribution ρ).pmf x * P.score x) -
        ∑ x, (P.distribution σ').pmf x * P.score x := by
    rw [P.mean_gap ρ σ' hmean, Matrix.trace_mul_comm]
    exact hsep σ' hs'
  let rate := (2*D)/(2*M)
  obtain ⟨k, hk, hcap, hscore⟩ :=
    OneWayTest.exists_tilt_gain P ρ σ hs (2*D) M (by positivity) hM hgap hsecond
  have hgain := gain_for_protocol entropyGainBound_proof τ ha hab hτ P
    (OneWayTest.bobTilt P rate) (OneWayTest.bobTilt_posDef P rate) hk hcap
  have hm : (2*D)^2/(4*M) ≤ extensionCMI τ * Real.log 2 := hscore.trans hgain
  change 2*((1/(6*Real.log 2))/(a:ℝ)) * Regularize.sepDistance ρ ^ 2 ≤ extensionCMI τ
  rw [hdist]
  apply (mul_le_mul_iff_of_pos_right hl).mp
  calc
    _ = D^2 / (3*(a:ℝ)) := by dsimp only [D]; field_simp; ring
    _ ≤ D^2 / M := div_le_div_of_nonneg_left (sq_nonneg _) hM (by dsimp [M]; linarith)
    _ = (2*D)^2/(4*M) := by ring
    _ ≤ _ := hm

/-- **Theorem 1** in the printed form: for all `dA, dB ≥ 1` and every bipartite state `ρ`
there is a separable `σ` with `E_sq(ρ) ≥ T(ρ, σ)^2 / (6 · min(dA, dB) · ln 2)` (bits). -/
theorem theorem1_main_bound (dA dB : ℕ) (ρ : DensityMatrix (dA * dB))
    (hA : 0 < dA) (hB : 0 < dB) :
    ∃ σ : DensityMatrix (dA * dB), @IsSeparable dA dB σ ∧
      (traceDistance ρ σ) ^ 2 / (6 * ((min dA dB : ℕ) : ℝ) * Real.log 2) ≤
        @squashedEntanglement dA dB ρ := by
  obtain ⟨σ, hσ, hb⟩ := boundWith_six_log_two dA dB ρ hA hB
  refine ⟨σ, hσ, le_of_eq_of_le ?_ hb⟩
  ring

/-- **Lemma 3** (quadratic score tilt) with the scalar second-moment hypotheses of the
paper. `θ = Δ / (2M)`, `G_i = I + θ B_i + (θ B_i)^2 / 2` (`OneWayTest.bobTilt`), and
`k = sup_{σ ∈ SEP} Re Tr(σ ∑ F_i ⊗ G_i)`. Conclusions: the explicit form of `G_i`,
`k ≥ 1/2`, and `Re Tr(ρ ∑ F_i ⊗ ln G_i) - ln k ≥ Δ² / (4M)` (nats). -/
theorem lemma3_tilt {ι : Type*} [Fintype ι] {a b : ℕ}
    (P : Readout.Protocol ι a b) (ρ : DensityMatrix (a*b)) (Δ M : ℝ) (hΔ : 0 ≤ Δ) (hM : 0 < M)
    (hgap : ∀ σ : DensityMatrix (a*b), @IsSeparable a b σ →
      Δ ≤ (∑ x, (P.distribution ρ).pmf x * P.score x) -
        ∑ x, (P.distribution σ).pmf x * P.score x)
    (hρ2 : ∑ x, (P.distribution ρ).pmf x * (P.score x) ^ 2 ≤ M)
    (hσ2 : ∀ σ : DensityMatrix (a*b), @IsSeparable a b σ →
      ∑ x, (P.distribution σ).pmf x * (P.score x) ^ 2 ≤ M) :
    let θ := Δ / (2 * M)
    let k := sSup ((fun σ : DensityMatrix (a*b) =>
      (σ.mat * ∑ i, kronMat (P.alice i) (OneWayTest.bobTilt P θ i)).trace.re) ''
        {σ | @IsSeparable a b σ})
    (∀ i, OneWayTest.bobTilt P θ i = 1 + θ • P.bob i + (1/2:ℝ) • (θ • P.bob i) ^ 2) ∧
    1 / 2 ≤ k ∧
    Δ ^ 2 / (4 * M) ≤
      (ρ.mat * ∑ i, kronMat (P.alice i) (CFC.log (OneWayTest.bobTilt P θ i))).trace.re -
        Real.log k := by
  intro θ k
  have hab : 0 < a * b := Regularize.dimension_pos ρ
  have ha : 0 < a := Nat.pos_of_ne_zero (fun h => by simp [h] at hab)
  have hb : 0 < b := Nat.pos_of_ne_zero (fun h => by simp [h] at hab)
  obtain ⟨σ₀, hσ₀, -⟩ := InfoTheory.QuantumFaithfulness.exists_traceDistance_eq_sepInf ha hb ρ
  -- Expectations of the tilted operator are the scalar tilt masses.
  have hkey (σ : DensityMatrix (a*b)) :
      (σ.mat * ∑ i, kronMat (P.alice i) (OneWayTest.bobTilt P θ i)).trace.re =
        OneWayTest.tiltMass (P.distribution σ) P.score θ := by
    change (σ.mat * OneWayTest.readoutOperator P (OneWayTest.tiltPolynomial θ)).trace.re = _
    rw [OneWayTest.readoutOperator_expectation]
    rfl
  let S := P.distribution '' {σ : DensityMatrix (a*b) | @IsSeparable a b σ}
  have hS : S.Nonempty := ⟨_, σ₀, hσ₀, rfl⟩
  have hkS : k = sSup ((fun q => OneWayTest.tiltMass q P.score θ) '' S) := by
    have hfun : (fun σ : DensityMatrix (a*b) =>
        (σ.mat * ∑ i, kronMat (P.alice i) (OneWayTest.bobTilt P θ i)).trace.re) =
        fun σ => OneWayTest.tiltMass (P.distribution σ) P.score θ := funext hkey
    show sSup ((fun σ : DensityMatrix (a*b) =>
        (σ.mat * ∑ i, kronMat (P.alice i) (OneWayTest.bobTilt P θ i)).trace.re) ''
          {σ | @IsSeparable a b σ}) = _
    rw [hfun, Set.image_image]
  let μ := (∑ x, (P.distribution ρ).pmf x * P.score x) - Δ
  have hq (q) (hqS : q ∈ S) : (∑ x, q.pmf x * P.score x) ≤ μ := by
    obtain ⟨σ, hσ, rfl⟩ := hqS
    dsimp only [μ]
    linarith only [hgap σ hσ]
  have hq2 (q) (hqS : q ∈ S) : (∑ x, q.pmf x * (P.score x) ^ 2) ≤ M := by
    obtain ⟨σ, hσ, rfl⟩ := hqS
    exact hσ2 σ hσ
  have hθ : 0 ≤ θ := div_nonneg hΔ (by positivity)
  have hcap (q) (hqS : q ∈ S) :
      OneWayTest.tiltMass q P.score θ ≤ 1 + θ * μ + θ ^ 2 / 2 * M := by
    rw [OneWayTest.tiltMass_eq]
    linarith only [mul_le_mul_of_nonneg_left (hq q hqS) hθ,
      mul_le_mul_of_nonneg_left (hq2 q hqS) (show 0 ≤ θ ^ 2 / 2 by positivity)]
  have hbdd : BddAbove ((fun q => OneWayTest.tiltMass q P.score θ) '' S) :=
    ⟨_, by rintro _ ⟨q, hq', rfl⟩; exact hcap q hq'⟩
  have hhalf : (1:ℝ) / 2 ≤ OneWayTest.tiltMass (P.distribution σ₀) P.score θ := by
    unfold OneWayTest.tiltMass
    calc
      (1:ℝ) / 2 = ∑ x, (P.distribution σ₀).pmf x * (1 / 2) := by
        rw [← Finset.sum_mul, (P.distribution σ₀).sum_one]; ring
      _ ≤ _ := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (show (1:ℝ) / 2 ≤ 1 + θ * P.score x + (θ * P.score x) ^ 2 / 2 by
          nlinarith [sq_nonneg (θ * P.score x + 1)]) ((P.distribution σ₀).nonneg x)
  refine ⟨fun i => OneWayTest.bobTilt_eq P θ i, ?_, ?_⟩
  · rw [hkS]
    exact hhalf.trans (le_csSup hbdd ⟨_, ⟨σ₀, hσ₀, rfl⟩, rfl⟩)
  · have hg := OneWayTest.tilt_gain (P.distribution ρ) S hS P.score μ Δ M hΔ hM
      (by dsimp [μ]; linarith) hρ2 hq hq2
    rw [hkS]
    simp_rw [OneWayTest.log_bobTilt]
    change Δ ^ 2 / (4 * M) ≤
      (ρ.mat * OneWayTest.readoutOperator P (fun x => OneWayTest.logScore (θ * x))).trace.re - _
    rw [OneWayTest.readoutOperator_expectation]
    exact hg

run_cmd do
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let targets : Array Lean.Name := #[
    ``statement_of_boundWith,
    ``boundWith_of_smaller_left,
    ``lemma1_fullRank_reduction,
    ``boundWith_six_log_two,
    ``theorem1_main_bound,
    ``lemma3_tilt
  ]
  for result in targets do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.QuantumSquashedEntanglementFaithfulness
