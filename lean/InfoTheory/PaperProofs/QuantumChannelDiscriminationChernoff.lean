import InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoffSupport.MatrixOps
import InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoffSupport.FidelityAndChernoff
import InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoffSupport.Protocols
import InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoffSupport.FlaggedIsometry
import InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoffSupport.UnitaryAlternative
import InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoffSupport.DepolarizingAmplitudeDamping
import InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoffSupport.AlgebraicGrid

/-!
# Adaptive Quantum Channel Discrimination

The guard below covers the transfer identity, the fidelity programs and
adaptive converse, the isometry and flagged-isometry results, unitary
alternatives and generalized damping, and the depolarizing versus damping
bounds. The mixed-output implication uses the published state Chernoff
direct theorem as an explicit hypothesis. Appendix A has both a direct
Gaussian-rational solver and a reduction to polynomial decisions over
the exact input coefficients.
-/

namespace InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoff

open InfoTheory InfoTheory.Bridge

/-- Proposition 1(a), including mixed outputs. The only imported scientific
hypothesis is the direct part of the i.i.d. state quantum Chernoff theorem
(Audenaert et al., 2007), spelled out using tensor powers and Helstrom errors.
The conclusion also records the rate of the particular repeated input. -/
theorem proposition1_mixed
    (stateDirect : ∀ {d : ℕ} (ρ σ : DensityMatrix d),
      stateChernoff ρ σ ≤ Filter.liminf (fun n : ℕ =>
        negLogEReal (helstromError (densityPower ρ n) (densityPower σ n)) / (n : EReal))
          Filter.atTop)
    {dA dB dR : ℕ} (hdA : 0 < dA) (hdR : 0 < dR)
    (N₀ N₁ : QuantumChannel dA dB) (ψ : DensityMatrix (dR * dA)) :
    let ρ := applyDensity (idTensorChannel dR N₀) ψ
    let σ := applyDensity (idTensorChannel dR N₁) ψ
    let c := 2 * negLogEReal (amortizedRootFidelity N₀ N₁)
    let rate := fun n : ℕ =>
      negLogEReal (helstromError (densityPower ρ n) (densityPower σ n)) / (n : EReal)
    stateChernoff ρ σ = c →
      Filter.liminf rate Filter.atTop = c ∧ Filter.limsup rate Filter.atTop = c ∧
      lowerParExponent N₀ N₁ = c ∧ upperParExponent N₀ N₁ = c ∧
      lowerAdapExponent N₀ N₁ = c ∧ upperAdapExponent N₀ N₁ = c := by
  intro ρ σ c rate ht
  have hnegLog_anti : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → negLogEReal b ≤ negLogEReal a := by
    intro a b ha hab; unfold negLogEReal
    by_cases hb0 : b ≤ 0
    · have ha0 : a ≤ 0 := hab.trans hb0
      simp [hb0, ha0]
    · by_cases ha0 : a ≤ 0
      · simp [hb0, ha0]
      · simp only [hb0, ha0, ↓reduceIte]
        exact EReal.coe_le_coe_iff.mpr (neg_le_neg (Real.log_le_log (lt_of_not_ge ha0) hab))
  have hpar_nonneg : ∀ n : ℕ, 0 ≤ parallelError N₀ N₁ n := fun n =>
    Real.sInf_nonneg fun _ ⟨_, h⟩ => h ▸ helstromError_nonneg _ _
  have hadap_nonneg : ∀ n : ℕ, 0 ≤ adaptiveError N₀ N₁ n := fun n =>
    Real.sInf_nonneg fun _ ⟨_, _, h⟩ => h ▸ helstromError_nonneg _ _
  have hseq_le : ∀ n : ℕ,
      negLogEReal (parallelError N₀ N₁ n) / (n : EReal) ≤
      negLogEReal (adaptiveError N₀ N₁ n) / (n : EReal) := fun n => by
    by_cases hn : n = 0
    · subst hn; simp
    · exact EReal.div_le_div_right_of_nonneg (by exact_mod_cast Nat.zero_le n)
        (hnegLog_anti (hadap_nonneg n) (adaptiveError_le_parallelError hdA N₀ N₁ n))
  have hliminf_par_adap : lowerParExponent N₀ N₁ ≤ lowerAdapExponent N₀ N₁ :=
    Filter.liminf_le_liminf (Filter.Eventually.of_forall hseq_le)
  have hlimsup_par_adap : upperParExponent N₀ N₁ ≤ upperAdapExponent N₀ N₁ :=
    Filter.limsup_le_limsup (Filter.Eventually.of_forall hseq_le)
  have hpar_liminf_le_limsup : lowerParExponent N₀ N₁ ≤ upperParExponent N₀ N₁ := Filter.liminf_le_limsup
  have hadap_liminf_le_limsup : lowerAdapExponent N₀ N₁ ≤ upperAdapExponent N₀ N₁ := Filter.liminf_le_limsup
  have hseq : ∀ n, rate n ≤ negLogEReal (parallelError N₀ N₁ n) / (n : EReal) :=
    fun n => EReal.div_le_div_right_of_nonneg (by exact_mod_cast Nat.zero_le n)
      (hnegLog_anti (hpar_nonneg n) (parallelError_le_iid hdR N₀ N₁ ψ n))
  have h₁ : c ≤ Filter.liminf rate Filter.atTop := ht ▸ stateDirect ρ σ
  have h₂ : Filter.liminf rate Filter.atTop ≤ lowerParExponent N₀ N₁ :=
    Filter.liminf_le_liminf (Filter.Eventually.of_forall hseq)
  have h₃ : Filter.limsup rate Filter.atTop ≤ upperParExponent N₀ N₁ :=
    Filter.limsup_le_limsup (Filter.Eventually.of_forall hseq)
  have h₄ : Filter.liminf rate Filter.atTop ≤ Filter.limsup rate Filter.atTop :=
    Filter.liminf_le_limsup
  have h₅ : upperAdapExponent N₀ N₁ ≤ c := (theorem1_adaptive_converse hdA N₀ N₁).2.2.1
  have hp := hlimsup_par_adap.trans h₅
  have hs := h₁.trans h₂
  exact ⟨le_antisymm (h₄.trans (h₃.trans hp)) h₁,
    le_antisymm (h₃.trans hp) (h₁.trans h₄),
    le_antisymm (hpar_liminf_le_limsup.trans hp) hs,
    le_antisymm hp (hs.trans hpar_liminf_le_limsup),
    le_antisymm (hadap_liminf_le_limsup.trans h₅) (hs.trans hliminf_par_adap),
    le_antisymm h₅ (hs.trans (hliminf_par_adap.trans hadap_liminf_le_limsup))⟩

/-- The final parenthesis of Theorem 2(b). -/
theorem theorem2_density {m d : ℕ} (hd : 0 < d) (p : Fin m → ℝ) (hp : ∀ j, 0 < p j)
    (H : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    flaggedMoment p H 2 = flaggedDfl p H ↔
    ∃ ρ : DensityMatrix d, ∑ j, p j * flaggedR (H j) ρ.mat ^ (2 : ℕ) = flaggedMoment p H 2 := by
  constructor
  · intro h
    rw [h]
    exact exists_min_flaggedDfl hd p hp H
  · rintro ⟨ρ, hρ⟩
    apply le_antisymm
    · obtain ⟨σ, hσ⟩ := exists_min_flaggedDfl hd p hp H
      rw [← hσ]
      unfold flaggedMoment
      apply csInf_le
      · refine ⟨0, ?_⟩
        rintro _ ⟨X, _, rfl⟩
        exact Finset.sum_nonneg fun j _ => mul_nonneg (hp j).le (Real.rpow_nonneg (norm_nonneg _) _)
      · exact ⟨σ.mat, σ.trace_one, by simp [Real.rpow_two]⟩
    · rw [← hρ]
      unfold flaggedDfl
      refine csInf_le ?_ ⟨ρ, rfl⟩
      refine ⟨0, ?_⟩
      rintro _ ⟨σ, rfl⟩
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hp j).le (sq_nonneg _)

run_cmd do
  for result in #[
      -- Protocols.lean (Lemma 1, Theorem 1, Proposition 1)
      ``rootFidelity_eq_traceNorm_purification_rect,
      ``purePair_transfer_identity,
      ``traceNorm_sdp,
      ``theorem1_primal,
      ``theorem1_channelFidelity,
      ``theorem1_dual1,
      ``theorem1_dual2,
      ``theorem1_relativeFidelity,
      ``theorem1_sdp_slater,
      ``theorem1_adaptive_converse,
      ``proposition1_a,
      ``proposition1_mixed,
      ``proposition1_b,
      -- FlaggedIsometry.lean (Theorem 2, Appendix A, Proposition 2)
      ``contraction_realization,
      ``flaggedIsometry_amortizedFidelity,
      ``appendixA_zero_test,
      ``appendixA_tail_and_lipschitz,
      ``flaggedIsometry_adaptive_converse,
      ``flaggedIsometry_adaptive_achievability,
      ``theorem2_a,
      ``theorem2_a_effective,
      ``theorem2_a_algebraic,
      ``theorem2_b,
      ``theorem2_density,
      ``proposition2,
      -- UnitaryAlternative.lean (Theorem 3, Unitary Reduction, Corollary 1)
      ``theorem3_a,
      ``theorem3_b,
      ``theorem3_c,
      ``theorem3_d,
      ``theorem3_unitary,
      ``corollary1_gad,
      -- DepolarizingAmplitudeDamping.lean (Theorem 4, Appendix B, Theorem 5)
      ``theorem4_a,
      ``theorem4_attainment,
      ``appendixB_kubo_ando_Dhalf,
      ``theorem4_b,
      ``theorem5
    ] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoff
