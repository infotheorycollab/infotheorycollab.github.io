import InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponentSupport.PolarDuality

noncomputable section

open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.Elementwise

namespace InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponent

/-! ### 1. Binary Data Processing and Core Definitions for Theorem 1 -/

/-- Helper: any finite POVM gives a lower bound on `measuredRenyiExp`. -/
lemma le_measuredRenyiExp {D m : ℕ} {α : ℝ} {ρ σ : Matrix (Fin D) (Fin D) ℂ}
    {M : Fin m → Matrix (Fin D) (Fin D) ℂ} (hM : IsPOVM M) :
    ∑ j : Fin m, renyiTerm α (trReal (M j) ρ) (trReal (M j) σ) ≤ measuredRenyiExp α ρ σ := by
  unfold measuredRenyiExp
  refine le_trans ?_ (le_iSup (fun m' : ℕ => ⨆ (M' : Fin m' → Matrix (Fin D) (Fin D) ℂ),
    ⨆ (_ : IsPOVM M'), ∑ j : Fin m', renyiTerm α (trReal (M' j) ρ) (trReal (M' j) σ)) m)
  refine le_trans ?_ (le_iSup (fun M' : Fin m → Matrix (Fin D) (Fin D) ℂ =>
    ⨆ (_ : IsPOVM M'), ∑ j : Fin m, renyiTerm α (trReal (M' j) ρ) (trReal (M' j) σ)) M)
  exact le_iSup (fun _ : IsPOVM M => ∑ j : Fin m, renyiTerm α (trReal (M j) ρ) (trReal (M j) σ)) hM

/-- For `α > 1`, `t = (α - 1) / α`, `ρ ∈ DensitySet D`, `σ ∈ SubNormSet D`, and effect `0 ≤ T ≤ 1`,
if `SuppIncluded ρ σ` then `Tr(T ρ) ≤ (Tr(T σ))^t * (sandwichedRenyiExp_real α ρ σ)^(1/α)`. -/
lemma binary_data_processing {D : ℕ} {α : ℝ} (hα : 1 < α)
    {ρ σ T : Matrix (Fin D) (Fin D) ℂ}
    (hρ : ρ ∈ DensitySet D) (hσ : σ ∈ SubNormSet D) (hT : T ∈ EffectSet D)
    (hsupp : SuppIncluded ρ σ) :
    let t := (α - 1) / α
    trReal T ρ ≤ (trReal T σ) ^ t *
      ((matRpow (matRpow σ (-t / 2) * ρ * matRpow σ (-t / 2)) α).trace.re) ^ (1 / α) := by
  intro t
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have ht0 : 0 < t := div_pos hα1 hα0
  set S : ℝ := (matRpow (matRpow σ (-t / 2) * ρ * matRpow σ (-t / 2)) α).trace.re
  have hS_nn : 0 ≤ S := (Complex.nonneg_iff.mp (matRpow_posSemidef _ α).trace_nonneg).1
  have hp_nn : 0 ≤ trReal T ρ := trReal_nonneg hT.1 hρ.1
  have hq_nn : 0 ≤ trReal T σ := trReal_nonneg hT.1 hσ.1
  rcases eq_or_lt_of_le hp_nn with hp0 | hp_pos
  · rw [← hp0]
    exact mul_nonneg (Real.rpow_nonneg hq_nn t) (Real.rpow_nonneg hS_nn (1 / α))
  · -- Apply measuredRenyiExp_le_sandwichedRenyiExp to the 2-outcome POVM ![T, 1 - T].
    let M : Fin 2 → Matrix (Fin D) (Fin D) ℂ := ![T, 1 - T]
    have hM : IsPOVM M := by
      refine ⟨fun j => ?_, ?_⟩
      · fin_cases j
        · exact hT.1
        · exact Matrix.le_iff.mp hT.2
      · rw [Fin.sum_univ_two]; simp [M]
    have hdp := measuredRenyiExp_le_sandwichedRenyiExp hα hρ hσ
    have hle1 : ∑ j : Fin 2, renyiTerm α (trReal (M j) ρ) (trReal (M j) σ) ≤ sandwichedRenyiExp α ρ σ :=
      le_trans (le_measuredRenyiExp hM) hdp
    rw [Fin.sum_univ_two] at hle1
    have hterm2_nn : (0 : EReal) ≤ renyiTerm α (trReal (1 - T) ρ) (trReal (1 - T) σ) := by
      unfold renyiTerm
      split_ifs with h1 h2
      · exact le_rfl
      · exact le_top
      · push Not at h1 h2
        rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
        exact mul_nonneg (Real.rpow_nonneg h1.le _) (Real.rpow_nonneg h2.le _)
    have hle2 : renyiTerm α (trReal T ρ) (trReal T σ) ≤ (S : EReal) := by
      have hsand : sandwichedRenyiExp α ρ σ = (S : EReal) := by
        simp [sandwichedRenyiExp, hsupp, S, t]
      rw [hsand] at hle1
      have : renyiTerm α (trReal (M 0) ρ) (trReal (M 0) σ) ≤
          renyiTerm α (trReal (M 0) ρ) (trReal (M 0) σ) + renyiTerm α (trReal (M 1) ρ) (trReal (M 1) σ) :=
        le_add_of_nonneg_right hterm2_nn
      simpa [M] using le_trans this hle1
    have hq_pos : 0 < trReal T σ := by
      by_contra hq_le
      have htop : renyiTerm α (trReal T ρ) (trReal T σ) = ⊤ := by
        unfold renyiTerm; simp [not_le.mpr hp_pos, not_lt.mp hq_le]
      rw [htop] at hle2
      exact absurd hle2 (not_le.mpr (EReal.coe_lt_top S))
    have hreal : (trReal T ρ) ^ α * (trReal T σ) ^ (1 - α) ≤ S := by
      unfold renyiTerm at hle2
      simp only [not_le.mpr hp_pos, not_le.mpr hq_pos, ↓reduceIte, EReal.coe_le_coe_iff] at hle2
      exact hle2
    have hmul : (trReal T ρ) ^ α ≤ (trReal T σ) ^ (α - 1) * S := by
      have hpos_q : 0 < (trReal T σ) ^ (α - 1) := Real.rpow_pos_of_pos hq_pos _
      have h := mul_le_mul_of_nonneg_left hreal hpos_q.le
      have hcancel : (trReal T σ) ^ (α - 1) * ((trReal T ρ) ^ α * (trReal T σ) ^ (1 - α)) =
          (trReal T ρ) ^ α := by
        rw [mul_left_comm, ← Real.rpow_add hq_pos, show (α - 1) + (1 - α) = 0 by ring,
          Real.rpow_zero, mul_one]
      rwa [hcancel] at h
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hp_pos.le α) hmul (one_div_nonneg.mpr hα0.le)
    rw [← Real.rpow_mul hp_pos.le, mul_one_div_cancel hα0.ne', Real.rpow_one,
      Real.mul_rpow (Real.rpow_nonneg hq_pos.le _) hS_nn,
      ← Real.rpow_mul hq_pos.le, show (α - 1) * (1 / α) = t by simp [t, div_eq_mul_inv]] at hrpow
    exact hrpow

/-- The faithful reference state `σ_ref` of a `BlockHypothesis` is positive definite. -/
lemma BlockHypothesis.σ_ref_posDef {D n : ℕ} {c₀ : ℝ} (h : BlockHypothesis D n c₀) :
    h.σ_ref.PosDef := by
  have h1 := posDef_smul_one (d := D) (Real.exp_pos (-(n : ℝ) * c₀))
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(h.hB_sub h.hσ_mem).1.isHermitian, fun v hv => ?_⟩
  have hle := (Matrix.le_iff.mp h.hσ_lb).dotProduct_mulVec_nonneg v
  rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hle
  exact lt_of_lt_of_le (h1.dotProduct_mulVec_pos hv) hle

/-- Every positive definite matrix has `SuppIncluded ρ σ` for any `ρ`. -/
lemma suppIncluded_of_posDef {D : ℕ} (hD : 0 < D) (ρ : Matrix (Fin D) (Fin D) ℂ)
    {σ : Matrix (Fin D) (Fin D) ℂ} (hσ : σ.PosDef) : SuppIncluded ρ σ := by
  refine ⟨?_, ?_⟩
  · intro h0
    let v : Fin D → ℂ := Pi.single ⟨0, hD⟩ 1
    have hv : v ≠ 0 := by
      intro h; have := congrFun h ⟨0, hD⟩; simp [v] at this
    have hpos := hσ.dotProduct_mulVec_pos hv
    rw [h0, Matrix.zero_mulVec, dotProduct_zero] at hpos
    exact lt_irrefl _ hpos
  · rw [matRpow_zero_mul hσ, Matrix.one_mul, Matrix.mul_one]

/-- `v_n = ⌈n * c₀ / log 2⌉ + 2` from Eq. (eq:c0-vn). -/
def v_n (n : ℕ) (c₀ : ℝ) : ℕ :=
  Nat.ceil ((n : ℝ) * c₀ / Real.log 2) + 2

/-- Finite-block normalized sandwiched Rényi divergence
`d_{α, n} = (1 / n) * inf_{ρ ∈ A, σ ∈ B} D̃_α(ρ ‖ σ)` (computed via `EReal.toReal` of the `EReal` infimum
of `exp((α - 1) D̃_α(ρ ‖ σ))`, which is always in `[1, exp(n c₀ (α - 1))]`). -/
def dAlphaN {D n : ℕ} {c₀ : ℝ} (h : BlockHypothesis D n c₀) (α : ℝ) : ℝ :=
  (1 / ((n : ℝ) * (α - 1))) *
    Real.log (EReal.toReal (⨅ ρ ∈ h.A, ⨅ σ ∈ h.B, sandwichedRenyiExp α ρ σ))

/-- Finite-block polar objective `Φ_n(t) = (1 / n) * log (sup_{ω ∈ B^∘} inf_{ρ ∈ A} Tr(ρ ω^t))`. -/
def phiN {D n : ℕ} {c₀ : ℝ} (h : BlockHypothesis D n c₀) (t : ℝ) : ℝ :=
  (1 / (n : ℝ)) * Real.log (sSup ((fun ω => minAccept h.A (matRpow ω t)) '' posPolar h.B))

/-- Binary-test ratio `K_n(t) = sup_{0 ≤ T ≤ I, T ≠ 0} min_{ρ ∈ A} Tr(T ρ) / μ_B(T)^t`. -/
def K_n {D n : ℕ} {c₀ : ℝ} (h : BlockHypothesis D n c₀) (t : ℝ) : ℝ :=
  sSup ((fun T => minAccept h.A T / (supportFunc h.B T) ^ t) '' (EffectSet D \ {0}))

/-- Hoeffding anti-divergence `H(r) = sup_{t ∈ (0, 1)} (t * r - t * d(1 / (1 - t)))`. -/
def hoeffdingAntiDiv (d : ℝ → ℝ) (r : ℝ) : ℝ :=
  sSup ((fun t => t * r - t * d (1 / (1 - t))) '' Set.Ioo (0 : ℝ) 1)

/-- Asymptotic lower strong converse exponent `s̲(r) = liminf_{n → ∞} s_n(r)`. -/
def lowerExp (s : ℕ → ℝ → ℝ) (r : ℝ) : ℝ :=
  Filter.liminf (fun n => s n r) Filter.atTop

/-- Asymptotic upper strong converse exponent `s̄(r) = limsup_{n → ∞} s_n(r)`. -/
def upperExp (s : ℕ → ℝ → ℝ) (r : ℝ) : ℝ :=
  Filter.limsup (fun n => s n r) Filter.atTop

/-! ### 2. Basic Properties of `posPolar` and `phiN` -/

lemma one_mem_posPolar {D n : ℕ} {c₀ : ℝ} (h : BlockHypothesis D n c₀) :
    (1 : Matrix (Fin D) (Fin D) ℂ) ∈ posPolar h.B :=
  ⟨Matrix.PosSemidef.one, h.supportFunc_one_le⟩

lemma le_exp_c0_of_mem_posPolar {D n : ℕ} {c₀ : ℝ} (h : BlockHypothesis D n c₀)
    {ω : Matrix (Fin D) (Fin D) ℂ} (hω : ω ∈ posPolar h.B) :
    ω ≤ ((Real.exp ((n : ℝ) * c₀) : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
  refine h.le_smul_one_of_supportFunc_le hω.1 ?_
  rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  exact hω.2

lemma polarObj_bounds {D n : ℕ} {c₀ : ℝ} (h : BlockHypothesis D n c₀) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) :
    1 ≤ sSup ((fun ω => minAccept h.A (matRpow ω t)) '' posPolar h.B) ∧
    sSup ((fun ω => minAccept h.A (matRpow ω t)) '' posPolar h.B) ≤ Real.exp ((n : ℝ) * c₀ * t) ∧
    BddAbove ((fun ω => minAccept h.A (matRpow ω t)) '' posPolar h.B) := by
  have hub : ∀ ω ∈ posPolar h.B, minAccept h.A (matRpow ω t) ≤ Real.exp ((n : ℝ) * c₀ * t) := by
    intro ω hω
    have hω_le := le_exp_c0_of_mem_posPolar h hω
    have hωt_le : matRpow ω t ≤ ((Real.exp ((n : ℝ) * c₀ * t) : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
      have h1 := loewner_heinz hω.1 (posSemidef_smul_real Matrix.PosSemidef.one (Real.exp_pos _).le) hω_le ht0 ht1
      rw [matRpow_smul Matrix.PosSemidef.one (Real.exp_pos _) ht0 ht1, matRpow_one_matrix t,
        ← Real.exp_mul] at h1
      exact h1
    obtain ⟨ρ₀, hρ₀A⟩ := h.hA_ne
    have hle1 : minAccept h.A (matRpow ω t) ≤ trReal ρ₀ (matRpow ω t) := by
      unfold minAccept
      refine csInf_le ?_ ⟨ρ₀, hρ₀A, trReal_comm (matRpow ω t) ρ₀⟩
      exact ⟨0, by rintro _ ⟨ρ, hρ, rfl⟩; exact trReal_nonneg (matRpow_posSemidef ω t) (h.hA_sub hρ).1⟩
    have hle2 : trReal ρ₀ (matRpow ω t) ≤ Real.exp ((n : ℝ) * c₀ * t) := by
      have h2 := trReal_mono_right (h.hA_sub hρ₀A).1 hωt_le
      rw [trReal_smul_right] at h2
      have htr1 : trReal ρ₀ 1 = 1 := by
        unfold trReal; rw [Matrix.mul_one, (h.hA_sub hρ₀A).2]; simp
      rwa [htr1, mul_one] at h2
    exact le_trans hle1 hle2
  have hbdd : BddAbove ((fun ω => minAccept h.A (matRpow ω t)) '' posPolar h.B) :=
    ⟨Real.exp ((n : ℝ) * c₀ * t), by rintro _ ⟨ω, hω, rfl⟩; exact hub ω hω⟩
  have h1_mem : (1 : ℝ) ∈ (fun ω => minAccept h.A (matRpow ω t)) '' posPolar h.B := by
    refine ⟨1, one_mem_posPolar h, ?_⟩
    dsimp only; rw [matRpow_one_matrix t, h.minAccept_one]
  refine ⟨le_csSup hbdd h1_mem, csSup_le ⟨1, h1_mem⟩ ?_, hbdd⟩
  rintro _ ⟨ω, hω, rfl⟩; exact hub ω hω

/-! ### 3. Theorem 1(1): Exact Polar Saddle-Point Identity -/

/-- **Theorem 1(1) (Exact polar saddle-point identity)**:
for every `α > 1` and `t = (α - 1) / α`,
`inf_{ρ ∈ A, σ ∈ B} exp((α - 1) D_α^M(ρ ‖ σ)) = (sup_{ω ∈ B^∘} inf_{ρ ∈ A} Tr(ρ ω^t))^α`
(equivalently, taking `1/α`-th powers, `inf_{ρ, σ} exp(t D_α^M(ρ ‖ σ)) = sup_{ω ∈ B^∘} inf_{ρ ∈ A} Tr(ρ ω^t)`). -/
theorem theorem1_part1_polar_saddle {D n : ℕ} {c₀ α : ℝ}
    (h : BlockHypothesis D n c₀) (hα : 1 < α) :
    let t := (α - 1) / α
    (⨅ ρ ∈ h.A, ⨅ σ ∈ h.B, measuredRenyiExp α ρ σ) =
      (((sSup ((fun ω => minAccept h.A (matRpow ω t)) '' posPolar h.B)) ^ α : ℝ) : EReal) := by
  intro t
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have ht0 : 0 < t := div_pos hα1 hα0
  have ht1 : t < 1 := by simp only [t]; rw [div_lt_one hα0]; linarith
  set S : ℝ := sSup ((fun ω => minAccept h.A (matRpow ω t)) '' posPolar h.B)
  obtain ⟨hS_ge1, _, hS_bdd⟩ := polarObj_bounds h ht0 ht1
  -- Step 1: Substitute bft_variational inside the infimum over (ρ, σ) ∈ A × B.
  have h_inf_eq : (⨅ ρ ∈ h.A, ⨅ σ ∈ h.B, measuredRenyiExp α ρ σ) =
      ⨅ y ∈ h.A ×ˢ h.B, ⨆ x ∈ {ω : Matrix (Fin D) (Fin D) ℂ | ω.PosSemidef},
        ((α * trReal y.1 (matRpow x t) - (α - 1) * trReal y.2 x : ℝ) : EReal) := by
    apply le_antisymm
    · refine le_iInf₂ fun y hy => ?_
      refine iInf₂_le_of_le y.1 hy.1 (iInf₂_le_of_le y.2 hy.2 ?_)
      rw [bft_variational hα (h.hA_sub hy.1) (h.hB_sub hy.2)]
      exact iSup₂_le fun ω hω => le_iSup₂_of_le ω hω le_rfl
    · refine le_iInf₂ fun ρ hρ => le_iInf₂ fun σ hσ => ?_
      refine iInf₂_le_of_le (ρ, σ) ⟨hρ, hσ⟩ ?_
      rw [bft_variational hα (h.hA_sub hρ) (h.hB_sub hσ)]
      exact iSup₂_le fun ω hω => le_iSup₂_of_le ω hω le_rfl
  rw [h_inf_eq]
  -- Step 2: Apply Sion's minimax theorem on X = {ω | ω.PosSemidef} and Y = A ×ˢ B.
  have hX_ne : {ω : Matrix (Fin D) (Fin D) ℂ | ω.PosSemidef}.Nonempty :=
    ⟨0, Matrix.PosSemidef.zero⟩
  have hX_conv : Convex ℝ {ω : Matrix (Fin D) (Fin D) ℂ | ω.PosSemidef} := by
    intro ω₁ hω₁ ω₂ hω₂ a b ha hb _
    exact (posSemidef_smul_real hω₁ ha).add (posSemidef_smul_real hω₂ hb)
  have hY_ne : (h.A ×ˢ h.B).Nonempty := h.hA_ne.prod h.hB_ne
  have hY_conv : Convex ℝ (h.A ×ˢ h.B) := h.hA_conv.prod h.hB_conv
  have hY_comp : IsCompact (h.A ×ˢ h.B) := h.hA_comp.prod h.hB_comp
  let f : Matrix (Fin D) (Fin D) ℂ → (Matrix (Fin D) (Fin D) ℂ × Matrix (Fin D) (Fin D) ℂ) → ℝ :=
    fun ω y => α * trReal y.1 (matRpow ω t) - (α - 1) * trReal y.2 ω
  have hf_conc : ∀ y ∈ h.A ×ˢ h.B, ConcaveOn ℝ {ω : Matrix (Fin D) (Fin D) ℂ | ω.PosSemidef} (fun ω => f ω y) := by
    intro y hy
    refine ⟨hX_conv, fun ω₁ hω₁ ω₂ hω₂ a b ha hb hab => ?_⟩
    simp only [f, smul_eq_mul]
    have hb_eq : b = 1 - a := by linarith
    have ha1 : a ≤ 1 := by linarith
    have hoc := matRpow_operator_concave hω₂ hω₁ ht0 ht1 ha ha1
    have hsm1 : ((1 - a : ℝ) : ℂ) • ω₂ + ((a : ℝ) : ℂ) • ω₁ = a • ω₁ + b • ω₂ := by
      rw [hb_eq, add_comm]; ext i j; simp [Complex.real_smul]
    have hsm2 : ((1 - a : ℝ) : ℂ) • matRpow ω₂ t + ((a : ℝ) : ℂ) • matRpow ω₁ t =
        ((a : ℝ) : ℂ) • matRpow ω₁ t + ((b : ℝ) : ℂ) • matRpow ω₂ t := by
      rw [hb_eq, add_comm]
    rw [hsm1, hsm2] at hoc
    have htr_ρ := trReal_mono_right (h.hA_sub hy.1).1 hoc
    have hlin1 : trReal y.1 (((a : ℝ) : ℂ) • matRpow ω₁ t + ((b : ℝ) : ℂ) • matRpow ω₂ t) =
        a * trReal y.1 (matRpow ω₁ t) + b * trReal y.1 (matRpow ω₂ t) := by
      unfold trReal
      rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
      simp [Complex.mul_re]
    have hlin2 : trReal y.2 (a • ω₁ + b • ω₂) = a * trReal y.2 ω₁ + b * trReal y.2 ω₂ := by
      have hsmul : a • ω₁ + b • ω₂ = ((a : ℝ) : ℂ) • ω₁ + ((b : ℝ) : ℂ) • ω₂ := by
        ext i j; simp [Complex.real_smul]
      rw [hsmul]
      unfold trReal
      rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
      simp [Complex.mul_re]
    rw [hlin1] at htr_ρ
    rw [hlin2]
    nlinarith
  have hf_conv : ∀ ω ∈ {ω : Matrix (Fin D) (Fin D) ℂ | ω.PosSemidef}, ConvexOn ℝ (h.A ×ˢ h.B) (f ω) := by
    intro ω _
    refine ⟨hY_conv, fun y₁ _ y₂ _ a b _ _ _ => ?_⟩
    simp only [f, smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
    have h1 : trReal (a • y₁.1 + b • y₂.1) (matRpow ω t) =
        a * trReal y₁.1 (matRpow ω t) + b * trReal y₂.1 (matRpow ω t) := by
      have hsm : a • y₁.1 + b • y₂.1 = ((a : ℝ) : ℂ) • y₁.1 + ((b : ℝ) : ℂ) • y₂.1 := by
        ext i j; simp [Complex.real_smul]
      rw [hsm]; unfold trReal
      rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
      simp [Complex.mul_re]
    have h2 : trReal (a • y₁.2 + b • y₂.2) ω = a * trReal y₁.2 ω + b * trReal y₂.2 ω := by
      have hsm : a • y₁.2 + b • y₂.2 = ((a : ℝ) : ℂ) • y₁.2 + ((b : ℝ) : ℂ) • y₂.2 := by
        ext i j; simp [Complex.real_smul]
      rw [hsm]; unfold trReal
      rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
      simp [Complex.mul_re]
    rw [h1, h2]; linarith
  have hf_cont : ∀ ω ∈ {ω : Matrix (Fin D) (Fin D) ℂ | ω.PosSemidef}, ContinuousOn (f ω) (h.A ×ˢ h.B) := by
    intro ω _
    have htr_cont : ∀ M : Matrix (Fin D) (Fin D) ℂ, Continuous (fun X : Matrix (Fin D) (Fin D) ℂ => trReal X M) := by
      intro M
      let L : Matrix (Fin D) (Fin D) ℂ →ₗ[ℝ] ℝ :=
        { toFun := fun X => trReal X M
          map_add' := fun X Y => by unfold trReal; rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re]
          map_smul' := fun r X => by
            have hsm : r • X = ((r : ℝ) : ℂ) • X := by ext i j; simp [Complex.real_smul]
            rw [hsm]; unfold trReal
            rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, RingHom.id_apply, smul_eq_mul] }
      exact L.continuous_of_finiteDimensional
    exact (((continuous_const.mul ((htr_cont (matRpow ω t)).comp continuous_fst)).sub
      (continuous_const.mul ((htr_cont ω).comp continuous_snd)))).continuousOn
  have : FirstCountableTopology (Matrix (Fin D) (Fin D) ℂ) := by
    change FirstCountableTopology (Fin D → Fin D → ℂ); infer_instance
  have hsion := sion_minimax_ereal hX_ne hX_conv hY_ne hY_conv hY_comp f hf_conc hf_conv hf_cont
  rw [hsion]
  -- Step 3: Evaluate inf_{y ∈ A ×ˢ B} (α * trReal y.1 ω^t - (α - 1) * trReal y.2 ω) and scale ω.
  have hinner : ∀ ω : Matrix (Fin D) (Fin D) ℂ, ω.PosSemidef →
      (⨅ y ∈ h.A ×ˢ h.B, ((f ω y : ℝ) : EReal)) =
        ((α * minAccept h.A (matRpow ω t) - (α - 1) * supportFunc h.B ω : ℝ) : EReal) := by
    intro ω hω
    obtain ⟨ρ₀, hρ₀A, hρ₀eq, hρ₀min⟩ := minAccept_attained h.hA_ne h.hA_comp (matRpow ω t)
    obtain ⟨σ₀, hσ₀B, hσ₀eq, hσ₀max⟩ := supportFunc_attained h.hB_ne h.hB_comp ω
    apply le_antisymm
    · refine iInf₂_le_of_le (ρ₀, σ₀) ⟨hρ₀A, hσ₀B⟩ ?_
      rw [EReal.coe_le_coe_iff]
      simp only [f, trReal_comm ρ₀ (matRpow ω t), trReal_comm σ₀ ω, ← hρ₀eq, ← hσ₀eq]
      exact le_rfl
    · refine le_iInf₂ fun y hy => ?_
      rw [EReal.coe_le_coe_iff]
      simp only [f]
      have h1 : minAccept h.A (matRpow ω t) ≤ trReal y.1 (matRpow ω t) := by
        rw [trReal_comm y.1 (matRpow ω t), hρ₀eq]; exact hρ₀min y.1 hy.1
      have h2 : trReal y.2 ω ≤ supportFunc h.B ω := by
        rw [trReal_comm y.2 ω, hσ₀eq]; exact hσ₀max y.2 hy.2
      nlinarith
  apply le_antisymm
  · refine iSup₂_le fun ω hω => ?_
    rw [hinner ω hω, EReal.coe_le_coe_iff]
    by_cases hω0 : ω = 0
    · subst hω0
      have h0r : matRpow (0 : Matrix (Fin D) (Fin D) ℂ) t = 0 := by
        simp only [matRpow, Matrix.isHermitian_zero, ↓reduceDIte]
        have hz := congrFun ((Matrix.isHermitian_zero (n := Fin D) (α := ℂ)).eigenvalues_eq_zero_iff.mpr rfl)
        simp [hz]
      obtain ⟨ρ₀, hρ₀A, hρ₀eq, _⟩ := minAccept_attained h.hA_ne h.hA_comp 0
      obtain ⟨σ₀, hσ₀B, hσ₀eq, _⟩ := supportFunc_attained h.hB_ne h.hB_comp 0
      rw [h0r, hρ₀eq, hσ₀eq]
      simp only [trReal, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re, mul_zero, sub_self]
      exact Real.rpow_nonneg (by linarith) α
    · have hb_pos : 0 < supportFunc h.B ω := h.supportFunc_pos hω hω0
      set b := supportFunc h.B ω
      set ω₀ : Matrix (Fin D) (Fin D) ℂ := ((b⁻¹ : ℝ) : ℂ) • ω
      have hω₀_mem : ω₀ ∈ posPolar h.B := by
        refine ⟨posSemidef_smul_real hω (inv_nonneg.mpr hb_pos.le), ?_⟩
        rw [supportFunc_smul h.hB_ne h.hB_comp (inv_nonneg.mpr hb_pos.le), inv_mul_cancel₀ hb_pos.ne']
      have hu_nn : 0 ≤ minAccept h.A (matRpow ω₀ t) := by
        obtain ⟨ρ₀, hρ₀A, hρ₀eq, _⟩ := minAccept_attained h.hA_ne h.hA_comp (matRpow ω₀ t)
        rw [hρ₀eq]; exact trReal_nonneg (matRpow_posSemidef ω₀ t) (h.hA_sub hρ₀A).1
      have hu_le : minAccept h.A (matRpow ω₀ t) ≤ S := le_csSup hS_bdd ⟨ω₀, hω₀_mem, rfl⟩
      have hscale : minAccept h.A (matRpow ω t) = b ^ t * minAccept h.A (matRpow ω₀ t) := by
        have hω_eq : ω = ((b : ℝ) : ℂ) • ω₀ := by
          simp only [ω₀, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hb_pos.ne',
            Complex.ofReal_one, one_smul]
        conv_lhs => rw [hω_eq]
        rw [matRpow_smul hω₀_mem.1 hb_pos ht0 ht1,
          minAccept_smul h.hA_ne h.hA_comp (Real.rpow_nonneg hb_pos.le t)]
      rw [hscale]
      have hy := young_renyi hα hu_nn zero_lt_one hb_pos.le
      rw [Real.one_rpow, mul_one] at hy
      have hpow : (minAccept h.A (matRpow ω₀ t)) ^ α ≤ S ^ α :=
        Real.rpow_le_rpow hu_nn hu_le hα0.le
      nlinarith
  · -- Lower bound: for any ω₀ ∈ posPolar B, test ω = u^α • ω₀ where u = minAccept A (ω₀^t).
    have hS_pow : S ^ α = sSup ((fun ω => (minAccept h.A (matRpow ω t)) ^ α) '' posPolar h.B) := by
      have hne : ((fun ω => minAccept h.A (matRpow ω t)) '' posPolar h.B).Nonempty :=
        ⟨minAccept h.A (matRpow 1 t), 1, one_mem_posPolar h, rfl⟩
      apply le_antisymm
      · have hbdd2 : BddAbove ((fun ω => (minAccept h.A (matRpow ω t)) ^ α) '' posPolar h.B) := by
          obtain ⟨M, hM⟩ := hS_bdd
          refine ⟨(max M 0) ^ α, ?_⟩
          rintro _ ⟨ω, hω, rfl⟩
          have hu_nn : 0 ≤ minAccept h.A (matRpow ω t) := by
            obtain ⟨ρ, hρ, hρeq, _⟩ := minAccept_attained h.hA_ne h.hA_comp (matRpow ω t)
            rw [hρeq]; exact trReal_nonneg (matRpow_posSemidef ω t) (h.hA_sub hρ).1
          exact Real.rpow_le_rpow hu_nn (le_trans (hM ⟨ω, hω, rfl⟩) (le_max_left M 0)) hα0.le
        have hs_nn : 0 ≤ sSup ((fun ω => (minAccept h.A (matRpow ω t)) ^ α) '' posPolar h.B) := by
          have h1 := le_csSup hbdd2 ⟨1, one_mem_posPolar h, rfl⟩
          have hu1 : 0 ≤ minAccept h.A (matRpow 1 t) := by
            obtain ⟨ρ, hρ, hρeq, _⟩ := minAccept_attained h.hA_ne h.hA_comp (matRpow 1 t)
            rw [hρeq]; exact trReal_nonneg (matRpow_posSemidef 1 t) (h.hA_sub hρ).1
          exact le_trans (Real.rpow_nonneg hu1 α) h1
        have hleS : S ≤ (sSup ((fun ω => (minAccept h.A (matRpow ω t)) ^ α) '' posPolar h.B)) ^ (1 / α) := by
          refine csSup_le hne ?_
          rintro _ ⟨ω, hω, rfl⟩
          have hu_nn : 0 ≤ minAccept h.A (matRpow ω t) := by
            obtain ⟨ρ, hρ, hρeq, _⟩ := minAccept_attained h.hA_ne h.hA_comp (matRpow ω t)
            rw [hρeq]; exact trReal_nonneg (matRpow_posSemidef ω t) (h.hA_sub hρ).1
          have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hu_nn α)
            (le_csSup hbdd2 ⟨ω, hω, rfl⟩) (one_div_nonneg.mpr hα0.le)
          rwa [← Real.rpow_mul hu_nn, mul_one_div_cancel hα0.ne', Real.rpow_one] at h1
        have h2 := Real.rpow_le_rpow (by linarith) hleS hα0.le
        rwa [← Real.rpow_mul hs_nn, one_div_mul_cancel hα0.ne', Real.rpow_one] at h2
      · refine csSup_le ⟨(minAccept h.A (matRpow 1 t)) ^ α, 1, one_mem_posPolar h, rfl⟩ ?_
        rintro _ ⟨ω, hω, rfl⟩
        have hu_nn : 0 ≤ minAccept h.A (matRpow ω t) := by
          obtain ⟨ρ, hρ, hρeq, _⟩ := minAccept_attained h.hA_ne h.hA_comp (matRpow ω t)
          rw [hρeq]; exact trReal_nonneg (matRpow_posSemidef ω t) (h.hA_sub hρ).1
        exact Real.rpow_le_rpow hu_nn (le_csSup hS_bdd ⟨ω, hω, rfl⟩) hα0.le
    rw [hS_pow]
    suffices hle : ∀ ω₀ ∈ posPolar h.B,
        (((minAccept h.A (matRpow ω₀ t)) ^ α : ℝ) : EReal) ≤
          ⨆ x ∈ {ω : Matrix (Fin D) (Fin D) ℂ | ω.PosSemidef},
            ⨅ y ∈ h.A ×ˢ h.B, ((f x y : ℝ) : EReal) by
      have htop_or : ∀ r : ℝ, r < sSup ((fun ω => (minAccept h.A (matRpow ω t)) ^ α) '' posPolar h.B) →
          (r : EReal) ≤ ⨆ x ∈ {ω : Matrix (Fin D) (Fin D) ℂ | ω.PosSemidef},
            ⨅ y ∈ h.A ×ˢ h.B, ((f x y : ℝ) : EReal) := by
        intro r hr
        have hne2 : ((fun ω => (minAccept h.A (matRpow ω t)) ^ α) '' posPolar h.B).Nonempty :=
          ⟨(minAccept h.A (matRpow 1 t)) ^ α, 1, one_mem_posPolar h, rfl⟩
        obtain ⟨_, ⟨ω₀, hω₀, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne2 hr
        exact le_trans (EReal.coe_le_coe_iff.mpr hlt.le) (hle ω₀ hω₀)
      refine le_of_forall_lt_imp_le_of_dense fun z hz => ?_
      cases z with
      | bot => exact bot_le
      | top => exact absurd hz (not_lt.mpr le_top)
      | coe r => exact htop_or r (EReal.coe_lt_coe_iff.mp hz)
    intro ω₀ hω₀
    set u := minAccept h.A (matRpow ω₀ t)
    have hu_nn : 0 ≤ u := by
      obtain ⟨ρ, hρ, hρeq, _⟩ := minAccept_attained h.hA_ne h.hA_comp (matRpow ω₀ t)
      dsimp only [u]; rw [hρeq]; exact trReal_nonneg (matRpow_posSemidef ω₀ t) (h.hA_sub hρ).1
    rcases eq_or_lt_of_le hu_nn with hu0 | hu_pos
    · rw [← hu0, Real.zero_rpow hα0.ne']
      refine le_iSup₂_of_le (0 : Matrix (Fin D) (Fin D) ℂ) Matrix.PosSemidef.zero ?_
      rw [hinner 0 Matrix.PosSemidef.zero, EReal.coe_le_coe_iff]
      have h0r : matRpow (0 : Matrix (Fin D) (Fin D) ℂ) t = 0 := by
        simp only [matRpow, Matrix.isHermitian_zero, ↓reduceDIte]
        have hz := congrFun ((Matrix.isHermitian_zero (n := Fin D) (α := ℂ)).eigenvalues_eq_zero_iff.mpr rfl)
        simp [hz]
      obtain ⟨ρ₀, hρ₀A, hρ₀eq, _⟩ := minAccept_attained h.hA_ne h.hA_comp 0
      obtain ⟨σ₀, hσ₀B, hσ₀eq, _⟩ := supportFunc_attained h.hB_ne h.hB_comp 0
      rw [h0r, hρ₀eq, hσ₀eq]
      simp [trReal]
    · set c : ℝ := u ^ α
      have hc_pos : 0 < c := Real.rpow_pos_of_pos hu_pos α
      set ω : Matrix (Fin D) (Fin D) ℂ := ((c : ℝ) : ℂ) • ω₀
      have hω_psd : ω.PosSemidef := posSemidef_smul_real hω₀.1 hc_pos.le
      refine le_iSup₂_of_le ω hω_psd ?_
      rw [hinner ω hω_psd, EReal.coe_le_coe_iff]
      have hscaleA : minAccept h.A (matRpow ω t) = c ^ t * u := by
        rw [show ω = ((c : ℝ) : ℂ) • ω₀ from rfl, matRpow_smul hω₀.1 hc_pos ht0 ht1,
          minAccept_smul h.hA_ne h.hA_comp (Real.rpow_nonneg hc_pos.le t)]
      have hscaleB : supportFunc h.B ω ≤ c := by
        rw [show ω = ((c : ℝ) : ℂ) • ω₀ from rfl, supportFunc_smul h.hB_ne h.hB_comp hc_pos.le]
        calc c * supportFunc h.B ω₀ ≤ c * 1 := mul_le_mul_of_nonneg_left hω₀.2 hc_pos.le
          _ = c := mul_one c
      have hct : c ^ t * u = u ^ α := by
        simp only [c]
        rw [← Real.rpow_mul hu_pos.le, show α * t = α - 1 by simp [t]; field_simp [hα0.ne']]
        calc u ^ (α - 1) * u = u ^ (α - 1) * u ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = u ^ ((α - 1) + 1) := (Real.rpow_add hu_pos (α - 1) 1).symm
          _ = u ^ α := by ring_nf
      rw [hscaleA, hct]
      nlinarith [hscaleB]

/-! ### 4. Theorem 1(2): Uniform Sandwiched–Measured Equivalence and Lipschitzness -/

/-- Helper: if `P * E = E` and `E * P = E`, then `trReal E X = trReal E (P * X * P)`. -/
lemma trReal_proj_eq {D : ℕ} {P E X : Matrix (Fin D) (Fin D) ℂ}
    (hPE : P * E = E) (hEP : E * P = E) : trReal E X = trReal E (P * X * P) := by
  unfold trReal; congr 1
  calc (E * X).trace = (P * E * P * X).trace := by rw [hPE, hEP]
    _ = (P * (E * P * X)).trace := by simp only [Matrix.mul_assoc]
    _ = (E * P * X * P).trace := Matrix.trace_mul_comm P (E * P * X)
    _ = (E * (P * X * P)).trace := by simp only [Matrix.mul_assoc]

/-- Helper: pinching inequality in Appendix A for `σ' = (1/2) σ + (1/2) σ_ref`.
For any `ρ ∈ DensitySet D`, `σ ∈ SubNormSet D`, `σ_ref ∈ SubNormSet D` with `σ_ref ≥ exp(-n c₀) I`,
`α > 1`, `t = (α - 1) / α`, setting `σ' = (1/2) σ + (1/2) σ_ref`, we have
`sandwichedRenyiExp α ρ σ' ≤ ((4^t * v_n n c₀)^α : ℝ) * measuredRenyiExp α ρ σ` (in `EReal`). -/
lemma appendixA_pinching_bound {D n : ℕ} {c₀ α : ℝ}
    (h : BlockHypothesis D n c₀) (hα : 1 < α)
    {ρ σ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ ∈ h.A) (hσ : σ ∈ h.B) :
    let t := (α - 1) / α
    let σ' : Matrix (Fin D) (Fin D) ℂ := ((1 / 2 : ℝ) : ℂ) • σ + ((1 / 2 : ℝ) : ℂ) • h.σ_ref
    sandwichedRenyiExp α ρ σ' ≤
      ((((4 : ℝ) ^ t * (v_n n c₀ : ℝ)) ^ α : ℝ) : EReal) * measuredRenyiExp α ρ σ := by
  classical
  intro t σ'
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have ht0 : 0 < t := div_pos hα1 hα0
  have ht1 : t < 1 := by simp only [t]; rw [div_lt_one hα0]; linarith
  have hσ'_mem : σ' ∈ h.B := by
    have hsm : σ' = (1 / 2 : ℝ) • σ + (1 / 2 : ℝ) • h.σ_ref := by
      ext i j; simp [σ', Complex.real_smul]
    rw [hsm]
    exact h.hB_conv hσ h.hσ_mem (by norm_num) (by norm_num) (by norm_num)
  have hσ'_lb : (((1 / 2 * Real.exp (-(n : ℝ) * c₀) : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)) ≤ σ' := by
    have h1 : (((1 / 2 : ℝ) : ℂ) • (((Real.exp (-(n : ℝ) * c₀) : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ))) ≤
        ((1 / 2 : ℝ) : ℂ) • h.σ_ref := by
      rw [Matrix.le_iff, ← smul_sub]
      exact posSemidef_smul_real (Matrix.le_iff.mp h.hσ_lb) (by norm_num)
    have h2 : ((1 / 2 : ℝ) : ℂ) • h.σ_ref ≤ σ' := by
      rw [Matrix.le_iff]
      have : σ' - ((1 / 2 : ℝ) : ℂ) • h.σ_ref = ((1 / 2 : ℝ) : ℂ) • σ := by simp [σ']
      rw [this]; exact posSemidef_smul_real (h.hB_sub hσ).1 (by norm_num)
    have h3 : (((1 / 2 * Real.exp (-(n : ℝ) * c₀) : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)) =
        ((1 / 2 : ℝ) : ℂ) • (((Real.exp (-(n : ℝ) * c₀) : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)) := by
      rw [smul_smul, Complex.ofReal_mul]
    rw [h3]; exact le_trans h1 h2
  have hσ'_pd : σ'.PosDef := by
    have h1 := posDef_smul_one (d := D) (show 0 < (1 / 2 : ℝ) * Real.exp (-(n : ℝ) * c₀) by positivity)
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨(h.hB_sub hσ'_mem).1.isHermitian, fun v hv => ?_⟩
    have hle := (Matrix.le_iff.mp hσ'_lb).dotProduct_mulVec_nonneg v
    rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hle
    exact lt_of_lt_of_le (h1.dotProduct_mulVec_pos hv) hle
  -- Eigenvalues of σ' lie in [(1/2) e^(-n c₀), 1].
  have heig_lb : ∀ i, (1 / 2 : ℝ) * Real.exp (-(n : ℝ) * c₀) ≤ hσ'_pd.isHermitian.eigenvalues i := by
    intro i
    have hle := (Matrix.le_iff.mp hσ'_lb).dotProduct_mulVec_nonneg (hσ'_pd.isHermitian.eigenvectorBasis i)
    rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, hσ'_pd.isHermitian.mulVec_eigenvectorBasis i,
      dotProduct_smul, Complex.real_smul] at hle
    have hnorm : star (hσ'_pd.isHermitian.eigenvectorBasis i).ofLp ⬝ᵥ
        (hσ'_pd.isHermitian.eigenvectorBasis i).ofLp = 1 := by
      have h1 := hσ'_pd.isHermitian.eigenvectorBasis.orthonormal.1 i
      rw [EuclideanSpace.norm_eq] at h1
      have hsq : ∑ j, ‖(hσ'_pd.isHermitian.eigenvectorBasis i).ofLp j‖ ^ 2 = 1 := by
        have := congrArg (· ^ 2) h1
        rwa [Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _), one_pow] at this
      apply Complex.ext
      · simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.one_re]
        rw [← hsq]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          Complex.sq_norm, Complex.normSq_apply]; ring
      · simp only [dotProduct, Pi.star_apply, Complex.im_sum, Complex.one_im]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    rw [hnorm, mul_one, mul_one] at hle
    have hre := (Complex.nonneg_iff.mp (sub_nonneg.mpr hle)).1
    rw [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at hre
    linarith
  have heig_ub : ∀ i, hσ'_pd.isHermitian.eigenvalues i ≤ 1 := by
    intro i
    have htr : σ'.trace.re ≤ 1 := (h.hB_sub hσ'_mem).2
    have hsum : ∑ j, hσ'_pd.isHermitian.eigenvalues j = σ'.trace.re := by
      have ht := hσ'_pd.isHermitian.trace_eq_sum_eigenvalues
      have := congrArg Complex.re ht
      simpa [Complex.re_sum] using this.symm
    calc hσ'_pd.isHermitian.eigenvalues i
        ≤ ∑ j, hσ'_pd.isHermitian.eigenvalues j :=
          Finset.single_le_sum (fun j _ => hσ'_pd.posSemidef.eigenvalues_nonneg j) (Finset.mem_univ i)
      _ = σ'.trace.re := hsum
      _ ≤ 1 := htr
  -- Dyadic rounding B = U * diag(2^(k_i)) * star U, where k_i = ⌈log₂(λ_i)⌉ ∈ [-⌈n c₀ / log 2⌉ - 1, 0].
  set U : Matrix (Fin D) (Fin D) ℂ := ↑hσ'_pd.isHermitian.eigenvectorUnitary
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hσ'_pd.isHermitian.eigenvectorUnitary
  have hUstarU : star U * U = 1 := Unitary.coe_star_mul_self hσ'_pd.isHermitian.eigenvectorUnitary
  let k : Fin D → ℤ := fun i => Int.ceil (Real.log (hσ'_pd.isHermitian.eigenvalues i) / Real.log 2)
  let b : Fin D → ℝ := fun i => (2 : ℝ) ^ (k i)
  have hb_pos : ∀ i, 0 < b i := fun i => zpow_pos two_pos (k i)
  have hσ'_le_b : ∀ i, hσ'_pd.isHermitian.eigenvalues i ≤ b i := by
    intro i
    have hlam_pos : 0 < hσ'_pd.isHermitian.eigenvalues i := hσ'_pd.eigenvalues_pos i
    have hle := Int.le_ceil (Real.log (hσ'_pd.isHermitian.eigenvalues i) / Real.log 2)
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h1 : Real.log (hσ'_pd.isHermitian.eigenvalues i) ≤ (k i : ℝ) * Real.log 2 := by
      rwa [div_le_iff₀ hlog2] at hle
    calc hσ'_pd.isHermitian.eigenvalues i = Real.exp (Real.log (hσ'_pd.isHermitian.eigenvalues i)) :=
          (Real.exp_log hlam_pos).symm
      _ ≤ Real.exp ((k i : ℝ) * Real.log 2) := Real.exp_le_exp.mpr h1
      _ = (2 : ℝ) ^ (k i : ℝ) := by rw [Real.rpow_def_of_pos two_pos, mul_comm]
      _ = b i := Real.rpow_intCast 2 (k i)
  have hb_le_2σ' : ∀ i, b i ≤ 2 * hσ'_pd.isHermitian.eigenvalues i := by
    intro i
    have hlam_pos : 0 < hσ'_pd.isHermitian.eigenvalues i := hσ'_pd.eigenvalues_pos i
    have hlt := Int.ceil_lt_add_one (Real.log (hσ'_pd.isHermitian.eigenvalues i) / Real.log 2)
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h1 : (k i : ℝ) * Real.log 2 ≤ Real.log (hσ'_pd.isHermitian.eigenvalues i) + Real.log 2 := by
      have h2 := mul_le_mul_of_nonneg_right hlt.le hlog2.le
      rw [add_mul, one_mul, div_mul_cancel₀ _ hlog2.ne'] at h2
      exact h2
    calc b i = (2 : ℝ) ^ (k i : ℝ) := (Real.rpow_intCast 2 (k i)).symm
      _ = Real.exp ((k i : ℝ) * Real.log 2) := by rw [Real.rpow_def_of_pos two_pos, mul_comm]
      _ ≤ Real.exp (Real.log (hσ'_pd.isHermitian.eigenvalues i) + Real.log 2) := Real.exp_le_exp.mpr h1
      _ = 2 * hσ'_pd.isHermitian.eigenvalues i := by
          rw [Real.exp_add, Real.exp_log hlam_pos, Real.exp_log two_pos, mul_comm]
  -- Bound the number of distinct values of k : Fin D → ℤ by v_n n c₀!
  let Kset : Finset ℤ := Finset.image k Finset.univ
  have hKset_card : Kset.card ≤ v_n n c₀ := by
    let M : ℤ := (Nat.ceil ((n : ℝ) * c₀ / Real.log 2) : ℤ) + 1
    have hsub : Kset ⊆ Finset.Icc (-M) 0 := by
      intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      rw [Finset.mem_Icc]
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      constructor
      · -- -M ≤ k i
        have h1 : Real.log ((1 / 2 : ℝ) * Real.exp (-(n : ℝ) * c₀)) ≤
            Real.log (hσ'_pd.isHermitian.eigenvalues i) :=
          Real.log_le_log (by positivity) (heig_lb i)
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_div one_ne_zero two_ne_zero,
          Real.log_one, zero_sub, Real.log_exp] at h1
        have h2 : -((n : ℝ) * c₀ / Real.log 2) - 1 ≤
            Real.log (hσ'_pd.isHermitian.eigenvalues i) / Real.log 2 := by
          rw [le_div_iff₀ hlog2]
          have : (-((n : ℝ) * c₀ / Real.log 2) - 1) * Real.log 2 = -((n : ℝ) * c₀) - Real.log 2 := by
            field_simp [hlog2.ne']
          linarith
        have h3 : (-M : ℝ) ≤ Real.log (hσ'_pd.isHermitian.eigenvalues i) / Real.log 2 := by
          have hceil : (n : ℝ) * c₀ / Real.log 2 ≤ (Nat.ceil ((n : ℝ) * c₀ / Real.log 2) : ℝ) :=
            Nat.le_ceil _
          have hM : (M : ℝ) = (Nat.ceil ((n : ℝ) * c₀ / Real.log 2) : ℝ) + 1 := by simp [M]
          linarith
        exact_mod_cast le_trans h3 (Int.le_ceil _)
      · -- k i ≤ 0
        have h1 : Real.log (hσ'_pd.isHermitian.eigenvalues i) ≤ 0 :=
          Real.log_nonpos (hσ'_pd.eigenvalues_pos i).le (heig_ub i)
        have h2 : Real.log (hσ'_pd.isHermitian.eigenvalues i) / Real.log 2 ≤ (0 : ℤ) := by
          simp only [Int.cast_zero]
          exact div_nonpos_of_nonpos_of_nonneg h1 hlog2.le
        exact Int.ceil_le.mpr h2
    calc Kset.card ≤ (Finset.Icc (-M) 0).card := Finset.card_le_card hsub
      _ = (0 + 1 - (-M)).toNat := Int.card_Icc (-M) 0
      _ = v_n n c₀ := by simp only [M, v_n]; omega
  set B : Matrix (Fin D) (Fin D) ℂ := U * Matrix.diagonal (fun i => (b i : ℂ)) * star U
  have hB_pd : B.PosDef := by
    have hdiag_pd : (Matrix.diagonal (fun i => (b i : ℂ))).PosDef := by
      rw [Matrix.posDef_diagonal_iff]; intro i
      exact Complex.pos_iff.mpr ⟨by simp [hb_pos i], by simp⟩
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨(hdiag_pd.posSemidef.mul_mul_conjTranspose_same U).isHermitian, fun v hv => ?_⟩
    have hv' : star U *ᵥ v ≠ 0 := fun h0 => hv (by
      calc v = (U * star U) *ᵥ v := by rw [hUU, Matrix.one_mulVec]
        _ = U *ᵥ (star U *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero])
    have hquad : star v ⬝ᵥ (B *ᵥ v) =
        star (star U *ᵥ v) ⬝ᵥ (Matrix.diagonal (fun i => (b i : ℂ)) *ᵥ (star U *ᵥ v)) := by
      simp only [B]; rw [star_mulVec_dotProduct_mulVec, Matrix.mulVec_mulVec]
      have : (star U)ᴴ = U := Matrix.conjTranspose_conjTranspose U
      rw [this]
    rw [hquad]; exact hdiag_pd.dotProduct_mulVec_pos hv'
  have hσ'_le_B : σ' ≤ B := by
    rw [Matrix.le_iff]
    have hσ's : σ' = U * Matrix.diagonal (fun i => (hσ'_pd.isHermitian.eigenvalues i : ℂ)) * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hσ'_pd.isHermitian.spectral_theorem
    have hdiff : B - σ' = U * Matrix.diagonal (fun i => ((b i - hσ'_pd.isHermitian.eigenvalues i : ℝ) : ℂ)) * star U := by
      conv_lhs => rw [hσ's]
      simp only [B, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiff]
    refine (Matrix.posSemidef_diagonal_iff.mpr fun i => ?_).mul_mul_conjTranspose_same U
    exact Complex.nonneg_iff.mpr ⟨by simp [hσ'_le_b i], by simp⟩
  have hB_le_2σ' : B ≤ ((2 : ℝ) : ℂ) • σ' := by
    rw [Matrix.le_iff]
    have hσ's : σ' = U * Matrix.diagonal (fun i => (hσ'_pd.isHermitian.eigenvalues i : ℂ)) * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hσ'_pd.isHermitian.spectral_theorem
    have hdiff : ((2 : ℝ) : ℂ) • σ' - B =
        U * Matrix.diagonal (fun i => ((2 * hσ'_pd.isHermitian.eigenvalues i - b i : ℝ) : ℂ)) * star U := by
      have h2σ' : ((2 : ℝ) : ℂ) • σ' =
          U * Matrix.diagonal (fun i => ((2 * hσ'_pd.isHermitian.eigenvalues i : ℝ) : ℂ)) * star U := by
        conv_lhs => rw [hσ's]
        rw [← Matrix.smul_mul, ← Matrix.mul_smul]
        congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
      rw [h2σ']
      simp only [B, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiff]
    refine (Matrix.posSemidef_diagonal_iff.mpr fun i => ?_).mul_mul_conjTranspose_same U
    exact Complex.nonneg_iff.mpr ⟨by simp [hb_le_2σ' i], by simp⟩
  -- Step 1: Tr((σ'^{-t/2} ρ σ'^{-t/2})^α) ≤ 2^(α t) Tr((B^{-t/2} ρ B^{-t/2})^α).
  have hstep1 : (matRpow (matRpow σ' (-t / 2) * ρ * matRpow σ' (-t / 2)) α).trace.re ≤
      (2 : ℝ) ^ (α * t) * (matRpow (matRpow B (-t / 2) * ρ * matRpow B (-t / 2)) α).trace.re := by
    have hρ12 := matRpow_isHermitian ρ (1 / 2)
    have hρ12_sq : matRpow ρ (1 / 2) * matRpow ρ (1 / 2) = ρ := by
      rw [matRpow_add (h.hA_sub hρ).1.isHermitian, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
        matRpow_one (h.hA_sub hρ).1]
    have hcyc : ∀ X : Matrix (Fin D) (Fin D) ℂ, X.PosDef →
        (matRpow (matRpow X (-t / 2) * ρ * matRpow X (-t / 2)) α).trace.re =
        (matRpow (matRpow ρ (1 / 2) * matRpow X (-t) * matRpow ρ (1 / 2)) α).trace.re := by
      intro X hX
      set M := matRpow X (-t / 2) * matRpow ρ (1 / 2)
      have hM1 : M * Mᴴ = matRpow X (-t / 2) * ρ * matRpow X (-t / 2) := by
        simp only [M, Matrix.conjTranspose_mul, hρ12.eq, (matRpow_isHermitian X (-t / 2)).eq, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (matRpow ρ (1 / 2)) (matRpow ρ (1 / 2)), hρ12_sq]
      have hM2 : Mᴴ * M = matRpow ρ (1 / 2) * matRpow X (-t) * matRpow ρ (1 / 2) := by
        simp only [M, Matrix.conjTranspose_mul, hρ12.eq, (matRpow_isHermitian X (-t / 2)).eq, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (matRpow X (-t / 2)) (matRpow X (-t / 2)),
          matRpow_add hX.isHermitian, show -t / 2 + -t / 2 = -t by ring]
      rw [← hM1, ← hM2]
      exact (trace_matRpow_conjTranspose_mul_self M hα0).symm
    rw [hcyc σ' hσ'_pd, hcyc B hB_pd]
    -- Since (1/2) B ≤ σ', σ'^{-1} ≤ 2 B^{-1}, so σ'^{-t} ≤ 2^t B^{-t}!
    have hinv : matRpow σ' (-1) ≤ ((2 : ℝ) : ℂ) • matRpow B (-1) := by
      have h12B : (((1 / 2 : ℝ) : ℂ) • B).PosDef := by
        rw [Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨(posSemidef_smul_real hB_pd.posSemidef (by norm_num)).isHermitian, fun v hv => ?_⟩
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        exact mul_pos (Complex.pos_iff.mpr ⟨by norm_num, by simp⟩) (hB_pd.dotProduct_mulVec_pos hv)
      have h12B_le : ((1 / 2 : ℝ) : ℂ) • B ≤ σ' := by
        rw [Matrix.le_iff]
        have : σ' - ((1 / 2 : ℝ) : ℂ) • B = ((1 / 2 : ℝ) : ℂ) • (((2 : ℝ) : ℂ) • σ' - B) := by
          rw [smul_sub, smul_smul, ← Complex.ofReal_mul]; norm_num
        rw [this]; exact posSemidef_smul_real (Matrix.le_iff.mp hB_le_2σ') (by norm_num)
      have hanti := matRpow_neg_one_anti h12B hσ'_pd h12B_le
      have hsm : matRpow (((1 / 2 : ℝ) : ℂ) • B) (-1) = ((2 : ℝ) : ℂ) • matRpow B (-1) := by
        -- Check inverse: (2 B^{-1}) * ((1/2) B) = 1.
        have h1 : (((2 : ℝ) : ℂ) • matRpow B (-1)) * (((1 / 2 : ℝ) : ℂ) • B) = 1 := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul]
          norm_num
          conv_lhs => arg 2; rw [← matRpow_one hB_pd.posSemidef]
          rw [matRpow_add hB_pd.isHermitian, neg_add_cancel, matRpow_zero_mul hB_pd]
        have h2 : (((1 / 2 : ℝ) : ℂ) • B) * matRpow (((1 / 2 : ℝ) : ℂ) • B) (-1) = 1 := by
          conv_lhs => arg 1; rw [← matRpow_one h12B.posSemidef]
          rw [matRpow_add h12B.isHermitian, add_neg_cancel, matRpow_zero_mul h12B]
        calc matRpow (((1 / 2 : ℝ) : ℂ) • B) (-1)
            = 1 * matRpow (((1 / 2 : ℝ) : ℂ) • B) (-1) := (Matrix.one_mul _).symm
          _ = ((((2 : ℝ) : ℂ) • matRpow B (-1)) * (((1 / 2 : ℝ) : ℂ) • B)) *
              matRpow (((1 / 2 : ℝ) : ℂ) • B) (-1) := by rw [h1]
          _ = ((2 : ℝ) : ℂ) • matRpow B (-1) := by rw [Matrix.mul_assoc, h2, Matrix.mul_one]
      rwa [hsm] at hanti
    have hpow_le : matRpow σ' (-t) ≤ (((2 : ℝ) ^ t : ℝ) : ℂ) • matRpow B (-t) := by
      have h1 := loewner_heinz (matRpow_posSemidef σ' (-1))
        (posSemidef_smul_real (matRpow_posSemidef B (-1)) two_pos.le) hinv ht0 ht1
      rw [matRpow_neg_one_rpow hσ'_pd ht0 ht1, matRpow_smul (matRpow_posSemidef B (-1)) two_pos ht0 ht1,
        matRpow_neg_one_rpow hB_pd ht0 ht1] at h1
      exact h1
    have hconj : matRpow ρ (1 / 2) * matRpow σ' (-t) * matRpow ρ (1 / 2) ≤
        (((2 : ℝ) ^ t : ℝ) : ℂ) • (matRpow ρ (1 / 2) * matRpow B (-t) * matRpow ρ (1 / 2)) := by
      rw [Matrix.le_iff]
      have hdiff : (((2 : ℝ) ^ t : ℝ) : ℂ) • (matRpow ρ (1 / 2) * matRpow B (-t) * matRpow ρ (1 / 2)) -
          matRpow ρ (1 / 2) * matRpow σ' (-t) * matRpow ρ (1 / 2) =
          (matRpow ρ (1 / 2))ᴴ * ((((2 : ℝ) ^ t : ℝ) : ℂ) • matRpow B (-t) - matRpow σ' (-t)) *
            matRpow ρ (1 / 2) := by
        rw [hρ12.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [hdiff]
      exact (Matrix.le_iff.mp hpow_le).conjTranspose_mul_mul_same (matRpow ρ (1 / 2))
    have hA1 : (matRpow ρ (1 / 2) * matRpow σ' (-t) * matRpow ρ (1 / 2)).PosSemidef := by
      have h1 := (matRpow_posSemidef σ' (-t)).conjTranspose_mul_mul_same (matRpow ρ (1 / 2))
      rwa [hρ12.eq] at h1
    have hB1 : (matRpow ρ (1 / 2) * matRpow B (-t) * matRpow ρ (1 / 2)).PosSemidef := by
      have h1 := (matRpow_posSemidef B (-t)).conjTranspose_mul_mul_same (matRpow ρ (1 / 2))
      rwa [hρ12.eq] at h1
    have hmono := trace_matRpow_mono hA1 (posSemidef_smul_real hB1 (Real.rpow_nonneg two_pos.le t)) hconj hα0
    -- Scale matRpow (c • M) α = c^α • matRpow M α!
    have hscale_α : (matRpow ((((2 : ℝ) ^ t : ℝ) : ℂ) • (matRpow ρ (1 / 2) * matRpow B (-t) * matRpow ρ (1 / 2))) α).trace.re =
        (2 : ℝ) ^ (α * t) * (matRpow (matRpow ρ (1 / 2) * matRpow B (-t) * matRpow ρ (1 / 2)) α).trace.re := by
      set M := matRpow ρ (1 / 2) * matRpow B (-t) * matRpow ρ (1 / 2)
      set c : ℝ := (2 : ℝ) ^ t
      have hc_pos : 0 < c := Real.rpow_pos_of_pos two_pos t
      set W : Matrix (Fin D) (Fin D) ℂ := ↑hB1.isHermitian.eigenvectorUnitary
      have hWW : W * star W = 1 := Unitary.coe_mul_star_self hB1.isHermitian.eigenvectorUnitary
      have hWstarW : star W * W = 1 := Unitary.coe_star_mul_self hB1.isHermitian.eigenvectorUnitary
      have hcM : ((c : ℝ) : ℂ) • M = W * Matrix.diagonal (fun i => ((c * hB1.isHermitian.eigenvalues i : ℝ) : ℂ)) * star W := by
        have hMs : M = W * Matrix.diagonal (fun i => (hB1.isHermitian.eigenvalues i : ℂ)) * star W := by
          simpa [W, Unitary.conjStarAlgAut_apply, Function.comp_def] using hB1.isHermitian.spectral_theorem
        conv_lhs => rw [hMs]
        rw [← Matrix.smul_mul, ← Matrix.mul_smul]
        congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
      have hrp := matRpow_eq_of_unitary_diag hWW hWstarW (fun i => c * hB1.isHermitian.eigenvalues i) hcM α
      rw [hrp, Matrix.trace_mul_cycle, hWstarW, Matrix.one_mul, Matrix.trace_diagonal]
      have hMα : (matRpow M α).trace.re = ∑ i, (if hB1.isHermitian.eigenvalues i ≤ 0 then 0 else (hB1.isHermitian.eigenvalues i) ^ α) := by
        simp only [matRpow, hB1.isHermitian, ↓reduceDIte]
        rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal]
        simp [Complex.re_sum]
      rw [hMα, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Complex.ofReal_re]
      by_cases hle : hB1.isHermitian.eigenvalues i ≤ 0
      · have hle' : c * hB1.isHermitian.eigenvalues i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc_pos.le hle
        simp [hle, hle']
      · push Not at hle
        have hpos' : 0 < c * hB1.isHermitian.eigenvalues i := mul_pos hc_pos hle
        simp only [not_le.mpr hle, not_le.mpr hpos', ↓reduceIte]
        rw [Real.mul_rpow hc_pos.le hle.le, show c ^ α = (2 : ℝ) ^ (α * t) by
          simp only [c]; rw [← Real.rpow_mul two_pos.le, mul_comm]]
    linarith
  -- Step 2 & 3: Pinch ρ into the v = Kset.card ≤ v_n n c₀ eigenspaces of B, then refine by eigenvectors!
  let v := Kset.card
  have hv_le : v ≤ v_n n c₀ := hKset_card
  let eK : Fin v ≃ Kset := (Fintype.equivFinOfCardEq (Fintype.card_coe Kset)).symm
  let P : Fin v → Matrix (Fin D) (Fin D) ℂ := fun j =>
    U * Matrix.diagonal (fun i => if k i = (eK j).1 then (1 : ℂ) else 0) * star U
  have hP_herm : ∀ j, (P j)ᴴ = P j := fun j => by
    have hD : (Matrix.diagonal (fun i => if k i = (eK j).1 then (1 : ℂ) else 0))ᴴ =
        Matrix.diagonal (fun i => if k i = (eK j).1 then (1 : ℂ) else 0) := by
      ext a b; by_cases hab : a = b
      · subst hab; simp
      · simp [hab, Ne.symm]
    have hstar : (star U)ᴴ = U := Matrix.conjTranspose_conjTranspose U
    show (U * Matrix.diagonal _ * star U)ᴴ = (U * Matrix.diagonal _ * star U)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hstar, hD, ← Matrix.mul_assoc]; rfl
  have hP_sum : ∑ j : Fin v, P j = 1 := by
    simp only [P, ← Matrix.sum_mul, ← Matrix.mul_sum]
    have hdiag : ∑ j : Fin v, Matrix.diagonal (fun i => if k i = (eK j).1 then (1 : ℂ) else 0) = 1 := by
      ext a b
      simp only [Matrix.sum_apply, Matrix.diagonal_apply]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte, Matrix.one_apply_eq]
        have hmem : k a ∈ Kset := Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
        set j₀ : Fin v := eK.symm ⟨k a, hmem⟩
        rw [Finset.sum_eq_single j₀]
        · simp [j₀]
        · intro j _ hne
          have : k a ≠ (eK j).1 := fun heq => hne (by
            apply eK.injective; apply Subtype.ext; simp [j₀, heq])
          simp [this]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      · simp [hab, Matrix.one_apply_ne hab]
    rw [hdiag, Matrix.mul_one, hUU]
  have hP_idem : ∀ j, P j * P j = P j := fun j => by
    simp only [P, unitary_diag_mul_unitary_diag hUstarU]
    congr 3; funext i; split_ifs <;> simp
  have hP_orth : ∀ j₁ j₂, j₁ ≠ j₂ → P j₁ * P j₂ = 0 := fun j₁ j₂ hne => by
    simp only [P, unitary_diag_mul_unitary_diag hUstarU]
    have : (fun i => (if k i = (eK j₁).1 then (1 : ℂ) else 0) * (if k i = (eK j₂).1 then (1 : ℂ) else 0)) = 0 := by
      funext i; by_cases h1 : k i = (eK j₁).1
      · have h2 : k i ≠ (eK j₂).1 := fun h2 => hne (eK.injective (Subtype.ext (h1.symm.trans h2)))
        simp [h1, hne]
      · simp [h1]
    rw [this]; simp
  let ρ_pinch : Matrix (Fin D) (Fin D) ℂ := ∑ j : Fin v, P j * ρ * P j
  have hρ_pinch_psd : ρ_pinch.PosSemidef := posSemidef_finset_sum Finset.univ _ fun j _ => by
    have h1 := (h.hA_sub hρ).1.conjTranspose_mul_mul_same (P j)
    rwa [hP_herm j] at h1
  have hpinch_le : ρ ≤ ((v : ℝ) : ℂ) • ρ_pinch := by
    have h1 := pinching_le P hP_herm hP_sum (h.hA_sub hρ).1
    simpa [ρ_pinch] using h1
  -- Step 2: Tr((B^{-t/2} ρ B^{-t/2})^α) ≤ v^α * Tr((B^{-t/2} ρ_pinch B^{-t/2})^α).
  have hstep2 : (matRpow (matRpow B (-t / 2) * ρ * matRpow B (-t / 2)) α).trace.re ≤
      (v : ℝ) ^ α * (matRpow (matRpow B (-t / 2) * ρ_pinch * matRpow B (-t / 2)) α).trace.re := by
    have hv_pos : 0 < (v : ℝ) := by
      have : 0 < v := Finset.card_pos.mpr ⟨k ⟨0, h.hD⟩, Finset.mem_image.mpr ⟨⟨0, h.hD⟩, Finset.mem_univ _, rfl⟩⟩
      exact_mod_cast this
    have hconj : matRpow B (-t / 2) * ρ * matRpow B (-t / 2) ≤
        ((v : ℝ) : ℂ) • (matRpow B (-t / 2) * ρ_pinch * matRpow B (-t / 2)) := by
      rw [Matrix.le_iff]
      have hdiff : ((v : ℝ) : ℂ) • (matRpow B (-t / 2) * ρ_pinch * matRpow B (-t / 2)) -
          matRpow B (-t / 2) * ρ * matRpow B (-t / 2) =
          (matRpow B (-t / 2))ᴴ * (((v : ℝ) : ℂ) • ρ_pinch - ρ) * matRpow B (-t / 2) := by
        rw [(matRpow_isHermitian B (-t / 2)).eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [hdiff]
      exact (Matrix.le_iff.mp hpinch_le).conjTranspose_mul_mul_same (matRpow B (-t / 2))
    have hA1 : (matRpow B (-t / 2) * ρ * matRpow B (-t / 2)).PosSemidef := by
      have h1 := (h.hA_sub hρ).1.conjTranspose_mul_mul_same (matRpow B (-t / 2))
      rwa [(matRpow_isHermitian B (-t / 2)).eq] at h1
    have hB1 : (matRpow B (-t / 2) * ρ_pinch * matRpow B (-t / 2)).PosSemidef := by
      have h1 := hρ_pinch_psd.conjTranspose_mul_mul_same (matRpow B (-t / 2))
      rwa [(matRpow_isHermitian B (-t / 2)).eq] at h1
    have hmono := trace_matRpow_mono hA1 (posSemidef_smul_real hB1 hv_pos.le) hconj hα0
    -- Scale out v^α:
    have hscale_v : (matRpow (((v : ℝ) : ℂ) • (matRpow B (-t / 2) * ρ_pinch * matRpow B (-t / 2))) α).trace.re =
        (v : ℝ) ^ α * (matRpow (matRpow B (-t / 2) * ρ_pinch * matRpow B (-t / 2)) α).trace.re := by
      set M := matRpow B (-t / 2) * ρ_pinch * matRpow B (-t / 2)
      set W : Matrix (Fin D) (Fin D) ℂ := ↑hB1.isHermitian.eigenvectorUnitary
      have hWW : W * star W = 1 := Unitary.coe_mul_star_self hB1.isHermitian.eigenvectorUnitary
      have hWstarW : star W * W = 1 := Unitary.coe_star_mul_self hB1.isHermitian.eigenvectorUnitary
      have hvM : ((v : ℝ) : ℂ) • M = W * Matrix.diagonal (fun i => (((v : ℝ) * hB1.isHermitian.eigenvalues i : ℝ) : ℂ)) * star W := by
        have hMs : M = W * Matrix.diagonal (fun i => (hB1.isHermitian.eigenvalues i : ℂ)) * star W := by
          simpa [W, Unitary.conjStarAlgAut_apply, Function.comp_def] using hB1.isHermitian.spectral_theorem
        conv_lhs => rw [hMs]
        rw [← Matrix.smul_mul, ← Matrix.mul_smul]
        congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
      rw [matRpow_eq_of_unitary_diag hWW hWstarW _ hvM α, Matrix.trace_mul_cycle, hWstarW,
        Matrix.one_mul, Matrix.trace_diagonal]
      have hMα : (matRpow M α).trace.re = ∑ i, (if hB1.isHermitian.eigenvalues i ≤ 0 then 0 else (hB1.isHermitian.eigenvalues i) ^ α) := by
        simp only [matRpow, hB1.isHermitian, ↓reduceDIte]
        rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal]
        simp [Complex.re_sum]
      rw [hMα, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Complex.ofReal_re]
      by_cases hle : hB1.isHermitian.eigenvalues i ≤ 0
      · have hle' : (v : ℝ) * hB1.isHermitian.eigenvalues i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hv_pos.le hle
        simp [hle, hle']
      · push Not at hle
        have hpos' : 0 < (v : ℝ) * hB1.isHermitian.eigenvalues i := mul_pos hv_pos hle
        simp only [not_le.mpr hle, not_le.mpr hpos', ↓reduceIte]
        exact Real.mul_rpow hv_pos.le hle.le
    linarith
  -- Step 3: Build a POVM from the positive eigenvectors of each block M_j = P_j ρ P_j + residual R_j!
  have hB_rpow : matRpow B (-t / 2) =
      U * Matrix.diagonal (fun i => (((b i) ^ (-t / 2) : ℝ) : ℂ)) * star U := by
    have h1 := matRpow_eq_of_unitary_diag hUU hUstarU b rfl (-t / 2)
    rw [h1]; congr 3; funext i; simp [not_le.mpr (hb_pos i)]
  have hBP : ∀ j : Fin v, matRpow B (-t / 2) * P j = ((((2 : ℝ) ^ (eK j).1) ^ (-t / 2) : ℝ) : ℂ) • P j ∧
      P j * matRpow B (-t / 2) = ((((2 : ℝ) ^ (eK j).1) ^ (-t / 2) : ℝ) : ℂ) • P j := by
    intro j
    constructor
    · rw [hB_rpow]
      simp only [P, unitary_diag_mul_unitary_diag hUstarU]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext a c; by_cases hac : a = c
      · subst hac; simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
        split_ifs with hk
        · simp [b, hk]
        · simp
      · simp [hac]
    · rw [hB_rpow]
      simp only [P, unitary_diag_mul_unitary_diag hUstarU]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext a c; by_cases hac : a = c
      · subst hac; simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
        split_ifs with hk
        · simp [b, hk]
        · simp
      · simp [hac]
  have hBP_one : ∀ j : Fin v, P j * B * P j = (((2 : ℝ) ^ (eK j).1 : ℝ) : ℂ) • P j := by
    intro j
    simp only [B, P, unitary_diag_mul_unitary_diag hUstarU]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext a c; by_cases hac : a = c
    · subst hac; simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
      split_ifs with hk
      · simp [b, hk]
      · simp
    · simp [hac]
  -- Let M_j = P_j ρ P_j. Then B^{-t/2} ρ_pinch B^{-t/2} = ∑_j (2^{k_j})^{-t} M_j, and the M_j's
  -- are pairwise orthogonal PSD blocks!
  -- Using the spectral decomposition of each M_j, its positive eigenvectors lie in ran(P_j)!
  -- We construct a finite POVM of size v * (D + 1) indexed by Fin v × Fin (D + 1):
  --   for d < D: if λ_{j, d} > 0 then E_{j, d} = |w_{j, d}⟩⟨w_{j, d}| else 0
  --   for d = D: residual R_j = P_j - ∑_{d < D} E_{j, d} ≥ 0!
  let Mblk : Fin v → Matrix (Fin D) (Fin D) ℂ := fun j => P j * ρ * P j
  have hMblk_psd : ∀ j, (Mblk j).PosSemidef := fun j => by
    have h1 := (h.hA_sub hρ).1.conjTranspose_mul_mul_same (P j)
    rwa [hP_herm j] at h1
  -- For each j, let E_{j, d} = if λ_{j,d} > 0 then rank-1 projector onto eigenvector d of Mblk j else 0.
  let Eblk : Fin v → Fin D → Matrix (Fin D) (Fin D) ℂ := fun j d =>
    if 0 < (hMblk_psd j).isHermitian.eigenvalues d then
      (↑(hMblk_psd j).isHermitian.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) *
        Matrix.diagonal (Pi.single d (1 : ℂ)) *
        star (↑(hMblk_psd j).isHermitian.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ)
    else 0
  have hEblk_psd : ∀ j d, (Eblk j d).PosSemidef := fun j d => by
    dsimp only [Eblk]; split_ifs
    · refine (Matrix.posSemidef_diagonal_iff.mpr fun i => ?_).mul_mul_conjTranspose_same _
      by_cases hid : i = d
      · subst hid; simp
      · simp [hid]
    · exact Matrix.PosSemidef.zero
  have hEblk_in_P : ∀ j d, P j * Eblk j d = Eblk j d ∧ Eblk j d * P j = Eblk j d := by
    intro j d
    dsimp only [Eblk]
    split_ifs with hpos
    · set W : Matrix (Fin D) (Fin D) ℂ := ↑(hMblk_psd j).isHermitian.eigenvectorUnitary
      -- Column d of W is the eigenvector w of Mblk j with eigenvalue λ > 0; since P_j * Mblk j = Mblk j,
      -- P_j *ᵥ w = w!
      have hw_eig : P j *ᵥ (W *ᵥ Pi.single d 1) = W *ᵥ Pi.single d 1 := by
        have hcol : W *ᵥ Pi.single d 1 = ((hMblk_psd j).isHermitian.eigenvectorBasis d).ofLp := by
          ext i
          simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, W,
            Matrix.IsHermitian.eigenvectorUnitary_apply]
        rw [hcol]
        have heig := (hMblk_psd j).isHermitian.mulVec_eigenvectorBasis d
        have hPM : P j * Mblk j = Mblk j := by
          simp only [Mblk, ← Matrix.mul_assoc, hP_idem j]
        have h1 : P j *ᵥ (Mblk j *ᵥ ((hMblk_psd j).isHermitian.eigenvectorBasis d).ofLp) =
            Mblk j *ᵥ ((hMblk_psd j).isHermitian.eigenvectorBasis d).ofLp := by
          rw [Matrix.mulVec_mulVec, hPM]
        rw [heig, Matrix.mulVec_smul] at h1
        exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr hpos.ne') h1
      have hPE : P j * (W * Matrix.diagonal (Pi.single d (1 : ℂ)) * star W) =
          W * Matrix.diagonal (Pi.single d (1 : ℂ)) * star W := by
        have hPW : P j * (W * Matrix.diagonal (Pi.single d (1 : ℂ))) =
            W * Matrix.diagonal (Pi.single d (1 : ℂ)) := by
          ext a b
          by_cases hbd : b = d
          · subst hbd
            have h1 : ∀ X : Matrix (Fin D) (Fin D) ℂ,
                (X * Matrix.diagonal (Pi.single b (1 : ℂ))) a b = (X *ᵥ Pi.single b 1) a := fun X => by
              simp [Matrix.mul_diagonal, Matrix.mulVec, dotProduct, Pi.single_apply]
            rw [← Matrix.mul_assoc, h1 (P j * W), h1 W, ← Matrix.mulVec_mulVec, hw_eig]
          · rw [← Matrix.mul_assoc, Matrix.mul_diagonal]; simp [hbd]
        rw [← Matrix.mul_assoc (P j), hPW]
      refine ⟨hPE, ?_⟩
      have hEherm : (W * Matrix.diagonal (Pi.single d (1 : ℂ)) * star W)ᴴ =
          W * Matrix.diagonal (Pi.single d (1 : ℂ)) * star W := by
        have hD : (Matrix.diagonal (Pi.single d (1 : ℂ)))ᴴ = Matrix.diagonal (Pi.single d (1 : ℂ)) := by
          ext a b; by_cases hab : a = b
          · subst hab; by_cases had : a = d <;> simp [had]
          · simp [hab, Ne.symm]
        have hstar : (star W)ᴴ = W := Matrix.conjTranspose_conjTranspose W
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hstar, hD, ← Matrix.mul_assoc]; rfl
      have := congrArg Matrix.conjTranspose hPE
      rwa [Matrix.conjTranspose_mul, hEherm, hP_herm j] at this
    · simp
  have hEblk_sum_le : ∀ j, ∑ d : Fin D, Eblk j d ≤ P j := by
    intro j
    set S_j := ∑ d : Fin D, Eblk j d
    have hS_le1 : S_j ≤ 1 := by
      set W : Matrix (Fin D) (Fin D) ℂ := ↑(hMblk_psd j).isHermitian.eigenvectorUnitary
      have hWW : W * star W = 1 := Unitary.coe_mul_star_self (hMblk_psd j).isHermitian.eigenvectorUnitary
      have hS_eq : S_j = W * Matrix.diagonal (fun d =>
          if 0 < (hMblk_psd j).isHermitian.eigenvalues d then (1 : ℂ) else 0) * star W := by
        have h1 : ∀ d : Fin D, Eblk j d = W * Matrix.diagonal (fun i =>
            if i = d ∧ 0 < (hMblk_psd j).isHermitian.eigenvalues d then (1 : ℂ) else 0) * star W := by
          intro d; dsimp only [Eblk, W]
          split_ifs with hpos
          · congr 2; ext a b; by_cases hab : a = b
            · subst hab; simp [Pi.single_apply, hpos]
            · simp [hab]
          · simp [hpos]
        simp_rw [S_j, h1, ← Matrix.sum_mul, ← Matrix.mul_sum]
        congr 2; ext a b
        simp only [Matrix.sum_apply, Matrix.diagonal_apply]
        by_cases hab : a = b
        · subst hab; simp only [↓reduceIte]
          rw [Finset.sum_eq_single a]
          · simp
          · intro d _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ a) h
        · simp [hab]
      rw [Matrix.le_iff]
      have h1_eq : (1 : Matrix (Fin D) (Fin D) ℂ) = W * Matrix.diagonal (fun _ => (1 : ℂ)) * star W := by
        have : Matrix.diagonal (fun _ : Fin D => (1 : ℂ)) = 1 := by
          ext a b; by_cases hab : a = b
          · subst hab; simp [Matrix.one_apply_eq]
          · simp [hab, Matrix.one_apply_ne hab]
        rw [this, Matrix.mul_one, hWW]
      have hdiff1 : (1 : Matrix (Fin D) (Fin D) ℂ) - S_j =
          W * (Matrix.diagonal (fun _ => (1 : ℂ)) -
            Matrix.diagonal (fun d => if 0 < (hMblk_psd j).isHermitian.eigenvalues d then (1 : ℂ) else 0)) * star W := by
        rw [h1_eq, hS_eq, ← Matrix.sub_mul, ← Matrix.mul_sub]
      rw [hdiff1]
      have hdiag : (Matrix.diagonal (fun _ : Fin D => (1 : ℂ)) -
          Matrix.diagonal (fun d => if 0 < (hMblk_psd j).isHermitian.eigenvalues d then (1 : ℂ) else 0)).PosSemidef := by
        have : Matrix.diagonal (fun _ : Fin D => (1 : ℂ)) -
            Matrix.diagonal (fun d => if 0 < (hMblk_psd j).isHermitian.eigenvalues d then (1 : ℂ) else 0) =
            Matrix.diagonal (fun d => if 0 < (hMblk_psd j).isHermitian.eigenvalues d then (0 : ℂ) else 1) := by
          ext a b; by_cases hab : a = b
          · subst hab; simp; split_ifs <;> simp
          · simp [hab]
        rw [this, Matrix.posSemidef_diagonal_iff]; intro d; split_ifs <;> simp
      exact hdiag.mul_mul_conjTranspose_same W
    have hPS : P j * S_j * P j = S_j := by
      simp only [S_j, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [(hEblk_in_P j d).1, (hEblk_in_P j d).2]
    rw [Matrix.le_iff]
    have hdiff : P j - S_j = (P j)ᴴ * (1 - S_j) * P j := by
      rw [hP_herm j, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hP_idem j, hPS]
    rw [hdiff]
    exact (Matrix.le_iff.mp hS_le1).conjTranspose_mul_mul_same (P j)
  -- Assemble the POVM of size v * (D + 1) indexed by Fin (v * (D + 1)) via finProdFinEquiv!
  let Rblk : Fin v → Matrix (Fin D) (Fin D) ℂ := fun j => P j - ∑ d : Fin D, Eblk j d
  let Mpovm_pair : Fin v × Fin (D + 1) → Matrix (Fin D) (Fin D) ℂ := fun ⟨j, idx⟩ =>
    if hlt : idx.val < D then Eblk j ⟨idx.val, hlt⟩ else Rblk j
  let Mpovm : Fin (v * (D + 1)) → Matrix (Fin D) (Fin D) ℂ := fun idx =>
    Mpovm_pair (finProdFinEquiv.symm idx)
  have hMpovm : IsPOVM Mpovm := by
    refine ⟨fun idx => ?_, ?_⟩
    · simp only [Mpovm, Mpovm_pair]
      split_ifs with hlt
      · exact hEblk_psd _ _
      · exact Matrix.le_iff.mp (hEblk_sum_le _)
    · rw [Equiv.sum_comp finProdFinEquiv.symm Mpovm_pair, Fintype.sum_prod_type]
      have hinner : ∀ j : Fin v, ∑ idx : Fin (D + 1), Mpovm_pair (j, idx) = P j := by
        intro j
        rw [Fin.sum_univ_castSucc]
        have h1 : ∑ i : Fin D, Mpovm_pair (j, i.castSucc) = ∑ d : Fin D, Eblk j d := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [Mpovm_pair, i.isLt]
        have h2 : Mpovm_pair (j, Fin.last D) = Rblk j := by
          simp [Mpovm_pair]
        rw [h1, h2]; simp [Rblk]
      simp_rw [hinner]; exact hP_sum
  -- Compute Tr((B^{-t/2} ρ_pinch B^{-t/2})^α) in terms of the positive eigenvalues of Mblk j!
  have hstep3 : ((matRpow (matRpow B (-t / 2) * ρ_pinch * matRpow B (-t / 2)) α).trace.re : EReal) ≤
      measuredRenyiExp α ρ σ' := by
    -- First show measuredRenyiExp α ρ σ' ≥ ∑_{j, d} renyiTerm α (Tr(Eblk j d ρ)) (Tr(Eblk j d σ')).
    have hdp_povm : ∑ idx : Fin (v * (D + 1)), renyiTerm α (trReal (Mpovm idx) ρ) (trReal (Mpovm idx) σ') ≤
        measuredRenyiExp α ρ σ' := le_measuredRenyiExp hMpovm
    -- Rewrite the POVM sum over Fin v × Fin (D + 1), dropping Rblk terms (which are ≥ 0).
    have hsum_ge : ∑ j : Fin v, ∑ d : Fin D, renyiTerm α (trReal (Eblk j d) ρ) (trReal (Eblk j d) σ') ≤
        ∑ idx : Fin (v * (D + 1)), renyiTerm α (trReal (Mpovm idx) ρ) (trReal (Mpovm idx) σ') := by
      rw [Equiv.sum_comp finProdFinEquiv.symm (fun p => renyiTerm α (trReal (Mpovm_pair p) ρ) (trReal (Mpovm_pair p) σ')),
        Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Fin.sum_univ_castSucc]
      have h1 : ∑ i : Fin D, renyiTerm α (trReal (Mpovm_pair (j, i.castSucc)) ρ) (trReal (Mpovm_pair (j, i.castSucc)) σ') =
          ∑ d : Fin D, renyiTerm α (trReal (Eblk j d) ρ) (trReal (Eblk j d) σ') := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Mpovm_pair, i.isLt]
      rw [h1]
      have hR_nn : (0 : EReal) ≤ renyiTerm α (trReal (Mpovm_pair (j, Fin.last D)) ρ) (trReal (Mpovm_pair (j, Fin.last D)) σ') := by
        unfold renyiTerm; split_ifs with h1 h2
        · exact le_rfl
        · exact le_top
        · push Not at h1 h2; rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
          exact mul_nonneg (Real.rpow_nonneg h1.le _) (Real.rpow_nonneg h2.le _)
      exact le_add_of_nonneg_right hR_nn
    -- Evaluate each term for Eblk j d: if λ_{j, d} > 0, Tr(Eblk j d ρ) = λ_{j, d} and Tr(Eblk j d σ') ≤ Tr(Eblk j d B) = 2^{k_j}!
    have hterm_ge : ∀ j : Fin v, ∀ d : Fin D,
        (((if 0 < (hMblk_psd j).isHermitian.eigenvalues d then
          ((hMblk_psd j).isHermitian.eigenvalues d) ^ α * ((2 : ℝ) ^ (eK j).1) ^ (1 - α) else 0 : ℝ) : EReal)) ≤
        renyiTerm α (trReal (Eblk j d) ρ) (trReal (Eblk j d) σ') := by
      intro j d
      split_ifs with hpos
      · have htr_ρ : trReal (Eblk j d) ρ = (hMblk_psd j).isHermitian.eigenvalues d := by
          have h1 : trReal (Eblk j d) ρ = trReal (Eblk j d) (Mblk j) :=
            trReal_proj_eq (hEblk_in_P j d).1 (hEblk_in_P j d).2
          rw [h1]
          set W : Matrix (Fin D) (Fin D) ℂ := ↑(hMblk_psd j).isHermitian.eigenvectorUnitary
          have hWstarW : star W * W = 1 := Unitary.coe_star_mul_self (hMblk_psd j).isHermitian.eigenvectorUnitary
          have hMs : Mblk j = W * Matrix.diagonal (fun i => ((hMblk_psd j).isHermitian.eigenvalues i : ℂ)) * star W := by
            simpa [W, Unitary.conjStarAlgAut_apply, Function.comp_def] using (hMblk_psd j).isHermitian.spectral_theorem
          have hE : Eblk j d = W * Matrix.diagonal (Pi.single d (1 : ℂ)) * star W := by
            simp [Eblk, hpos, W]
          unfold trReal
          conv_lhs => rw [hE, hMs]
          rw [unitary_diag_mul_unitary_diag hWstarW, Matrix.trace_mul_cycle,
            hWstarW, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
          rw [Finset.sum_eq_single d]
          · simp
          · intro i _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ d) h
        have htr_B : trReal (Eblk j d) B = (2 : ℝ) ^ (eK j).1 := by
          have h1 : trReal (Eblk j d) B = trReal (Eblk j d) (P j * B * P j) :=
            trReal_proj_eq (hEblk_in_P j d).1 (hEblk_in_P j d).2
          rw [h1, hBP_one j, trReal_smul_right]
          have htr_P : trReal (Eblk j d) (P j) = 1 := by
            rw [show trReal (Eblk j d) (P j) = (Eblk j d).trace.re by
              unfold trReal; rw [(hEblk_in_P j d).2]]
            set W : Matrix (Fin D) (Fin D) ℂ := ↑(hMblk_psd j).isHermitian.eigenvectorUnitary
            have hWstarW : star W * W = 1 := Unitary.coe_star_mul_self (hMblk_psd j).isHermitian.eigenvectorUnitary
            have hE : Eblk j d = W * Matrix.diagonal (Pi.single d (1 : ℂ)) * star W := by
              simp [Eblk, hpos, W]
            rw [hE, Matrix.trace_mul_cycle, hWstarW, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
            rw [Finset.sum_eq_single d]
            · simp
            · intro b _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ d) h
          rw [htr_P, mul_one]
        have htr_σ'_le : trReal (Eblk j d) σ' ≤ (2 : ℝ) ^ (eK j).1 := by
          rw [← htr_B]; exact trReal_mono_right (hEblk_psd j d) hσ'_le_B
        have htr_σ'_pos : 0 < trReal (Eblk j d) σ' := by
          -- Eblk j d is nonzero (trace 1) and σ' is PosDef!
          have hne0 : Eblk j d ≠ 0 := by
            intro h0
            have : (hMblk_psd j).isHermitian.eigenvalues d = 0 := by
              rw [← htr_ρ, h0]; simp [trReal]
            linarith
          have hE_tr : (Eblk j d).trace.re = 1 := by
            set W : Matrix (Fin D) (Fin D) ℂ := ↑(hMblk_psd j).isHermitian.eigenvectorUnitary
            have hWstarW : star W * W = 1 := Unitary.coe_star_mul_self (hMblk_psd j).isHermitian.eigenvectorUnitary
            have hE : Eblk j d = W * Matrix.diagonal (Pi.single d (1 : ℂ)) * star W := by
              simp [Eblk, hpos, W]
            rw [hE, Matrix.trace_mul_cycle, hWstarW, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
            rw [Finset.sum_eq_single d]
            · simp
            · intro b _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ d) h
          have hlb := trReal_mono_right (hEblk_psd j d) hσ'_lb
          rw [trReal_smul_right] at hlb
          have h1 : trReal (Eblk j d) 1 = 1 := by unfold trReal; rw [Matrix.mul_one]; exact hE_tr
          rw [h1, mul_one] at hlb
          linarith [Real.exp_pos (-(n : ℝ) * c₀)]
        unfold renyiTerm
        rw [htr_ρ]
        simp only [not_le.mpr hpos, not_le.mpr htr_σ'_pos, ↓reduceIte, EReal.coe_le_coe_iff]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hpos.le α)
        exact Real.rpow_le_rpow_of_nonpos htr_σ'_pos htr_σ'_le (by linarith)
      · unfold renyiTerm; split_ifs with h1 h2
        · exact le_rfl
        · exact le_top
        · push Not at h1 h2; rw [EReal.coe_le_coe_iff]
          exact mul_nonneg (Real.rpow_nonneg h1.le _) (Real.rpow_nonneg h2.le _)
    -- Show (matRpow (matRpow B (-t/2) * ρ_pinch * matRpow B (-t/2)) α).trace.re equals
    -- ∑ j, ∑ d, if 0 < λ_{j,d} then λ_{j,d}^α * (2^{k_j})^(1-α) else 0!
    have htrace_eq : (matRpow (matRpow B (-t / 2) * ρ_pinch * matRpow B (-t / 2)) α).trace.re =
        ∑ j : Fin v, ∑ d : Fin D,
          if 0 < (hMblk_psd j).isHermitian.eigenvalues d then
            ((hMblk_psd j).isHermitian.eigenvalues d) ^ α * ((2 : ℝ) ^ (eK j).1) ^ (1 - α)
          else 0 := by
      -- First rewrite matRpow B (-t/2) * ρ_pinch * matRpow B (-t/2) = ∑ j, ((2^{k_j})^(-t)) • Mblk j!
      set X := matRpow B (-t / 2) * ρ_pinch * matRpow B (-t / 2)
      have hX_eq : X = ∑ j : Fin v, ((((2 : ℝ) ^ (eK j).1) ^ (-t) : ℝ) : ℂ) • Mblk j := by
        simp only [X, ρ_pinch, Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hL := (hBP j).1
        have hR := (hBP j).2
        calc matRpow B (-t / 2) * (P j * ρ * P j) * matRpow B (-t / 2)
            = (matRpow B (-t / 2) * P j) * ρ * (P j * matRpow B (-t / 2)) := by simp only [Matrix.mul_assoc]
          _ = (((((2 : ℝ) ^ (eK j).1) ^ (-t / 2) : ℝ) : ℂ) • P j) * ρ *
              (((((2 : ℝ) ^ (eK j).1) ^ (-t / 2) : ℝ) : ℂ) • P j) := by rw [hL, hR]
          _ = (((((2 : ℝ) ^ (eK j).1) ^ (-t / 2) * ((2 : ℝ) ^ (eK j).1) ^ (-t / 2) : ℝ) : ℂ)) • Mblk j := by
              simp only [Mblk, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]
          _ = ((((2 : ℝ) ^ (eK j).1) ^ (-t) : ℝ) : ℂ) • Mblk j := by
              congr 2
              rw [← Real.rpow_add (zpow_pos two_pos _), show -t / 2 + -t / 2 = -t by ring]
      -- Each Eblk j d is an eigenvector of X with eigenvalue (2^{k_j})^(-t) * λ_{j, d}, and the blocks are orthogonal!
      -- So matRpow X α = ∑ j, ∑ d, (if 0 < λ_{j,d} then ((2^{k_j})^(-t) * λ_{j,d})^α else 0) • Eblk j d!
      have hX_herm : X.IsHermitian := by
        have h1 := hρ_pinch_psd.conjTranspose_mul_mul_same (matRpow B (-t / 2))
        rw [(matRpow_isHermitian B (-t / 2)).eq] at h1; exact h1.isHermitian
      have hX_rpow : matRpow X α = ∑ j : Fin v, ∑ d : Fin D,
          (((if 0 < (hMblk_psd j).isHermitian.eigenvalues d then
            (((2 : ℝ) ^ (eK j).1) ^ (-t) * (hMblk_psd j).isHermitian.eigenvalues d) ^ α else 0 : ℝ) : ℂ)) •
            Eblk j d := by
        -- Check by multiplying on the right by P j₀ and checking on each eigenvector of Mblk j₀!
        suffices hmul : ∀ j₀ : Fin v,
            matRpow X α * P j₀ = (∑ j : Fin v, ∑ d : Fin D,
              (((if 0 < (hMblk_psd j).isHermitian.eigenvalues d then
                (((2 : ℝ) ^ (eK j).1) ^ (-t) * (hMblk_psd j).isHermitian.eigenvalues d) ^ α else 0 : ℝ) : ℂ)) •
                Eblk j d) * P j₀ by
          calc matRpow X α = matRpow X α * ∑ j₀ : Fin v, P j₀ := by rw [hP_sum, Matrix.mul_one]
            _ = ∑ j₀ : Fin v, matRpow X α * P j₀ := Matrix.mul_sum _ _ _
            _ = ∑ j₀ : Fin v, (∑ j : Fin v, ∑ d : Fin D, _) * P j₀ := Finset.sum_congr rfl fun j₀ _ => hmul j₀
            _ = (∑ j : Fin v, ∑ d : Fin D, _) * ∑ j₀ : Fin v, P j₀ := (Matrix.mul_sum _ _ _).symm
            _ = _ := by rw [hP_sum, Matrix.mul_one]
        intro j₀
        -- Simplify RHS * P j₀: for j ≠ j₀, Eblk j d * P j₀ = (Eblk j d * P j) * P j₀ = 0!
        have hRHS : (∑ j : Fin v, ∑ d : Fin D,
            (((if 0 < (hMblk_psd j).isHermitian.eigenvalues d then
              (((2 : ℝ) ^ (eK j).1) ^ (-t) * (hMblk_psd j).isHermitian.eigenvalues d) ^ α else 0 : ℝ) : ℂ)) •
              Eblk j d) * P j₀ =
            ∑ d : Fin D, (((if 0 < (hMblk_psd j₀).isHermitian.eigenvalues d then
              (((2 : ℝ) ^ (eK j₀).1) ^ (-t) * (hMblk_psd j₀).isHermitian.eigenvalues d) ^ α else 0 : ℝ) : ℂ)) •
              Eblk j₀ d := by
          rw [Matrix.sum_mul, Finset.sum_eq_single j₀]
          · rw [Matrix.sum_mul]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Matrix.smul_mul, (hEblk_in_P j₀ d).2]
          · intro j _ hne
            rw [Matrix.sum_mul]
            refine Finset.sum_eq_zero fun d _ => ?_
            rw [Matrix.smul_mul, ← (hEblk_in_P j d).2, Matrix.mul_assoc, hP_orth j j₀ hne,
              Matrix.mul_zero, smul_zero]
          · intro h; exact absurd (Finset.mem_univ j₀) h
        rw [hRHS]
        -- Now check both sides applied to every vector w_d = eigenvector d of Mblk j₀ (which form a basis)!
        set W : Matrix (Fin D) (Fin D) ℂ := ↑(hMblk_psd j₀).isHermitian.eigenvectorUnitary
        have hWW : W * star W = 1 := Unitary.coe_mul_star_self (hMblk_psd j₀).isHermitian.eigenvectorUnitary
        set Rsum : Matrix (Fin D) (Fin D) ℂ := ∑ d : Fin D,
          (((if 0 < (hMblk_psd j₀).isHermitian.eigenvalues d then
            (((2 : ℝ) ^ (eK j₀).1) ^ (-t) * (hMblk_psd j₀).isHermitian.eigenvalues d) ^ α else 0 : ℝ) : ℂ)) •
            Eblk j₀ d
        suffices hW : (matRpow X α * P j₀) * W = Rsum * W by
          calc matRpow X α * P j₀ = (matRpow X α * P j₀) * (W * star W) := by rw [hWW, Matrix.mul_one]
            _ = ((matRpow X α * P j₀) * W) * star W := by simp only [Matrix.mul_assoc]
            _ = (Rsum * W) * star W := by rw [hW]
            _ = Rsum * (W * star W) := by simp only [Matrix.mul_assoc]
            _ = Rsum := by rw [hWW, Matrix.mul_one]
        ext a d
        have hsingle : ∀ Y : Matrix (Fin D) (Fin D) ℂ, (Y * W) a d = (Y *ᵥ (W *ᵥ Pi.single d 1)) a := fun Y => by
          rw [Matrix.mulVec_mulVec]; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        rw [hsingle, hsingle]
        set w : Fin D → ℂ := W *ᵥ Pi.single d 1
        have hw_col : w = ((hMblk_psd j₀).isHermitian.eigenvectorBasis d).ofLp := by
          ext i; simp only [w, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, W,
            Matrix.IsHermitian.eigenvectorUnitary_apply]
        have hMw : Mblk j₀ *ᵥ w = (((hMblk_psd j₀).isHermitian.eigenvalues d : ℝ) : ℂ) • w := by
          rw [hw_col]; exact (hMblk_psd j₀).isHermitian.mulVec_eigenvectorBasis d
        -- Note X *ᵥ (P j₀ *ᵥ w) = (((2^{k_{j₀}})^(-t) * λ_{j₀, d})) • (P j₀ *ᵥ w)!
        have hX_Pw : X *ᵥ (P j₀ *ᵥ w) =
            ((((2 : ℝ) ^ (eK j₀).1) ^ (-t) * (hMblk_psd j₀).isHermitian.eigenvalues d : ℝ) : ℂ) • (P j₀ *ᵥ w) := by
          have hXP : X * P j₀ = ((((2 : ℝ) ^ (eK j₀).1) ^ (-t) : ℝ) : ℂ) • Mblk j₀ := by
            rw [hX_eq, Matrix.sum_mul, Finset.sum_eq_single j₀]
            · rw [Matrix.smul_mul]; simp only [Mblk, Matrix.mul_assoc, hP_idem j₀]
            · intro j _ hne
              rw [Matrix.smul_mul]; simp only [Mblk, Matrix.mul_assoc, hP_orth j j₀ hne,
                Matrix.mul_zero, smul_zero]
            · intro h; exact absurd (Finset.mem_univ j₀) h
          rw [Matrix.mulVec_mulVec, hXP, Matrix.smul_mulVec, hMw, smul_smul, ← Complex.ofReal_mul]
          by_cases hpos : 0 < (hMblk_psd j₀).isHermitian.eigenvalues d
          · have hPw : P j₀ *ᵥ w = w := by
              have hPM : P j₀ * Mblk j₀ = Mblk j₀ := by simp only [Mblk, ← Matrix.mul_assoc, hP_idem j₀]
              have h1 : P j₀ *ᵥ (Mblk j₀ *ᵥ w) = Mblk j₀ *ᵥ w := by rw [Matrix.mulVec_mulVec, hPM]
              rw [hMw, Matrix.mulVec_smul] at h1
              exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr hpos.ne') h1
            rw [hPw]
          · have h0 : (hMblk_psd j₀).isHermitian.eigenvalues d = 0 :=
              le_antisymm (not_lt.mp hpos) ((hMblk_psd j₀).eigenvalues_nonneg d)
            simp [h0]
        rw [← Matrix.mulVec_mulVec, matRpow_mulVec_of_eigenvector hX_herm hX_Pw α]
        -- Also evaluate RHS *ᵥ w:
        have hEw : ∀ d' : Fin D, Eblk j₀ d' *ᵥ w =
            if d' = d ∧ 0 < (hMblk_psd j₀).isHermitian.eigenvalues d then w else 0 := by
          intro d'
          dsimp only [Eblk]
          split_ifs with h1 h2 h3
          · rcases h2 with ⟨rfl, _⟩
            have hWstarW : star W * W = 1 := Unitary.coe_star_mul_self (hMblk_psd j₀).isHermitian.eigenvectorUnitary
            calc (W * Matrix.diagonal (Pi.single d' (1 : ℂ)) * star W) *ᵥ (W *ᵥ Pi.single d' 1)
                = W *ᵥ (Matrix.diagonal (Pi.single d' (1 : ℂ)) *ᵥ ((star W * W) *ᵥ Pi.single d' 1)) := by
                    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
              _ = W *ᵥ (Matrix.diagonal (Pi.single d' (1 : ℂ)) *ᵥ Pi.single d' 1) := by
                    rw [hWstarW, Matrix.one_mulVec]
              _ = w := by
                    simp only [w]; congr 1; ext i
                    simp [Matrix.mulVec_diagonal, Pi.single_apply]
          · have hne : d' ≠ d := fun heq => h2 ⟨heq, heq ▸ h1⟩
            have hWstarW : star W * W = 1 := Unitary.coe_star_mul_self (hMblk_psd j₀).isHermitian.eigenvectorUnitary
            calc (W * Matrix.diagonal (Pi.single d' (1 : ℂ)) * star W) *ᵥ (W *ᵥ Pi.single d 1)
                = W *ᵥ (Matrix.diagonal (Pi.single d' (1 : ℂ)) *ᵥ ((star W * W) *ᵥ Pi.single d 1)) := by
                    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
              _ = W *ᵥ (Matrix.diagonal (Pi.single d' (1 : ℂ)) *ᵥ Pi.single d 1) := by
                    rw [hWstarW, Matrix.one_mulVec]
              _ = 0 := by
                    have : Matrix.diagonal (Pi.single d' (1 : ℂ)) *ᵥ Pi.single d 1 = 0 := by
                      ext i; simp [Matrix.mulVec_diagonal, Pi.single_apply]
                      by_cases hid : i = d'
                      · subst hid; simp [hne]
                      · simp [hid]
                    rw [this, Matrix.mulVec_zero]
          · rcases h3 with ⟨rfl, hpos⟩; exact absurd hpos h1
          · rw [Matrix.zero_mulVec]
        rw [Matrix.sum_mulVec]
        simp_rw [Matrix.smul_mulVec, hEw]
        rw [Finset.sum_apply, Finset.sum_eq_single d]
        · by_cases hpos : 0 < (hMblk_psd j₀).isHermitian.eigenvalues d
          · have hPw : P j₀ *ᵥ w = w := by
              have hPM : P j₀ * Mblk j₀ = Mblk j₀ := by simp only [Mblk, ← Matrix.mul_assoc, hP_idem j₀]
              have h1 : P j₀ *ᵥ (Mblk j₀ *ᵥ w) = Mblk j₀ *ᵥ w := by rw [Matrix.mulVec_mulVec, hPM]
              rw [hMw, Matrix.mulVec_smul] at h1
              exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr hpos.ne') h1
            have hprod_pos : 0 < ((2 : ℝ) ^ (eK j₀).1) ^ (-t) * (hMblk_psd j₀).isHermitian.eigenvalues d :=
              mul_pos (Real.rpow_pos_of_pos (zpow_pos two_pos _) _) hpos
            simp [hpos, not_le.mpr hprod_pos, hPw]
          · have h0 : (hMblk_psd j₀).isHermitian.eigenvalues d = 0 :=
              le_antisymm (not_lt.mp hpos) ((hMblk_psd j₀).eigenvalues_nonneg d)
            simp [h0]
        · intro d' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ d) h
      -- Take trace of hX_rpow!
      rw [hX_rpow, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      split_ifs with hpos
      · have hE_tr : (Eblk j d).trace.re = 1 := by
          set W : Matrix (Fin D) (Fin D) ℂ := ↑(hMblk_psd j).isHermitian.eigenvectorUnitary
          have hWstarW : star W * W = 1 := Unitary.coe_star_mul_self (hMblk_psd j).isHermitian.eigenvectorUnitary
          have hE : Eblk j d = W * Matrix.diagonal (Pi.single d (1 : ℂ)) * star W := by
            simp [Eblk, hpos, W]
          rw [hE, Matrix.trace_mul_cycle, hWstarW, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
          rw [Finset.sum_eq_single d]
          · simp
          · intro b _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ d) h
        rw [hE_tr, mul_one, Real.mul_rpow (Real.rpow_nonneg (zpow_pos two_pos _).le _) hpos.le,
          ← Real.rpow_mul (zpow_pos two_pos _).le, mul_comm,
          show (-t) * α = 1 - α by simp [t]; field_simp [hα0.ne']; ring]
      · simp
    rw [htrace_eq]
    calc ((∑ j : Fin v, ∑ d : Fin D,
            if 0 < (hMblk_psd j).isHermitian.eigenvalues d then
              ((hMblk_psd j).isHermitian.eigenvalues d) ^ α * ((2 : ℝ) ^ (eK j).1) ^ (1 - α) else 0 : ℝ) : EReal)
        = ∑ j : Fin v, ∑ d : Fin D,
            ((if 0 < (hMblk_psd j).isHermitian.eigenvalues d then
              ((hMblk_psd j).isHermitian.eigenvalues d) ^ α * ((2 : ℝ) ^ (eK j).1) ^ (1 - α) else 0 : ℝ) : EReal) := by
            rw [ereal_coe_finset_sum]
            refine Finset.sum_congr rfl fun j _ => ereal_coe_finset_sum _ _
      _ ≤ ∑ j : Fin v, ∑ d : Fin D, renyiTerm α (trReal (Eblk j d) ρ) (trReal (Eblk j d) σ') :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun d _ => hterm_ge j d
      _ ≤ ∑ idx : Fin (v * (D + 1)), renyiTerm α (trReal (Mpovm idx) ρ) (trReal (Mpovm idx) σ') := hsum_ge
      _ ≤ measuredRenyiExp α ρ σ' := hdp_povm
  -- Step 4: Since σ' ≥ (1/2) σ, measuredRenyiExp α ρ σ' ≤ 2^(α - 1) * measuredRenyiExp α ρ σ!
  have hstep4 : measuredRenyiExp α ρ σ' ≤ (((2 : ℝ) ^ (α - 1) : ℝ) : EReal) * measuredRenyiExp α ρ σ := by
    have hσ'_ge : ((1 / 2 : ℝ) : ℂ) • σ ≤ σ' := by
      rw [Matrix.le_iff]
      have : σ' - ((1 / 2 : ℝ) : ℂ) • σ = ((1 / 2 : ℝ) : ℂ) • h.σ_ref := by simp [σ']
      rw [this]; exact posSemidef_smul_real (h.hB_sub h.hσ_mem).1 (by norm_num)
    refine iSup_le fun m => iSup_le fun M => iSup_le fun hM => ?_
    have hterm : ∀ j : Fin m,
        renyiTerm α (trReal (M j) ρ) (trReal (M j) σ') ≤
          (((2 : ℝ) ^ (α - 1) : ℝ) : EReal) * renyiTerm α (trReal (M j) ρ) (trReal (M j) σ) := by
      intro j
      have hq_le : (1 / 2 : ℝ) * trReal (M j) σ ≤ trReal (M j) σ' := by
        have h1 := trReal_mono_right (hM.1 j) hσ'_ge
        rwa [trReal_smul_right] at h1
      have hq_nn : 0 ≤ trReal (M j) σ := trReal_nonneg (hM.1 j) (h.hB_sub hσ).1
      unfold renyiTerm
      by_cases hp : trReal (M j) ρ ≤ 0
      · simp [hp]
      · push Not at hp
        by_cases hq : trReal (M j) σ ≤ 0
        · simp only [not_le.mpr hp, hq, ↓reduceIte]
          have hpos : (0 : EReal) < (((2 : ℝ) ^ (α - 1) : ℝ) : EReal) :=
            EReal.coe_pos.mpr (Real.rpow_pos_of_pos two_pos _)
          rw [EReal.mul_top_of_pos hpos]; exact le_top
        · push Not at hq
          have hq' : 0 < trReal (M j) σ' := by linarith
          simp only [not_le.mpr hp, not_le.mpr hq, not_le.mpr hq', ↓reduceIte,
            ← EReal.coe_mul, EReal.coe_le_coe_iff]
          have h1 : (trReal (M j) σ') ^ (1 - α) ≤ ((1 / 2 : ℝ) * trReal (M j) σ) ^ (1 - α) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hq_le (by linarith)
          rw [Real.mul_rpow (by norm_num) hq.le] at h1
          have h12 : (1 / 2 : ℝ) ^ (1 - α) = (2 : ℝ) ^ (α - 1) := by
            rw [one_div, Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le, neg_sub]
          rw [h12] at h1
          calc (trReal (M j) ρ) ^ α * (trReal (M j) σ') ^ (1 - α)
              ≤ (trReal (M j) ρ) ^ α * ((2 : ℝ) ^ (α - 1) * (trReal (M j) σ) ^ (1 - α)) :=
                mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hp.le α)
            _ = (2 : ℝ) ^ (α - 1) * ((trReal (M j) ρ) ^ α * (trReal (M j) σ) ^ (1 - α)) := by ring
    calc ∑ j : Fin m, renyiTerm α (trReal (M j) ρ) (trReal (M j) σ')
        ≤ ∑ j : Fin m, (((2 : ℝ) ^ (α - 1) : ℝ) : EReal) * renyiTerm α (trReal (M j) ρ) (trReal (M j) σ) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = (((2 : ℝ) ^ (α - 1) : ℝ) : EReal) * ∑ j : Fin m, renyiTerm α (trReal (M j) ρ) (trReal (M j) σ) := by
          have hnn : (0 : EReal) ≤ (((2 : ℝ) ^ (α - 1) : ℝ) : EReal) :=
            EReal.coe_nonneg.mpr (Real.rpow_nonneg two_pos.le _)
          -- Finset.mul_sum for EReal with nonnegative constant:
          induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
            have ha_nn : (0 : EReal) ≤ renyiTerm α (trReal (M a) ρ) (trReal (M a) σ) := by
              unfold renyiTerm; split_ifs with h1 h2
              · exact le_rfl
              · exact le_top
              · push Not at h1 h2; rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
                exact mul_nonneg (Real.rpow_nonneg h1.le _) (Real.rpow_nonneg h2.le _)
            have hs_nn : (0 : EReal) ≤ ∑ x ∈ s, renyiTerm α (trReal (M x) ρ) (trReal (M x) σ) :=
              Finset.sum_nonneg fun x _ => by
                unfold renyiTerm; split_ifs with h1 h2
                · exact le_rfl
                · exact le_top
                · push Not at h1 h2; rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
                  exact mul_nonneg (Real.rpow_nonneg h1.le _) (Real.rpow_nonneg h2.le _)
            exact (EReal.left_distrib_of_nonneg ha_nn hs_nn).symm
      _ ≤ (((2 : ℝ) ^ (α - 1) : ℝ) : EReal) * measuredRenyiExp α ρ σ :=
          mul_le_mul_of_nonneg_left (le_measuredRenyiExp hM)
            (EReal.coe_nonneg.mpr (Real.rpow_nonneg two_pos.le _))
  -- Combine Steps 1, 2, 3, 4!
  have hsupp' : SuppIncluded ρ σ' := suppIncluded_of_posDef h.hD ρ hσ'_pd
  have hsand_eq : sandwichedRenyiExp α ρ σ' =
      (((matRpow (matRpow σ' (-t / 2) * ρ * matRpow σ' (-t / 2)) α).trace.re : ℝ) : EReal) := by
    simp [sandwichedRenyiExp, hsupp', t]
  rw [hsand_eq]
  have hv_le' : (v : ℝ) ^ α ≤ (v_n n c₀ : ℝ) ^ α :=
    Real.rpow_le_rpow (Nat.cast_nonneg v) (Nat.cast_le.mpr hv_le) hα0.le
  have hcoef : (2 : ℝ) ^ (α * t) * (v_n n c₀ : ℝ) ^ α * (2 : ℝ) ^ (α - 1) =
      ((4 : ℝ) ^ t * (v_n n c₀ : ℝ)) ^ α := by
    rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) t) (Nat.cast_nonneg _),
      ← Real.rpow_mul (by norm_num), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul two_pos.le]
    have hat : α * t = α - 1 := by simp only [t]; field_simp [hα0.ne']
    have h2 : (2 : ℝ) ^ (α * t) * (2 : ℝ) ^ (α - 1) = (2 : ℝ) ^ (2 * (t * α)) := by
      rw [← Real.rpow_add two_pos, hat]; congr 1; linarith
    calc (2 : ℝ) ^ (α * t) * (v_n n c₀ : ℝ) ^ α * (2 : ℝ) ^ (α - 1)
        = (2 : ℝ) ^ (α * t) * (2 : ℝ) ^ (α - 1) * (v_n n c₀ : ℝ) ^ α := by ring
      _ = (2 : ℝ) ^ (2 * (t * α)) * (v_n n c₀ : ℝ) ^ α := by rw [h2]
  have htr_nn : 0 ≤ (matRpow (matRpow B (-t / 2) * ρ_pinch * matRpow B (-t / 2)) α).trace.re :=
    (Complex.nonneg_iff.mp (matRpow_posSemidef _ α).trace_nonneg).1
  have h12 : (matRpow (matRpow σ' (-t / 2) * ρ * matRpow σ' (-t / 2)) α).trace.re ≤
      ((2 : ℝ) ^ (α * t) * (v_n n c₀ : ℝ) ^ α) *
        (matRpow (matRpow B (-t / 2) * ρ_pinch * matRpow B (-t / 2)) α).trace.re := by
    have h2' : (v : ℝ) ^ α * (matRpow (matRpow B (-t / 2) * ρ_pinch * matRpow B (-t / 2)) α).trace.re ≤
        (v_n n c₀ : ℝ) ^ α * (matRpow (matRpow B (-t / 2) * ρ_pinch * matRpow B (-t / 2)) α).trace.re :=
      mul_le_mul_of_nonneg_right hv_le' htr_nn
    nlinarith [Real.rpow_pos_of_pos two_pos (α * t)]
  calc (((matRpow (matRpow σ' (-t / 2) * ρ * matRpow σ' (-t / 2)) α).trace.re : ℝ) : EReal)
      ≤ ((((2 : ℝ) ^ (α * t) * (v_n n c₀ : ℝ) ^ α : ℝ) : EReal)) *
          ((matRpow (matRpow B (-t / 2) * ρ_pinch * matRpow B (-t / 2)) α).trace.re : EReal) := by
        rw [← EReal.coe_mul, EReal.coe_le_coe_iff]; exact h12
    _ ≤ ((((2 : ℝ) ^ (α * t) * (v_n n c₀ : ℝ) ^ α : ℝ) : EReal)) * measuredRenyiExp α ρ σ' :=
        mul_le_mul_of_nonneg_left hstep3 (EReal.coe_nonneg.mpr (by positivity))
    _ ≤ ((((2 : ℝ) ^ (α * t) * (v_n n c₀ : ℝ) ^ α : ℝ) : EReal)) *
          ((((2 : ℝ) ^ (α - 1) : ℝ) : EReal) * measuredRenyiExp α ρ σ) :=
        mul_le_mul_of_nonneg_left hstep4 (EReal.coe_nonneg.mpr (by positivity))
    _ = ((((4 : ℝ) ^ t * (v_n n c₀ : ℝ)) ^ α : ℝ) : EReal) * measuredRenyiExp α ρ σ := by
        rw [← mul_assoc, ← EReal.coe_mul, hcoef]

end InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponent
end