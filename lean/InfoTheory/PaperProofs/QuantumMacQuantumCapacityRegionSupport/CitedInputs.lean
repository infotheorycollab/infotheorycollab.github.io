import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.Defs

/-!
# Published Literature Inputs (Passed as Explicit Hypotheses, Never Axioms)

Per `paper/MANUSCRIPT_STANDARDS.md` §1.6, results cited from published primary literature
are packaged as explicit Lean `structure` / `Prop` hypotheses passed to the theorems that
invoke them — NEVER as Lean `axiom` declarations — together with non-vacuity witnesses.

Published inputs encoded here:
1. `QMACQuantumEntropyInputs` — Lieb & Ruskai (1973) strong subadditivity (SSA), concavity
   of conditional von Neumann entropy, and data processing of quantum mutual information;
   Devetak & Shor (2005) / Yard, Hayden & Devetak (2008) / Chou (2022) degradable coherent
   information properties. Some additional channel-specific consequences remain hypotheses.
2. `QTSContinuityInputs` — Uhlmann (1976), Fuchs & van de Graaf (1999), and Winter (2016,
   Lemma 2) uniform continuity of conditional von Neumann entropy, giving compactness of
   `𝒯₁(𝒩)` and the explicit continuity modulus `ω(δ)` on trace-distance `δ`-nets.
3. `SpectralPerturbationInputs` — Horn & Johnson (2013, 2nd ed.): Thm. 4.3.1 (Weyl),
   Thm. 4.3.17 (Cauchy interlacing), and Thm. 4.5.9 (Ostrowski congruence) applied to the
   `2^{n+1} × 2^{n+1}` block matrix `M` in Theorem 4.
-/

open scoped BigOperators
open Set

namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion

/-- **Published quantum entropy & coding inputs** for a QMAC `N`:
    - Lieb & Ruskai (1973): strong subadditivity (SSA), concavity of conditional entropy,
      data processing of quantum mutual information.
    - Devetak & Shor (2005) / Yard, Hayden & Devetak (2008) / Chou (2022): degradable
      nonnegativity of coherent information and sum-cut telescoping subadditivity.
    Product-input bounds are proved separately from matrix realizations. -/
structure QMACQuantumEntropyInputs (N : QMACSystem) where
  /-- Compactness of the single-use triple set `𝒯₁(𝒩) ⊂ ℝ³` (continuous image of
      `𝒮(ℋ_{A₁}) × 𝒮(ℋ_{A₂})` via Uhlmann + Fuchs–van de Graaf + Winter 2016). -/
  T1_compact : IsCompact N.T1
  /-- Nonemptiness of `𝒯₁(𝒩)`. -/
  T1_nonempty : N.T1.Nonempty
  /-- Degradable single-user coherent information is nonnegative (`I(R : B') - I(R : E') ≥ 0`
      by data processing under the degrading map `𝒟`). Applied to `𝒩^{⊗ n}`, `ℳ_{1,φ₂}`,
      and `ℳ_{2,φ₁}`. -/
  degradable_nonneg : N.IsDegradable → ∀ (n : ℕ) (ρ₁ : N.State1 n) (ρ₂ : N.State2 n),
    (N.triple n ρ₁ ρ₂).Nonneg
  /-- Strong subadditivity `H(R₁ R₂ | Eⁿ) = H(R₁ | Eⁿ) + H(R₂ | R₁ Eⁿ) ≤ H(R₁ | Eⁿ) + H(R₂ | Eⁿ)`
      (Lieb–Ruskai 1973). -/
  sum_le_add : ∀ (n : ℕ) (ρ₁ : N.State1 n) (ρ₂ : N.State2 n),
    (N.triple n ρ₁ ρ₂).2.2 ≤ (N.triple n ρ₁ ρ₂).1 + (N.triple n ρ₁ ρ₂).2.1
  /-- Separate concavity of `(F₁, F₂, F₁₂)` in `ρ₁⁽ⁿ⁾` for degradable QMACs
      (Lieb–Ruskai 1973 concavity of conditional entropy + YHD 2008). -/
  concave_in_1 : N.IsDegradable → ∀ (n : ℕ) (a : ℝ), 0 ≤ a → a ≤ 1 →
    ∀ (ρ₁ ρ₁' : N.State1 n) (ρ₂ : N.State2 n),
      let τm := N.triple n (N.mix1 a ρ₁ ρ₁') ρ₂
      let τ  := N.triple n ρ₁ ρ₂
      let τ' := N.triple n ρ₁' ρ₂
      a * τ.1 + (1 - a) * τ'.1 ≤ τm.1 ∧
      a * τ.2.1 + (1 - a) * τ'.2.1 ≤ τm.2.1 ∧
      a * τ.2.2 + (1 - a) * τ'.2.2 ≤ τm.2.2
  /-- Separate concavity of `(F₁, F₂, F₁₂)` in `ρ₂⁽ⁿ⁾` for degradable QMACs. -/
  concave_in_2 : N.IsDegradable → ∀ (n : ℕ) (a : ℝ), 0 ≤ a → a ≤ 1 →
    ∀ (ρ₁ : N.State1 n) (ρ₂ ρ₂' : N.State2 n),
      let τm := N.triple n ρ₁ (N.mix2 a ρ₂ ρ₂')
      let τ  := N.triple n ρ₁ ρ₂
      let τ' := N.triple n ρ₁ ρ₂'
      a * τ.1 + (1 - a) * τ'.1 ≤ τm.1 ∧
      a * τ.2.1 + (1 - a) * τ'.2.1 ≤ τm.2.1 ∧
      a * τ.2.2 + (1 - a) * τ'.2.2 ≤ τm.2.2
  /-- Devetak–Shor (2005) / YHD (2008) / Chou (2022) sum-cut telescoping subadditivity
      for degradable QMACs: `F₁₂(ρ₁⁽ⁿ⁾, ρ₂⁽ⁿ⁾) ≤ ∑_t f₁₂(ρ_{1,t}, ρ_{2,t})`. -/
  sum_cut_subadd : N.IsDegradable → ∀ (n : ℕ) (ρ₁ : N.State1 n) (ρ₂ : N.State2 n),
    (N.triple n ρ₁ ρ₂).2.2 ≤ ∑ t : Fin n, (N.triple 1 (N.marg1 ρ₁ t) (N.marg2 ρ₂ t)).2.2
/-- Inclusion of a single weak pentagon in the regularized region.
This uses the definition of CQ, independently of any operational coding theorem. -/
lemma weak_pentagon_subset_CQ (N : QMACSystem) (x : N.State1 1) (y : N.State2 1) :
    pentagon (N.triple 1 x y) ⊆ N.CQ := by
  intro q hq
  apply subset_closure
  apply mem_iUnion₂.mpr
  refine ⟨1, Nat.one_pos, q, subset_closure (subset_convexHull ℝ _ ?_), by simp⟩
  exact mem_iUnion₂.mpr ⟨_, ⟨x, y, rfl⟩, hq⟩

/-- A zero second cut gives the first-axis endpoint only for a nonnegative sum cut. -/
theorem axis1_achievable {N : QMACSystem} (inp : QMACQuantumEntropyInputs N)
    (x : N.State1 1) (y : N.State2 1)
    (hz : (N.triple 1 x y).2.1 = 0) (hs : 0 ≤ (N.triple 1 x y).2.2) :
    ((N.triple 1 x y).2.2, (0 : ℝ)) ∈ N.CQ := by
  have h := inp.sum_le_add 1 x y
  rw [hz, add_zero] at h
  exact weak_pentagon_subset_CQ N x y ⟨hs, le_rfl, h, hz.ge, by simp⟩

/-- Symmetric second-axis endpoint, under the same sign condition. -/
theorem axis2_achievable {N : QMACSystem} (inp : QMACQuantumEntropyInputs N)
    (x : N.State1 1) (y : N.State2 1)
    (hz : (N.triple 1 x y).1 = 0) (hs : 0 ≤ (N.triple 1 x y).2.2) :
    ((0 : ℝ), (N.triple 1 x y).2.2) ∈ N.CQ := by
  have h := inp.sum_le_add 1 x y
  rw [hz, zero_add] at h
  exact weak_pentagon_subset_CQ N x y ⟨le_rfl, hs, hz.ge, h, by simp⟩

/-- **Published continuity & finite-net inputs** for Lemma 2(2) / Appendix A:
    Uhlmann's theorem (1976), Fuchs–van de Graaf inequality (1999), and Winter's
    uniform continuity bound for conditional von Neumann entropy (2016, Lemma 2). -/
noncomputable def winterModulus (d1 d2 : ℕ) (δ : ℝ) : ℝ :=
  let r := 2 * Real.sqrt (2 * δ)
  2 * r * log2 ((d1 * d2 : ℕ) : ℝ) + (1 + r) * binaryEntropy (r / (1 + r))

/-- Explicit continuity & net-approximation hypothesis for a degradable QMAC `N`:
    for every `δ ∈ (0, 1/8]` and `η > 0`, there is a finite set `T_hat ⊂ ℝ_{≥ 0}³`
    approximating `𝒯₁(𝒩)` within `a = ω(δ) + η` in `ℓ_∞` (each `τ ∈ 𝒯₁` within `a`
    of some `τ̂ ∈ T_hat`, and each `τ̂ ∈ T_hat` within `η` of some `τ ∈ 𝒯₁`). -/
structure QTSContinuityInputs (N : QMACSystem) where
  finite_net_approx : ∀ (δ η : ℝ), 0 < δ → δ ≤ 1 / 8 → 0 < η →
    ∃ (T_hat : Finset RateTriple),
      (∀ τ ∈ T_hat, τ.Nonneg) ∧
      (∀ τ ∈ N.T1, ∃ τ_hat ∈ T_hat,
        |τ.1 - τ_hat.1| ≤ winterModulus N.d1 N.d2 δ + η ∧
        |τ.2.1 - τ_hat.2.1| ≤ winterModulus N.d1 N.d2 δ + η ∧
        |τ.2.2 - τ_hat.2.2| ≤ winterModulus N.d1 N.d2 δ + η) ∧
      (∀ τ_hat ∈ T_hat, ∃ τ ∈ N.T1,
        |τ.1 - τ_hat.1| ≤ η ∧
        |τ.2.1 - τ_hat.2.1| ≤ η ∧
        |τ.2.2 - τ_hat.2.2| ≤ η)

/-- Count `N₁(b) = |{j : b_j = 1}|` (where `false` represents symbol `1`). -/
def count1 {n : ℕ} (b : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin n => b j = false).card

/-- Fix the indexing of the small eigenvalues by binary strings. -/
noncomputable def binaryIndex (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → Bool) :=
  (Fintype.equivFinOfCardEq (by simp [Fintype.card_fun])).symm

noncomputable def schurCoeff (n : ℕ) (k : Fin (2 ^ n)) : ℝ :=
  (4 * ((count1 (binaryIndex n k) : ℝ) ^ 2)) / ((n : ℝ) ^ 2 * (2 : ℝ) ^ n)

lemma schurCoeff_nonneg (n : ℕ) (k : Fin (2 ^ n)) : 0 ≤ schurCoeff n k := by
  unfold schurCoeff
  positivity

/-- **Published spectral perturbation inputs** for Theorem 4 Step 4 / Appendix B:
    Horn & Johnson (2013, 2nd ed.) Thm. 4.3.1 (Weyl), Thm. 4.3.17 (Cauchy interlacing),
    and Thm. 4.5.9 (Ostrowski congruence) applied to the `2^{n+1} × 2^{n+1}` block matrix `M(ε)`
    and `2^n × 2^n` matrix `ρ_{E^n}|_{no-zero}` for fixed `n ≥ 2`. -/
structure SpectralPerturbationInputs (n : ℕ) where
  /-- Small eigenvalues `λ_k^{small}(ε)` of `M(ε)` (`k ∈ Fin (2^n)`). -/
  lamSmall : ℝ → Fin (2 ^ n) → ℝ
  /-- Large eigenvalues `λ_k^{big}(ε)` of `M(ε)` (`k ∈ Fin (2^n)`). -/
  lamBig : ℝ → Fin (2 ^ n) → ℝ
  /-- Eigenvalues `μ_k(ε)` of `ρ_{E^n}|_{no-zero}` (`k ∈ Fin (2^n)`). -/
  muE : ℝ → Fin (2 ^ n) → ℝ
  /-- Exact `F₁(ε) = H(M(ε)) - H(ρ_{E^n}|_{no-zero})` after one-zero cancellation. -/
  F1 : ℝ → ℝ
  hF1_eq : ∀ ε, 0 < ε → ε < 1 →
    F1 ε = (∑ k : Fin (2 ^ n), negPLogP (lamSmall ε k)) +
           (∑ k : Fin (2 ^ n), negPLogP (lamBig ε k)) -
           (∑ k : Fin (2 ^ n), negPLogP (muE ε k))
  /-- Nonnegativity of all eigenvalues for `ε ∈ (0, 1)`. -/
  hSmall_nonneg : ∀ ε, 0 < ε → ε < 1 → ∀ k, 0 ≤ lamSmall ε k
  hBig_nonneg : ∀ ε, 0 < ε → ε < 1 → ∀ k, 0 ≤ lamBig ε k
  hMu_nonneg : ∀ ε, 0 < ε → ε < 1 → ∀ k, 0 ≤ muE ε k
  /-- Trace identity: `Tr(M(ε)) = Tr(ρ_{E^n}|_{no-zero}) = 1 - ε² / n`. -/
  hTraceM : ∀ ε, 0 < ε → ε < 1 →
    (∑ k : Fin (2 ^ n), lamSmall ε k) + (∑ k : Fin (2 ^ n), lamBig ε k) = 1 - ε ^ 2 / (n : ℝ)
  hTraceE : ∀ ε, 0 < ε → ε < 1 →
    (∑ k : Fin (2 ^ n), muE ε k) = 1 - ε ^ 2 / (n : ℝ)
  /-- Ostrowski + Weyl consequence for small eigenvalues:
      `∃ C > 0, ε₀ > 0` such that `|λ_k^{small}(ε) - s_k ε²| ≤ C ε^{5/2}` for `0 < ε < ε₀`. -/
  ostrowski_weyl_small : ∃ C > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ k,
    |lamSmall ε k - schurCoeff n k * ε ^ 2| ≤ C * ε ^ 2 * Real.sqrt ε
  /-- Cauchy interlacing + block perturbation for large eigenvalues:
      `∃ C > 0, ε₀ > 0` such that `|λ_k^{big}(ε) - 2^{-n}| ≤ C ε` for `0 < ε < ε₀`. -/
  cauchy_interlacing_big : ∃ C > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ k,
    |lamBig ε k - (2 : ℝ)⁻¹ ^ n| ≤ C * ε
  /-- Weyl perturbation for `ρ_{E^n}|_{no-zero}`:
      `∃ C > 0, ε₀ > 0` such that `|μ_k(ε) - 2^{-n}| ≤ C ε` for `0 < ε < ε₀`. -/
  weyl_env : ∃ C > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ k,
    |muE ε k - (2 : ℝ)⁻¹ ^ n| ≤ C * ε

/-! ### Non-vacuity witnesses (unconditionally proved, zero axioms) -/

/-- Trivial one-dimensional QMAC witnessing non-vacuity of `QMACSystem`,
    `QMACQuantumEntropyInputs`, and `QTSContinuityInputs`. -/
def trivialQMAC : QMACSystem where
  d1 := 1
  d2 := 1
  hd1 := Nat.one_pos
  hd2 := Nat.one_pos
  State1 := fun _ => Unit
  State2 := fun _ => Unit
  marg1 := fun _ _ => ()
  marg2 := fun _ _ => ()
  prod1 := fun _ => ()
  prod2 := fun _ => ()
  marg1_prod1 := fun _ _ => rfl
  marg2_prod2 := fun _ _ => rfl
  mix1 := fun _ _ _ => ()
  mix2 := fun _ _ _ => ()
  triple := fun _ _ _ => (0, 0, 0)
  hR1_given_B := fun _ _ _ => 0
  hR2_given_B := fun _ _ _ => 0
  cut_diff_1 := fun _ _ _ => by simp
  cut_diff_2 := fun _ _ _ => by simp
  triple_prod := fun _ _ => by simp
  IsDegradable := True

theorem trivialQMAC_entropyInputs_nonempty : Nonempty (QMACQuantumEntropyInputs trivialQMAC) := by
  refine ⟨{
    T1_compact := by
      have h : trivialQMAC.T1 = {(0, 0, 0)} := by
        ext τ; simp [QMACSystem.T1, trivialQMAC]
      rw [h]; exact isCompact_singleton
    T1_nonempty := ⟨(0, 0, 0), (), (), rfl⟩
    degradable_nonneg := fun _ _ _ _ => ⟨le_rfl, le_rfl, le_rfl⟩
    sum_le_add := fun _ _ _ => by simp [trivialQMAC]
    concave_in_1 := fun _ _ _ _ _ _ _ _ => by simp [trivialQMAC]
    concave_in_2 := fun _ _ _ _ _ _ _ _ => by simp [trivialQMAC]
    sum_cut_subadd := fun _ _ _ _ => by simp [trivialQMAC]
  }⟩

theorem trivialQMAC_continuityInputs_nonempty : Nonempty (QTSContinuityInputs trivialQMAC) := by
  refine ⟨{
    finite_net_approx := fun δ η hδ _ hη => by
      refine ⟨{(0, 0, 0)}, ?_, ?_, ?_⟩
      · intro τ hτ
        simp only [Finset.mem_singleton] at hτ
        subst hτ; exact ⟨le_rfl, le_rfl, le_rfl⟩
      · intro τ hτ
        rcases hτ with ⟨_, _, rfl⟩
        refine ⟨(0, 0, 0), Finset.mem_singleton_self _, ?_⟩
        have hr : 0 ≤ 2 * Real.sqrt (2 * δ) := by positivity
        have hwm : 0 ≤ winterModulus 1 1 δ := by
          unfold winterModulus
          dsimp only
          have hlog : log2 ((1 * 1 : ℕ) : ℝ) = 0 := by simp [log2]
          rw [hlog, mul_zero, zero_add]
          have h1 : 0 ≤ 1 + 2 * Real.sqrt (2 * δ) := by linarith
          have hb : 0 ≤ binaryEntropy (2 * Real.sqrt (2 * δ) / (1 + 2 * Real.sqrt (2 * δ))) := by
            unfold binaryEntropy negPLogP
            have h0 : 0 ≤ 2 * Real.sqrt (2 * δ) / (1 + 2 * Real.sqrt (2 * δ)) := div_nonneg hr h1
            have hle1 : 2 * Real.sqrt (2 * δ) / (1 + 2 * Real.sqrt (2 * δ)) ≤ 1 := by
              rw [div_le_one (by linarith)]; linarith
            have hneg1 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ (if x ≤ 0 then 0 else -x * log2 x) := by
              intro x hx0 hx1
              split_ifs with h
              · exact le_rfl
              · push_neg at h
                have hlogx : log2 x ≤ 0 := by
                  unfold log2
                  exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hx0 hx1)
                    (Real.log_nonneg (by norm_num))
                nlinarith
            exact add_nonneg (hneg1 _ h0 hle1) (hneg1 _ (by linarith) (by linarith))
          exact mul_nonneg h1 hb
        simp [trivialQMAC]; linarith
      · intro τ_hat hτ
        simp only [Finset.mem_singleton] at hτ
        subst hτ
        exact ⟨(0, 0, 0), ⟨(), (), rfl⟩, by simp [hη.le]⟩
  }⟩

end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion
