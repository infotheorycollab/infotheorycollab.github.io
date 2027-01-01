import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic

/-!
# Theorem 3 (`thm:immse`) and Proposition 1 (`prop:peak_nonempty`)

Lean 4 formalization of Theorem 3 (`thm:immse`) and Proposition 1 (`prop:peak_nonempty`)
from `paper/monostatic-isac-finite-coherence-tradeoff/main.tex` (Section III & Appendix A):
- **Theorem 3(a):** Universal Euler–I-MMSE scaling identity `μ̃ P - η ε = σ_c^{-2} MMSE`;
- **Theorem 3(b):** Exact minimum-CRB right slope `b_{M,T} = (P - MMSE_0) / (ε_min σ_c^2)`,
  closed-form LMMSE bounds `P^2 / (ε_min σ_c^2 (P + MT σ_c^2)) ≤ b_{M,T} < P / (ε_min σ_c^2)`,
  and exact right-derivative attainment from rank-1 spike mixtures;
- **Theorem 3(c):** Exact CRB excess functional `D(σ)`, spectral escape `E[D 1_{‖σ‖≤L}] = o(δ)`,
  and exact `√M` rank-1 spike dominance `lim_{E→∞} √E h(σ_{r1}(E))/D(σ_{r1}(E)) = 2 σ_0^5 / (σ_c^2 c T)`
  vs `√M` times that for `σ_{iso}(E)`;
- **Proposition 1 (`prop:peak_nonempty`):** Real Laplacian identity
  `Δ_X Ψ_0(X_0) = (4 / σ_c^2) (MT - (MT/P + 1/σ_c^2) MMSE_0) > 0` and strict `ω > 0`
  even when the average-power constraint is inactive (`μ̃ = 0`).
-/

noncomputable section
namespace InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoff

open Filter Topology Real Set Finset

/-! ## Theorem 3(a): Universal Euler–I-MMSE Scaling Identity -/

/-- **Theorem 3(a) (`thm:immse`):** Universal Euler–I-MMSE scaling identity.
Given any Pareto boundary `V(P, ε)` with supergradient `(μ̃, η)` at `(P, ε)`, and any
scaling curve `f(τ) = I(√τ H_c X^★; √τ H_c X^★ + Z_c)` satisfying `f(τ) ≤ V(τ P, ε / τ)`
for all `τ > 0`, `f(1) = V(P, ε)`, and I-MMSE derivative `f'(1) = MMSE / σ_c^2`,
we have `μ̃ P - η ε = MMSE / σ_c^2`. -/
theorem thm_immse_euler {V : ℝ → ℝ → ℝ} {P ε mu_tilde η σ_c2 MMSE : ℝ}
    (hV_sup : ∀ P' ε' : ℝ, 0 < P' → 0 < ε' →
      V P' ε' ≤ V P ε + mu_tilde * (P' - P) + η * (ε' - ε))
    (hP : 0 < P) (hε : 0 < ε)
    {f : ℝ → ℝ}
    (hf_le : ∀ τ : ℝ, 0 < τ → f τ ≤ V (τ * P) (ε / τ))
    (hf_eq : f 1 = V P ε)
    (hf_deriv : HasDerivAt f (MMSE / σ_c2) 1) :
    mu_tilde * P - η * ε = MMSE / σ_c2 := by
  let u : ℝ → ℝ := fun τ => V P ε + mu_tilde * (τ - 1) * P + η * (τ⁻¹ - 1) * ε
  have hu_deriv : HasDerivAt u (mu_tilde * P - η * ε) 1 := by
    have hd1 : HasDerivAt (fun τ : ℝ => mu_tilde * (τ - 1) * P) (mu_tilde * P) 1 := by
      have hsub : HasDerivAt (fun τ : ℝ => τ - 1) 1 1 := (hasDerivAt_id (1 : ℝ)).sub_const 1
      have hmul := (hsub.const_mul mu_tilde).mul_const P
      convert hmul using 1
      ring
    have hd2 : HasDerivAt (fun τ : ℝ => η * (τ⁻¹ - 1) * ε) (-(η * ε)) 1 := by
      have hinv : HasDerivAt (fun τ : ℝ => τ⁻¹ - 1) (-1) 1 := by
        simpa using (hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)).sub_const 1
      have hmul := (hinv.const_mul η).mul_const ε
      convert hmul using 1
      ring
    have hsum := ((hasDerivAt_const (1 : ℝ) (V P ε)).add hd1).add hd2
    convert hsum using 1
    ring
  -- g(τ) := u(τ) - f(τ) ≥ 0 on (0, ∞) and g(1) = 0, so 1 is a local minimum of g
  let g : ℝ → ℝ := fun τ => u τ - f τ
  have hg_min : IsLocalMin g 1 := by
    rw [IsLocalMin, IsMinFilter]
    filter_upwards [Ioi_mem_nhds zero_lt_one] with τ hτ
    have hτ' : 0 < τ := hτ
    have hg1 : g 1 = 0 := by
      dsimp only [g, u]
      rw [hf_eq]
      simp
    rw [hg1]
    have h1 := hf_le τ hτ'
    have h2 := hV_sup (τ * P) (ε / τ) (mul_pos hτ' hP) (div_pos hε hτ')
    have hu_eq : V P ε + mu_tilde * (τ * P - P) + η * (ε / τ - ε) = u τ := by
      dsimp only [u]
      rw [div_eq_mul_inv]
      ring
    rw [hu_eq] at h2
    dsimp only [g]
    linarith
  have hg_deriv : HasDerivAt g (mu_tilde * P - η * ε - MMSE / σ_c2) 1 := hu_deriv.sub hf_deriv
  have hzero : mu_tilde * P - η * ε - MMSE / σ_c2 = 0 := hg_min.hasDerivAt_eq_zero hg_deriv
  linarith

/-! ## Theorem 3(b): Exact Minimum-CRB Right Slope and Closed-Form Bounds -/

/-- Exact minimum-CRB right slope `b_{M,T} = (P - MMSE_0) / (ε_min * σ_c^2)`. -/
def slopeB (P ε_min σ_c2 MMSE_0 : ℝ) : ℝ :=
  (P - MMSE_0) / (ε_min * σ_c2)

/-- Equivalent Stiefel gradient form `b_{M,T} = σ_0^3 γ_{M,T} / (2 c T)` where
`ε_min = c M^2 T / P`, `σ_0 = √(P / M)`, and `γ_{M,T} = (2 / (M σ_0 σ_c^2)) (P - MMSE_0)`. -/
theorem slopeB_eq_gamma_form {M : ℕ} (hM : 1 ≤ M) {P c T σ_c2 MMSE_0 : ℝ}
    (hP : 0 < P) (hc : 0 < c) (hT : 0 < T) (hσ : 0 < σ_c2) :
    let σ₀ : ℝ := Real.sqrt (P / M)
    let ε_min : ℝ := c * (M : ℝ) ^ 2 * T / P
    let γ : ℝ := (2 / ((M : ℝ) * σ₀ * σ_c2)) * (P - MMSE_0)
    σ₀ ^ 3 * γ / (2 * c * T) = slopeB P ε_min σ_c2 MMSE_0 := by
  intro σ₀ ε_min γ
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hσ₀_pos : 0 < σ₀ := Real.sqrt_pos.mpr (div_pos hP hMpos)
  have hσ₀_sq : σ₀ ^ 2 = P / M := Real.sq_sqrt (div_pos hP hMpos).le
  have hσ₀_ne : σ₀ ≠ 0 := hσ₀_pos.ne'
  dsimp only [slopeB, ε_min, γ]
  have hcube : σ₀ ^ 3 = σ₀ * (P / M) := by rw [pow_succ', hσ₀_sq]
  rw [hcube]
  field_simp

/-- **Theorem 3(b) closed-form bounds:**
`P^2 / (ε_min * σ_c^2 * (P + M T σ_c^2)) ≤ b_{M,T} < P / (ε_min * σ_c^2)`
whenever `0 < MMSE_0 ≤ P σ_c^2 / (P / (M T) + σ_c^2)`. -/
theorem thm_immse_slope_bounds {M T : ℕ} (hM : 1 ≤ M) (hT : 1 ≤ T)
    {P ε_min σ_c2 MMSE_0 : ℝ}
    (hP : 0 < P) (hε : 0 < ε_min) (hσ : 0 < σ_c2)
    (hMMSE_pos : 0 < MMSE_0)
    (hMMSE_le : MMSE_0 ≤ P * σ_c2 / (P / ((M : ℝ) * (T : ℝ)) + σ_c2)) :
    P ^ 2 / (ε_min * σ_c2 * (P + (M : ℝ) * (T : ℝ) * σ_c2)) ≤ slopeB P ε_min σ_c2 MMSE_0 ∧
      slopeB P ε_min σ_c2 MMSE_0 < P / (ε_min * σ_c2) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hMT : 0 < (M : ℝ) * (T : ℝ) := mul_pos hMpos hTpos
  unfold slopeB
  constructor
  · have hrew : P * σ_c2 / (P / ((M : ℝ) * (T : ℝ)) + σ_c2) =
        P * (M : ℝ) * (T : ℝ) * σ_c2 / (P + (M : ℝ) * (T : ℝ) * σ_c2) := by
      have hden1 : P / ((M : ℝ) * (T : ℝ)) + σ_c2 ≠ 0 := by positivity
      have hden2 : P + (M : ℝ) * (T : ℝ) * σ_c2 ≠ 0 := by positivity
      field_simp
    rw [hrew] at hMMSE_le
    have hdiff : P - P * (M : ℝ) * (T : ℝ) * σ_c2 / (P + (M : ℝ) * (T : ℝ) * σ_c2) =
        P ^ 2 / (P + (M : ℝ) * (T : ℝ) * σ_c2) := by
      have hden2 : P + (M : ℝ) * (T : ℝ) * σ_c2 ≠ 0 := by positivity
      field_simp
      ring
    have hnum : P ^ 2 / (P + (M : ℝ) * (T : ℝ) * σ_c2) ≤ P - MMSE_0 := by linarith
    have hstep := div_le_div_of_nonneg_right hnum (mul_pos hε hσ).le
    rwa [div_div, mul_comm (P + (M : ℝ) * (T : ℝ) * σ_c2) (ε_min * σ_c2)] at hstep
  · exact div_lt_div_of_pos_right (by linarith) (mul_pos hε hσ)

/-- Exact right derivative `V'_{M,T,+}(ε_min) = b_{M,T}` from upper tangent bound and
arbitrarily tight lower slope sequences `b_{M,T} - η_k` (`η_k → 0`). -/
theorem thm_immse_right_slope {V : ℝ → ℝ} {ε_min b : ℝ}
    (hupper : ∀ δ : ℝ, 0 < δ → V (ε_min + δ) - V ε_min ≤ b * δ)
    (hlower : ∀ η > 0, ∀ᶠ δ : ℝ in 𝓝[>] 0, (b - η) * δ ≤ V (ε_min + δ) - V ε_min) :
    Tendsto (fun δ : ℝ => (V (ε_min + δ) - V ε_min) / δ) (𝓝[>] 0) (𝓝 b) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  have hev := hlower (η / 2) (by linarith)
  rw [Filter.Eventually, mem_nhdsWithin] at hev
  obtain ⟨U, hUopen, hU0, hUsub⟩ := hev
  obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp hUopen 0 hU0
  refine ⟨r, hrpos, fun δ hδpos hδdist => ?_⟩
  have hδgt : 0 < δ := hδpos
  have hmem : δ ∈ U ∩ Set.Ioi 0 := ⟨hrball hδdist, hδpos⟩
  have hlo : (b - η / 2) * δ ≤ V (ε_min + δ) - V ε_min := hUsub hmem
  have hhi : V (ε_min + δ) - V ε_min ≤ b * δ := hupper δ hδgt
  have hdiv_lo : b - η / 2 ≤ (V (ε_min + δ) - V ε_min) / δ := (le_div_iff₀ hδgt).mpr hlo
  have hdiv_hi : (V (ε_min + δ) - V ε_min) / δ ≤ b := (div_le_iff₀ hδgt).mpr hhi
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ## Theorem 3(c): CRB Excess `D(σ)`, Spectral Escape, and `√M` Rank-1 Dominance -/

/-- Exact CRB excess functional `D(σ) = c T ∑_{k=1}^M (σ_k^2 - σ_0^2)^2 / (σ_0^4 σ_k^2)`. -/
def crbExcess {M : ℕ} (c T σ₀ : ℝ) (σ : Fin M → ℝ) : ℝ :=
  c * T * ∑ k : Fin M, (σ k ^ 2 - σ₀ ^ 2) ^ 2 / (σ₀ ^ 4 * σ k ^ 2)

/-- `D(σ) ≥ 0`, and when `∑ σ_k^2 = M σ_0^2`, `D(σ) = c T ∑ (σ_k^{-2} - σ_0^{-2})`. -/
theorem crbExcess_eq_crb_diff {M : ℕ} {c T σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (σ : Fin M → ℝ) (hσ : ∀ k, 0 < σ k)
    (hpow : ∑ k : Fin M, σ k ^ 2 = (M : ℝ) * σ₀ ^ 2) :
    crbExcess c T σ₀ σ = c * T * ∑ k : Fin M, ((σ k ^ 2)⁻¹ - (σ₀ ^ 2)⁻¹) := by
  unfold crbExcess
  congr 1
  have hterm : ∀ k : Fin M,
      (σ k ^ 2 - σ₀ ^ 2) ^ 2 / (σ₀ ^ 4 * σ k ^ 2) =
        ((σ k ^ 2)⁻¹ - (σ₀ ^ 2)⁻¹) + (σ k ^ 2 - σ₀ ^ 2) / σ₀ ^ 4 := by
    intro k
    have h1 : σ k ≠ 0 := (hσ k).ne'
    have h2 : σ₀ ≠ 0 := hσ₀.ne'
    field_simp
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hpow, sub_self,
    zero_div, add_zero]

/-- Rank-1 spike vector `σ_{r1}(E) = (√(E - (M - 1) σ_0^2), σ_0, ..., σ_0)`. -/
def rank1Spike (M : ℕ) (σ₀ E : ℝ) : Fin M → ℝ :=
  fun k => if k.val = 0 then Real.sqrt (E - ((M : ℝ) - 1) * σ₀ ^ 2) else σ₀

/-- Isotropic spike vector `σ_{iso}(E) = (√(E / M), ..., √(E / M))`. -/
def isoSpike (M : ℕ) (E : ℝ) : Fin M → ℝ :=
  fun _ => Real.sqrt (E / M)

/-- **Theorem 3(c) (`thm:immse`, eq. `sqrtM`):** Exact `√M` rank-1 spike dominance.
Given any excess penalty `h(σ)` with asymptotic form
`h(σ) = (2 σ₀ / σ_c^2) ∑ σ_k + r(σ)` where `|r(σ)| ≤ C_1 + C_2 * log(1 + ‖σ‖_2^2)`
(as proved in Appendix A.2 for `g_0(σ) - g_0(σ_0 1) + b_{M,T} c T ∑ (σ_k^{-2} - σ_0^{-2})`):
- `lim_{E → ∞} √E * h(σ_{r1}(E)) / D(σ_{r1}(E)) = 2 σ₀^5 / (σ_c^2 c T)`;
- `lim_{E → ∞} √E * h(σ_{iso}(E)) / D(σ_{iso}(E)) = √M * (2 σ₀^5 / (σ_c^2 c T))`. -/
theorem thm_immse_sqrtM_dominance {M : ℕ} (hM : 1 ≤ M) {c T σ₀ σ_c2 : ℝ}
    (hc : 0 < c) (hT : 0 < T) (hσ₀ : 0 < σ₀) (hσ : 0 < σ_c2)
    (h_pen : (Fin M → ℝ) → ℝ)
    (hr1_asymp : Tendsto (fun E : ℝ =>
      (h_pen (rank1Spike M σ₀ E) - (2 * σ₀ / σ_c2) * Real.sqrt E) / Real.sqrt E) atTop (𝓝 0))
    (hiso_asymp : Tendsto (fun E : ℝ =>
      (h_pen (isoSpike M E) - (2 * σ₀ / σ_c2) * Real.sqrt ((M : ℝ) * E)) / Real.sqrt E) atTop (𝓝 0)) :
    Tendsto (fun E : ℝ => Real.sqrt E * h_pen (rank1Spike M σ₀ E) / crbExcess c T σ₀ (rank1Spike M σ₀ E))
      atTop (𝓝 (2 * σ₀ ^ 5 / (σ_c2 * c * T))) ∧
    Tendsto (fun E : ℝ => Real.sqrt E * h_pen (isoSpike M E) / crbExcess c T σ₀ (isoSpike M E))
      atTop (𝓝 (Real.sqrt M * (2 * σ₀ ^ 5 / (σ_c2 * c * T)))) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hKpos : 0 < c * T / σ₀ ^ 4 := by positivity
  -- Helper: D(rank1Spike M σ₀ E) / E → c T / σ₀^4
  have hD_r1 : Tendsto (fun E : ℝ => crbExcess c T σ₀ (rank1Spike M σ₀ E) / E)
      atTop (𝓝 (c * T / σ₀ ^ 4)) := by
    have hev : ∀ᶠ E : ℝ in atTop,
        crbExcess c T σ₀ (rank1Spike M σ₀ E) / E =
          (c * T / σ₀ ^ 4) * ((1 - (M : ℝ) * σ₀ ^ 2 / E) ^ 2 / (1 - ((M : ℝ) - 1) * σ₀ ^ 2 / E)) := by
      filter_upwards [eventually_gt_atTop (max 1 ((M : ℝ) * σ₀ ^ 2))] with E hE
      have hE0 : 0 < E := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hE.le)
      have hE_gt : (M : ℝ) * σ₀ ^ 2 < E := lt_of_le_of_lt (le_max_right _ _) hE
      have hdiff_pos : 0 < E - ((M : ℝ) - 1) * σ₀ ^ 2 := by nlinarith
      unfold crbExcess rank1Spike
      let i0 : Fin M := ⟨0, hM⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have herase : ∑ k ∈ Finset.univ.erase i0,
          ((if k.val = 0 then Real.sqrt (E - ((M : ℝ) - 1) * σ₀ ^ 2) else σ₀) ^ 2 - σ₀ ^ 2) ^ 2 /
            (σ₀ ^ 4 * (if k.val = 0 then Real.sqrt (E - ((M : ℝ) - 1) * σ₀ ^ 2) else σ₀) ^ 2) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hkne : k.val ≠ 0 := fun h0 => Finset.ne_of_mem_erase hk (Fin.ext h0)
        simp [hkne]
      rw [herase, add_zero]
      simp only [i0, ↓reduceIte, Real.sq_sqrt hdiff_pos.le]
      have hEne : E ≠ 0 := hE0.ne'
      have hσne : σ₀ ≠ 0 := hσ₀.ne'
      have hden_ne : E - ((M : ℝ) - 1) * σ₀ ^ 2 ≠ 0 := hdiff_pos.ne'
      have hden2_ne : 1 - ((M : ℝ) - 1) * σ₀ ^ 2 / E ≠ 0 := by
        rw [sub_ne_zero]; intro h1
        have : E = ((M : ℝ) - 1) * σ₀ ^ 2 := by field_simp at h1; linarith
        linarith
      field_simp
      ring
    rw [tendsto_congr' hev]
    have h1 : Tendsto (fun E : ℝ => 1 - (M : ℝ) * σ₀ ^ 2 / E) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (M : ℝ) * σ₀ ^ 2)).div_atTop tendsto_id)
    have h2 : Tendsto (fun E : ℝ => 1 - ((M : ℝ) - 1) * σ₀ ^ 2 / E) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := ((M : ℝ) - 1) * σ₀ ^ 2)).div_atTop tendsto_id)
    have hq := (h1.pow 2).div h2 one_ne_zero
    simpa using hq.const_mul (c * T / σ₀ ^ 4)
  -- Helper: D(isoSpike M E) / E → c T / σ₀^4
  have hD_iso : Tendsto (fun E : ℝ => crbExcess c T σ₀ (isoSpike M E) / E)
      atTop (𝓝 (c * T / σ₀ ^ 4)) := by
    have hev : ∀ᶠ E : ℝ in atTop,
        crbExcess c T σ₀ (isoSpike M E) / E =
          (c * T / σ₀ ^ 4) * (1 - (M : ℝ) * σ₀ ^ 2 / E) ^ 2 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with E hE
      unfold crbExcess isoSpike
      have hEM : 0 < E / (M : ℝ) := div_pos hE hMpos
      simp only [Real.sq_sqrt hEM.le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hEne : E ≠ 0 := hE.ne'
      have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
      have hσne : σ₀ ≠ 0 := hσ₀.ne'
      field_simp
    rw [tendsto_congr' hev]
    have h1 : Tendsto (fun E : ℝ => 1 - (M : ℝ) * σ₀ ^ 2 / E) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (M : ℝ) * σ₀ ^ 2)).div_atTop tendsto_id)
    simpa using (h1.pow 2).const_mul (c * T / σ₀ ^ 4)
  constructor
  · -- Rank-1 limit
    have hnum : Tendsto (fun E : ℝ => h_pen (rank1Spike M σ₀ E) / Real.sqrt E)
        atTop (𝓝 (2 * σ₀ / σ_c2)) := by
      have hev : ∀ᶠ E : ℝ in atTop,
          h_pen (rank1Spike M σ₀ E) / Real.sqrt E =
            (h_pen (rank1Spike M σ₀ E) - (2 * σ₀ / σ_c2) * Real.sqrt E) / Real.sqrt E +
              (2 * σ₀ / σ_c2) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with E hE
        have hsne : Real.sqrt E ≠ 0 := (Real.sqrt_pos.mpr hE).ne'
        field_simp
        ring
      rw [tendsto_congr' hev]
      simpa using hr1_asymp.add_const (2 * σ₀ / σ_c2)
    have hquot := hnum.div hD_r1 hKpos.ne'
    have hval : (2 * σ₀ / σ_c2) / (c * T / σ₀ ^ 4) = 2 * σ₀ ^ 5 / (σ_c2 * c * T) := by
      field_simp
    rw [hval] at hquot
    refine hquot.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with E hE
    have hsq : Real.sqrt E * Real.sqrt E = E := Real.mul_self_sqrt hE.le
    have hsne : Real.sqrt E ≠ 0 := (Real.sqrt_pos.mpr hE).ne'
    have hdiv : E / Real.sqrt E = Real.sqrt E := (div_eq_iff hsne).mpr hsq.symm
    simp only [Pi.div_apply]
    rw [div_div_div_eq]
    calc h_pen (rank1Spike M σ₀ E) * E / (Real.sqrt E * crbExcess c T σ₀ (rank1Spike M σ₀ E))
        = (E / Real.sqrt E) * h_pen (rank1Spike M σ₀ E) / crbExcess c T σ₀ (rank1Spike M σ₀ E) := by
          field_simp
      _ = Real.sqrt E * h_pen (rank1Spike M σ₀ E) / crbExcess c T σ₀ (rank1Spike M σ₀ E) := by
          rw [hdiv]
  · -- Isotropic limit
    have hnum : Tendsto (fun E : ℝ => h_pen (isoSpike M E) / Real.sqrt E)
        atTop (𝓝 (Real.sqrt M * (2 * σ₀ / σ_c2))) := by
      have hev : ∀ᶠ E : ℝ in atTop,
          h_pen (isoSpike M E) / Real.sqrt E =
            (h_pen (isoSpike M E) - (2 * σ₀ / σ_c2) * Real.sqrt ((M : ℝ) * E)) / Real.sqrt E +
              Real.sqrt M * (2 * σ₀ / σ_c2) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with E hE
        have hsne : Real.sqrt E ≠ 0 := (Real.sqrt_pos.mpr hE).ne'
        rw [Real.sqrt_mul hMpos.le]
        field_simp
        ring
      rw [tendsto_congr' hev]
      simpa using hiso_asymp.add_const (Real.sqrt M * (2 * σ₀ / σ_c2))
    have hquot := hnum.div hD_iso hKpos.ne'
    have hval : (Real.sqrt M * (2 * σ₀ / σ_c2)) / (c * T / σ₀ ^ 4) =
        Real.sqrt M * (2 * σ₀ ^ 5 / (σ_c2 * c * T)) := by
      field_simp
    rw [hval] at hquot
    refine hquot.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with E hE
    have hsq : Real.sqrt E * Real.sqrt E = E := Real.mul_self_sqrt hE.le
    have hsne : Real.sqrt E ≠ 0 := (Real.sqrt_pos.mpr hE).ne'
    have hdiv : E / Real.sqrt E = Real.sqrt E := (div_eq_iff hsne).mpr hsq.symm
    simp only [Pi.div_apply]
    rw [div_div_div_eq]
    calc h_pen (isoSpike M E) * E / (Real.sqrt E * crbExcess c T σ₀ (isoSpike M E))
        = (E / Real.sqrt E) * h_pen (isoSpike M E) / crbExcess c T σ₀ (isoSpike M E) := by
          field_simp
      _ = Real.sqrt E * h_pen (isoSpike M E) / crbExcess c T σ₀ (isoSpike M E) := by
          rw [hdiv]

/-- **Theorem 3(c) spectral escape:** If `m_L > 0` satisfies `m_L * D(σ) ≤ h(σ)` on
`{‖σ‖ ≤ L}` and `E[h(σ^★)] / δ → 0` as `δ → 0⁺`, then `E[D(σ^★) 1_{‖σ^★‖ ≤ L}] / δ → 0`. -/
theorem thm_immse_spectral_escape {m_L : ℝ} (hm : 0 < m_L)
    (eD_loc eH : ℝ → ℝ)
    (hnn : ∀ δ > 0, 0 ≤ eD_loc δ)
    (hle : ∀ δ > 0, m_L * eD_loc δ ≤ eH δ)
    (ho : Tendsto (fun δ : ℝ => eH δ / δ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun δ : ℝ => eD_loc δ / δ) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (by simpa using ho.const_mul m_L⁻¹)
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact div_nonneg (hnn δ hδ) (Set.mem_Ioi.mp hδ).le
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ' : 0 < δ := hδ
    have h1 : eD_loc δ ≤ m_L⁻¹ * eH δ := by
      rw [inv_mul_eq_div, le_div_iff₀ hm]
      linarith [hle δ hδ']
    calc eD_loc δ / δ ≤ (m_L⁻¹ * eH δ) / δ := div_le_div_of_nonneg_right h1 hδ'.le
      _ = m_L⁻¹ * (eH δ / δ) := by ring

/-! ## Proposition 1 (`prop:peak_nonempty`): Peak-Constrained Non-Emptiness & Strict `ω > 0` -/

/-- **Proposition 1 (`prop:peak_nonempty`, eq. `real_laplacian`):**
Exact real-Laplacian identity at the Stiefel sphere `X_0 = σ_0 V` and its strict positivity
whenever `MMSE_0 < MT / (MT / P + 1 / σ_c^2)` (strict Gaussian LMMSE gap for non-Gaussian `X_0`). -/
theorem prop_peak_nonempty_laplacian {M T : ℕ} (hM : 1 ≤ M) (hT : 1 ≤ T)
    {P σ_c2 MMSE_0 : ℝ} (hP : 0 < P) (hσ : 0 < σ_c2)
    (hMMSE_lt : MMSE_0 < ((M : ℝ) * (T : ℝ)) / (((M : ℝ) * (T : ℝ)) / P + 1 / σ_c2)) :
    let ω₀ : ℝ := (1 / σ_c2) * (1 - MMSE_0 / P)
    let lapΨ₀ : ℝ := 4 * (M : ℝ) * (T : ℝ) * ω₀ - (4 / σ_c2 ^ 2) * MMSE_0
    lapΨ₀ = (4 / σ_c2) * ((M : ℝ) * (T : ℝ) - (((M : ℝ) * (T : ℝ)) / P + 1 / σ_c2) * MMSE_0) ∧
      0 < lapΨ₀ := by
  intro ω₀ lapΨ₀
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hMT : 0 < (M : ℝ) * (T : ℝ) := mul_pos hMpos hTpos
  have hden : 0 < ((M : ℝ) * (T : ℝ)) / P + 1 / σ_c2 := by positivity
  have hid : lapΨ₀ = (4 / σ_c2) * ((M : ℝ) * (T : ℝ) - (((M : ℝ) * (T : ℝ)) / P + 1 / σ_c2) * MMSE_0) := by
    dsimp only [lapΨ₀, ω₀]
    field_simp
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have hprod : (((M : ℝ) * (T : ℝ)) / P + 1 / σ_c2) * MMSE_0 < (M : ℝ) * (T : ℝ) := by
    have := (lt_div_iff₀ hden).mp hMMSE_lt
    linarith
  exact mul_pos (by positivity) (by linarith)

/-- **Proposition 1 (`prop:peak_nonempty`, second part):** Strict `ω = σ_c^{-2} - μ̃ > 0`
even when the peak constraint renders the average-power constraint inactive (`μ̃ = 0`).
In particular, if `μ̃ ≥ 0`, `η > 0`, and `ω ≤ 0` would force `ε = ε_min` (contradicting
`ε > ε_min`), then `ω > 0`. -/
theorem prop_peak_strict_omega {σ_c2 mu_tilde ε ε_min : ℝ} (hσ : 0 < σ_c2) (hε : ε_min < ε)
    (hconc_forces_stiefel : 1 / σ_c2 - mu_tilde ≤ 0 → ε = ε_min) :
    0 < 1 / σ_c2 - mu_tilde := by
  by_contra hle
  push Not at hle
  exact hε.ne' (hconc_forces_stiefel hle)

end InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoff
