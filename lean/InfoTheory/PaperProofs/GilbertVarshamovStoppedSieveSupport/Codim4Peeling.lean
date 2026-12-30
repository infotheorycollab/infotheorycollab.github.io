import InfoTheory.PaperProofs.GilbertVarshamovStoppedSieveSupport.KrawtchoukPeeling
import InfoTheory.PaperProofs.GilbertVarshamovStoppedSieveSupport.PeelingDynamics
import InfoTheory.PaperProofs.GilbertVarshamovStoppedSieveSupport.AppReturns
import InfoTheory.PaperProofs.GilbertVarshamovStoppedSieveSupport.PlantedCircuit
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Codimension-4 Iterated Peeling Across All Distance Regimes (Theorem 3(b))

This module formalizes Theorem 3(b) (`thm:codim4`(b)) of
`paper/gilbert-varshamov-stopped-sieve/main.tex`:

- Perturbed peeling recurrence `sBar ρ₀ ε i` and existence of valid peeling parameters
  `(ρ₀, ε, η₀, δ₀)` for any `r ≥ 2` and `1 < β < β_r^*`;
- Deterministic iterated Krawtchouk–Jacobi hyperplane peeling on the good event
  `𝒢 = {|S(G)| ≤ s_max ∧ girth(S(G)) > d^⊥}`;
- General hit-set Chebyshev and truncated girth union bounds for any forbidden set
  `K ⊆ 𝔽_2^n` (covering both the Hamming ball `K = B_2(n, t)` and the balanced ball
  `K_± = K ∪ (1 + K)`);
- Theorem 3(b) (`codim4_peeling_interior_plotkin`, `codim4_peeling_sublinear`) for both
  standard `[n, k, t+1]_2` binary linear codes and balanced binary linear codes.
-/

open scoped BigOperators Classical
open Finset Filter Topology

namespace InfoTheory.PaperProofs.GilbertVarshamovStoppedSieve

noncomputable local instance instFintypeLinMapCodim4 (m n : ℕ) :
    Fintype ((Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) := by
  haveI : Finite ((Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  exact Fintype.ofFinite _

/-! ## Section 1: Perturbed Peeling Recurrence & Parameter Selection -/

/-- Perturbed peeling trajectory `s̄_0 = 1`, `s̄_{i+1} = s̄_i (φ(ρ₀ / s̄_i) + ε)`. -/
noncomputable def peelSBar (ρ₀ ε : ℝ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => peelSBar ρ₀ ε i * (phi (ρ₀ / peelSBar ρ₀ ε i) + ε)

/-- `phi` is strictly decreasing on `[0, 1]`. -/
lemma phi_strictAntiOn : StrictAntiOn phi (Set.Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  unfold phi
  have h1 : (x / 2) * (1 - x / 2) < (y / 2) * (1 - y / 2) := by
    nlinarith [hx.1, hx.2, hy.1, hy.2]
  have h2 : 0 ≤ (x / 2) * (1 - x / 2) := by nlinarith [hx.1, hx.2]
  have h3 := Real.sqrt_lt_sqrt h2 h1
  linarith

/-- `phi` is continuous on `ℝ`. -/
lemma continuous_phi : Continuous phi := by
  unfold phi
  fun_prop

/-- `peelT` is strictly increasing on `(0, 1)`. -/
lemma peelT_strictMonoOn : StrictMonoOn peelT (Set.Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  unfold peelT
  have hphi_x : 0 < phi x := by
    unfold phi
    have h1 : (x / 2) * (1 - x / 2) < 1 / 4 := by nlinarith [hx.1, hx.2]
    have h2 : Real.sqrt ((x / 2) * (1 - x / 2)) < Real.sqrt (1 / 4) :=
      Real.sqrt_lt_sqrt (by nlinarith [hx.1, hx.2]) h1
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h2
    linarith
  have hphi_y : 0 < phi y := by
    unfold phi
    have h1 : (y / 2) * (1 - y / 2) < 1 / 4 := by nlinarith [hy.1, hy.2]
    have h2 : Real.sqrt ((y / 2) * (1 - y / 2)) < Real.sqrt (1 / 4) :=
      Real.sqrt_lt_sqrt (by nlinarith [hy.1, hy.2]) h1
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h2
    linarith
  have hphi_lt : phi y < phi x := phi_strictAntiOn ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ hxy
  rw [div_lt_div_iff₀ hphi_x hphi_y]
  nlinarith [hx.1, hy.1]

/-- `peelT` is continuous at any `ρ ∈ (0, 1)`. -/
lemma continuousAt_peelT {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : ContinuousAt peelT ρ := by
  unfold peelT
  have hphi : phi ρ ≠ 0 := by
    unfold phi
    have h1 : (ρ / 2) * (1 - ρ / 2) < 1 / 4 := by nlinarith
    have h2 : Real.sqrt ((ρ / 2) * (1 - ρ / 2)) < 1 / 2 := by
      have := Real.sqrt_lt_sqrt (by nlinarith) h1
      rwa [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
    linarith
  exact continuousAt_id.div continuous_phi.continuousAt hphi

/-- Exact `ε = 0` trajectory satisfies `peelSBar ρ₀ 0 i = ρ₀ / peelT^[i] ρ₀` whenever
the iterates `peelT^[j] ρ₀` stay in `(0, 1)` for `j < i`. -/
lemma peelSBar_zero_eq {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∀ i : ℕ, (∀ j < i, 0 < peelT^[j] ρ₀ ∧ peelT^[j] ρ₀ < 1) →
      0 < peelT^[i] ρ₀ ∧ peelSBar ρ₀ 0 i = ρ₀ / peelT^[i] ρ₀ := by
  intro i
  induction i with
  | zero =>
    intro _; simp [peelSBar, div_self hρ₀.ne', hρ₀]
  | succ i ih =>
    intro hlt
    have hprev := ih (fun j hj => hlt j (Nat.lt_succ_of_lt hj))
    have hi := hlt i (Nat.lt_succ_self i)
    have hphi_pos : 0 < phi (peelT^[i] ρ₀) := by
      unfold phi
      have h1 : (peelT^[i] ρ₀ / 2) * (1 - peelT^[i] ρ₀ / 2) < 1 / 4 := by nlinarith [hi.1, hi.2]
      have h2 := Real.sqrt_lt_sqrt (by nlinarith [hi.1, hi.2]) h1
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h2
      linarith
    have hTi1_eq : peelT^[i + 1] ρ₀ = peelT (peelT^[i] ρ₀) := Function.iterate_succ_apply' peelT i ρ₀
    have hTi1_pos : 0 < peelT^[i + 1] ρ₀ := by
      rw [hTi1_eq]; exact div_pos hi.1 hphi_pos
    refine ⟨hTi1_pos, ?_⟩
    rw [peelSBar, hprev.2, add_zero]
    have hdiv : ρ₀ / (ρ₀ / peelT^[i] ρ₀) = peelT^[i] ρ₀ := by
      field_simp [hρ₀.ne', hi.1.ne']
    rw [hdiv, hTi1_eq, peelT]
    field_simp [hphi_pos.ne', hi.1.ne']

/-- Iterates of `peelT` on `ySeq k` climb back up: `peelT^[i] (ySeq k) = ySeq (k - i)` for `i ≤ k`. -/
lemma peelT_iterate_ySeq : ∀ i k : ℕ, i ≤ k → peelT^[i] (ySeq k) = ySeq (k - i) := by
  intro i
  induction i with
  | zero => intro k _; simp
  | succ i ih =>
    intro k hik
    rw [Function.iterate_succ_apply', ih k (by omega)]
    have hki : k - i = (k - (i + 1)) + 1 := by omega
    rw [hki, ySeq, peelT_peelTinv (ySeq_pos (k - (i + 1)))]

/-- For `r ≥ 2` and `1 < β < betaStar r`, there exist `ρ₀, ε, η₀, δ₀` satisfying the two
conditions in the proof of Theorem 3(b). -/
theorem exists_peeling_params (r : ℕ) (hr : 2 ≤ r) {β : ℝ} (hβ1 : 1 < β) (hβ : β < betaStar r) :
    ∃ ρ₀ ε η₀ δ₀ : ℝ,
      ySeq (r - 1) < ρ₀ ∧ ρ₀ < 1 ∧ 0 < ε ∧ ε < 1 / 4 ∧ 0 < η₀ ∧ 0 < δ₀ ∧
      ρ₀ * (1 + ε) < 1 ∧
      (1 + ε) * β * ρ₀ * (1 - Real.log ρ₀) < 1 - η₀ ∧
      (∀ i ≤ r - 2, ρ₀ < peelSBar ρ₀ ε i) ∧
      peelSBar ρ₀ ε (r - 1) < ρ₀ - δ₀ := by
  -- Step 1: `y_{r-1} ∈ (0, 1)` and `β * y_{r-1} * (1 - log y_{r-1}) < 1`.
  have hy_pos : 0 < ySeq (r - 1) := ySeq_pos (r - 1)
  have hy_lt1 : ySeq (r - 1) < 1 := by
    have hdec := ySeq_strictAnti (show 0 < r - 1 by omega)
    simpa [ySeq] using hdec
  have hden_pos : 0 < ySeq (r - 1) * (1 - Real.log (ySeq (r - 1))) := by
    have hlog_neg : Real.log (ySeq (r - 1)) < 0 := Real.log_neg hy_pos hy_lt1
    nlinarith
  have hβ_lt : β * (ySeq (r - 1) * (1 - Real.log (ySeq (r - 1)))) < 1 := by
    have h1 := mul_lt_mul_of_pos_right hβ hden_pos
    rwa [betaStar, one_div_mul_cancel hden_pos.ne'] at h1
  -- Step 2: Continuity of `peelT^[i]` at `ySeq (r - 1)` for `0 ≤ i ≤ r - 1`.
  have hcont_iter : ∀ i ≤ r - 1, ContinuousAt (peelT^[i]) (ySeq (r - 1)) := by
    intro i
    induction i with
    | zero => intro _; exact continuousAt_id
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hval : peelT^[i] (ySeq (r - 1)) = ySeq (r - 1 - i) :=
        peelT_iterate_ySeq i (r - 1) (by omega)
      have hpos : 0 < ySeq (r - 1 - i) := ySeq_pos _
      have hlt1 : ySeq (r - 1 - i) < 1 := by
        have := ySeq_strictAnti (show 0 < r - 1 - i by omega)
        simpa [ySeq] using this
      have hc : ContinuousAt peelT (peelT^[i] (ySeq (r - 1))) := by
        rw [hval]; exact continuousAt_peelT hpos hlt1
      rw [Function.iterate_succ']
      exact hc.comp hprev
  -- Step 3: Find `ρ₀ > ySeq (r - 1)` close enough that:
  --   (a) `ρ₀ < 1`, (b) `β * ρ₀ * (1 - log ρ₀) < 1`, (c) `peelT^[i] ρ₀ ∈ (0, 1)` for `0 ≤ i ≤ r - 2`.
  have hcont_f : ContinuousAt (fun x : ℝ => β * (x * (1 - Real.log x))) (ySeq (r - 1)) := by
    have hlog := Real.continuousAt_log hy_pos.ne'
    exact continuousAt_const.mul (continuousAt_id.mul (continuousAt_const.sub hlog))
  have hev_f : ∀ᶠ x in nhds (ySeq (r - 1)), β * (x * (1 - Real.log x)) < 1 :=
    hcont_f.eventually (gt_mem_nhds hβ_lt)
  have hev_lt1 : ∀ᶠ x in nhds (ySeq (r - 1)), x < 1 :=
    continuousAt_id.eventually (gt_mem_nhds hy_lt1)
  have hev_iter : ∀ᶠ x in nhds (ySeq (r - 1)), ∀ i ≤ r - 2, 0 < peelT^[i] x ∧ peelT^[i] x < 1 := by
    have hfin : ∀ i ∈ Finset.range (r - 1),
        ∀ᶠ x in nhds (ySeq (r - 1)), 0 < peelT^[i] x ∧ peelT^[i] x < 1 := fun i hi => by
      have hi' : i ≤ r - 2 := by rw [Finset.mem_range] at hi; omega
      have hval : peelT^[i] (ySeq (r - 1)) = ySeq (r - 1 - i) :=
        peelT_iterate_ySeq i (r - 1) (by omega)
      have hpos : 0 < ySeq (r - 1 - i) := ySeq_pos _
      have hlt1 : ySeq (r - 1 - i) < 1 := by
        have := ySeq_strictAnti (show 0 < r - 1 - i by omega)
        simpa [ySeq] using this
      have hc := hcont_iter i (by omega)
      exact (hc.eventually (lt_mem_nhds (by rwa [hval]))).and
        (hc.eventually (gt_mem_nhds (by rwa [hval])))
    have hall := (Filter.eventually_all_finset (Finset.range (r - 1))).mpr hfin
    filter_upwards [hall] with x hx i hi
    exact hx i (Finset.mem_range.mpr (by omega))
  have hev_all := (hev_f.and hev_lt1).and hev_iter
  rw [Metric.eventually_nhds_iff] at hev_all
  rcases hev_all with ⟨δ_nhds, hδ_nhds_pos, hδ_nhds⟩
  set ρ₀ : ℝ := ySeq (r - 1) + δ_nhds / 2
  have hρ₀_gt : ySeq (r - 1) < ρ₀ := by dsimp [ρ₀]; linarith
  have hρ₀_pos : 0 < ρ₀ := lt_trans hy_pos hρ₀_gt
  have hdist : dist ρ₀ (ySeq (r - 1)) < δ_nhds := by
    rw [Real.dist_eq, show ρ₀ - ySeq (r - 1) = δ_nhds / 2 by dsimp [ρ₀]; ring,
      abs_of_pos (by linarith)]
    linarith
  obtain ⟨⟨hβρ₀, hρ₀_lt1⟩, hiter_ρ₀⟩ := hδ_nhds hdist
  -- Step 4: Strict monotonicity of `peelT` gives `peelT^[i] ρ₀ > ySeq (r - 1 - i)` for all `i ≤ r - 1`,
  -- and in particular `peelT^[r - 1] ρ₀ > ySeq 0 = 1`!
  have hstrict_iter : ∀ i ≤ r - 1, ySeq (r - 1 - i) < peelT^[i] ρ₀ := by
    intro i
    induction i with
    | zero => intro _; simpa using hρ₀_gt
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hlt_y : ySeq (r - 1 - i) < 1 := by
        have := ySeq_strictAnti (show 0 < r - 1 - i by omega)
        simpa [ySeq] using this
      have hρ_i := hiter_ρ₀ i (by omega)
      have hstep : peelT (ySeq (r - 1 - i)) < peelT (peelT^[i] ρ₀) :=
        peelT_strictMonoOn ⟨ySeq_pos _, hlt_y⟩ hρ_i hprev
      have hlhs : peelT (ySeq (r - 1 - i)) = ySeq (r - 1 - (i + 1)) := by
        have hki : r - 1 - i = (r - 1 - (i + 1)) + 1 := by omega
        rw [hki, ySeq, peelT_peelTinv (ySeq_pos _)]
      rw [Function.iterate_succ_apply', ← hlhs]
      exact hstep
  have hTr1_gt1 : 1 < peelT^[r - 1] ρ₀ := by
    have := hstrict_iter (r - 1) le_rfl
    simpa [Nat.sub_self, ySeq] using this
  -- Step 5: At `ε = 0`, `peelSBar ρ₀ 0 i > ρ₀` for `i ≤ r - 2` and `peelSBar ρ₀ 0 (r - 1) < ρ₀`.
  have hSBar0 : ∀ i ≤ r - 1, 0 < peelT^[i] ρ₀ ∧ peelSBar ρ₀ 0 i = ρ₀ / peelT^[i] ρ₀ := fun i hi =>
    peelSBar_zero_eq hρ₀_pos i (fun j hj => hiter_ρ₀ j (by omega))
  have hSBar0_gt : ∀ i ≤ r - 2, ρ₀ < peelSBar ρ₀ 0 i := fun i hi => by
    rw [(hSBar0 i (by omega)).2]
    have hTi := hiter_ρ₀ i hi
    rw [lt_div_iff₀ hTi.1]; nlinarith
  have hSBar0_last : peelSBar ρ₀ 0 (r - 1) < ρ₀ := by
    rw [(hSBar0 (r - 1) le_rfl).2]
    rw [div_lt_iff₀ (by linarith : 0 < peelT^[r - 1] ρ₀)]; nlinarith
  -- Step 6: Continuity of `ε ↦ peelSBar ρ₀ ε i` at `ε = 0` for `i ≤ r - 1`.
  have hcont_SBar : ∀ i ≤ r - 1, ContinuousAt (fun ε => peelSBar ρ₀ ε i) 0 := by
    intro i
    induction i with
    | zero => intro _; simpa [peelSBar] using continuousAt_const
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hs_pos : 0 < peelSBar ρ₀ 0 i := lt_trans hρ₀_pos (hSBar0_gt i (by omega))
      have hdiv_cont : ContinuousAt (fun ε => ρ₀ / peelSBar ρ₀ ε i) 0 :=
        continuousAt_const.div hprev hs_pos.ne'
      have hphi_cont : ContinuousAt (fun ε => phi (ρ₀ / peelSBar ρ₀ ε i)) 0 :=
        continuous_phi.continuousAt.comp hdiv_cont
      exact hprev.mul (hphi_cont.add continuousAt_id)
  -- Step 7: Pick `ε ∈ (0, 1/4)` small enough for all conditions!
  have hev_eps_S : ∀ᶠ ε in nhds (0 : ℝ),
      (∀ i ≤ r - 2, ρ₀ < peelSBar ρ₀ ε i) ∧ peelSBar ρ₀ ε (r - 1) < ρ₀ := by
    have hfin : ∀ i ∈ Finset.range (r - 1), ∀ᶠ ε in nhds (0 : ℝ), ρ₀ < peelSBar ρ₀ ε i := fun i hi => by
      have hi' : i ≤ r - 2 := by rw [Finset.mem_range] at hi; omega
      exact (hcont_SBar i (by omega)).eventually (lt_mem_nhds (hSBar0_gt i hi'))
    have hall := (Filter.eventually_all_finset (Finset.range (r - 1))).mpr hfin
    have hlast := (hcont_SBar (r - 1) le_rfl).eventually (gt_mem_nhds hSBar0_last)
    filter_upwards [hall, hlast] with ε hε hεlast
    exact ⟨fun i hi => hε i (Finset.mem_range.mpr (by omega)), hεlast⟩
  have hev_eps_1 : ∀ᶠ ε in nhds (0 : ℝ), ρ₀ * (1 + ε) < 1 := by
    have hc : ContinuousAt (fun ε : ℝ => ρ₀ * (1 + ε)) 0 := by fun_prop
    exact hc.eventually (gt_mem_nhds (by simpa using hρ₀_lt1))
  have hev_eps_2 : ∀ᶠ ε in nhds (0 : ℝ), (1 + ε) * β * ρ₀ * (1 - Real.log ρ₀) < 1 := by
    have hc : ContinuousAt (fun ε : ℝ => (1 + ε) * β * ρ₀ * (1 - Real.log ρ₀)) 0 := by fun_prop
    refine hc.eventually (gt_mem_nhds ?_)
    simpa [mul_assoc] using hβρ₀
  have hev_eps := (hev_eps_S.and hev_eps_1).and hev_eps_2
  rw [Metric.eventually_nhds_iff] at hev_eps
  rcases hev_eps with ⟨δ_eps, hδ_eps_pos, hδ_eps⟩
  set ε : ℝ := min (1 / 8) (δ_eps / 2)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε_lt : ε < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hdist_eps : dist ε 0 < δ_eps := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  obtain ⟨⟨⟨hS_gt, hS_last⟩, hρ₀ε⟩, hβ₀_lt⟩ := hδ_eps hdist_eps
  set η₀ : ℝ := (1 - (1 + ε) * β * ρ₀ * (1 - Real.log ρ₀)) / 2
  set δ₀ : ℝ := (ρ₀ - peelSBar ρ₀ ε (r - 1)) / 2
  refine ⟨ρ₀, ε, η₀, δ₀, hρ₀_gt, hρ₀_lt1, hε_pos, hε_lt, by dsimp [η₀]; linarith,
    by dsimp [δ₀]; linarith, hρ₀ε, by dsimp [η₀]; linarith, hS_gt, by dsimp [δ₀]; linarith⟩

/-! ## Section 2: Deterministic Iterated Hyperplane Peeling -/

/-- Monotonicity of `u ↦ u * (phi (ρ₀ / u) + ε)` on `[ρ₀, ∞)` for `ρ₀ > 0`, `ε ≥ 0`. -/
lemma peel_step_mono {ρ₀ ε u₁ u₂ : ℝ} (hρ₀ : 0 < ρ₀) (hε : 0 ≤ ε)
    (hu₁ : ρ₀ ≤ u₁) (hu₁₂ : u₁ ≤ u₂) :
    u₁ * (phi (ρ₀ / u₁) + ε) ≤ u₂ * (phi (ρ₀ / u₂) + ε) := by
  have hu₁_pos : 0 < u₁ := lt_of_lt_of_le hρ₀ hu₁
  have hu₂_pos : 0 < u₂ := lt_of_lt_of_le hu₁_pos hu₁₂
  -- Rewrite `u * phi (ρ₀ / u) = u / 2 - √((ρ₀ / 2) * (u - ρ₀ / 2))`.
  have hrw : ∀ u : ℝ, ρ₀ ≤ u →
      u * (phi (ρ₀ / u) + ε) = (1 / 2 + ε) * u - Real.sqrt ((ρ₀ / 2) * (u - ρ₀ / 2)) := fun u hu => by
    have hu_pos : 0 < u := lt_of_lt_of_le hρ₀ hu
    unfold phi
    have hprod : u * Real.sqrt ((ρ₀ / u / 2) * (1 - ρ₀ / u / 2)) =
        Real.sqrt ((ρ₀ / 2) * (u - ρ₀ / 2)) := by
      calc u * Real.sqrt ((ρ₀ / u / 2) * (1 - ρ₀ / u / 2))
          = Real.sqrt (u ^ 2) * Real.sqrt ((ρ₀ / u / 2) * (1 - ρ₀ / u / 2)) := by rw [Real.sqrt_sq hu_pos.le]
        _ = Real.sqrt (u ^ 2 * ((ρ₀ / u / 2) * (1 - ρ₀ / u / 2))) := (Real.sqrt_mul (sq_nonneg u) _).symm
        _ = Real.sqrt ((ρ₀ / 2) * (u - ρ₀ / 2)) := by congr 1; field_simp [hu_pos.ne']
    linarith [show u * (1 / 2 - Real.sqrt ((ρ₀ / u / 2) * (1 - ρ₀ / u / 2)) + ε) =
      (1 / 2 + ε) * u - u * Real.sqrt ((ρ₀ / u / 2) * (1 - ρ₀ / u / 2)) by ring]
  rw [hrw u₁ hu₁, hrw u₂ (le_trans hu₁ hu₁₂)]
  -- Rationalize `√A₂ - √A₁ = (A₂ - A₁) / (√A₂ + √A₁)` where `√A_i ≥ ρ₀ / 2`.
  set A₁ : ℝ := (ρ₀ / 2) * (u₁ - ρ₀ / 2)
  set A₂ : ℝ := (ρ₀ / 2) * (u₂ - ρ₀ / 2)
  have hA₁_ge : (ρ₀ / 2) ^ 2 ≤ A₁ := by dsimp [A₁]; nlinarith
  have hA₂_ge : (ρ₀ / 2) ^ 2 ≤ A₂ := by dsimp [A₂]; nlinarith
  have hsq₁ : ρ₀ / 2 ≤ Real.sqrt A₁ := by
    calc ρ₀ / 2 = Real.sqrt ((ρ₀ / 2) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt A₁ := Real.sqrt_le_sqrt hA₁_ge
  have hsq₂ : ρ₀ / 2 ≤ Real.sqrt A₂ := by
    calc ρ₀ / 2 = Real.sqrt ((ρ₀ / 2) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt A₂ := Real.sqrt_le_sqrt hA₂_ge
  have hsum_pos : 0 < Real.sqrt A₂ + Real.sqrt A₁ := by linarith
  have hdiff_sq : (Real.sqrt A₂ - Real.sqrt A₁) * (Real.sqrt A₂ + Real.sqrt A₁) =
      (ρ₀ / 2) * (u₂ - u₁) := by
    have h1 : (Real.sqrt A₂) ^ 2 = A₂ := Real.sq_sqrt (by linarith [sq_nonneg (ρ₀ / 2)])
    have h2 : (Real.sqrt A₁) ^ 2 = A₁ := Real.sq_sqrt (by linarith [sq_nonneg (ρ₀ / 2)])
    dsimp [A₁, A₂] at h1 h2 ⊢; nlinarith
  have hdiff_le : Real.sqrt A₂ - Real.sqrt A₁ ≤ (1 / 2) * (u₂ - u₁) := by
    have h1 : (Real.sqrt A₂ - Real.sqrt A₁) * (Real.sqrt A₂ + Real.sqrt A₁) ≤
        ((1 / 2) * (u₂ - u₁)) * (Real.sqrt A₂ + Real.sqrt A₁) := by
      rw [hdiff_sq]; nlinarith
    exact le_of_mul_le_mul_right h1 hsum_pos
  nlinarith

set_option maxHeartbeats 800000 in
/-- Any linearly independent finite subset `S` of a `(k + 1)`-dimensional `𝔽_2`-subspace `W'`
is avoided by a `k`-dimensional subspace `W ≤ W'`. -/
lemma exists_avoiding_hyperplane_of_linearIndependent {m k : ℕ}
    (W' : Submodule (ZMod 2) (Fin m → ZMod 2))
    (hW' : Module.finrank (ZMod 2) W' = k + 1)
    (S : Finset (Fin m → ZMod 2))
    (hSW' : ∀ x ∈ S, x ∈ W')
    (hind : LinearIndependent (ZMod 2) (fun x : ↥S => x.1)) :
    ∃ W : Submodule (ZMod 2) (Fin m → ZMod 2),
      W ≤ W' ∧ Module.finrank (ZMod 2) W = k ∧ ∀ x ∈ S, x ∉ W := by
  -- Pull `S` into `W'`.
  let S' : Set W' := {w | w.1 ∈ S}
  have hind' : LinearIndependent (ZMod 2) (fun w : S' => (w : W')) := by
    have hinj : Function.Injective (fun w : S' => (⟨w.1.1, w.2⟩ : ↥S)) :=
      fun _ _ hab => Subtype.ext (Subtype.ext (congrArg (Subtype.val : ↥S → _) hab))
    have h1 : LinearIndependent (ZMod 2) (W'.subtype ∘ (fun w : S' => (w : W'))) :=
      hind.comp _ hinj
    exact LinearIndependent.of_comp W'.subtype h1
  -- Construct a nonzero linear functional `φ : W' →ₗ[ZMod 2] ZMod 2` taking value `1` on `S'`.
  have hex_φ : ∃ φ : W' →ₗ[ZMod 2] ZMod 2, φ ≠ 0 ∧ ∀ w ∈ S', φ w = 1 := by
    by_cases hSne : S'.Nonempty
    · let bas := Module.Basis.span hind'
      let f0 : Submodule.span (ZMod 2) (Set.range (fun w : S' => (w : W'))) →ₗ[ZMod 2] ZMod 2 :=
        bas.constr (ZMod 2) (fun _ => (1 : ZMod 2))
      obtain ⟨φ, hφ⟩ := f0.exists_extend
      have hφ1 : ∀ w ∈ S', φ w = 1 := fun w hw => by
        have hw_mem : w ∈ Submodule.span (ZMod 2) (Set.range (fun w : S' => (w : W'))) :=
          Submodule.subset_span ⟨⟨w, hw⟩, rfl⟩
        have h1 : φ w = f0 ⟨w, hw_mem⟩ := by
          have := LinearMap.congr_fun hφ ⟨w, hw_mem⟩; simpa using this
        have hbas : (⟨w, hw_mem⟩ : Submodule.span (ZMod 2) _) = bas ⟨w, hw⟩ :=
          (Module.Basis.span_apply hind' ⟨w, hw⟩).symm
        rw [h1, hbas]
        exact bas.constr_basis (ZMod 2) (fun _ => (1 : ZMod 2)) ⟨w, hw⟩
      rcases hSne with ⟨w₀, hw₀⟩
      refine ⟨φ, fun h0 => one_ne_zero ((hφ1 w₀ hw₀).symm.trans (by rw [h0]; rfl)), hφ1⟩
    · -- `S'` is empty; pick any nonzero vector `w₀ ∈ W'` (exists since `finrank W' = k + 1 ≥ 1`).
      have hW'_ne : ∃ w₀ : W', w₀ ≠ 0 := by
        by_contra hall; push Not at hall
        have hbot : (⊤ : Submodule (ZMod 2) W') = ⊥ := by
          ext w; simp [hall w]
        have : Module.finrank (ZMod 2) W' = 0 := by
          rw [← finrank_top (ZMod 2) W', hbot, finrank_bot]
        omega
      rcases hW'_ne with ⟨w₀, hw₀⟩
      have hind0 : LinearIndependent (ZMod 2) (fun _ : Unit => w₀) :=
        Fintype.linearIndependent_iff.mpr fun c hc u => by
          simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at hc
          exact (smul_eq_zero.mp hc).resolve_right hw₀
      let bas := Module.Basis.span hind0
      let f0 : Submodule.span (ZMod 2) (Set.range (fun _ : Unit => w₀)) →ₗ[ZMod 2] ZMod 2 :=
        bas.constr (ZMod 2) (fun _ => (1 : ZMod 2))
      obtain ⟨φ, hφ⟩ := f0.exists_extend
      have hφ0 : φ w₀ = 1 := by
        have hw_mem : w₀ ∈ Submodule.span (ZMod 2) (Set.range (fun _ : Unit => w₀)) :=
          Submodule.subset_span ⟨(), rfl⟩
        have h1 : φ w₀ = f0 ⟨w₀, hw_mem⟩ := by
          have := LinearMap.congr_fun hφ ⟨w₀, hw_mem⟩; simpa using this
        have hbas : (⟨w₀, hw_mem⟩ : Submodule.span (ZMod 2) _) = bas () :=
          (Module.Basis.span_apply hind0 ()).symm
        rw [h1, hbas]
        exact bas.constr_basis (ZMod 2) (fun _ => (1 : ZMod 2)) ()
      exact ⟨φ, fun h0 => one_ne_zero (hφ0.symm.trans (by rw [h0]; rfl)), fun w hw => absurd ⟨w, hw⟩ hSne⟩
  obtain ⟨φ, hφ_ne, hφ1⟩ := hex_φ
  -- `W := (LinearMap.ker φ).map W'.subtype` has `finrank = k` and avoids `S`.
  let W : Submodule (ZMod 2) (Fin m → ZMod 2) := (LinearMap.ker φ).map W'.subtype
  have hW_le : W ≤ W' := by
    rintro x ⟨w, _, rfl⟩; exact w.2
  have hsurj : Function.Surjective φ := by
    have hne_bot : LinearMap.range φ ≠ ⊥ := by
      intro hbot; apply hφ_ne; ext x
      have hx : φ x ∈ LinearMap.range φ := LinearMap.mem_range_self φ x
      rw [hbot, Submodule.mem_bot] at hx; exact hx
    have htop : LinearMap.range φ = ⊤ := by
      have h1 := Submodule.finrank_le (LinearMap.range φ)
      have h2 : Module.finrank (ZMod 2) (ZMod 2) = 1 := Module.finrank_self (ZMod 2)
      have hpos : 0 < Module.finrank (ZMod 2) (LinearMap.range φ) := by
        by_contra h0
        have h0' : Module.finrank (ZMod 2) (LinearMap.range φ) = 0 := by omega
        exact hne_bot (Submodule.finrank_eq_zero.mp h0')
      exact Submodule.eq_top_of_finrank_eq (by omega)
    exact LinearMap.range_eq_top.mp htop
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker φ) = k := by
    have h := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hW'] at h
    omega
  have hW_dim : Module.finrank (ZMod 2) W = k := by
    rw [← hker_dim]
    exact Submodule.finrank_map_subtype_eq W' (LinearMap.ker φ)
  refine ⟨W, hW_le, hW_dim, fun x hxS hxW => ?_⟩
  rcases hxW with ⟨w, hwker, hwx⟩
  have hwS' : w ∈ S' := by change w.1 ∈ S; rw [show w.1 = x from hwx]; exact hxS
  have h1 : φ w = 1 := hφ1 w hwS'
  have h0 : φ w = 0 := LinearMap.mem_ker.mp hwker
  exact one_ne_zero (h1.symm.trans h0)

/-- Any subspace `W'` of dimension `d + 1` admits a hyperplane `W ≤ W'` of dimension `d`. -/
lemma exists_hyperplane_of_finrank_succ {m d : ℕ}
    (W' : Submodule (ZMod 2) (Fin m → ZMod 2))
    (hW' : Module.finrank (ZMod 2) W' = d + 1) :
    ∃ W : Submodule (ZMod 2) (Fin m → ZMod 2), W ≤ W' ∧ Module.finrank (ZMod 2) W = d := by
  obtain ⟨W, hle, hdim, _⟩ := exists_avoiding_hyperplane_of_linearIndependent W' hW' ∅
    (by simp) (by simp [linearIndependent_empty_type])
  exact ⟨W, hle, hdim⟩

/-- Krawtchouk–Jacobi hyperplane peeling inside an arbitrary `d`-dimensional subspace `W'`. -/
lemma krawtchouk_peeling_subspace {m d : ℕ}
    (W' : Submodule (ZMod 2) (Fin m → ZMod 2))
    (hW' : Module.finrank (ZMod 2) W' = d)
    (S : Finset (Fin m → ZMod 2)) (p : ℕ)
    (hSW' : ∀ x ∈ S, x ∈ W')
    (hp1 : 1 ≤ p) (hp : 2 * p + 1 ≤ S.card)
    (hgirth : ∀ A ⊆ S, A.Nonempty → A.card ≤ 2 * p + 1 → ∑ x ∈ A, x ≠ 0) :
    ∃ W : Submodule (ZMod 2) (Fin m → ZMod 2),
      W ≤ W' ∧ Module.finrank (ZMod 2) W = d - 1 ∧
      ((S.filter (fun x => x ∈ W)).card : ℝ) ≤
        (S.card : ℝ) / 2 - (1 - 2 / Real.sqrt (p : ℝ)) * Real.sqrt ((p : ℝ) * ((S.card : ℝ) - (p : ℝ))) := by
  -- Transport `W'` to `Fin d → ZMod 2` via a finite basis.
  let e : W' ≃ₗ[ZMod 2] (Fin d → ZMod 2) := (Module.finBasisOfFinrankEq (ZMod 2) W' hW').equivFun
  let toFin : (Fin m → ZMod 2) → (Fin d → ZMod 2) := fun x =>
    if hx : x ∈ W' then e ⟨x, hx⟩ else 0
  let S_fin : Finset (Fin d → ZMod 2) := S.image toFin
  have hinj_S : Set.InjOn toFin (S : Set (Fin m → ZMod 2)) := by
    intro x hx y hy hxy
    simp only [toFin, dif_pos (hSW' x hx), dif_pos (hSW' y hy)] at hxy
    have := e.injective hxy
    exact congrArg Subtype.val this
  have hSfin_card : S_fin.card = S.card := Finset.card_image_of_injOn hinj_S
  have hgirth_fin : ∀ A ⊆ S_fin, A.Nonempty → A.card ≤ 2 * p + 1 → ∑ y ∈ A, y ≠ 0 := by
    intro A hAS hAne hAcard hsum0
    let A₀ : Finset (Fin m → ZMod 2) := S.filter (fun x => toFin x ∈ A)
    have hA₀_sub : A₀ ⊆ S := Finset.filter_subset _ _
    have hA₀_img : A₀.image toFin = A := by
      ext y; simp only [A₀, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨_, hxy⟩, rfl⟩; exact hxy
      · intro hy
        rcases Finset.mem_image.mp (hAS hy) with ⟨x, hxS, rfl⟩
        exact ⟨x, ⟨hxS, hy⟩, rfl⟩
    have hA₀_card : A₀.card = A.card := by
      rw [← hA₀_img, Finset.card_image_of_injOn (hinj_S.mono (by exact_mod_cast hA₀_sub))]
    have hA₀_ne : A₀.Nonempty := by
      rw [← Finset.card_pos, hA₀_card]; exact Finset.card_pos.mpr hAne
    have hsum_img : ∑ y ∈ A, y = e ⟨∑ x ∈ A₀, x, Submodule.sum_mem W' (fun x hx => hSW' x (hA₀_sub hx))⟩ := by
      rw [← hA₀_img, Finset.sum_image (hinj_S.mono (by exact_mod_cast hA₀_sub))]
      have hsub_sum : (⟨∑ x ∈ A₀, x, Submodule.sum_mem W' (fun x hx => hSW' x (hA₀_sub hx))⟩ : W') =
          ∑ x ∈ A₀.attach, (⟨x.1, hSW' x.1 (hA₀_sub x.2)⟩ : W') := by
        apply Subtype.ext; rw [Submodule.coe_sum, Finset.sum_attach A₀ (fun x => x)]
      rw [hsub_sum, map_sum, ← Finset.sum_attach A₀ toFin]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [toFin, dif_pos (hSW' x.1 (hA₀_sub x.2))]
    rw [hsum_img] at hsum0
    have h0 : (⟨∑ x ∈ A₀, x, Submodule.sum_mem W' (fun x hx => hSW' x (hA₀_sub hx))⟩ : W') = 0 :=
      e.injective (by simpa using hsum0)
    exact hgirth A₀ hA₀_sub hA₀_ne (by omega) (congrArg Subtype.val h0)
  -- Apply `krawtchouk_hyperplane_peeling` in `Fin d → ZMod 2`.
  obtain ⟨ψ, hψ_ne, hpeel⟩ := krawtchouk_hyperplane_peeling S_fin p (by omega) (by omega) hgirth_fin
  -- Define `φ : W' →ₗ[ZMod 2] ZMod 2` by `φ w = dotProduct ψ (e w)`.
  let dotLin : (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun v => dotProduct ψ v
      map_add' := fun u v => dotProduct_add ψ u v
      map_smul' := fun c v => by simp [dotProduct_smul] }
  let φ : W' →ₗ[ZMod 2] ZMod 2 := dotLin.comp e.toLinearMap
  have hφ_ne : φ ≠ 0 := by
    intro h0
    apply hψ_ne; funext i
    have h1 : φ (e.symm (Pi.single i (1 : ZMod 2))) = 0 := by rw [h0]; rfl
    simp only [φ, dotLin, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, LinearMap.coe_mk, AddHom.coe_mk,
      dotProduct_single, mul_one] at h1
    exact h1
  let W : Submodule (ZMod 2) (Fin m → ZMod 2) := (LinearMap.ker φ).map W'.subtype
  have hW_le : W ≤ W' := by rintro x ⟨w, _, rfl⟩; exact w.2
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have hd0' : d = 0 := by omega
    apply hψ_ne; funext i; exact Fin.elim0 (hd0' ▸ i)
  have hsurj : Function.Surjective φ := by
    have hne_bot : LinearMap.range φ ≠ ⊥ := by
      intro hbot; apply hφ_ne; ext x
      have hx : φ x ∈ LinearMap.range φ := LinearMap.mem_range_self φ x
      rw [hbot, Submodule.mem_bot] at hx; exact hx
    have htop : LinearMap.range φ = ⊤ := by
      have h1 := Submodule.finrank_le (LinearMap.range φ)
      have h2 : Module.finrank (ZMod 2) (ZMod 2) = 1 := Module.finrank_self (ZMod 2)
      have hpos : 0 < Module.finrank (ZMod 2) (LinearMap.range φ) := by
        by_contra h0
        exact hne_bot (Submodule.finrank_eq_zero.mp (by omega))
      exact Submodule.eq_top_of_finrank_eq (by omega)
    exact LinearMap.range_eq_top.mp htop
  have hW_dim : Module.finrank (ZMod 2) W = d - 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hW'] at h
    rw [Submodule.finrank_map_subtype_eq W' (LinearMap.ker φ)]
    omega
  -- Compare `(S.filter (· ∈ W)).card` with `(S_fin.filter (dotProduct ψ · = 0)).card`.
  have hcard_eq : (S.filter (fun x => x ∈ W)).card =
      (S_fin.filter (fun y => dotProduct ψ y = 0)).card := by
    have himg : (S.filter (fun x => x ∈ W)).image toFin =
        S_fin.filter (fun y => dotProduct ψ y = 0) := by
      ext y; simp only [Finset.mem_image, Finset.mem_filter, S_fin]
      constructor
      · rintro ⟨x, ⟨hxS, hxW⟩, rfl⟩
        refine ⟨⟨x, hxS, rfl⟩, ?_⟩
        rcases hxW with ⟨w, hwker, hwx⟩
        have hw_eq : w = ⟨x, hSW' x hxS⟩ := Subtype.ext hwx
        rw [hw_eq] at hwker
        simpa [toFin, dif_pos (hSW' x hxS), φ, dotLin] using LinearMap.mem_ker.mp hwker
      · rintro ⟨⟨x, hxS, rfl⟩, hdot⟩
        refine ⟨x, ⟨hxS, ?_⟩, rfl⟩
        refine ⟨⟨x, hSW' x hxS⟩, ?_, rfl⟩
        exact LinearMap.mem_ker.mpr (by simpa [toFin, dif_pos (hSW' x hxS), φ, dotLin] using hdot)
    rw [← himg, Finset.card_image_of_injOn (hinj_S.mono (by exact_mod_cast Finset.filter_subset _ _))]
  -- Combine `hpeel` with `krawtchouk_rayleigh_sqrt`.
  have hfloor_le : ((S_fin.filter (fun y => dotProduct ψ y = 0)).card : ℝ) ≤
      krawtchoukMinRoot S_fin.card p := by
    have h1 : ((S_fin.filter (fun y => dotProduct ψ y = 0)).card : ℝ) ≤
        (⌊krawtchoukMinRoot S_fin.card p⌋ : ℝ) := by exact_mod_cast hpeel
    exact le_trans h1 (Int.floor_le _)
  have hray := krawtchouk_rayleigh_sqrt S_fin.card p hp1 (by omega)
  rw [Nat.cast_sub (by omega : p ≤ S_fin.card)] at hray
  refine ⟨W, hW_le, hW_dim, ?_⟩
  rw [hcard_eq]
  calc ((S_fin.filter (fun y => dotProduct ψ y = 0)).card : ℝ)
      ≤ krawtchoukMinRoot S_fin.card p := hfloor_le
    _ ≤ (S_fin.card : ℝ) / 2 - (1 - 2 / Real.sqrt (p : ℝ)) *
          Real.sqrt ((p : ℝ) * ((S_fin.card : ℝ) - (p : ℝ))) := hray
    _ = (S.card : ℝ) / 2 - (1 - 2 / Real.sqrt (p : ℝ)) *
          Real.sqrt ((p : ℝ) * ((S.card : ℝ) - (p : ℝ))) := by rw [hSfin_card]

/-- **Deterministic Iterated Peeling Theorem:**
On the good event `|S| ≤ s_max` and `girth(S) > d_perp`, `r - 1` rounds of Krawtchouk–Jacobi
peeling followed by one avoiding hyperplane yield a `k`-dimensional subspace `W ⊂ 𝔽_2^{k+r}`
completely disjoint from `S`. -/
theorem deterministic_iterated_peeling {k r d_perp : ℕ} (hr : 2 ≤ r)
    (S : Finset (Fin (k + r) → ZMod 2))
    {s_max ρ₀ ε δ₀ : ℝ}
    (hs_max_pos : 0 < s_max) (hρ₀_pos : 0 < ρ₀) (hρ₀_lt1 : ρ₀ < 1)
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 4) (hδ₀_pos : 0 < δ₀)
    (hd_ge3 : 3 ≤ d_perp)
    (hd_floor : (d_perp : ℝ) ≤ ρ₀ * s_max ∧ ρ₀ * s_max - 1 < (d_perp : ℝ))
    (hS_card : (S.card : ℝ) ≤ s_max)
    (hgirth : ∀ A ⊆ S, A.Nonempty → A.card ≤ d_perp → ∑ x ∈ A, x ≠ 0)
    (hSBar_gt : ∀ i ≤ r - 2, ρ₀ < peelSBar ρ₀ ε i)
    (hSBar_last : peelSBar ρ₀ ε (r - 1) < ρ₀ - δ₀)
    (h1_smax : 1 / s_max < δ₀)
    (hpeel_approx : ∀ s : ℝ, (d_perp : ℝ) ≤ s → s ≤ s_max →
      let p : ℕ := (d_perp - 1) / 2
      s / 2 - (1 - 2 / Real.sqrt (p : ℝ)) * Real.sqrt ((p : ℝ) * (s - (p : ℝ))) ≤
        s * (phi ((d_perp : ℝ) / s) + ε / 2))
    (hphi_uc : ∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → |u - v| ≤ 1 / (d_perp : ℝ) →
      |phi u - phi v| ≤ ε / 2) :
    ∃ W : Submodule (ZMod 2) (Fin (k + r) → ZMod 2),
      Module.finrank (ZMod 2) W = k ∧ ∀ x ∈ S, x ∉ W := by
  set p : ℕ := (d_perp - 1) / 2
  have hp1 : 1 ≤ p := by dsimp [p]; omega
  have h2p1 : 2 * p + 1 ≤ d_perp := by dsimp [p]; omega
  -- Inductively construct `W_i` (`0 ≤ i ≤ r - 1`) with `finrank W_i = k + r - i` and
  -- either `|S ∩ W_i| < d_perp` or `|S ∩ W_i| / s_max ≤ peelSBar ρ₀ ε i`.
  have hstep : ∀ i ≤ r - 1,
      ∃ W_i : Submodule (ZMod 2) (Fin (k + r) → ZMod 2),
        Module.finrank (ZMod 2) W_i = k + r - i ∧
        ((S.filter (fun x => x ∈ W_i)).card < d_perp ∨
          ((S.filter (fun x => x ∈ W_i)).card : ℝ) / s_max ≤ peelSBar ρ₀ ε i) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨⊤, by rw [finrank_top, Module.finrank_pi, Fintype.card_fin]; omega, Or.inr ?_⟩
      have hle : ((S.filter (fun x => x ∈ (⊤ : Submodule (ZMod 2) (Fin (k + r) → ZMod 2)))).card : ℝ) ≤
          (S.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
      rw [peelSBar, div_le_one hs_max_pos]
      exact le_trans hle hS_card
    | succ i ih =>
      intro hi
      obtain ⟨W_i, hW_dim, hW_prop⟩ := ih (by omega)
      set S_i := S.filter (fun x => x ∈ W_i)
      by_cases hsmall : S_i.card < d_perp
      · -- Already `< d_perp`: pick any hyperplane `W_{i+1} ⊂ W_i`.
        have hdim_succ : Module.finrank (ZMod 2) W_i = (k + r - (i + 1)) + 1 := by omega
        obtain ⟨W_next, hle, hdim_next⟩ := exists_hyperplane_of_finrank_succ W_i hdim_succ
        refine ⟨W_next, hdim_next, Or.inl ?_⟩
        have hsub : S.filter (fun x => x ∈ W_next) ⊆ S_i := by
          intro x hx
          simp only [S_i, Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, hle hx.2⟩
        exact lt_of_le_of_lt (Finset.card_le_card hsub) hsmall
      · -- `|S_i| ≥ d_perp`: apply Krawtchouk–Jacobi peeling inside `W_i`.
        push_neg at hsmall
        have hSi_ub : (S_i.card : ℝ) ≤ s_max :=
          le_trans (by exact_mod_cast Finset.card_filter_le _ _) hS_card
        have hgirth_i : ∀ A ⊆ S_i, A.Nonempty → A.card ≤ 2 * p + 1 → ∑ x ∈ A, x ≠ 0 :=
          fun A hA hne hcard => hgirth A (Subset.trans hA (Finset.filter_subset _ _)) hne (by omega)
        obtain ⟨W_next, hle, hdim_next, hcard_next⟩ :=
          krawtchouk_peeling_subspace W_i hW_dim S_i p
            (fun x hx => (Finset.mem_filter.mp hx).2) hp1 (by omega) hgirth_i
        have hfilter_eq : S.filter (fun x => x ∈ W_next) = S_i.filter (fun x => x ∈ W_next) := by
          ext x; simp only [S_i, Finset.mem_filter]
          exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, hle h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
        rw [← hfilter_eq] at hcard_next
        have hdim_eq : k + r - i - 1 = k + r - (i + 1) := by omega
        rw [hdim_eq] at hdim_next
        have hpeel1 := hpeel_approx (S_i.card : ℝ) (by exact_mod_cast hsmall) hSi_ub
        have hcard_le1 : ((S.filter (fun x => x ∈ W_next)).card : ℝ) ≤
            (S_i.card : ℝ) * (phi ((d_perp : ℝ) / (S_i.card : ℝ)) + ε / 2) :=
          le_trans hcard_next hpeel1
        by_cases heq : S_i.card = d_perp
        · -- `|S_i| = d_perp`: `phi(1) = 0` immediately gives `|S_{i+1}| ≤ (ε/2) d_perp < d_perp`.
          refine ⟨W_next, hdim_next, Or.inl ?_⟩
          have hd_pos : (0 : ℝ) < (d_perp : ℝ) := by positivity
          have hphi1 : phi 1 = 0 := by
            unfold phi; norm_num
            have h4 : Real.sqrt 4 = 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            rw [h4]; norm_num
          rw [heq, div_self hd_pos.ne', hphi1, zero_add] at hcard_le1
          have hlt_real : ((S.filter (fun x => x ∈ W_next)).card : ℝ) < (d_perp : ℝ) := by nlinarith
          exact_mod_cast hlt_real
        · -- `|S_i| > d_perp`: since `|S_i|` is an integer and `d_perp > ρ₀ s_max - 1`, `|S_i| ≥ ρ₀ s_max`.
          have hSi_gt : d_perp + 1 ≤ S_i.card := by omega
          have hSi_ge_ρs : ρ₀ * s_max ≤ (S_i.card : ℝ) := by
            have h1 : (d_perp : ℝ) + 1 ≤ (S_i.card : ℝ) := by exact_mod_cast hSi_gt
            linarith [hd_floor.2]
          have hSi_pos : (0 : ℝ) < (S_i.card : ℝ) := by exact_mod_cast (by omega : 0 < S_i.card)
          set u : ℝ := (S_i.card : ℝ) / s_max
          have hu_ge : ρ₀ ≤ u := (le_div_iff₀ hs_max_pos).mpr hSi_ge_ρs
          have hu_pos : 0 < u := lt_of_lt_of_le hρ₀_pos hu_ge
          have hv1_mem : 0 ≤ (d_perp : ℝ) / (S_i.card : ℝ) ∧ (d_perp : ℝ) / (S_i.card : ℝ) ≤ 1 :=
            ⟨by positivity, (div_le_one hSi_pos).mpr (by exact_mod_cast hsmall)⟩
          have hv2_mem : 0 ≤ ρ₀ / u ∧ ρ₀ / u ≤ 1 :=
            ⟨by positivity, (div_le_one hu_pos).mpr hu_ge⟩
          have hdiff_le : |(d_perp : ℝ) / (S_i.card : ℝ) - ρ₀ / u| ≤ 1 / (d_perp : ℝ) := by
            have hρu : ρ₀ / u = (ρ₀ * s_max) / (S_i.card : ℝ) := by
              dsimp [u]; field_simp [hs_max_pos.ne', hSi_pos.ne']
            rw [hρu, ← sub_div, abs_div, abs_of_pos hSi_pos, abs_of_nonpos (by linarith [hd_floor.1])]
            rw [neg_sub]
            have hnum : ρ₀ * s_max - (d_perp : ℝ) ≤ 1 := by linarith [hd_floor.2]
            calc (ρ₀ * s_max - (d_perp : ℝ)) / (S_i.card : ℝ)
                ≤ 1 / (S_i.card : ℝ) := div_le_div_of_nonneg_right hnum hSi_pos.le
              _ ≤ 1 / (d_perp : ℝ) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hsmall)
          have hphi_diff := hphi_uc _ _ hv1_mem.1 hv1_mem.2 hv2_mem.1 hv2_mem.2 hdiff_le
          have hphi_le : phi ((d_perp : ℝ) / (S_i.card : ℝ)) ≤ phi (ρ₀ / u) + ε / 2 := by
            linarith [(abs_le.mp hphi_diff).2]
          have hnext_le : ((S.filter (fun x => x ∈ W_next)).card : ℝ) / s_max ≤ u * (phi (ρ₀ / u) + ε) := by
            rw [div_le_iff₀ hs_max_pos]
            calc ((S.filter (fun x => x ∈ W_next)).card : ℝ)
                ≤ (S_i.card : ℝ) * (phi ((d_perp : ℝ) / (S_i.card : ℝ)) + ε / 2) := hcard_le1
              _ ≤ (S_i.card : ℝ) * (phi (ρ₀ / u) + ε) :=
                  mul_le_mul_of_nonneg_left (by linarith) hSi_pos.le
              _ = u * (phi (ρ₀ / u) + ε) * s_max := by
                  dsimp [u]; field_simp [hs_max_pos.ne']
          have hu_le_sbar : u ≤ peelSBar ρ₀ ε i := by
            rcases hW_prop with hlt | hle_s
            · exact absurd hlt (by omega)
            · exact hle_s
          refine ⟨W_next, hdim_next, Or.inr ?_⟩
          rw [peelSBar]
          exact le_trans hnext_le (peel_step_mono hρ₀_pos hε_pos.le hu_ge hu_le_sbar)
  -- At `i = r - 1`, `|S_{r-1}| < d_perp` ALWAYS holds!
  obtain ⟨W_last, hW_last_dim, hW_last_prop⟩ := hstep (r - 1) le_rfl
  set S_last := S.filter (fun x => x ∈ W_last)
  have hS_last_lt : S_last.card < d_perp := by
    rcases hW_last_prop with hlt | hle
    · exact hlt
    · have h1 : (S_last.card : ℝ) / s_max < (d_perp : ℝ) / s_max := by
        calc (S_last.card : ℝ) / s_max ≤ peelSBar ρ₀ ε (r - 1) := hle
          _ < ρ₀ - δ₀ := hSBar_last
          _ < ρ₀ - 1 / s_max := by linarith
          _ = (ρ₀ * s_max - 1) / s_max := by field_simp [hs_max_pos.ne']
          _ < (d_perp : ℝ) / s_max := div_lt_div_of_pos_right hd_floor.2 hs_max_pos
      have h2 : (S_last.card : ℝ) < (d_perp : ℝ) := (div_lt_div_iff_of_pos_right hs_max_pos).mp h1
      exact_mod_cast h2
  -- Therefore `S_last` is linearly independent inside `W_last` (which has dimension `k + 1`).
  have hS_last_ind : LinearIndependent (ZMod 2) (fun x : ↥S_last => x.1) := by
    by_contra hdep
    have h0S : (0 : Fin (k + r) → ZMod 2) ∉ S_last := fun h0 =>
      hgirth {0} (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp h0).1)
        (Finset.singleton_nonempty 0) (by rw [Finset.card_singleton]; omega) (by simp)
    obtain ⟨C, hCS, hCcirc⟩ := exists_circuit_of_not_linearIndependent S_last h0S hdep
    have hCsub : C ⊆ S := Subset.trans hCS (Finset.filter_subset _ _)
    have hCne : C.Nonempty := Finset.card_pos.mp (by have := hCcirc.1; omega)
    have hCcard : C.card ≤ d_perp := le_trans (Finset.card_le_card hCS) hS_last_lt.le
    exact hgirth C hCsub hCne hCcard hCcirc.2.2.1
  have hdim_last : Module.finrank (ZMod 2) W_last = k + 1 := by omega
  obtain ⟨W, hW_le, hW_dim, hW_avoid⟩ :=
    exists_avoiding_hyperplane_of_linearIndependent W_last hdim_last S_last
      (fun x hx => (Finset.mem_filter.mp hx).2) hS_last_ind
  refine ⟨W, hW_dim, fun x hxS hxW => ?_⟩
  exact hW_avoid x (Finset.mem_filter.mpr ⟨hxS, hW_le hxW⟩) hxW

/-! ## Section 3: General Hit-Set Chebyshev & Truncated Girth Union Bound -/

/-- The hit set `S_K(G) = {x ∈ 𝔽_2^m \ {0} : G x ∈ K}` for an arbitrary forbidden set `K ⊆ 𝔽_2^n`. -/
noncomputable def binHitsOf {m n : ℕ} (K : Finset (Fin n → ZMod 2))
    (G : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) : Finset (Fin m → ZMod 2) :=
  Finset.univ.filter (fun x : Fin m → ZMod 2 => x ≠ 0 ∧ G x ∈ K)

/-- For any `x ≠ 0` in `𝔽_2^m`, `Pr[G x ∈ K] = |K| / 2^n`. -/
lemma prob_eval_mem_set {m n : ℕ} (K : Finset (Fin n → ZMod 2))
    {x : Fin m → ZMod 2} (hx : x ≠ 0) :
    ((Finset.univ.filter (fun G : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) => G x ∈ K)).card : ℝ) /
      (Fintype.card ((Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) : ℝ) =
      (K.card : ℝ) / (2 : ℝ) ^ n := by
  let ev : ((Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    LinearMap.applyₗ x
  have hsurj : Function.Surjective ev := by
    intro y
    have hind : LinearIndependent (ZMod 2) (fun _ : Unit => x) :=
      Fintype.linearIndependent_iff.mpr fun c hc u => by
        simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at hc
        exact (smul_eq_zero.mp hc).resolve_right hx
    let bas := Module.Basis.span hind
    let f0 : Submodule.span (ZMod 2) (Set.range (fun _ : Unit => x)) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
      bas.constr (ZMod 2) (fun _ => y)
    obtain ⟨G, hG⟩ := f0.exists_extend
    refine ⟨G, ?_⟩
    have hx_mem : x ∈ Submodule.span (ZMod 2) (Set.range (fun _ : Unit => x)) :=
      Submodule.subset_span ⟨(), rfl⟩
    have h1 : G x = f0 ⟨x, hx_mem⟩ := by
      have := LinearMap.congr_fun hG ⟨x, hx_mem⟩
      simpa using this
    rw [show ev G = G x from rfl, h1]
    have hbas : (⟨x, hx_mem⟩ : Submodule.span (ZMod 2) _) = bas () :=
      (Module.Basis.span_apply hind ()).symm
    rw [hbas]
    exact bas.constr_basis (ZMod 2) (fun _ => y) ()
  haveI : Fintype (LinearMap.ker ev) := Fintype.ofFinite _
  have hfib : ∀ y : Fin n → ZMod 2,
      (Finset.univ.filter (fun G => ev G = y)).card = Fintype.card (LinearMap.ker ev) := fun y => by
    rcases hsurj y with ⟨G₀, rfl⟩
    refine Finset.card_bij (fun G hG => (⟨G - G₀, by
        rw [LinearMap.mem_ker, map_sub, (Finset.mem_filter.mp hG).2, sub_self]⟩ : LinearMap.ker ev))
      (fun _ _ => Finset.mem_univ _)
      (fun G₁ _ G₂ _ h => sub_left_inj.mp (congrArg Subtype.val h))
      (fun ⟨H, hH⟩ _ => ⟨H + G₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp [map_add, LinearMap.mem_ker.mp hH]⟩, by ext; simp⟩)
  have htot : Fintype.card ((Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) =
      Fintype.card (Fin n → ZMod 2) * Fintype.card (LinearMap.ker ev) := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := ev) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hfilt : (Finset.univ.filter (fun G => ev G ∈ K)).card =
      K.card * Fintype.card (LinearMap.ker ev) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := ev) (s := Finset.univ.filter (fun G => ev G ∈ K))
      (t := K) (fun G hG => (Finset.mem_filter.mp hG).2)]
    have hcongr : ∀ y ∈ K,
        (Finset.filter (fun a => ev a = y) (Finset.filter (fun G => ev G ∈ K) Finset.univ)).card =
        (Finset.univ.filter (fun G => ev G = y)).card := fun y hy => by
      congr 1; ext G; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hy, h⟩⟩
    rw [Finset.sum_congr rfl hcongr]
    simp_rw [hfib, Finset.sum_const, smul_eq_mul]
  have hker_pos : (0 : ℝ) < (Fintype.card (LinearMap.ker ev) : ℝ) := by positivity
  have hcard_fn : (Fintype.card (Fin n → ZMod 2) : ℝ) = (2 : ℝ) ^ n := by
    simp [ZMod.card]
  change ((Finset.univ.filter (fun G => ev G ∈ K)).card : ℝ) / _ = _
  rw [hfilt, htot]; push_cast; rw [hcard_fn]
  field_simp [hker_pos.ne']

/-- For any two distinct nonzero vectors `x ≠ y` in `𝔽_2^m`, `Pr[G x ∈ K ∧ G y ∈ K] = (|K| / 2^n)^2`. -/
lemma prob_eval_pair_mem_set {m n : ℕ} (K : Finset (Fin n → ZMod 2))
    {x y : Fin m → ZMod 2} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    ((Finset.univ.filter (fun G : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) =>
        G x ∈ K ∧ G y ∈ K)).card : ℝ) /
      (Fintype.card ((Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) : ℝ) =
      ((K.card : ℝ) / (2 : ℝ) ^ n) ^ 2 := by
  let ev : ((Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) →ₗ[ZMod 2]
      ((Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
    (LinearMap.applyₗ x).prod (LinearMap.applyₗ y)
  have hlin : LinearIndependent (ZMod 2) (fun b : Bool => if b then x else y) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : c true • x + c false • y = 0 := by simpa [Fintype.sum_bool] using hc
    have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases hz2 (c true) with h1 | h1 <;> rcases hz2 (c false) with h2 | h2
    · intro b; cases b <;> assumption
    · rw [h1, h2, zero_smul, one_smul, zero_add] at h0; exact absurd h0 hy
    · rw [h1, h2, one_smul, zero_smul, add_zero] at h0; exact absurd h0 hx
    · rw [h1, h2, one_smul, one_smul] at h0
      have : x = y := by
        have hadd := congrArg (· + y) h0
        simp only [add_assoc, zero_add] at hadd
        have hyy : y + y = 0 := by
          funext i; have := CharTwo.add_self_eq_zero (y i); simpa using this
        rwa [hyy, add_zero] at hadd
      exact absurd this hxy
  have hsurj : Function.Surjective ev := by
    rintro ⟨u, v⟩
    let bas := Module.Basis.span hlin
    let f0 := bas.constr (ZMod 2) (fun b : Bool => if b then u else v)
    obtain ⟨G, hG⟩ := f0.exists_extend
    refine ⟨G, Prod.ext ?_ ?_⟩
    · have hx_mem : x ∈ Submodule.span (ZMod 2) (Set.range (fun b : Bool => if b then x else y)) :=
        Submodule.subset_span ⟨true, rfl⟩
      have h1 : G x = f0 ⟨x, hx_mem⟩ := by
        have := LinearMap.congr_fun hG ⟨x, hx_mem⟩; simpa using this
      have hbas : (⟨x, hx_mem⟩ : Submodule.span (ZMod 2) _) = bas true :=
        (Module.Basis.span_apply hlin true).symm
      rw [show (ev G).1 = G x from rfl, h1, hbas]
      exact bas.constr_basis (ZMod 2) (fun b : Bool => if b then u else v) true
    · have hy_mem : y ∈ Submodule.span (ZMod 2) (Set.range (fun b : Bool => if b then x else y)) :=
        Submodule.subset_span ⟨false, rfl⟩
      have h1 : G y = f0 ⟨y, hy_mem⟩ := by
        have := LinearMap.congr_fun hG ⟨y, hy_mem⟩; simpa using this
      have hbas : (⟨y, hy_mem⟩ : Submodule.span (ZMod 2) _) = bas false :=
        (Module.Basis.span_apply hlin false).symm
      rw [show (ev G).2 = G y from rfl, h1, hbas]
      exact bas.constr_basis (ZMod 2) (fun b : Bool => if b then u else v) false
  haveI : Fintype (LinearMap.ker ev) := Fintype.ofFinite _
  have hfib : ∀ p : (Fin n → ZMod 2) × (Fin n → ZMod 2),
      (Finset.univ.filter (fun G => ev G = p)).card = Fintype.card (LinearMap.ker ev) := fun p => by
    rcases hsurj p with ⟨G₀, rfl⟩
    refine Finset.card_bij (fun G hG => (⟨G - G₀, by
        rw [LinearMap.mem_ker, map_sub, (Finset.mem_filter.mp hG).2, sub_self]⟩ : LinearMap.ker ev))
      (fun _ _ => Finset.mem_univ _)
      (fun G₁ _ G₂ _ h => sub_left_inj.mp (congrArg Subtype.val h))
      (fun ⟨H, hH⟩ _ => ⟨H + G₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp [map_add, LinearMap.mem_ker.mp hH]⟩, by ext; simp⟩)
  have htot : Fintype.card ((Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) =
      Fintype.card ((Fin n → ZMod 2) × (Fin n → ZMod 2)) * Fintype.card (LinearMap.ker ev) := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := ev) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hfilt : (Finset.univ.filter (fun G => ev G ∈ K ×ˢ K)).card =
      (K ×ˢ K).card * Fintype.card (LinearMap.ker ev) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := ev) (s := Finset.univ.filter (fun G => ev G ∈ K ×ˢ K))
      (t := K ×ˢ K) (fun G hG => (Finset.mem_filter.mp hG).2)]
    have hcongr : ∀ p ∈ K ×ˢ K,
        (Finset.filter (fun a => ev a = p) (Finset.filter (fun G => ev G ∈ K ×ˢ K) Finset.univ)).card =
        (Finset.univ.filter (fun G => ev G = p)).card := fun p hp => by
      congr 1; ext G; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hp, h⟩⟩
    rw [Finset.sum_congr rfl hcongr]
    simp_rw [hfib, Finset.sum_const, smul_eq_mul]
  have hfilt_eq : (Finset.univ.filter (fun G : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) =>
      G x ∈ K ∧ G y ∈ K)) = Finset.univ.filter (fun G => ev G ∈ K ×ˢ K) := by
    ext G; simp [ev, Finset.mem_product]
  have hker_pos : (0 : ℝ) < (Fintype.card (LinearMap.ker ev) : ℝ) := by positivity
  have hcard_fn : (Fintype.card ((Fin n → ZMod 2) × (Fin n → ZMod 2)) : ℝ) = ((2 : ℝ) ^ n) ^ 2 := by
    simp [ZMod.card, sq]
  rw [hfilt_eq, hfilt, htot, Finset.card_product]; push_cast; rw [hcard_fn]
  field_simp [hker_pos.ne']

set_option maxHeartbeats 800000 in
/-- **General Chebyshev upper-tail bound for `|binHitsOf K G|`:**
For any `K ⊆ 𝔽_2^n`, `λ = (2^m - 1) |K| / 2^n > 0`, and `ε > 0`,
`Pr[|binHitsOf K G| > (1 + ε) λ] ≤ 1 / (ε^2 λ)`. -/
theorem general_hits_chebyshev {m n : ℕ} (K : Finset (Fin n → ZMod 2))
    {ε : ℝ} (hε : 0 < ε)
    (hlam_pos : 0 < ((2 : ℝ) ^ m - 1) * ((K.card : ℝ) / (2 : ℝ) ^ n)) :
    let lam : ℝ := ((2 : ℝ) ^ m - 1) * ((K.card : ℝ) / (2 : ℝ) ^ n)
    ((Finset.univ.filter (fun G : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) =>
        (1 + ε) * lam < ((binHitsOf K G).card : ℝ))).card : ℝ) /
      (Fintype.card ((Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) : ℝ) ≤
      1 / (ε ^ 2 * lam) := by
  intro lam
  set a : ℝ := (K.card : ℝ) / (2 : ℝ) ^ n
  set N : ℝ := (Fintype.card ((Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) : ℝ)
  have hN_pos : 0 < N := by positivity
  set NZ : Finset (Fin m → ZMod 2) := Finset.univ.erase 0
  have hNZ_card : (NZ.card : ℝ) = (2 : ℝ) ^ m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_pi_const, ZMod.card]
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
    rw [Nat.cast_sub h1]; simp
  -- First moment `E[|S_K(G)|] = lam`.
  have hE1 : (∑ G : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2), ((binHitsOf K G).card : ℝ)) / N = lam := by
    have hcard : ∀ G, ((binHitsOf K G).card : ℝ) = ∑ x ∈ NZ, if G x ∈ K then (1 : ℝ) else 0 := fun G => by
      rw [binHitsOf, Finset.card_filter]; push_cast
      rw [← Finset.sum_subset (Finset.subset_univ NZ)]
      · refine Finset.sum_congr rfl fun x hx => ?_
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
        simp [hx0]
      · intro x _ hx; simp [NZ] at hx; simp [hx]
    simp_rw [hcard]
    rw [Finset.sum_comm, Finset.sum_div]
    have hterm : ∀ x ∈ NZ,
        (∑ G : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2), (if G x ∈ K then (1 : ℝ) else 0)) / N = a := fun x hx => by
      have hcf : (∑ G : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2), (if G x ∈ K then (1 : ℝ) else 0)) =
          ((Finset.univ.filter (fun G : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) => G x ∈ K)).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]; simp
      rw [hcf]; exact prob_eval_mem_set K (Finset.mem_erase.mp hx).1
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hNZ_card]
  -- Second moment `E[|S_K(G)|^2] = lam + (2^m - 1)(2^m - 2) a^2 ≤ lam + lam^2`.
  have hE2 : (∑ G : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2), ((binHitsOf K G).card : ℝ) ^ 2) / N ≤
      lam + lam ^ 2 := by
    have hcard : ∀ G, ((binHitsOf K G).card : ℝ) ^ 2 =
        ∑ x ∈ NZ, ∑ y ∈ NZ, if G x ∈ K ∧ G y ∈ K then (1 : ℝ) else 0 := fun G => by
      have h1 : ((binHitsOf K G).card : ℝ) = ∑ x ∈ NZ, if G x ∈ K then (1 : ℝ) else 0 := by
        rw [binHitsOf, Finset.card_filter]; push_cast
        rw [← Finset.sum_subset (Finset.subset_univ NZ)]
        · refine Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_erase.mp hx).1]
        · intro x _ hx; simp [NZ] at hx; simp [hx]
      rw [h1, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp_all
    simp_rw [hcard]
    rw [Finset.sum_comm, Finset.sum_div]
    have hinner : ∀ x ∈ NZ,
        (∑ G : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2),
          ∑ y ∈ NZ, if G x ∈ K ∧ G y ∈ K then (1 : ℝ) else 0) / N ≤ a + a * lam := fun x hx => by
      rw [Finset.sum_comm, Finset.sum_div]
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      rw [← Finset.add_sum_erase _ _ hx]
      have hdiag : (∑ G : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2),
          if G x ∈ K ∧ G x ∈ K then (1 : ℝ) else 0) / N = a := by
        have hcf : (∑ G : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2),
            if G x ∈ K ∧ G x ∈ K then (1 : ℝ) else 0) =
            ((Finset.univ.filter (fun G : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) => G x ∈ K)).card : ℝ) := by
          rw [Finset.card_filter, Nat.cast_sum]; simp
        rw [hcf]; exact prob_eval_mem_set K hx0
      have hoff : ∀ y ∈ NZ.erase x,
          (∑ G : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2),
            if G x ∈ K ∧ G y ∈ K then (1 : ℝ) else 0) / N = a ^ 2 := fun y hy => by
        have hcf : (∑ G : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2),
            if G x ∈ K ∧ G y ∈ K then (1 : ℝ) else 0) =
            ((Finset.univ.filter (fun G : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) => G x ∈ K ∧ G y ∈ K)).card : ℝ) := by
          rw [Finset.card_filter, Nat.cast_sum]; simp
        rw [hcf]
        exact prob_eval_pair_mem_set K hx0 (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
          (Finset.mem_erase.mp hy).1.symm
      rw [hdiag, Finset.sum_congr rfl hoff, Finset.sum_const, nsmul_eq_mul]
      have hcard_er : ((NZ.erase x).card : ℝ) ≤ (NZ.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.erase_subset x NZ)
      have ha_nn : 0 ≤ a := by positivity
      calc a + ((NZ.erase x).card : ℝ) * a ^ 2
          ≤ a + (NZ.card : ℝ) * a ^ 2 := by nlinarith [sq_nonneg a]
        _ = a + a * lam := by rw [hNZ_card]; dsimp [lam, a]; ring
    calc ∑ x ∈ NZ, (∑ G : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2),
            ∑ y ∈ NZ, if G x ∈ K ∧ G y ∈ K then (1 : ℝ) else 0) / N
        ≤ ∑ _x ∈ NZ, (a + a * lam) := Finset.sum_le_sum fun x hx => hinner x hx
      _ = (NZ.card : ℝ) * (a + a * lam) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = lam + lam ^ 2 := by rw [hNZ_card]; dsimp [lam, a]; ring
  -- Markov on `(|S_K(G)| - lam)^2`.
  have hvar : (∑ G : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2),
      (((binHitsOf K G).card : ℝ) - lam) ^ 2) / N ≤ lam := by
    have hexp : ∀ G : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2), (((binHitsOf K G).card : ℝ) - lam) ^ 2 =
        ((binHitsOf K G).card : ℝ) ^ 2 - 2 * lam * ((binHitsOf K G).card : ℝ) + lam ^ 2 := fun G => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [add_div, sub_div, mul_div_assoc, mul_div_cancel_left₀ _ hN_pos.ne', hE1]
    linarith
  set E := Finset.univ.filter (fun G : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) =>
      (1 + ε) * lam < ((binHitsOf K G).card : ℝ))
  have hmarkov : (ε * lam) ^ 2 * (E.card : ℝ) ≤
      ∑ G : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2), (((binHitsOf K G).card : ℝ) - lam) ^ 2 := by
    calc (ε * lam) ^ 2 * (E.card : ℝ)
        = ∑ _G ∈ E, (ε * lam) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ G ∈ E, (((binHitsOf K G).card : ℝ) - lam) ^ 2 := Finset.sum_le_sum fun G hG => by
          have hgt := (Finset.mem_filter.mp hG).2
          have hsub : ε * lam ≤ ((binHitsOf K G).card : ℝ) - lam := by linarith
          nlinarith [mul_pos hε hlam_pos]
      _ ≤ ∑ G ∈ Finset.univ, (((binHitsOf K G).card : ℝ) - lam) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
  have hdenom_pos : 0 < (ε * lam) ^ 2 := by positivity
  rw [div_le_div_iff₀ hN_pos (by positivity : 0 < ε ^ 2 * lam)]
  have h1 : (ε * lam) ^ 2 * ((E.card : ℝ) / N) ≤ lam := by
    calc (ε * lam) ^ 2 * ((E.card : ℝ) / N)
        = ((ε * lam) ^ 2 * (E.card : ℝ)) / N := by ring
      _ ≤ (∑ G, (((binHitsOf K G).card : ℝ) - lam) ^ 2) / N := div_le_div_of_nonneg_right hmarkov hN_pos.le
      _ ≤ lam := hvar
  have h2 : (E.card : ℝ) / N ≤ lam / (ε * lam) ^ 2 := (le_div_iff₀' hdenom_pos).mpr h1
  have h3 : lam / (ε * lam) ^ 2 = 1 / (ε ^ 2 * lam) := by
    field_simp [hε.ne', hlam_pos.ne']
  rw [h3] at h2
  exact (div_le_div_iff₀ hN_pos (by positivity : 0 < ε ^ 2 * lam)).mp h2

/-- For any binary circuit `C` of size `j + 1` (`j ≥ 1`) and any nonempty `K ⊆ 𝔽_2^n`,
`Pr[C ⊆ binHitsOf K G] = (|K| / 2^n)^j * subsetReturnProb K j`. -/
lemma general_prob_circuit_subset_hits {m n j : ℕ} (hj : 1 ≤ j) (K : Finset (Fin n → ZMod 2))
    (hK : K.Nonempty) (C : Finset (Fin m → ZMod 2))
    (hC : IsBinCircuit C) (hCcard : C.card = j + 1) :
    ((Finset.univ.filter (fun G : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) =>
        C ⊆ binHitsOf K G)).card : ℝ) /
      (Fintype.card ((Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) : ℝ) =
      ((K.card : ℝ) / (2 : ℝ) ^ n) ^ j * subsetReturnProb K j := by
  have hCne : C.Nonempty := Finset.card_pos.mp (by omega : 0 < C.card)
  rcases hCne with ⟨c₀, hc₀⟩
  set C' : Finset (Fin m → ZMod 2) := C.erase c₀
  have hC'card : C'.card = j := by rw [Finset.card_erase_of_mem hc₀, hCcard]; omega
  have hC'_ind : LinearIndependent (ZMod 2) (fun x : ↥C' => x.1) := hC.2.2.2 c₀ hc₀
  have hc₀_sum : c₀ = ∑ x ∈ C', x := by
    have h := hC.2.2.1
    rw [← Finset.add_sum_erase C (fun x => x) hc₀] at h
    have hadd := congrArg (· + c₀) h
    simp only [zero_add] at hadd
    have hc₀0 : c₀ + c₀ = 0 := by
      funext i; have := CharTwo.add_self_eq_zero (c₀ i); simpa using this
    rw [add_comm c₀ (∑ x ∈ C', x), add_assoc, hc₀0, add_zero] at hadd
    exact hadd.symm
  have hC_nz : ∀ x ∈ C, x ≠ 0 := fun x hx h0 => hC.2.1 (h0 ▸ hx)
  -- Define evaluation map `ev : (𝔽_2^m →ₗ 𝔽_2^n) →ₗ (C' → 𝔽_2^n)`.
  let ev : ((Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) →ₗ[ZMod 2] (↥C' → (Fin n → ZMod 2)) :=
    { toFun := fun G x => G x.1
      map_add' := fun G₁ G₂ => by funext x; simp
      map_smul' := fun c G => by funext x; simp }
  have hsurj : Function.Surjective ev := by
    intro U
    let bas := Module.Basis.span hC'_ind
    let f0 := bas.constr (ZMod 2) U
    obtain ⟨G, hG⟩ := f0.exists_extend
    refine ⟨G, ?_⟩
    funext x
    have hx_mem : x.1 ∈ Submodule.span (ZMod 2) (Set.range (fun y : ↥C' => y.1)) :=
      Submodule.subset_span ⟨x, rfl⟩
    have h1 : G x.1 = f0 ⟨x.1, hx_mem⟩ := by
      have := LinearMap.congr_fun hG ⟨x.1, hx_mem⟩; simpa using this
    have hbas : (⟨x.1, hx_mem⟩ : Submodule.span (ZMod 2) _) = bas x :=
      (Module.Basis.span_apply hC'_ind x).symm
    change G x.1 = U x
    rw [h1, hbas]
    exact bas.constr_basis (ZMod 2) U x
  have hfib : ∀ U : ↥C' → (Fin n → ZMod 2),
      (Finset.univ.filter (fun G => ev G = U)).card = Fintype.card (LinearMap.ker ev) := fun U => by
    rcases hsurj U with ⟨G₀, rfl⟩
    refine Finset.card_bij (fun G hG => (⟨G - G₀, by
        rw [LinearMap.mem_ker, map_sub, (Finset.mem_filter.mp hG).2, sub_self]⟩ : LinearMap.ker ev))
      (fun _ _ => Finset.mem_univ _)
      (fun G₁ _ G₂ _ h => sub_left_inj.mp (congrArg Subtype.val h))
      (fun ⟨H, hH⟩ _ => ⟨H + G₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp [map_add, LinearMap.mem_ker.mp hH]⟩, by ext; simp⟩)
  have htot : Fintype.card ((Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) =
      Fintype.card (↥C' → (Fin n → ZMod 2)) * Fintype.card (LinearMap.ker ev) := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := ev) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  let Good : Finset (↥C' → (Fin n → ZMod 2)) :=
    Finset.univ.filter (fun U => (∀ x : ↥C', U x ∈ K) ∧ (∑ x : ↥C', U x) ∈ K)
  have hiff : ∀ G : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2),
      C ⊆ binHitsOf K G ↔ ev G ∈ Good := fun G => by
    simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and, ev, LinearMap.coe_mk, AddHom.coe_mk]
    have hGc₀ : G c₀ = ∑ x : ↥C', G x.1 := by
      rw [hc₀_sum, map_sum, ← Finset.sum_attach C' (fun x => G x), ← Finset.univ_eq_attach]
    constructor
    · intro hsub
      refine ⟨fun x => ?_, ?_⟩
      · exact (Finset.mem_filter.mp (hsub (Finset.mem_of_mem_erase x.2))).2.2
      · rw [← hGc₀]; exact (Finset.mem_filter.mp (hsub hc₀)).2.2
    · rintro ⟨hall, hsum⟩ x hxC
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC_nz x hxC, ?_⟩
      by_cases hxc : x = c₀
      · rw [hxc, hGc₀]; exact hsum
      · exact hall ⟨x, Finset.mem_erase.mpr ⟨hxc, hxC⟩⟩
  have hfilt : (Finset.univ.filter (fun G => C ⊆ binHitsOf K G)).card =
      Good.card * Fintype.card (LinearMap.ker ev) := by
    have heq : Finset.univ.filter (fun G => C ⊆ binHitsOf K G) =
        Finset.univ.filter (fun G => ev G ∈ Good) := by ext G; simp [hiff]
    rw [heq, Finset.card_eq_sum_card_fiberwise (f := ev) (s := Finset.univ.filter (fun G => ev G ∈ Good))
      (t := Good) (fun G hG => (Finset.mem_filter.mp hG).2)]
    have hcongr : ∀ U ∈ Good,
        (Finset.filter (fun a => ev a = U) (Finset.filter (fun G => ev G ∈ Good) Finset.univ)).card =
        (Finset.univ.filter (fun G => ev G = U)).card := fun U hU => by
      congr 1; ext G; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hU, h⟩⟩
    rw [Finset.sum_congr rfl hcongr]
    simp_rw [hfib, Finset.sum_const, smul_eq_mul]
  -- Biject `Good` with `Finset.univ.filter (fun U : Fin j → ↥K => (∑ i, (U i).1) ∈ K)`.
  let eC : Fin j ≃ ↥C' := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hC'card])).symm
  have hGood_card : Good.card =
      (Finset.univ.filter (fun U : Fin j → ↥K => (∑ i : Fin j, (U i).1) ∈ K)).card := by
    refine Finset.card_bij (fun U hU i => ⟨U (eC i), (Finset.mem_filter.mp hU).2.1 (eC i)⟩)
      (fun U hU => by
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        have hsum : ∑ i : Fin j, U (eC i) = ∑ x : ↥C', U x := Equiv.sum_comp eC U
        simpa [hsum] using (Finset.mem_filter.mp hU).2.2)
      (fun U₁ _ U₂ _ h => by
        funext x
        have := congrArg Subtype.val (congrFun h (eC.symm x))
        simpa using this)
      (fun V hV => by
        refine ⟨fun x => (V (eC.symm x)).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x => (V _).2, ?_⟩, ?_⟩
        · have hsum : ∑ x : ↥C', (V (eC.symm x)).1 = ∑ i : Fin j, (V i).1 := by
            rw [← Equiv.sum_comp eC]; refine Finset.sum_congr rfl fun i _ => by simp
          rw [hsum]; exact (Finset.mem_filter.mp hV).2
        · funext i; ext; simp)
  have hker_pos : (0 : ℝ) < (Fintype.card (LinearMap.ker ev) : ℝ) := by positivity
  have hK_pos : (0 : ℝ) < (K.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hK
  have hcard_dom : (Fintype.card (↥C' → (Fin n → ZMod 2)) : ℝ) = ((2 : ℝ) ^ n) ^ j := by
    rw [Fintype.card_fun, Fintype.card_coe, hC'card, Fintype.card_pi_const, ZMod.card]
    push_cast; rfl
  rw [hfilt, htot, hGood_card, subsetReturnProb]
  push_cast
  rw [hcard_dom, mul_div_mul_right _ _ hker_pos.ne', div_pow, div_mul_div_comm,
    mul_comm ((K.card : ℝ) ^ j), mul_div_mul_right _ _ (pow_ne_zero j hK_pos.ne')]

/-- **General truncated girth union bound:**
For any nonempty `K ⊆ 𝔽_2^n` and `d_cut : ℕ`, the probability that `binHitsOf K G` contains a
nonempty zero-sum subset of size `≤ d_cut` is at most
`∑_{j=2}^{d_cut - 1} (λ^j / (j+1)!) * subsetReturnProb K j`, where `λ = (2^m - 1) |K| / 2^n`.
(Notice `0 ∉ binHitsOf K G`, so every circuit in `binHitsOf K G` has cardinality `≥ 3`, i.e. `j ≥ 2`.) -/
theorem general_girth_union_bound {m n : ℕ} (K : Finset (Fin n → ZMod 2)) (hK : K.Nonempty)
    (d_cut : ℕ) :
    let lam : ℝ := ((2 : ℝ) ^ m - 1) * ((K.card : ℝ) / (2 : ℝ) ^ n)
    ((Finset.univ.filter (fun G : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) =>
        ∃ A ⊆ binHitsOf K G, A.Nonempty ∧ A.card ≤ d_cut ∧ ∑ x ∈ A, x = 0)).card : ℝ) /
      (Fintype.card ((Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) : ℝ) ≤
      ∑ j ∈ Finset.Ico 2 d_cut, lam ^ j / ((j + 1).factorial : ℝ) * subsetReturnProb K j := by
  intro lam
  set N : ℝ := (Fintype.card ((Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) : ℝ)
  have hN_pos : 0 < N := by positivity
  -- Every nonempty zero-sum subset `A ⊆ binHitsOf K G` of size `≤ d_cut` contains a minimal
  -- nonempty zero-sum subset (i.e. a circuit `C ⊆ binHitsOf K G`) of size `3 ≤ |C| ≤ d_cut`.
  have hsub_circ :
      Finset.univ.filter (fun G : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) =>
        ∃ A ⊆ binHitsOf K G, A.Nonempty ∧ A.card ≤ d_cut ∧ ∑ x ∈ A, x = 0) ⊆
      (Finset.Ico 2 d_cut).biUnion (fun j =>
        (Finset.univ.filter (fun C : Finset (Fin m → ZMod 2) => IsBinCircuit C ∧ C.card = j + 1)).biUnion
          (fun C => Finset.univ.filter (fun G => C ⊆ binHitsOf K G))) := by
    intro G hG
    rcases (Finset.mem_filter.mp hG).2 with ⟨A, hAsub, hAne, hAcard, hAsum⟩
    -- Take a minimal-cardinality nonempty zero-sum subset `C ⊆ A`.
    have hC_ex : ∃ C ⊆ A, IsBinCircuit C := by
      have hdep : ¬ LinearIndependent (ZMod 2) (fun x : ↥A => x.1) := by
        intro hind
        have hlin := (Fintype.linearIndependent_iff.mp hind) (fun _ => (1 : ZMod 2)) (by
          simp only [one_smul]; rw [Finset.univ_eq_attach, Finset.sum_attach A (fun x => x)]; exact hAsum)
        rcases hAne with ⟨a, ha⟩
        exact one_ne_zero (hlin ⟨a, ha⟩)
      have h0A : (0 : Fin m → ZMod 2) ∉ A := fun h0 => (Finset.mem_filter.mp (hAsub h0)).2.1 rfl
      exact exists_circuit_of_not_linearIndependent A h0A hdep
    rcases hC_ex with ⟨C, hCA, hCcirc⟩
    have hCsub : C ⊆ binHitsOf K G := Subset.trans hCA hAsub
    have hC_ge3 : 3 ≤ C.card := hCcirc.1
    have hC_le : C.card ≤ d_cut := le_trans (Finset.card_le_card hCA) hAcard
    rw [Finset.mem_biUnion]
    refine ⟨C.card - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCcirc, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCsub⟩⟩
  calc ((Finset.univ.filter (fun G : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) =>
          ∃ A ⊆ binHitsOf K G, A.Nonempty ∧ A.card ≤ d_cut ∧ ∑ x ∈ A, x = 0)).card : ℝ) / N
      ≤ (((Finset.Ico 2 d_cut).biUnion (fun j =>
          (Finset.univ.filter (fun C : Finset (Fin m → ZMod 2) => IsBinCircuit C ∧ C.card = j + 1)).biUnion
            (fun C => Finset.univ.filter (fun G => C ⊆ binHitsOf K G)))).card : ℝ) / N :=
        div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub_circ) hN_pos.le
    _ ≤ (∑ j ∈ Finset.Ico 2 d_cut,
          ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin m → ZMod 2) => IsBinCircuit C ∧ C.card = j + 1),
            ((Finset.univ.filter (fun G => C ⊆ binHitsOf K G)).card : ℝ)) / N := by
        apply div_le_div_of_nonneg_right _ hN_pos.le
        have h1 : (((Finset.Ico 2 d_cut).biUnion (fun j =>
            (Finset.univ.filter (fun C : Finset (Fin m → ZMod 2) => IsBinCircuit C ∧ C.card = j + 1)).biUnion
              (fun C => Finset.univ.filter (fun G : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) => C ⊆ binHitsOf K G)))).card : ℝ) ≤
            ∑ j ∈ Finset.Ico 2 d_cut,
              (((Finset.univ.filter (fun C : Finset (Fin m → ZMod 2) => IsBinCircuit C ∧ C.card = j + 1)).biUnion
                (fun C => Finset.univ.filter (fun G : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) => C ⊆ binHitsOf K G))).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
        refine le_trans h1 (Finset.sum_le_sum fun j _ => ?_)
        exact_mod_cast Finset.card_biUnion_le
    _ = ∑ j ∈ Finset.Ico 2 d_cut,
          ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin m → ZMod 2) => IsBinCircuit C ∧ C.card = j + 1),
            ((Finset.univ.filter (fun G => C ⊆ binHitsOf K G)).card : ℝ) / N := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => Finset.sum_div _ _ _
    _ ≤ ∑ j ∈ Finset.Ico 2 d_cut, lam ^ j / ((j + 1).factorial : ℝ) * subsetReturnProb K j := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
        have hterm : ∀ C ∈ Finset.univ.filter (fun C : Finset (Fin m → ZMod 2) => IsBinCircuit C ∧ C.card = j + 1),
            ((Finset.univ.filter (fun G => C ⊆ binHitsOf K G)).card : ℝ) / N =
              ((K.card : ℝ) / (2 : ℝ) ^ n) ^ j * subsetReturnProb K j := fun C hC => by
          have hCm := (Finset.mem_filter.mp hC).2
          exact general_prob_circuit_subset_hits (by omega) K hK C hCm.1 hCm.2
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
        have hcc := card_binCircuits_mul_factorial_le m j hj2
        have hfac_pos : (0 : ℝ) < ((j + 1).factorial : ℝ) := by positivity
        have hcc_real : ((Finset.univ.filter (fun C : Finset (Fin m → ZMod 2) =>
            IsBinCircuit C ∧ C.card = j + 1)).card : ℝ) ≤
            ((2 : ℝ) ^ m - 1) ^ j / ((j + 1).factorial : ℝ) := by
          rw [le_div_iff₀ hfac_pos]; exact hcc
        have hP_nn : 0 ≤ subsetReturnProb K j := by unfold subsetReturnProb; positivity
        have ha_nn : 0 ≤ ((K.card : ℝ) / (2 : ℝ) ^ n) ^ j := by positivity
        calc ((Finset.univ.filter (fun C : Finset (Fin m → ZMod 2) =>
                IsBinCircuit C ∧ C.card = j + 1)).card : ℝ) *
              (((K.card : ℝ) / (2 : ℝ) ^ n) ^ j * subsetReturnProb K j)
            ≤ (((2 : ℝ) ^ m - 1) ^ j / ((j + 1).factorial : ℝ)) *
              (((K.card : ℝ) / (2 : ℝ) ^ n) ^ j * subsetReturnProb K j) :=
              mul_le_mul_of_nonneg_right hcc_real (mul_nonneg ha_nn hP_nn)
          _ = lam ^ j / ((j + 1).factorial : ℝ) * subsetReturnProb K j := by
              dsimp [lam]; rw [mul_pow]; ring

/-! ## Section 4: Unified Codimension-`r` Peeling Theorem & Both Regimes (Theorem 3(b)) -/

/-- Helper: elementary uniform approximation of Krawtchouk–Jacobi peeling by `phi`. -/
lemma peel_krawtchouk_approx_phi {d_perp : ℕ} {s_max ε : ℝ}
    (hε_pos : 0 < ε) (hd_large : 4 / ε ≤ Real.sqrt (((d_perp - 1) / 2 : ℕ) : ℝ))
    (hd_ge3 : 3 ≤ d_perp) :
    ∀ s : ℝ, (d_perp : ℝ) ≤ s → s ≤ s_max →
      let p : ℕ := (d_perp - 1) / 2
      s / 2 - (1 - 2 / Real.sqrt (p : ℝ)) * Real.sqrt ((p : ℝ) * (s - (p : ℝ))) ≤
        s * (phi ((d_perp : ℝ) / s) + ε / 2) := by
  intro s hs_ge _ p
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by dsimp [p]; omega : 0 < p)
  have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs_ge
  have hdp_ge : (p : ℝ) ≤ (d_perp : ℝ) / 2 := by
    have : 2 * p ≤ d_perp := by dsimp [p]; omega
    have h1 : (2 : ℝ) * (p : ℝ) ≤ (d_perp : ℝ) := by exact_mod_cast this
    linarith
  have hdp_diff : (d_perp : ℝ) / 2 - (p : ℝ) ≤ 1 := by
    have : d_perp ≤ 2 * p + 2 := by dsimp [p]; omega
    have h1 : (d_perp : ℝ) ≤ 2 * (p : ℝ) + 2 := by exact_mod_cast this
    linarith
  -- Rewrite `s * phi (d_perp / s) = s / 2 - √((d_perp / 2) * (s - d_perp / 2))`.
  have hsphi : s * phi ((d_perp : ℝ) / s) = s / 2 - Real.sqrt (((d_perp : ℝ) / 2) * (s - (d_perp : ℝ) / 2)) := by
    unfold phi
    have hprod : s * Real.sqrt (((d_perp : ℝ) / s / 2) * (1 - (d_perp : ℝ) / s / 2)) =
        Real.sqrt (((d_perp : ℝ) / 2) * (s - (d_perp : ℝ) / 2)) := by
      calc s * Real.sqrt (((d_perp : ℝ) / s / 2) * (1 - (d_perp : ℝ) / s / 2))
          = Real.sqrt (s ^ 2) * Real.sqrt (((d_perp : ℝ) / s / 2) * (1 - (d_perp : ℝ) / s / 2)) := by rw [Real.sqrt_sq hs_pos.le]
        _ = Real.sqrt (s ^ 2 * (((d_perp : ℝ) / s / 2) * (1 - (d_perp : ℝ) / s / 2))) := (Real.sqrt_mul (sq_nonneg s) _).symm
        _ = Real.sqrt (((d_perp : ℝ) / 2) * (s - (d_perp : ℝ) / 2)) := by congr 1; field_simp [hs_pos.ne']
    linarith [show s * (1 / 2 - Real.sqrt (((d_perp : ℝ) / s / 2) * (1 - (d_perp : ℝ) / s / 2))) =
      s / 2 - s * Real.sqrt (((d_perp : ℝ) / s / 2) * (1 - (d_perp : ℝ) / s / 2)) by ring]
  -- Bound 1: `√(p(s - p)) ≤ s / 2` by AM-GM.
  have hAMGM : Real.sqrt ((p : ℝ) * (s - (p : ℝ))) ≤ s / 2 := by
    have h1 : (p : ℝ) * (s - (p : ℝ)) ≤ (s / 2) ^ 2 := by nlinarith [sq_nonneg ((p : ℝ) - s / 2)]
    calc Real.sqrt ((p : ℝ) * (s - (p : ℝ))) ≤ Real.sqrt ((s / 2) ^ 2) := Real.sqrt_le_sqrt h1
      _ = s / 2 := Real.sqrt_sq (by linarith)
  -- Bound 2: `√((d/2)(s - d/2)) - √(p(s - p)) ≤ √s`.
  have hdiff_sq : Real.sqrt (((d_perp : ℝ) / 2) * (s - (d_perp : ℝ) / 2)) -
      Real.sqrt ((p : ℝ) * (s - (p : ℝ))) ≤ Real.sqrt s := by
    set A := ((d_perp : ℝ) / 2) * (s - (d_perp : ℝ) / 2)
    set B := (p : ℝ) * (s - (p : ℝ))
    have hA_nn : 0 ≤ A := by dsimp [A]; nlinarith
    have hB_nn : 0 ≤ B := by dsimp [B]; nlinarith
    have hAB : A - B ≤ s := by
      dsimp [A, B]
      have hfact : ((d_perp : ℝ) / 2) * (s - (d_perp : ℝ) / 2) - (p : ℝ) * (s - (p : ℝ)) =
          ((d_perp : ℝ) / 2 - (p : ℝ)) * (s - (d_perp : ℝ) / 2 - (p : ℝ)) := by ring
      rw [hfact]
      have hfac2 : s - (d_perp : ℝ) / 2 - (p : ℝ) ≤ s := by linarith
      nlinarith
    have hsq_le : Real.sqrt A ≤ Real.sqrt B + Real.sqrt s := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt B + Real.sqrt s)]
      apply Real.sqrt_le_sqrt
      have h1 : (Real.sqrt B + Real.sqrt s) ^ 2 = B + s + 2 * Real.sqrt B * Real.sqrt s := by
        rw [add_sq, Real.sq_sqrt hB_nn, Real.sq_sqrt hs_pos.le]; ring
      rw [h1]
      nlinarith [mul_nonneg (Real.sqrt_nonneg B) (Real.sqrt_nonneg s)]
    linarith
  -- Bound 3: `√s ≤ s / √p` (since `p ≤ d_perp ≤ s`).
  have hsq_p_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hsqrts_le : Real.sqrt s ≤ s / Real.sqrt (p : ℝ) := by
    rw [le_div_iff₀ hsq_p_pos, ← Real.sqrt_mul hs_pos.le]
    have hp_le_s : (p : ℝ) ≤ s := by linarith
    calc Real.sqrt (s * (p : ℝ)) ≤ Real.sqrt (s * s) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hp_le_s hs_pos.le)
      _ = s := Real.sqrt_mul_self hs_pos.le
  -- Bound 4: `2 / √p ≤ ε / 2`.
  have h2p : 2 / Real.sqrt (p : ℝ) ≤ ε / 2 := by
    rw [div_le_iff₀ hsq_p_pos]
    have h1 : 4 ≤ Real.sqrt (p : ℝ) * ε := (div_le_iff₀ hε_pos).mp hd_large
    linarith
  -- Combine!
  have hcomb : Real.sqrt (((d_perp : ℝ) / 2) * (s - (d_perp : ℝ) / 2)) -
      (1 - 2 / Real.sqrt (p : ℝ)) * Real.sqrt ((p : ℝ) * (s - (p : ℝ))) ≤ (ε / 2) * s := by
    calc Real.sqrt (((d_perp : ℝ) / 2) * (s - (d_perp : ℝ) / 2)) -
          (1 - 2 / Real.sqrt (p : ℝ)) * Real.sqrt ((p : ℝ) * (s - (p : ℝ)))
        = (Real.sqrt (((d_perp : ℝ) / 2) * (s - (d_perp : ℝ) / 2)) - Real.sqrt ((p : ℝ) * (s - (p : ℝ)))) +
          (2 / Real.sqrt (p : ℝ)) * Real.sqrt ((p : ℝ) * (s - (p : ℝ))) := by ring
      _ ≤ s / Real.sqrt (p : ℝ) + (2 / Real.sqrt (p : ℝ)) * (s / 2) := by
          linarith [le_trans hdiff_sq hsqrts_le,
            mul_le_mul_of_nonneg_left hAMGM (by positivity : 0 ≤ 2 / Real.sqrt (p : ℝ))]
      _ = (2 / Real.sqrt (p : ℝ)) * s := by ring
      _ ≤ (ε / 2) * s := mul_le_mul_of_nonneg_right h2p hs_pos.le
  rw [mul_add, hsphi]; linarith

/-- Helper: elementary uniform continuity bound for `phi` on `[0, 1]`. -/
lemma phi_uc_bound {d_perp : ℕ} {ε : ℝ} (hε_pos : 0 < ε)
    (hd_large : 2 / ε ^ 2 ≤ (d_perp : ℝ)) :
    ∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → |u - v| ≤ 1 / (d_perp : ℝ) →
      |phi u - phi v| ≤ ε / 2 := by
  intro u v hu0 hu1 hv0 hv1 huv
  unfold phi
  rw [show (1 / 2 - Real.sqrt ((u / 2) * (1 - u / 2))) - (1 / 2 - Real.sqrt ((v / 2) * (1 - v / 2))) =
    Real.sqrt ((v / 2) * (1 - v / 2)) - Real.sqrt ((u / 2) * (1 - u / 2)) by ring]
  set A := (v / 2) * (1 - v / 2)
  set B := (u / 2) * (1 - u / 2)
  have hA_nn : 0 ≤ A := by dsimp [A]; nlinarith
  have hB_nn : 0 ≤ B := by dsimp [B]; nlinarith
  have habs_sqrt : |Real.sqrt A - Real.sqrt B| ≤ Real.sqrt |A - B| := by
    rw [abs_le]; constructor
    · have h1 : Real.sqrt B ≤ Real.sqrt A + Real.sqrt |A - B| := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt A + Real.sqrt |A - B|)]
        apply Real.sqrt_le_sqrt
        rw [add_sq, Real.sq_sqrt hA_nn, Real.sq_sqrt (abs_nonneg _)]
        nlinarith [neg_le_abs (A - B), mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg |A - B|)]
      linarith
    · have h1 : Real.sqrt A ≤ Real.sqrt B + Real.sqrt |A - B| := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt B + Real.sqrt |A - B|)]
        apply Real.sqrt_le_sqrt
        rw [add_sq, Real.sq_sqrt hB_nn, Real.sq_sqrt (abs_nonneg _)]
        nlinarith [le_abs_self (A - B), mul_nonneg (Real.sqrt_nonneg B) (Real.sqrt_nonneg |A - B|)]
      linarith
  have hAB_le : |A - B| ≤ 1 / (2 * (d_perp : ℝ)) := by
    have hfact : A - B = ((v - u) / 2) * (1 - (u + v) / 2) := by dsimp [A, B]; ring
    rw [hfact, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm]
    have h1 : |1 - (u + v) / 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc |u - v| / 2 * |1 - (u + v) / 2|
        ≤ |u - v| / 2 * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = |u - v| / 2 := mul_one _
      _ ≤ (1 / (d_perp : ℝ)) / 2 := div_le_div_of_nonneg_right huv (by norm_num)
      _ = 1 / (2 * (d_perp : ℝ)) := by ring
  have h12d : 1 / (2 * (d_perp : ℝ)) ≤ (ε / 2) ^ 2 := by
    have hd_pos : (0 : ℝ) < (d_perp : ℝ) := lt_of_lt_of_le (by positivity) hd_large
    rw [div_le_iff₀ (by positivity : 0 < 2 * (d_perp : ℝ))]
    have h1 : 2 ≤ (d_perp : ℝ) * ε ^ 2 := (div_le_iff₀ (sq_pos_of_pos hε_pos)).mp hd_large
    nlinarith
  calc |Real.sqrt A - Real.sqrt B| ≤ Real.sqrt |A - B| := habs_sqrt
    _ ≤ Real.sqrt ((ε / 2) ^ 2) := Real.sqrt_le_sqrt (le_trans hAB_le h12d)
    _ = ε / 2 := Real.sqrt_sq (by linarith)

/-- Helper: `ySeq (r - 1) < 1 / 2` and `1 < betaStar r` for `r ≥ 2`. -/
lemma one_lt_betaStar {r : ℕ} (hr : 2 ≤ r) : 1 < betaStar r := by
  have hy_pos : 0 < ySeq (r - 1) := ySeq_pos (r - 1)
  have hy_lt1 : ySeq (r - 1) < 1 := by
    have := ySeq_strictAnti (show 0 < r - 1 by omega)
    simpa [ySeq] using this
  -- `y * (1 - log y) < 1` for all `y ∈ (0, 1)` since `log(1/y) < 1/y - 1`.
  have hlog : -Real.log (ySeq (r - 1)) < 1 / ySeq (r - 1) - 1 := by
    have h1 := Real.log_lt_sub_one_of_pos (one_div_pos.mpr hy_pos) (by
      intro h; exact hy_lt1.ne' (by field_simp [hy_pos.ne'] at h; linarith))
    rwa [Real.log_div one_ne_zero hy_pos.ne', Real.log_one, zero_sub] at h1
  have hprod_lt1 : ySeq (r - 1) * (1 - Real.log (ySeq (r - 1))) < 1 := by
    have h1 : 1 - Real.log (ySeq (r - 1)) < 1 / ySeq (r - 1) := by linarith
    have h2 := mul_lt_mul_of_pos_left h1 hy_pos
    rwa [mul_one_div_cancel hy_pos.ne'] at h2
  have hprod_pos : 0 < ySeq (r - 1) * (1 - Real.log (ySeq (r - 1))) := by
    have := Real.log_neg hy_pos hy_lt1; nlinarith
  unfold betaStar
  exact (one_lt_div hprod_pos).mpr hprod_lt1

/-- Elementary Stirling–monotonicity bound: for `0 < d ≤ lam` and `1 ≤ j ≤ d`,
`lam^j / (j+1)! ≤ exp(d * (1 + log(lam / d)))`. -/
private lemma pow_div_factorial_mono_le {lam d : ℝ} (hlam : 0 < lam) (hd : 0 < d) (hd_le : d ≤ lam)
    (j : ℕ) (hj1 : 1 ≤ j) (hj_le : (j : ℝ) ≤ d) :
    lam ^ j / ((j + 1).factorial : ℝ) ≤ Real.exp (d * (1 + Real.log (lam / d))) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hfac_lb : ((j : ℝ) ^ j) / (j.factorial : ℝ) ≤ Real.exp (j : ℝ) := by
    have h1 := Real.sum_le_exp_of_nonneg hj_pos.le (j + 1)
    have h2 : (j : ℝ) ^ j / (j.factorial : ℝ) ≤ ∑ i ∈ Finset.range (j + 1), (j : ℝ) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i => (j : ℝ) ^ i / (i.factorial : ℝ)) (fun _ _ => by positivity)
        (Finset.mem_range.mpr (Nat.lt_succ_self j))
    exact h2.trans h1
  have hstep1 : lam ^ j / ((j + 1).factorial : ℝ) ≤ Real.exp ((j : ℝ) * (1 + Real.log (lam / (j : ℝ)))) := by
    have hfac_ge : (j.factorial : ℝ) ≤ ((j + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_le (by omega)
    have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
    have h1 : lam ^ j / ((j + 1).factorial : ℝ) ≤ lam ^ j / (j.factorial : ℝ) :=
      div_le_div_of_nonneg_left (pow_nonneg hlam.le j) hfac_pos hfac_ge
    have h2 : lam ^ j / (j.factorial : ℝ) = ((j : ℝ) ^ j / (j.factorial : ℝ)) * (lam / (j : ℝ)) ^ j := by
      rw [div_pow]; field_simp [hfac_pos.ne', (pow_pos hj_pos j).ne']
    have h3 : (lam / (j : ℝ)) ^ j = Real.exp ((j : ℝ) * Real.log (lam / (j : ℝ))) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (div_pos hlam hj_pos), mul_comm]
    calc lam ^ j / ((j + 1).factorial : ℝ)
        ≤ lam ^ j / (j.factorial : ℝ) := h1
      _ = ((j : ℝ) ^ j / (j.factorial : ℝ)) * (lam / (j : ℝ)) ^ j := h2
      _ ≤ Real.exp (j : ℝ) * Real.exp ((j : ℝ) * Real.log (lam / (j : ℝ))) := by
            rw [h3]; exact mul_le_mul_of_nonneg_right hfac_lb (Real.exp_pos _).le
      _ = Real.exp ((j : ℝ) * (1 + Real.log (lam / (j : ℝ)))) := by
            rw [← Real.exp_add]; congr 1; ring
  refine hstep1.trans (Real.exp_le_exp.mpr ?_)
  -- `j * (1 + log(lam / j)) ≤ d * (1 + log(lam / d))` because `log(d / j) ≤ d / j - 1` gives
  -- `j * log(d / j) ≤ d - j`, and `log(lam / d) ≥ 0` gives `(d - j) * log(lam / d) ≥ 0`!
  have hlog_dj : Real.log (d / (j : ℝ)) ≤ d / (j : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hd hj_pos)
  have h1 : (j : ℝ) * Real.log (d / (j : ℝ)) ≤ d - (j : ℝ) := by
    have := mul_le_mul_of_nonneg_left hlog_dj hj_pos.le
    rw [mul_sub, mul_div_cancel₀ _ hj_pos.ne', mul_one] at this
    exact this
  have hlog_split : Real.log (lam / (j : ℝ)) = Real.log (lam / d) + Real.log (d / (j : ℝ)) := by
    rw [Real.log_div hlam.ne' hj_pos.ne', Real.log_div hlam.ne' hd.ne', Real.log_div hd.ne' hj_pos.ne']; ring
  have hlog_nn : 0 ≤ Real.log (lam / d) := Real.log_nonneg ((one_le_div hd).mpr hd_le)
  rw [hlog_split]
  nlinarith

set_option maxHeartbeats 2000000 in
/-- **Unified Codimension-`r` Peeling Theorem for a dependent forbidden family `K n ⊆ 𝔽_2^n`.** -/
theorem codim4_peeling_for_family (r : ℕ) (hr1 : 1 ≤ r) (c : ℝ) (hc0 : 0 < c) (hc : c < alphaStar r)
    (K : ∀ n : ℕ, Finset (Fin n → ZMod 2))
    (hK_ne : ∀ᶠ n : ℕ in atTop, (K n).Nonempty)
    (hB_top : Tendsto (fun n : ℕ => -Real.log (((K n).card : ℝ) / (2 : ℝ) ^ n)) atTop atTop)
    (hcirc_trunc : ∀ (β η₀ : ℝ), 1 < β → 0 < η₀ → η₀ < 1 →
      ∀ (lam : ℕ → ℝ) (d : ℕ → ℕ),
        (∀ᶠ n : ℕ in atTop,
          let B : ℝ := -Real.log (((K n).card : ℝ) / (2 : ℝ) ^ n)
          0 ≤ lam n ∧ lam n ≤ β * B ∧ (d n : ℝ) ≤ β * B ∧
          ∀ j, 2 ≤ j → j < d n → (lam n) ^ j / ((j + 1).factorial : ℝ) ≤ Real.exp ((1 - η₀) * B)) →
        Tendsto (fun n : ℕ => ∑ j ∈ Finset.Ico 2 (d n),
          (lam n) ^ j / ((j + 1).factorial : ℝ) * subsetReturnProb (K n) j) atTop (nhds 0))
    (hcirc_full : ∀ (β' : ℝ), 0 < β' → β' < 1 →
      ∀ (lam : ℕ → ℝ) (M : ℕ → ℕ),
        (∀ᶠ n : ℕ in atTop,
          let B : ℝ := -Real.log (((K n).card : ℝ) / (2 : ℝ) ^ n)
          0 ≤ lam n ∧ lam n ≤ β' * B) →
        Tendsto (fun n : ℕ => ∑ j ∈ Finset.Icc 2 (M n),
          (lam n) ^ j / ((j + 1).factorial : ℝ) * subsetReturnProb (K n) j) atTop (nhds 0)) :
    ∀ ε_prob : ℝ, 0 < ε_prob →
      ∀ᶠ n : ℕ in atTop,
        ∀ k : ℕ, 1 ≤ k → k + r ≤ n →
          let B : ℝ := -Real.log (((K n).card : ℝ) / (2 : ℝ) ^ n)
          (2 : ℝ) ^ k ≤ c * B * ((2 : ℝ) ^ n / ((K n).card : ℝ)) →
          1 - ε_prob ≤
            ((Finset.univ.filter (fun G : (Fin (k + r) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) =>
              ∃ W : Submodule (ZMod 2) (Fin (k + r) → ZMod 2),
                Module.finrank (ZMod 2) W = k ∧ ∀ x ∈ binHitsOf (K n) G, x ∉ W)).card : ℝ) /
              (Fintype.card ((Fin (k + r) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) : ℝ) := by
  intro ε_prob hε_prob
  -- Helper: if `binHitsOf (K n) G` has no nonempty zero-sum subset of size `≤ k + r + 1`
  -- (equivalently, is linearly independent), then an avoiding `k`-dim subspace `W` exists!
  have havoid_of_indep : ∀ {n k : ℕ} (G : (Fin (k + r) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)),
      (∀ A ⊆ binHitsOf (K n) G, A.Nonempty → A.card ≤ k + r + 1 → ∑ x ∈ A, x ≠ 0) →
      ∃ W : Submodule (ZMod 2) (Fin (k + r) → ZMod 2),
        Module.finrank (ZMod 2) W = k ∧ ∀ x ∈ binHitsOf (K n) G, x ∉ W := by
    intro n k G hno
    -- Any circuit in `𝔽_2^{k+r}` has size `≤ k + r + 1`, so `binHitsOf (K n) G` is linearly independent!
    have hind : LinearIndependent (ZMod 2) (fun x : ↥(binHitsOf (K n) G) => x.1) := by
      by_contra hdep
      have h0S : (0 : Fin (k + r) → ZMod 2) ∉ binHitsOf (K n) G := fun h0 => (Finset.mem_filter.mp h0).2.1 rfl
      obtain ⟨C, hCS, hCcirc⟩ := exists_circuit_of_not_linearIndependent (binHitsOf (K n) G) h0S hdep
      -- Any circuit `C` in `𝔽_2^{k+r}` has `|C| ≤ k + r + 1` (since `C.erase c₀` is linearly independent).
      have hCne : C.Nonempty := Finset.card_pos.mp (by have := hCcirc.1; omega)
      have hC_le : C.card ≤ k + r + 1 := by
        obtain ⟨c₀, hc₀⟩ := hCne
        have hC'_ind : LinearIndependent (ZMod 2) (fun x : ↥(C.erase c₀) => x.1) := hCcirc.2.2.2 c₀ hc₀
        have hle := hC'_ind.fintype_card_le_finrank
        rw [Fintype.card_coe, Finset.card_erase_of_mem hc₀, Module.finrank_pi, Fintype.card_fin] at hle
        have hpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨c₀, hc₀⟩
        omega
      exact hno C hCS hCne hC_le hCcirc.2.2.1
    -- Peel `r - 1` arbitrary hyperplanes from `⊤` (of dim `k + r`) down to `W'` of dim `k + 1`,
    -- or directly avoid `binHitsOf (K n) G` in `⊤` (dim `k + r`) and take a `k`-dim subspace!
    have hex_dim : ∀ d ≤ r - 1, ∃ W' : Submodule (ZMod 2) (Fin (k + r) → ZMod 2),
        Module.finrank (ZMod 2) W' = k + r - d := by
      intro d
      induction d with
      | zero => intro _; exact ⟨⊤, by rw [finrank_top, Module.finrank_pi, Fintype.card_fin]; omega⟩
      | succ d ih =>
        intro hd
        obtain ⟨W', hW'⟩ := ih (by omega)
        obtain ⟨W'', _, hW''⟩ := exists_hyperplane_of_finrank_succ W' (d := k + r - d - 1) (by omega)
        exact ⟨W'', by omega⟩
    obtain ⟨W', hW'⟩ := hex_dim (r - 1) le_rfl
    have hW'_dim : Module.finrank (ZMod 2) W' = k + 1 := by omega
    let S' := (binHitsOf (K n) G).filter (fun x => x ∈ W')
    have hind' : LinearIndependent (ZMod 2) (fun x : ↥S' => x.1) := by
      have hinj : Function.Injective (fun x : ↥S' => (⟨x.1, (Finset.mem_filter.mp x.2).1⟩ : ↥(binHitsOf (K n) G))) :=
        fun _ _ hab => Subtype.ext (congrArg (Subtype.val : ↥(binHitsOf (K n) G) → _) hab)
      exact hind.comp _ hinj
    obtain ⟨W, hW_le, hW_dim, hW_av⟩ :=
      exists_avoiding_hyperplane_of_linearIndependent W' hW'_dim S' (fun x hx => (Finset.mem_filter.mp hx).2) hind'
    exact ⟨W, hW_dim, fun x hx hxW => hW_av x (Finset.mem_filter.mpr ⟨hx, hW_le hxW⟩) hxW⟩
  -- Split on `r = 1` vs `r ≥ 2`.
  by_cases hr_eq1 : r = 1
  · -- Case `r = 1`: `β = 2 c < 1` directly!
    subst hr_eq1
    have hβ1 : 2 * c < 1 := by
      have ha1 : alphaStar 1 = 1 / 2 := by
        unfold alphaStar betaStar ySeq; norm_num
      linarith
    have hsum_zero := hcirc_full (2 * c) (by positivity) hβ1
      (fun n => 2 * c * (-Real.log (((K n).card : ℝ) / (2 : ℝ) ^ n)))
      (fun n => n + 1)
      (by
        filter_upwards [hB_top.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with n hB1
        intro B; exact ⟨by positivity, le_rfl⟩)
    filter_upwards [hK_ne, hB_top.eventually (Filter.eventually_ge_atTop (1 : ℝ)),
      hsum_zero.eventually (gt_mem_nhds hε_prob)] with n hKn hB1 hsum_lt
    intro k hk1 hkr B h2k
    set a : ℝ := ((K n).card : ℝ) / (2 : ℝ) ^ n
    have ha_pos : 0 < a := by
      have hKp : (0 : ℝ) < ((K n).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hKn
      positivity
    set lam : ℝ := ((2 : ℝ) ^ (k + 1) - 1) * a
    have hlam_le : lam ≤ 2 * c * B := by
      have h1 : (2 : ℝ) ^ (k + 1) * a ≤ 2 * c * B := by
        rw [pow_succ, mul_comm ((2 : ℝ) ^ k) 2, mul_assoc]
        have h2 : (2 : ℝ) ^ k * a ≤ c * B := by
          have := mul_le_mul_of_nonneg_right h2k ha_pos.le
          have hcancel : ((2 : ℝ) ^ n / ((K n).card : ℝ)) * a = 1 := by
            dsimp [a]; field_simp [ha_pos.ne']
          rwa [mul_assoc, hcancel, mul_one] at this
        linarith
      have h2 : lam ≤ (2 : ℝ) ^ (k + 1) * a := by dsimp [lam]; nlinarith
      exact le_trans h2 h1
    have hlam_nn : 0 ≤ lam := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast Nat.one_le_pow (k + 1) 2 (by norm_num)
      dsimp [lam]; nlinarith
    -- Complement bound via `general_girth_union_bound` at `d_cut = k + 1 + 1`.
    set N : ℝ := (Fintype.card ((Fin (k + 1) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) : ℝ)
    have hN_pos : 0 < N := by positivity
    have hbad := general_girth_union_bound (m := k + 1) (K n) hKn (k + 1 + 1)
    have hbad_le : ∑ j ∈ Finset.Ico 2 (k + 1 + 1), lam ^ j / ((j + 1).factorial : ℝ) * subsetReturnProb (K n) j ≤
        ∑ j ∈ Finset.Icc 2 (n + 1), (2 * c * B) ^ j / ((j + 1).factorial : ℝ) * subsetReturnProb (K n) j := by
      have hsub : Finset.Ico 2 (k + 1 + 1) ⊆ Finset.Icc 2 (n + 1) := by
        intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_Icc]; omega
      refine le_trans (Finset.sum_le_sum fun j _ => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => by
          have : 0 ≤ subsetReturnProb (K n) j := by unfold subsetReturnProb; positivity
          positivity)
      have : 0 ≤ subsetReturnProb (K n) j := by unfold subsetReturnProb; positivity
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ hlam_nn hlam_le j) (by positivity)) this
    have hbad_lt : ((Finset.univ.filter (fun G : (Fin (k + 1) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) =>
        ∃ A ⊆ binHitsOf (K n) G, A.Nonempty ∧ A.card ≤ k + 1 + 1 ∧ ∑ x ∈ A, x = 0)).card : ℝ) / N < ε_prob :=
      lt_of_le_of_lt (le_trans hbad hbad_le) hsum_lt
    -- Good event contains complement of bad event.
    have hcompl : (Finset.univ.filter (fun G : (Fin (k + 1) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) =>
        ¬ ∃ A ⊆ binHitsOf (K n) G, A.Nonempty ∧ A.card ≤ k + 1 + 1 ∧ ∑ x ∈ A, x = 0)).card ≤
      (Finset.univ.filter (fun G : (Fin (k + 1) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) =>
        ∃ W : Submodule (ZMod 2) (Fin (k + 1) → ZMod 2),
          Module.finrank (ZMod 2) W = k ∧ ∀ x ∈ binHitsOf (K n) G, x ∉ W)).card := by
      refine Finset.card_le_card fun G hG => ?_
      rw [Finset.mem_filter] at hG ⊢
      refine ⟨Finset.mem_univ _, havoid_of_indep G ?_⟩
      intro A hA hne hcard hsum
      exact hG.2 ⟨A, hA, hne, hcard, hsum⟩
    have hadd := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun G : (Fin (k + 1) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) =>
        ∃ A ⊆ binHitsOf (K n) G, A.Nonempty ∧ A.card ≤ k + 1 + 1 ∧ ∑ x ∈ A, x = 0)
    rw [Finset.card_univ] at hadd
    have hadd_real : ((Finset.univ.filter (fun G : (Fin (k + 1) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) =>
        ∃ A ⊆ binHitsOf (K n) G, A.Nonempty ∧ A.card ≤ k + 1 + 1 ∧ ∑ x ∈ A, x = 0)).card : ℝ) +
      ((Finset.univ.filter (fun G : (Fin (k + 1) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) =>
        ¬ ∃ A ⊆ binHitsOf (K n) G, A.Nonempty ∧ A.card ≤ k + 1 + 1 ∧ ∑ x ∈ A, x = 0)).card : ℝ) = N := by
      dsimp only [N]; exact_mod_cast hadd
    have hcompl_real : ((Finset.univ.filter (fun G : (Fin (k + 1) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) =>
        ¬ ∃ A ⊆ binHitsOf (K n) G, A.Nonempty ∧ A.card ≤ k + 1 + 1 ∧ ∑ x ∈ A, x = 0)).card : ℝ) / N ≤
      ((Finset.univ.filter (fun G : (Fin (k + 1) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) =>
        ∃ W : Submodule (ZMod 2) (Fin (k + 1) → ZMod 2),
          Module.finrank (ZMod 2) W = k ∧ ∀ x ∈ binHitsOf (K n) G, x ∉ W)).card : ℝ) / N :=
      div_le_div_of_nonneg_right (by exact_mod_cast hcompl) hN_pos.le
    have h1sub : 1 - ((Finset.univ.filter (fun G : (Fin (k + 1) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) =>
        ∃ A ⊆ binHitsOf (K n) G, A.Nonempty ∧ A.card ≤ k + 1 + 1 ∧ ∑ x ∈ A, x = 0)).card : ℝ) / N =
      ((Finset.univ.filter (fun G : (Fin (k + 1) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) =>
        ¬ ∃ A ⊆ binHitsOf (K n) G, A.Nonempty ∧ A.card ≤ k + 1 + 1 ∧ ∑ x ∈ A, x = 0)).card : ℝ) / N := by
      field_simp [hN_pos.ne']; linarith
    linarith
  · -- Case `r ≥ 2`!
    have hr2 : 2 ≤ r := by omega
    have hβstar_gt1 : 1 < betaStar r := one_lt_betaStar hr2
    -- Increase `β` within `(1, betaStar r)` if needed so `max (2^r * c) ((1 + betaStar r) / 2)`.
    set β : ℝ := max ((2 : ℝ) ^ r * c) ((1 + betaStar r) / 2)
    have hβ_ge : (2 : ℝ) ^ r * c ≤ β := le_max_left _ _
    have hβ_gt1 : 1 < β := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hβ_lt : β < betaStar r := by
      apply max_lt _ (by linarith)
      have h1 : c < betaStar r / (2 : ℝ) ^ r := by simpa [alphaStar] using hc
      exact (lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ r)).mp h1 |> fun h => by linarith
    -- Obtain peeling parameters `(ρ₀, ε, η₀, δ₀)`.
    obtain ⟨ρ₀, ε, η₀, δ₀, hρ₀_gt, hρ₀_lt1, hε_pos, hε_lt, hη₀_pos, hδ₀_pos,
      hρ₀ε_lt1, hβ₀_bound, hSBar_gt, hSBar_last⟩ := exists_peeling_params r hr2 hβ_gt1 hβ_lt
    have hρ₀_pos : 0 < ρ₀ := lt_trans (ySeq_pos (r - 1)) hρ₀_gt
    -- Full circuit sum at `β' = 1/2` (for the `λ ≤ B / 2` branch).
    have hsum_half := hcirc_full (1 / 2) (by norm_num) (by norm_num)
      (fun n => (1 / 2) * (-Real.log (((K n).card : ℝ) / (2 : ℝ) ^ n)))
      (fun n => n + 1)
      (by
        filter_upwards [hB_top.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with n hB1
        intro B; exact ⟨by positivity, le_rfl⟩)
    -- Truncated circuit sum at `lam_max = β * B`, `d_max = ⌊ρ₀ * (1 + ε) * β * B⌋` (for the `B / 2 < λ ≤ β B` branch).
    have hη₀_lt1 : η₀ < 1 := by
      have hlog_neg : Real.log ρ₀ < 0 := Real.log_neg hρ₀_pos hρ₀_lt1
      have hpos : 0 < (1 + ε) * β * ρ₀ * (1 - Real.log ρ₀) := by
        have : 0 < 1 - Real.log ρ₀ := by linarith
        have : 0 < β := by linarith
        have : 0 < 1 + ε := by linarith
        positivity
      linarith
    have hsum_trunc := hcirc_trunc β η₀ hβ_gt1 hη₀_pos hη₀_lt1
      (fun n => β * (-Real.log (((K n).card : ℝ) / (2 : ℝ) ^ n)))
      (fun n => Nat.floor (ρ₀ * (1 + ε) * β * (-Real.log (((K n).card : ℝ) / (2 : ℝ) ^ n))))
      (by
        filter_upwards [hB_top.eventually (Filter.eventually_ge_atTop (4 / (ρ₀ * (1 + ε) * β) + 1))] with n hB_big
        intro B
        have hB_pos : 0 < B := lt_of_lt_of_le (by positivity) hB_big
        refine ⟨by positivity, le_rfl, ?_, ?_⟩
        · have h1 : (Nat.floor (ρ₀ * (1 + ε) * β * B) : ℝ) ≤ ρ₀ * (1 + ε) * β * B :=
            Nat.floor_le (by positivity)
          nlinarith [mul_pos (by linarith : 0 < β) hB_pos]
        · intro j hj2 hj_lt
          have hlam_pos : 0 < β * B := by positivity
          have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
          have hj_le_d : (j : ℝ) ≤ ρ₀ * (1 + ε) * β * B := by
            have h1 : (j : ℝ) ≤ (Nat.floor (ρ₀ * (1 + ε) * β * B) : ℝ) := by
              dsimp only [B] at hj_lt ⊢; exact_mod_cast hj_lt.le
            exact le_trans h1 (Nat.floor_le (by positivity))
          -- Monotonicity of `u ↦ u * log(e * lam / u)` on `(0, lam]` gives
          -- `lam^j / (j+1)! ≤ (e * lam / j)^j ≤ exp(d * (1 - log(d / lam))) ≤ exp((1 - η₀) * B)`.
          have h1 := pow_div_factorial_mono_le hlam_pos (by positivity : 0 < ρ₀ * (1 + ε) * β * B)
            (by nlinarith) j (by omega) hj_le_d
          have hdiv_eq : β * B / (ρ₀ * (1 + ε) * β * B) = 1 / (ρ₀ * (1 + ε)) := by
            field_simp [hβ_gt1.ne', hB_pos.ne', hρ₀_pos.ne', (show 0 < 1 + ε by linarith).ne']
          rw [hdiv_eq, Real.log_div one_ne_zero (mul_ne_zero hρ₀_pos.ne' (by linarith)),
            Real.log_one, zero_sub, Real.log_mul hρ₀_pos.ne' (by linarith)] at h1
          have hlog1e : 0 ≤ Real.log (1 + ε) := Real.log_nonneg (by linarith)
          have hexp_le : ρ₀ * (1 + ε) * β * B * (1 + -(Real.log ρ₀ + Real.log (1 + ε))) ≤ (1 - η₀) * B := by
            have h2 : ρ₀ * (1 + ε) * β * (1 + -(Real.log ρ₀ + Real.log (1 + ε))) ≤
                (1 + ε) * β * ρ₀ * (1 - Real.log ρ₀) := by nlinarith
            have h3 : (1 + ε) * β * ρ₀ * (1 - Real.log ρ₀) < 1 - η₀ := hβ₀_bound
            nlinarith
          exact le_trans h1 (Real.exp_le_exp.mpr hexp_le))
    -- Threshold `B_0` large enough for Chebyshev + peeling approximation + `phi` UC + `1 / s_max < δ₀`.
    set B_thresh : ℝ := max (4 / (ε ^ 2 * ε_prob) + 1)
      (max (2 / (ρ₀ * (1 + ε)) * (max 10 (max (2 * (4 / ε) ^ 2 + 4) (2 / ε ^ 2 + 2))))
        (4 / ((1 + ε) * δ₀) + 2))
    filter_upwards [hK_ne, hB_top.eventually (Filter.eventually_ge_atTop B_thresh),
      hsum_half.eventually (gt_mem_nhds hε_prob),
      hsum_trunc.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε_prob / 2))]
      with n hKn hB_big hhalf_lt htrunc_lt
    intro k hk1 hkr B h2k
    have hB_ge1 : 4 / (ε ^ 2 * ε_prob) + 1 ≤ B := le_trans (le_max_left _ _) hB_big
    have hB_ge2 : 2 / (ρ₀ * (1 + ε)) * (max 10 (max (2 * (4 / ε) ^ 2 + 4) (2 / ε ^ 2 + 2))) ≤ B :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hB_big
    have hB_ge3 : 4 / ((1 + ε) * δ₀) + 2 ≤ B :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hB_big
    have hB_pos : 0 < B := lt_of_lt_of_le (by positivity) hB_ge1
    set a : ℝ := ((K n).card : ℝ) / (2 : ℝ) ^ n
    have ha_pos : 0 < a := by
      have hKp : (0 : ℝ) < ((K n).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hKn
      positivity
    set lam : ℝ := ((2 : ℝ) ^ (k + r) - 1) * a
    have hlam_nn : 0 ≤ lam := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (k + r) := by exact_mod_cast Nat.one_le_pow (k + r) 2 (by norm_num)
      dsimp [lam]; nlinarith
    have hlam_le_βB : lam ≤ β * B := by
      have h1 : (2 : ℝ) ^ k * a ≤ c * B := by
        have := mul_le_mul_of_nonneg_right h2k ha_pos.le
        have hcancel : ((2 : ℝ) ^ n / ((K n).card : ℝ)) * a = 1 := by
          dsimp [a]; field_simp [ha_pos.ne']
        rwa [mul_assoc, hcancel, mul_one] at this
      have h2 : (2 : ℝ) ^ (k + r) * a ≤ (2 : ℝ) ^ r * c * B := by
        rw [pow_add, mul_assoc]; nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ r)]
      have h3 : lam ≤ (2 : ℝ) ^ (k + r) * a := by dsimp [lam]; nlinarith
      nlinarith
    set N : ℝ := (Fintype.card ((Fin (k + r) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) : ℝ)
    have hN_pos : 0 < N := by positivity
    -- Split on `lam ≤ B / 2` vs `B / 2 < lam ≤ β B`.
    by_cases hlam_small : lam ≤ B / 2
    · -- Branch 1: `lam ≤ B / 2` → full circuit sum gives linear independence w.h.p.!
      have hbad := general_girth_union_bound (m := k + r) (K n) hKn (k + r + 1)
      have hbad_le : ∑ j ∈ Finset.Ico 2 (k + r + 1), lam ^ j / ((j + 1).factorial : ℝ) * subsetReturnProb (K n) j ≤
          ∑ j ∈ Finset.Icc 2 (n + 1), ((1 / 2) * B) ^ j / ((j + 1).factorial : ℝ) * subsetReturnProb (K n) j := by
        have hsub : Finset.Ico 2 (k + r + 1) ⊆ Finset.Icc 2 (n + 1) := by
          intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_Icc]; omega
        refine le_trans (Finset.sum_le_sum fun j _ => ?_)
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => by
            have : 0 ≤ subsetReturnProb (K n) j := by unfold subsetReturnProb; positivity
            positivity)
        have : 0 ≤ subsetReturnProb (K n) j := by unfold subsetReturnProb; positivity
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ hlam_nn (by linarith) j) (by positivity)) this
      have hbad_lt : ((Finset.univ.filter (fun G : (Fin (k + r) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) =>
          ∃ A ⊆ binHitsOf (K n) G, A.Nonempty ∧ A.card ≤ k + r + 1 ∧ ∑ x ∈ A, x = 0)).card : ℝ) / N < ε_prob :=
        lt_of_le_of_lt (le_trans hbad hbad_le) hhalf_lt
      have hcompl : (Finset.univ.filter (fun G : (Fin (k + r) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) =>
          ¬ ∃ A ⊆ binHitsOf (K n) G, A.Nonempty ∧ A.card ≤ k + r + 1 ∧ ∑ x ∈ A, x = 0)).card ≤
        (Finset.univ.filter (fun G : (Fin (k + r) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) =>
          ∃ W : Submodule (ZMod 2) (Fin (k + r) → ZMod 2),
            Module.finrank (ZMod 2) W = k ∧ ∀ x ∈ binHitsOf (K n) G, x ∉ W)).card := by
        refine Finset.card_le_card fun G hG => ?_
        rw [Finset.mem_filter] at hG ⊢
        exact ⟨Finset.mem_univ _, havoid_of_indep G fun A hA hne hcard hsum => hG.2 ⟨A, hA, hne, hcard, hsum⟩⟩
      have hadd := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun G : (Fin (k + r) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) =>
          ∃ A ⊆ binHitsOf (K n) G, A.Nonempty ∧ A.card ≤ k + r + 1 ∧ ∑ x ∈ A, x = 0)
      rw [Finset.card_univ] at hadd
      have hadd_real : ((Finset.univ.filter (fun G : (Fin (k + r) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) =>
          ∃ A ⊆ binHitsOf (K n) G, A.Nonempty ∧ A.card ≤ k + r + 1 ∧ ∑ x ∈ A, x = 0)).card : ℝ) +
        ((Finset.univ.filter (fun G : (Fin (k + r) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) =>
          ¬ ∃ A ⊆ binHitsOf (K n) G, A.Nonempty ∧ A.card ≤ k + r + 1 ∧ ∑ x ∈ A, x = 0)).card : ℝ) = N := by
        dsimp only [N]; exact_mod_cast hadd
      have hcompl_real : ((Finset.univ.filter (fun G : (Fin (k + r) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) =>
          ¬ ∃ A ⊆ binHitsOf (K n) G, A.Nonempty ∧ A.card ≤ k + r + 1 ∧ ∑ x ∈ A, x = 0)).card : ℝ) / N ≤
        ((Finset.univ.filter (fun G : (Fin (k + r) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) =>
          ∃ W : Submodule (ZMod 2) (Fin (k + r) → ZMod 2),
            Module.finrank (ZMod 2) W = k ∧ ∀ x ∈ binHitsOf (K n) G, x ∉ W)).card : ℝ) / N :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcompl) hN_pos.le
      have h1sub : 1 - ((Finset.univ.filter (fun G : (Fin (k + r) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) =>
          ∃ A ⊆ binHitsOf (K n) G, A.Nonempty ∧ A.card ≤ k + r + 1 ∧ ∑ x ∈ A, x = 0)).card : ℝ) / N =
        ((Finset.univ.filter (fun G : (Fin (k + r) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) =>
          ¬ ∃ A ⊆ binHitsOf (K n) G, A.Nonempty ∧ A.card ≤ k + r + 1 ∧ ∑ x ∈ A, x = 0)).card : ℝ) / N := by
        field_simp [hN_pos.ne']; linarith
      linarith
    · -- Branch 2: `B / 2 < lam ≤ β B` → iterated peeling on `𝒢 = {|S(G)| ≤ s_max ∧ girth(S(G)) > d_perp}`!
      push_neg at hlam_small
      have hlam_pos : 0 < lam := by linarith
      set s_max : ℝ := (1 + ε) * lam
      have hs_max_pos : 0 < s_max := by positivity
      set d_perp : ℕ := Nat.floor (ρ₀ * s_max)
      have hd_floor : (d_perp : ℝ) ≤ ρ₀ * s_max ∧ ρ₀ * s_max - 1 < (d_perp : ℝ) :=
        ⟨Nat.floor_le (by positivity), by linarith [Nat.lt_floor_add_one (ρ₀ * s_max)]⟩
      -- Lower bound on `ρ₀ * s_max` and `d_perp`:
      have hρs_ge : max 10 (max (2 * (4 / ε) ^ 2 + 4) (2 / ε ^ 2 + 2)) ≤ ρ₀ * s_max := by
        have h1 : (ρ₀ * (1 + ε)) / 2 * B < ρ₀ * s_max := by
          dsimp [s_max]; nlinarith [mul_pos hρ₀_pos (show 0 < 1 + ε by linarith)]
        have h2 : max 10 (max (2 * (4 / ε) ^ 2 + 4) (2 / ε ^ 2 + 2)) ≤ (ρ₀ * (1 + ε)) / 2 * B := by
          have hpos : 0 < ρ₀ * (1 + ε) := by positivity
          have hmul := mul_le_mul_of_nonneg_left hB_ge2 (show 0 ≤ ρ₀ * (1 + ε) / 2 by positivity)
          have hcancel : ρ₀ * (1 + ε) / 2 * (2 / (ρ₀ * (1 + ε))) = 1 := by field_simp [hpos.ne']
          rwa [← mul_assoc, hcancel, one_mul] at hmul
        linarith
      have hd_ge3 : 3 ≤ d_perp := by
        have h1 : (9 : ℝ) < (d_perp : ℝ) := by linarith [le_max_left (10 : ℝ) (max (2 * (4 / ε) ^ 2 + 4) (2 / ε ^ 2 + 2)), hd_floor.2]
        have h2 : (3 : ℝ) ≤ (d_perp : ℝ) := by linarith
        exact_mod_cast h2
      have h1_smax : 1 / s_max < δ₀ := by
        have h1 : (1 + ε) * (B / 2) < s_max := by dsimp [s_max]; nlinarith
        have h2 : 2 / ((1 + ε) * δ₀) < B / 2 := by
          have hdiv : 4 / ((1 + ε) * δ₀) / 2 = 2 / ((1 + ε) * δ₀) := by ring
          linarith
        have h3 : 1 / δ₀ < s_max := by
          have h4 := mul_lt_mul_of_pos_left h2 (show 0 < 1 + ε by linarith)
          have h5 : (1 + ε) * (2 / ((1 + ε) * δ₀)) = 2 / δ₀ := by field_simp [(show 0 < 1 + ε by linarith).ne']
          rw [h5] at h4
          have h6 : 1 / δ₀ < 2 / δ₀ := by
            rw [div_lt_div_iff_of_pos_right hδ₀_pos]; norm_num
          linarith
        exact (div_lt_iff₀ hs_max_pos).mpr (by
          have := (div_lt_iff₀ hδ₀_pos).mp h3; linarith)
      have hpeel_approx : ∀ s : ℝ, (d_perp : ℝ) ≤ s → s ≤ s_max →
          let p : ℕ := (d_perp - 1) / 2
          s / 2 - (1 - 2 / Real.sqrt (p : ℝ)) * Real.sqrt ((p : ℝ) * (s - (p : ℝ))) ≤
            s * (phi ((d_perp : ℝ) / s) + ε / 2) := by
        apply peel_krawtchouk_approx_phi hε_pos _ hd_ge3
        have h1 : 2 * (4 / ε) ^ 2 + 4 ≤ ρ₀ * s_max :=
          le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hρs_ge
        have h2 : 2 * (4 / ε) ^ 2 + 3 < (d_perp : ℝ) := by linarith [hd_floor.2]
        have h3 : (d_perp : ℝ) ≤ 2 * (((d_perp - 1) / 2 : ℕ) : ℝ) + 2 := by
          have : d_perp ≤ 2 * ((d_perp - 1) / 2) + 2 := by omega
          exact_mod_cast this
        have h4 : (4 / ε) ^ 2 ≤ (((d_perp - 1) / 2 : ℕ) : ℝ) := by linarith
        calc 4 / ε = Real.sqrt ((4 / ε) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt (((d_perp - 1) / 2 : ℕ) : ℝ) := Real.sqrt_le_sqrt h4
      have hphi_uc : ∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → |u - v| ≤ 1 / (d_perp : ℝ) →
          |phi u - phi v| ≤ ε / 2 := by
        apply phi_uc_bound hε_pos
        have h1 : 2 / ε ^ 2 + 2 ≤ ρ₀ * s_max :=
          le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hρs_ge
        linarith [hd_floor.2]
      -- Probability of Bad1 (`|S(G)| > s_max`) is `< ε_prob / 2` by Chebyshev!
      set Bad1 := Finset.univ.filter (fun G : (Fin (k + r) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) =>
        s_max < ((binHitsOf (K n) G).card : ℝ))
      have hBad1_lt : (Bad1.card : ℝ) / N < ε_prob / 2 := by
        have hcheb := general_hits_chebyshev (m := k + r) (K n) hε_pos hlam_pos
        have h1 : 1 / (ε ^ 2 * lam) < ε_prob / 2 := by
          rw [div_lt_iff₀ (by positivity : 0 < ε ^ 2 * lam)]
          have h2 : 4 / (ε ^ 2 * ε_prob) < B := by linarith
          have h3 : 4 / (ε ^ 2 * ε_prob) < 2 * lam := by linarith
          have h4 := (div_lt_iff₀ (by positivity : 0 < ε ^ 2 * ε_prob)).mp h3
          linarith
        exact lt_of_le_of_lt hcheb h1
      -- Probability of Bad2 (`∃ zero-sum subset of size ≤ d_perp`) is `< ε_prob / 2` by `hsum_trunc`!
      set Bad2 := Finset.univ.filter (fun G : (Fin (k + r) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) =>
        ∃ A ⊆ binHitsOf (K n) G, A.Nonempty ∧ A.card ≤ d_perp ∧ ∑ x ∈ A, x = 0)
      have hBad2_lt : (Bad2.card : ℝ) / N < ε_prob / 2 := by
        have hgb := general_girth_union_bound (m := k + r) (K n) hKn d_perp
        have hd_le_dmax : d_perp ≤ Nat.floor (ρ₀ * (1 + ε) * β * B) := by
          apply Nat.floor_mono; dsimp [s_max]; nlinarith [mul_pos hρ₀_pos (show 0 < 1 + ε by linarith)]
        have hsub : Finset.Ico 2 d_perp ⊆ Finset.Ico 2 (Nat.floor (ρ₀ * (1 + ε) * β * B)) := by
          intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
        have hsum_le : ∑ j ∈ Finset.Ico 2 d_perp, lam ^ j / ((j + 1).factorial : ℝ) * subsetReturnProb (K n) j ≤
            ∑ j ∈ Finset.Ico 2 (Nat.floor (ρ₀ * (1 + ε) * β * B)),
              (β * B) ^ j / ((j + 1).factorial : ℝ) * subsetReturnProb (K n) j := by
          refine le_trans (Finset.sum_le_sum fun j _ => ?_)
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => by
              have : 0 ≤ subsetReturnProb (K n) j := by unfold subsetReturnProb; positivity
              positivity)
          have : 0 ≤ subsetReturnProb (K n) j := by unfold subsetReturnProb; positivity
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (pow_le_pow_left₀ hlam_nn hlam_le_βB j) (by positivity)) this
        exact lt_of_le_of_lt (le_trans hgb hsum_le) htrunc_lt
      -- Every `G ∉ Bad1 ∪ Bad2` satisfies `𝒢`, hence `deterministic_iterated_peeling` yields `W`!
      set Good := Finset.univ.filter (fun G : (Fin (k + r) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) =>
        ∃ W : Submodule (ZMod 2) (Fin (k + r) → ZMod 2),
          Module.finrank (ZMod 2) W = k ∧ ∀ x ∈ binHitsOf (K n) G, x ∉ W)
      have hsub_good : Finset.univ \ (Bad1 ∪ Bad2) ⊆ Good := by
        intro G hG
        rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hG
        have hnot1 : ((binHitsOf (K n) G).card : ℝ) ≤ s_max := by
          have := hG.2.1; simp only [Bad1, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this
          exact this
        have hnot2 : ∀ A ⊆ binHitsOf (K n) G, A.Nonempty → A.card ≤ d_perp → ∑ x ∈ A, x ≠ 0 := by
          intro A hA hne hcard hsum
          exact hG.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, A, hA, hne, hcard, hsum⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          deterministic_iterated_peeling hr2 (binHitsOf (K n) G) hs_max_pos hρ₀_pos hρ₀_lt1
            hε_pos hε_lt hδ₀_pos hd_ge3 hd_floor hnot1 hnot2 hSBar_gt hSBar_last h1_smax hpeel_approx hphi_uc⟩
      have hcard_sdiff : N - ((Bad1 ∪ Bad2).card : ℝ) ≤ (Good.card : ℝ) := by
        let U : Finset ((Fin (k + r) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) := Finset.univ
        have h1 : U.card - (Bad1 ∪ Bad2).card ≤ Good.card := by
          rw [← Finset.card_sdiff_of_subset (Finset.subset_univ (Bad1 ∪ Bad2))]
          exact Finset.card_le_card hsub_good
        have hle_univ : (Bad1 ∪ Bad2).card ≤ U.card := Finset.card_le_univ _
        have h2 : ((U.card - (Bad1 ∪ Bad2).card : ℕ) : ℝ) =
            N - ((Bad1 ∪ Bad2).card : ℝ) := by
          rw [Nat.cast_sub hle_univ]; simp [U, N]
        rw [← h2]; exact_mod_cast h1
      have hunion_le : ((Bad1 ∪ Bad2).card : ℝ) ≤ (Bad1.card : ℝ) + (Bad2.card : ℝ) := by
        exact_mod_cast Finset.card_union_le Bad1 Bad2
      have hGood_ge : 1 - ((Bad1.card : ℝ) / N + (Bad2.card : ℝ) / N) ≤ (Good.card : ℝ) / N := by
        have h1 : N - ((Bad1.card : ℝ) + (Bad2.card : ℝ)) ≤ (Good.card : ℝ) := by linarith
        have h2 := div_le_div_of_nonneg_right h1 hN_pos.le
        have h3 : (N - ((Bad1.card : ℝ) + (Bad2.card : ℝ))) / N = 1 - ((Bad1.card : ℝ) / N + (Bad2.card : ℝ) / N) := by
          field_simp [hN_pos.ne']
        rwa [h3] at h2
      linarith

/-- Helper: if `W ⊂ 𝔽_2^{k+r}` has `finrank W = k` and avoids `binHitsOf K G` (with `0 ∈ K`),
then `G(W) ⊂ 𝔽_2^n` has `finrank = k` and every nonzero `v ∈ G(W)` satisfies `v ∉ K`. -/
lemma linear_code_of_avoiding_subspace {m n k : ℕ} {K : Finset (Fin n → ZMod 2)} (h0K : 0 ∈ K)
    {G : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)}
    {W : Submodule (ZMod 2) (Fin m → ZMod 2)}
    (hW_dim : Module.finrank (ZMod 2) W = k)
    (hW_av : ∀ x ∈ binHitsOf K G, x ∉ W) :
    Module.finrank (ZMod 2) (W.map G) = k ∧ ∀ v ∈ W.map G, v ≠ 0 → v ∉ K := by
  have hinj : Set.InjOn G W := by
    intro x hx y hy hxy
    by_contra hne
    have hdiff_mem : x - y ∈ W := W.sub_mem hx hy
    have hdiff_ne : x - y ≠ 0 := sub_ne_zero.mpr hne
    have hG0 : G (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hhit : x - y ∈ binHitsOf K G :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiff_ne, hG0.symm ▸ h0K⟩
    exact hW_av (x - y) hhit hdiff_mem
  have hker_eq : LinearMap.ker (G.domRestrict W) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    have hGw : G w.1 = 0 := LinearMap.mem_ker.mp hw
    have h0 : G 0 = 0 := map_zero G
    exact Subtype.ext (hinj w.2 W.zero_mem (hGw.trans h0.symm))
  have hdim : Module.finrank (ZMod 2) (W.map G) = k := by
    have hrange : LinearMap.range (G.domRestrict W) = W.map G := by
      ext v; simp [LinearMap.mem_range, Submodule.mem_map]
    have h := LinearMap.finrank_range_add_finrank_ker (G.domRestrict W)
    rw [hrange, hker_eq, finrank_bot, add_zero, hW_dim] at h
    exact h
  refine ⟨hdim, fun v hv hv0 hvK => ?_⟩
  rcases Submodule.mem_map.mp hv with ⟨x, hxW, rfl⟩
  have hx0 : x ≠ 0 := fun h0 => hv0 (by rw [h0, map_zero])
  exact hW_av x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0, hvK⟩) hxW

/-- Membership characterization of `balancedBall n t`: for `2 * t < n`,
`v ∉ balancedBall n t` iff `t + 1 ≤ hammingWt v ∧ hammingWt v ≤ n - t - 1`. -/
lemma not_mem_balancedBall_iff {n t : ℕ} (ht2 : 2 * t < n) (v : Fin n → ZMod 2) :
    v ∉ balancedBall n t ↔ t + 1 ≤ hammingWt v ∧ hammingWt v ≤ n - t - 1 := by
  have hcomp_wt : hammingWt ((fun _ : Fin n => (1 : ZMod 2)) + v) = n - hammingWt v := by
    have hsum : hammingWt v + hammingWt ((fun _ : Fin n => (1 : ZMod 2)) + v) = n := by
      unfold hammingWt
      simp only [Finset.card_filter, ← Finset.sum_add_distrib]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans (by simp : (∑ _i : Fin n, (1 : ℕ)) = n)
      have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases hz2 (v i) with h | h <;> simp [Pi.add_apply, h, show (1 : ZMod 2) + 1 = 0 by decide]
    omega
  have hmem_img : v ∈ (hammingBall (ZMod 2) n t).image (fun x => (fun _ => 1) + x) ↔
      hammingWt ((fun _ : Fin n => (1 : ZMod 2)) + v) ≤ t := by
    constructor
    · rintro hv
      rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
      have h11 : (fun _ : Fin n => (1 : ZMod 2)) + ((fun _ : Fin n => (1 : ZMod 2)) + x) = x := by
        funext i; have : (1 : ZMod 2) + 1 = 0 := by decide
        simp [← add_assoc, this]
      rw [h11]; exact (Finset.mem_filter.mp hx).2
    · intro hwt
      refine Finset.mem_image.mpr ⟨(fun _ => 1) + v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt⟩, ?_⟩
      funext i; have : (1 : ZMod 2) + 1 = 0 := by decide
      simp [← add_assoc, this]
  unfold balancedBall
  rw [Finset.mem_union, not_or, hmem_img, hcomp_wt]
  simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
  have hwt_le : hammingWt v ≤ n := by
    unfold hammingWt; exact (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
  omega

/-- **Theorem 3(b) — Interior or Plotkin moderate-deviation regime (both standard & balanced codes):**
Fix `r ≥ 1` and `0 < c < alphaStar r`. Under `θ₀ ≤ t_n / n < 1/2` and `n (1/2 - t_n / n)^2 → ∞`,
for every `ε_prob > 0`, for all sufficiently large `n` and every `1 ≤ k ≤ n - r`:
1. If `2^k ≤ c B · 2^n / V_2(n, t)`, then with probability `≥ 1 - ε_prob`, `G` admits a
   `k`-dim subspace `W` whose image `G(W)` is an `[n, k, t+1]_2` binary linear code.
2. If `2^k ≤ c (B - log 2) · 2^n / (2 V_2(n, t))`, then with probability `≥ 1 - ε_prob`, `G` admits a
   `k`-dim subspace `W` whose image `G(W)` is a balanced `[n, k]_2` binary linear code (all nonzero
   codewords of weight in `[t+1, n - t - 1]`). -/
theorem codim4_peeling_interior_plotkin (r : ℕ) (hr1 : 1 ≤ r) (c : ℝ) (hc0 : 0 < c) (hc : c < alphaStar r)
    (θ₀ : ℝ) (hθ₀ : 0 < θ₀) (hθ₀' : θ₀ < 1 / 2)
    (t : ℕ → ℕ)
    (ht_range : ∀ᶠ n : ℕ in atTop, θ₀ ≤ (t n : ℝ) / (n : ℝ) ∧ (t n : ℝ) / (n : ℝ) < 1 / 2)
    (hnu2 : Tendsto (fun n : ℕ => (n : ℝ) * (1 / 2 - (t n : ℝ) / (n : ℝ)) ^ 2) atTop atTop) :
    (∀ ε_prob : ℝ, 0 < ε_prob →
      ∀ᶠ n : ℕ in atTop,
        ∀ k : ℕ, 1 ≤ k → k + r ≤ n →
          let B : ℝ := -Real.log (((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n)
          (2 : ℝ) ^ k ≤ c * B * ((2 : ℝ) ^ n / ((hammingBall (ZMod 2) n (t n)).card : ℝ)) →
          1 - ε_prob ≤
            ((Finset.univ.filter (fun G : (Fin (k + r) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) =>
              ∃ W : Submodule (ZMod 2) (Fin (k + r) → ZMod 2),
                Module.finrank (ZMod 2) W = k ∧
                Module.finrank (ZMod 2) (W.map G) = k ∧
                ∀ v ∈ W.map G, v ≠ 0 → t n + 1 ≤ hammingWt v)).card : ℝ) /
              (Fintype.card ((Fin (k + r) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) : ℝ)) ∧
    (∀ ε_prob : ℝ, 0 < ε_prob →
      ∀ᶠ n : ℕ in atTop,
        ∀ k : ℕ, 1 ≤ k → k + r ≤ n →
          let B : ℝ := -Real.log (((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n)
          (2 : ℝ) ^ k ≤ c * (B - Real.log 2) * ((2 : ℝ) ^ n / (2 * ((hammingBall (ZMod 2) n (t n)).card : ℝ))) →
          1 - ε_prob ≤
            ((Finset.univ.filter (fun G : (Fin (k + r) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) =>
              ∃ W : Submodule (ZMod 2) (Fin (k + r) → ZMod 2),
                Module.finrank (ZMod 2) W = k ∧
                Module.finrank (ZMod 2) (W.map G) = k ∧
                ∀ v ∈ W.map G, v ≠ 0 → t n + 1 ≤ hammingWt v ∧ hammingWt v ≤ n - t n - 1)).card : ℝ) /
              (Fintype.card ((Fin (k + r) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) : ℝ)) := by
  have hcs := circuit_sums_interior_plotkin θ₀ hθ₀ hθ₀' t ht_range hnu2
  obtain ⟨_, _, _, _, hreg⟩ := app_returns_interior_plotkin θ₀ hθ₀ hθ₀' t ht_range hnu2
  have hB_top : Tendsto (fun n : ℕ => -Real.log (((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n)) atTop atTop := by
    rw [Filter.tendsto_atTop]; intro M
    filter_upwards [hreg, hnu2.eventually (Filter.eventually_ge_atTop (M / 2))] with n hn hnu
    linarith [hn.1]
  have h2t_lt : ∀ᶠ n : ℕ in atTop, 2 * t n < n := by
    filter_upwards [ht_range, eventually_ge_atTop 1] with n ⟨_, hlt⟩ hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h1 : (2 : ℝ) * (t n : ℝ) < (n : ℝ) := by
      have := (div_lt_iff₀ hn_pos).mp hlt; linarith
    exact_mod_cast h1
  constructor
  · -- Part 1: Standard `[n, k, t+1]_2` linear codes.
    have hmain := codim4_peeling_for_family r hr1 c hc0 hc (fun n => hammingBall (ZMod 2) n (t n))
      (Eventually.of_forall fun n => Finset.card_pos.mp (card_hammingBall_pos n (t n)))
      hB_top
      (fun β η₀ hβ hη _ lam d hcond => by
        have h := (hcs.1 β η₀ hβ hη lam d hcond).1
        simpa only [subsetReturnProb_hammingBall] using h)
      (fun β' hβ'0 hβ'1 lam M hcond => by
        have h := (hcs.2 β' hβ'0 hβ'1 lam M hcond).1
        simpa only [subsetReturnProb_hammingBall] using h)
    intro ε_prob hε_prob
    filter_upwards [hmain ε_prob hε_prob] with n hn
    intro k hk1 hkr B h2k
    have h1 := hn k hk1 hkr h2k
    refine le_trans h1 (div_le_div_of_nonneg_right ?_ (by positivity))
    exact_mod_cast Finset.card_le_card fun G hG => by
      rw [Finset.mem_filter] at hG ⊢
      rcases hG.2 with ⟨W, hW_dim, hW_av⟩
      have h0K : (0 : Fin n → ZMod 2) ∈ hammingBall (ZMod 2) n (t n) := by
        simp [hammingBall, hammingWt]
      obtain ⟨hdim, hmiss⟩ := linear_code_of_avoiding_subspace h0K hW_dim hW_av
      refine ⟨Finset.mem_univ _, W, hW_dim, hdim, fun v hv hv0 => ?_⟩
      have hnot := hmiss v hv hv0
      simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      omega
  · -- Part 2: Balanced binary linear codes (`K_n = balancedBall n (t n)`).
    have hBbal_eq : ∀ᶠ n : ℕ in atTop,
        -Real.log (((balancedBall n (t n)).card : ℝ) / (2 : ℝ) ^ n) =
        -Real.log (((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n) - Real.log 2 := by
      filter_upwards [h2t_lt] with n ht2
      rw [card_balancedBall ht2]; push_cast
      have hV_pos : (0 : ℝ) < ((hammingBall (ZMod 2) n (t n)).card : ℝ) := by
        exact_mod_cast card_hammingBall_pos n (t n)
      rw [mul_div_assoc, Real.log_mul (by norm_num) (by positivity)]
      ring
    have hBbal_top : Tendsto (fun n : ℕ => -Real.log (((balancedBall n (t n)).card : ℝ) / (2 : ℝ) ^ n)) atTop atTop := by
      refine Filter.Tendsto.congr' (hBbal_eq.mono fun _ h => h.symm) ?_
      exact Filter.Tendsto.atTop_add hB_top tendsto_const_nhds
    have hmain := codim4_peeling_for_family r hr1 c hc0 hc (fun n => balancedBall n (t n))
      (Eventually.of_forall fun n => ⟨0, Finset.mem_union_left _ (by simp [hammingBall, hammingWt])⟩)
      hBbal_top
      (fun β η₀ hβ hη hη1 lam d hcond => by
        have hcond' : ∀ᶠ n : ℕ in atTop,
            let B : ℝ := -Real.log (((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n)
            0 ≤ lam n ∧ lam n ≤ β * B ∧ (d n : ℝ) ≤ β * B ∧
            ∀ j, 2 ≤ j → j < d n → (lam n) ^ j / ((j + 1).factorial : ℝ) ≤ Real.exp ((1 - η₀) * B) := by
          filter_upwards [hcond, hBbal_eq] with n hcn hBeq
          intro B
          rw [hBeq] at hcn
          have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          refine ⟨hcn.1, by nlinarith [hcn.2.1], by nlinarith [hcn.2.2.1], fun j hj1 hj2 => ?_⟩
          refine le_trans (hcn.2.2.2 j hj1 hj2) (Real.exp_le_exp.mpr ?_)
          nlinarith
        exact (hcs.1 β η₀ hβ hη lam d hcond').2)
      (fun β' hβ'0 hβ'1 lam M hcond => by
        have hcond' : ∀ᶠ n : ℕ in atTop,
            let B : ℝ := -Real.log (((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n)
            0 ≤ lam n ∧ lam n ≤ β' * B := by
          filter_upwards [hcond, hBbal_eq] with n hcn hBeq
          intro B; rw [hBeq] at hcn
          have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          exact ⟨hcn.1, by nlinarith [hcn.2]⟩
        exact (hcs.2 β' hβ'0 hβ'1 lam M hcond').2)
    intro ε_prob hε_prob
    filter_upwards [hmain ε_prob hε_prob, h2t_lt, hBbal_eq] with n hn ht2 hBeq
    intro k hk1 hkr B h2k
    have h2k' : (2 : ℝ) ^ k ≤ c * (-Real.log (((balancedBall n (t n)).card : ℝ) / (2 : ℝ) ^ n)) *
        ((2 : ℝ) ^ n / ((balancedBall n (t n)).card : ℝ)) := by
      rw [hBeq, card_balancedBall ht2]; push_cast; exact h2k
    have h1 := hn k hk1 hkr h2k'
    refine le_trans h1 (div_le_div_of_nonneg_right ?_ (by positivity))
    exact_mod_cast Finset.card_le_card fun G hG => by
      rw [Finset.mem_filter] at hG ⊢
      rcases hG.2 with ⟨W, hW_dim, hW_av⟩
      have h0K : (0 : Fin n → ZMod 2) ∈ balancedBall n (t n) :=
        Finset.mem_union_left _ (by simp [hammingBall, hammingWt])
      obtain ⟨hdim, hmiss⟩ := linear_code_of_avoiding_subspace h0K hW_dim hW_av
      refine ⟨Finset.mem_univ _, W, hW_dim, hdim, fun v hv hv0 => ?_⟩
      exact (not_mem_balancedBall_iff ht2 v).mp (hmiss v hv hv0)

/-- **Theorem 3(b) — Diverging sublinear regime (`t_n → ∞`, `t_n / n → 0`, both standard & balanced codes):**
Fix `r ≥ 1` and `0 < c < alphaStar r`. Under `t_n → ∞` and `t_n / n → 0`,
for every `ε_prob > 0`, for all sufficiently large `n` and every `1 ≤ k ≤ n - r`:
1. If `2^k ≤ c B · 2^n / V_2(n, t)`, then with probability `≥ 1 - ε_prob`, `G` admits a
   `k`-dim subspace `W` whose image `G(W)` is an `[n, k, t+1]_2` binary linear code.
2. If `2^k ≤ c (B - log 2) · 2^n / (2 V_2(n, t))`, then with probability `≥ 1 - ε_prob`, `G` admits a
   `k`-dim subspace `W` whose image `G(W)` is a balanced `[n, k]_2` binary linear code. -/
theorem codim4_peeling_sublinear (r : ℕ) (hr1 : 1 ≤ r) (c : ℝ) (hc0 : 0 < c) (hc : c < alphaStar r)
    (t : ℕ → ℕ)
    (ht_top : Tendsto (fun n : ℕ => (t n : ℝ)) atTop atTop)
    (ht_zero : Tendsto (fun n : ℕ => (t n : ℝ) / (n : ℝ)) atTop (nhds 0)) :
    (∀ ε_prob : ℝ, 0 < ε_prob →
      ∀ᶠ n : ℕ in atTop,
        ∀ k : ℕ, 1 ≤ k → k + r ≤ n →
          let B : ℝ := -Real.log (((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n)
          (2 : ℝ) ^ k ≤ c * B * ((2 : ℝ) ^ n / ((hammingBall (ZMod 2) n (t n)).card : ℝ)) →
          1 - ε_prob ≤
            ((Finset.univ.filter (fun G : (Fin (k + r) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) =>
              ∃ W : Submodule (ZMod 2) (Fin (k + r) → ZMod 2),
                Module.finrank (ZMod 2) W = k ∧
                Module.finrank (ZMod 2) (W.map G) = k ∧
                ∀ v ∈ W.map G, v ≠ 0 → t n + 1 ≤ hammingWt v)).card : ℝ) /
              (Fintype.card ((Fin (k + r) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) : ℝ)) ∧
    (∀ ε_prob : ℝ, 0 < ε_prob →
      ∀ᶠ n : ℕ in atTop,
        ∀ k : ℕ, 1 ≤ k → k + r ≤ n →
          let B : ℝ := -Real.log (((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n)
          (2 : ℝ) ^ k ≤ c * (B - Real.log 2) * ((2 : ℝ) ^ n / (2 * ((hammingBall (ZMod 2) n (t n)).card : ℝ))) →
          1 - ε_prob ≤
            ((Finset.univ.filter (fun G : (Fin (k + r) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) =>
              ∃ W : Submodule (ZMod 2) (Fin (k + r) → ZMod 2),
                Module.finrank (ZMod 2) W = k ∧
                Module.finrank (ZMod 2) (W.map G) = k ∧
                ∀ v ∈ W.map G, v ≠ 0 → t n + 1 ≤ hammingWt v ∧ hammingWt v ≤ n - t n - 1)).card : ℝ) /
              (Fintype.card ((Fin (k + r) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) : ℝ)) := by
  have hcs := circuit_sums_sublinear t ht_top ht_zero
  have hB_lim := hcs.1
  have hB_top : Tendsto (fun n : ℕ => -Real.log (((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n)) atTop atTop := by
    rw [Filter.tendsto_atTop]; intro M
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    filter_upwards [hB_lim.eventually (lt_mem_nhds (by linarith : Real.log 2 / 2 < Real.log 2)),
      eventually_ge_atTop (Nat.ceil (2 * max M 1 / Real.log 2) + 1)] with n hBn hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h1 := (lt_div_iff₀ hn_pos).mp hBn
    have h2 : 2 * max M 1 / Real.log 2 ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil _ ≤ n))
    have h3 : max M 1 ≤ (Real.log 2 / 2) * (n : ℝ) := by
      have := (div_le_iff₀ hlog2).mp h2; linarith
    linarith [le_max_left M 1]
  have h2t_lt : ∀ᶠ n : ℕ in atTop, 2 * t n < n := by
    filter_upwards [ht_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      eventually_ge_atTop 1] with n hlt hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h1 : (2 : ℝ) * (t n : ℝ) < (n : ℝ) := by
      have := (div_lt_iff₀ hn_pos).mp hlt; linarith
    exact_mod_cast h1
  constructor
  · -- Part 1: Standard `[n, k, t+1]_2` linear codes.
    have hmain := codim4_peeling_for_family r hr1 c hc0 hc (fun n => hammingBall (ZMod 2) n (t n))
      (Eventually.of_forall fun n => Finset.card_pos.mp (card_hammingBall_pos n (t n)))
      hB_top
      (fun β η₀ hβ hη _ lam d hcond => by
        have h := (hcs.2.1 β η₀ hβ hη lam d hcond).1
        simpa only [subsetReturnProb_hammingBall] using h)
      (fun β' hβ'0 hβ'1 lam M hcond => by
        have h := (hcs.2.2 β' hβ'0 hβ'1 lam M hcond).1
        simpa only [subsetReturnProb_hammingBall] using h)
    intro ε_prob hε_prob
    filter_upwards [hmain ε_prob hε_prob] with n hn
    intro k hk1 hkr B h2k
    have h1 := hn k hk1 hkr h2k
    refine le_trans h1 (div_le_div_of_nonneg_right ?_ (by positivity))
    exact_mod_cast Finset.card_le_card fun G hG => by
      rw [Finset.mem_filter] at hG ⊢
      rcases hG.2 with ⟨W, hW_dim, hW_av⟩
      have h0K : (0 : Fin n → ZMod 2) ∈ hammingBall (ZMod 2) n (t n) := by
        simp [hammingBall, hammingWt]
      obtain ⟨hdim, hmiss⟩ := linear_code_of_avoiding_subspace h0K hW_dim hW_av
      refine ⟨Finset.mem_univ _, W, hW_dim, hdim, fun v hv hv0 => ?_⟩
      have hnot := hmiss v hv hv0
      simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      omega
  · -- Part 2: Balanced binary linear codes (`K_n = balancedBall n (t n)`).
    have hBbal_eq : ∀ᶠ n : ℕ in atTop,
        -Real.log (((balancedBall n (t n)).card : ℝ) / (2 : ℝ) ^ n) =
        -Real.log (((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n) - Real.log 2 := by
      filter_upwards [h2t_lt] with n ht2
      rw [card_balancedBall ht2]; push_cast
      have hV_pos : (0 : ℝ) < ((hammingBall (ZMod 2) n (t n)).card : ℝ) := by
        exact_mod_cast card_hammingBall_pos n (t n)
      rw [mul_div_assoc, Real.log_mul (by norm_num) (by positivity)]
      ring
    have hBbal_top : Tendsto (fun n : ℕ => -Real.log (((balancedBall n (t n)).card : ℝ) / (2 : ℝ) ^ n)) atTop atTop := by
      refine Filter.Tendsto.congr' (hBbal_eq.mono fun _ h => h.symm) ?_
      exact Filter.Tendsto.atTop_add hB_top tendsto_const_nhds
    have hmain := codim4_peeling_for_family r hr1 c hc0 hc (fun n => balancedBall n (t n))
      (Eventually.of_forall fun n => ⟨0, Finset.mem_union_left _ (by simp [hammingBall, hammingWt])⟩)
      hBbal_top
      (fun β η₀ hβ hη hη1 lam d hcond => by
        have hcond' : ∀ᶠ n : ℕ in atTop,
            let B : ℝ := -Real.log (((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n)
            0 ≤ lam n ∧ lam n ≤ β * B ∧ (d n : ℝ) ≤ β * B ∧
            ∀ j, 2 ≤ j → j < d n → (lam n) ^ j / ((j + 1).factorial : ℝ) ≤ Real.exp ((1 - η₀) * B) := by
          filter_upwards [hcond, hBbal_eq] with n hcn hBeq
          intro B
          rw [hBeq] at hcn
          have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          refine ⟨hcn.1, by nlinarith [hcn.2.1], by nlinarith [hcn.2.2.1], fun j hj1 hj2 => ?_⟩
          refine le_trans (hcn.2.2.2 j hj1 hj2) (Real.exp_le_exp.mpr ?_)
          nlinarith
        exact (hcs.2.1 β η₀ hβ hη lam d hcond').2)
      (fun β' hβ'0 hβ'1 lam M hcond => by
        have hcond' : ∀ᶠ n : ℕ in atTop,
            let B : ℝ := -Real.log (((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n)
            0 ≤ lam n ∧ lam n ≤ β' * B := by
          filter_upwards [hcond, hBbal_eq] with n hcn hBeq
          intro B; rw [hBeq] at hcn
          have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          exact ⟨hcn.1, by nlinarith [hcn.2]⟩
        exact (hcs.2.2 β' hβ'0 hβ'1 lam M hcond').2)
    intro ε_prob hε_prob
    filter_upwards [hmain ε_prob hε_prob, h2t_lt, hBbal_eq] with n hn ht2 hBeq
    intro k hk1 hkr B h2k
    have h2k' : (2 : ℝ) ^ k ≤ c * (-Real.log (((balancedBall n (t n)).card : ℝ) / (2 : ℝ) ^ n)) *
        ((2 : ℝ) ^ n / ((balancedBall n (t n)).card : ℝ)) := by
      rw [hBeq, card_balancedBall ht2]; push_cast; exact h2k
    have h1 := hn k hk1 hkr h2k'
    refine le_trans h1 (div_le_div_of_nonneg_right ?_ (by positivity))
    exact_mod_cast Finset.card_le_card fun G hG => by
      rw [Finset.mem_filter] at hG ⊢
      rcases hG.2 with ⟨W, hW_dim, hW_av⟩
      have h0K : (0 : Fin n → ZMod 2) ∈ balancedBall n (t n) :=
        Finset.mem_union_left _ (by simp [hammingBall, hammingWt])
      obtain ⟨hdim, hmiss⟩ := linear_code_of_avoiding_subspace h0K hW_dim hW_av
      refine ⟨Finset.mem_univ _, W, hW_dim, hdim, fun v hv hv0 => ?_⟩
      exact (not_mem_balancedBall_iff ht2 v).mp (hmiss v hv hv0)

end InfoTheory.PaperProofs.GilbertVarshamovStoppedSieve

