import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateTheorem
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.CayleyAndWalk

/-!
# Theorem 3 (Constant-`δ` Concatenation, Cayley Expander Walks, and Markov-Chain Converse)

Formalizes Theorem 3 (`thm:const-delta`):
- Part (a): Constant-`δ` independent-multiplier failure bound and GMD distance via
  `exists_inner_code_const_delta` and `theorem1a_finite_failure`.
- Part (b): Monotonicity of `g(t) = log₂(1 + t) - δ_in log₂((1+t)/(1-t))` on `[0, 1 - 2δ]`,
  Cayley expander-walk seed-rate inequality (eq. `cayley-seed`), and finite-blocklength
  two-sided failure bound for random walks on any symmetric `d`-regular expander on `F^×`
  combining Lemma 5, Lemma 6, and Lemma 2.
- Part (c): Exact finite-blocklength Markov-chain converse
  `E_α[z(s')^{W_f(α)}] ≥ (d / (Q - 1)) (z(s')^{d_in} / d)^n` and its asymptotic rate lower
  bound (eq. `markov-converse`).
-/

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Finset BigOperators
open Filter
open scoped Classical

noncomputable section

/-! ### Part (b): `g(t)` Monotonicity and Seed-Rate Bound (eq. `cayley-seed`) -/

/-- `γ(δ, r, τ) = r_crit(δ) - δ_in * log₂((1 - δ) / δ)`. -/
def gammaParam (δ δ_in : ℝ) : ℝ := rCrit δ - δ_in * log2 ((1 - δ) / δ)

/-- Function `g(t) = log₂(1 + t) - δ_in * log₂((1 + t) / (1 - t))` on `[0, 1 - 2δ]`. -/
def gTilt (δ_in t : ℝ) : ℝ := log2 (1 + t) - δ_in * log2 ((1 + t) / (1 - t))

/-- Exact identity: `gTilt δ_in (1 - 2δ) = gammaParam δ δ_in`. -/
lemma gTilt_at_opt {δ δ_in : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    gTilt δ_in (1 - 2 * δ) = gammaParam δ δ_in := by
  rw [gTilt, gammaParam, rCrit]
  have h1 : 1 + (1 - 2 * δ) = 2 * (1 - δ) := by ring
  have h2 : 1 - (1 - 2 * δ) = 2 * δ := by ring
  rw [h1, h2]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : log2 (2 * (1 - δ)) = 1 + log2 (1 - δ) := by
    rw [log2, log2, Real.log_mul (by norm_num) (by linarith), add_div, div_self hlog2.ne']
  have h4 : (2 * (1 - δ)) / (2 * δ) = (1 - δ) / δ := by ring
  rw [h3, h4]

/-- Exact identity: `(1 / m) * log₂(z(s')^{δ_in m} / U(s')) = gTilt δ_in s'`. -/
lemma log2_B_div_U_eq_gTilt {m : ℕ} (hm : 1 ≤ m) {s' δ_in : ℝ} (hs0 : 0 < s') (hs1 : s' < 1) :
    log2 ((zParam s') ^ (δ_in * (m : ℝ)) / UParam m s') / (m : ℝ) = gTilt δ_in s' := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hz0 : 0 < zParam s' := div_pos (by linarith) (by linarith)
  have hU0 : 0 < UParam m s' := by rw [UParam]; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [log2, Real.log_div (Real.rpow_pos_of_pos hz0 _).ne' hU0.ne', Real.log_rpow hz0]
  rw [UParam, Real.log_inv, Real.log_pow, sub_neg_eq_add]
  have hlogz : Real.log (zParam s') = -Real.log ((1 + s') / (1 - s')) := by
    rw [zParam, ← Real.log_inv, inv_div]
  rw [hlogz, gTilt, log2, log2]
  field_simp [hm_pos.ne', hlog2.ne']
  ring

/-- `gTilt δ_in` is monotone increasing on `[0, 1 - 2δ]` whenever `δ_in ≤ δ` (Theorem 3, Step 3). -/
lemma gTilt_monotoneOn {δ δ_in : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hdin : δ_in ≤ δ) :
    MonotoneOn (gTilt δ_in) (Set.Icc 0 (1 - 2 * δ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) (1 - 2 * δ),
      HasDerivAt (gTilt δ_in) ((1 - t - 2 * δ_in) / ((1 - t ^ 2) * Real.log 2)) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 - 2 * δ := ht.2
    have h1p : 0 < 1 + t := by linarith
    have h1m : 0 < 1 - t := by linarith
    have hd1 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + t)) t :=
      ((hasDerivAt_id t).const_add 1).log h1p.ne'
    have hd2 : HasDerivAt (fun x => Real.log (1 - x)) ((-1) / (1 - t)) t :=
      ((hasDerivAt_id t).const_sub 1).log h1m.ne'
    have hdiv_log : ∀ᶠ x in nhds t, log2 ((1 + x) / (1 - x)) = log2 (1 + x) - log2 (1 - x) := by
      filter_upwards [Ioo_mem_nhds (by linarith : -1 < t) (by linarith : t < 1)] with x hx
      rw [log2, log2, log2, Real.log_div (by linarith [hx.1]) (by linarith [hx.2]), sub_div]
    have hd_sub : HasDerivAt (fun x => log2 (1 + x) - log2 (1 - x))
        ((1 / (1 + t)) / Real.log 2 - ((-1) / (1 - t)) / Real.log 2) t :=
      (hd1.div_const (Real.log 2)).sub (hd2.div_const (Real.log 2))
    have hd_ratio : HasDerivAt (fun x => log2 ((1 + x) / (1 - x)))
        ((1 / (1 + t)) / Real.log 2 - ((-1) / (1 - t)) / Real.log 2) t :=
      hd_sub.congr_of_eventuallyEq hdiv_log
    have hd_g := (hd1.div_const (Real.log 2)).sub (hd_ratio.const_mul δ_in)
    have hfn : gTilt δ_in =
        (fun x => Real.log (1 + x) / Real.log 2) - fun y => δ_in * log2 ((1 + y) / (1 - y)) := by
      ext x; simp [gTilt, log2]
    rw [hfn]
    convert hd_g using 1
    have h1t2 : 1 - t ^ 2 ≠ 0 := by nlinarith
    field_simp [h1p.ne', h1m.ne', h1t2, hlog2.ne']
    ring
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 - 2 * δ))
  · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht' := interior_subset ht
    rw [(hderiv t ht').deriv]
    have hnum : 0 ≤ 1 - t - 2 * δ_in := by linarith [ht'.2, hdin]
    have hden : 0 < (1 - t ^ 2) * Real.log 2 := by
      have : 0 < 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2, hδ0]
      exact mul_pos this hlog2
    exact div_nonneg hnum hden.le

/-- **Theorem 3(b) (Cayley Expander Seed-Rate Bound — eq. `cayley-seed`).** -/
theorem theorem3b_seed_rate_bound {m Q : ℕ} (hm : 1 ≤ m) (hQ : 2 ≤ Q)
    {δ δ_in s' ν d : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hdin : δ_in ≤ δ)
    (hs'0 : 0 < s') (hs'le : s' ≤ 1 - 2 * δ) (hν : 0 < ν) (hd0 : 0 < d)
    (hd_le : d ≤ 32 * Real.log (4 * (Q : ℝ)) / ν ^ 2 *
      ((zParam s') ^ (δ_in * (m : ℝ)) / UParam m s') ^ 2) :
    log2 d / (m : ℝ) ≤
      2 * gammaParam δ δ_in +
        (log2 (32 * Real.log (4 * (Q : ℝ))) + 2 * log2 (1 / ν)) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs'1 : s' < 1 := by linarith
  have hlog4Q : 0 < Real.log (4 * (Q : ℝ)) := Real.log_pos (by
    have : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    linarith)
  have hBU_pos : 0 < (zParam s') ^ (δ_in * (m : ℝ)) / UParam m s' := by
    have hz0 : 0 < zParam s' := div_pos (by linarith) (by linarith)
    have hU0 : 0 < UParam m s' := by rw [UParam]; positivity
    exact div_pos (Real.rpow_pos_of_pos hz0 _) hU0
  have hlog_d : log2 d ≤ log2 (32 * Real.log (4 * (Q : ℝ)) / ν ^ 2 *
      ((zParam s') ^ (δ_in * (m : ℝ)) / UParam m s') ^ 2) := by
    rw [log2, log2]
    exact div_le_div_of_nonneg_right (Real.log_le_log hd0 hd_le) hlog2.le
  have hlog_rhs : log2 (32 * Real.log (4 * (Q : ℝ)) / ν ^ 2 *
      ((zParam s') ^ (δ_in * (m : ℝ)) / UParam m s') ^ 2) =
      log2 (32 * Real.log (4 * (Q : ℝ))) + 2 * log2 (1 / ν) +
      2 * log2 ((zParam s') ^ (δ_in * (m : ℝ)) / UParam m s') := by
    rw [log2, Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (sq_pos_of_pos hν).ne',
      Real.log_pow, Real.log_pow, log2, log2, log2, one_div, Real.log_inv]
    push_cast
    field_simp [hlog2.ne']
    ring
  have hg_le : log2 ((zParam s') ^ (δ_in * (m : ℝ)) / UParam m s') / (m : ℝ) ≤
      gammaParam δ δ_in := by
    rw [log2_B_div_U_eq_gTilt hm hs'0 hs'1, ← gTilt_at_opt hδ0 hδ1]
    exact gTilt_monotoneOn hδ0 hδ1 hdin ⟨hs'0.le, hs'le⟩ ⟨by linarith, le_rfl⟩ hs'le
  have hdiv := div_le_div_of_nonneg_right (hlog_d.trans_eq hlog_rhs) hm_pos.le
  calc log2 d / (m : ℝ)
      ≤ (log2 (32 * Real.log (4 * (Q : ℝ))) + 2 * log2 (1 / ν) +
          2 * log2 ((zParam s') ^ (δ_in * (m : ℝ)) / UParam m s')) / (m : ℝ) := hdiv
    _ = 2 * (log2 ((zParam s') ^ (δ_in * (m : ℝ)) / UParam m s') / (m : ℝ)) +
          (log2 (32 * Real.log (4 * (Q : ℝ))) + 2 * log2 (1 / ν)) / (m : ℝ) := by ring
    _ ≤ 2 * gammaParam δ δ_in +
          (log2 (32 * Real.log (4 * (Q : ℝ))) + 2 * log2 (1 / ν)) / (m : ℝ) := by linarith

/-! ### Part (b): Walk Moment Bound Connecting Lemma 6 to Concatenated Codewords -/

/-- Exact matrix-vector expectation of a length-`n` Markov walk starting from `Unif(Fin N₀)`
    with diagonal weights `D : Fin n → Fin N₀ → ℝ`:
    `E_walk[∏_{i=0}^{n-1} D_i(α_i)] = ⟨u₀, D_{n-1} P D_{n-2} P ⋯ P D_0 u₀⟩`. -/
def markovWalkProb {N₀ : ℕ} (P : Matrix (Fin N₀) (Fin N₀) ℝ) :
    (n : ℕ) → (Fin n → Fin N₀) → ℝ
  | 0, _ => 1
  | 1, _ => ((N₀ : ℝ)⁻¹)
  | n + 2, α => markovWalkProb P (n + 1) (fun i => α i.castSucc) *
      P (α (Fin.last n).castSucc) (α (Fin.last (n + 1)))

/-- Helper: expectation of a diagonal product over a Markov walk equals `⟨u₀, v_end⟩`
    where `v_end` applies `D_i` and `P` sequentially. -/
def walkStepVec {N₀ : ℕ} (P : Matrix (Fin N₀) (Fin N₀) ℝ) :
    (n : ℕ) → (Fin n → Fin N₀ → ℝ) → (Fin N₀ → ℝ)
  | 0, _ => fun _ => (Real.sqrt (N₀ : ℝ))⁻¹
  | 1, D => fun x => D 0 x * (Real.sqrt (N₀ : ℝ))⁻¹
  | n + 2, D =>
    let vprev := walkStepVec P (n + 1) (fun i => D i.castSucc)
    fun x => D (Fin.last (n + 1)) x * P.mulVec vprev x

lemma markovWalk_expect_eq_inner {N₀ : ℕ} (hN₀ : 0 < N₀)
    (P : Matrix (Fin N₀) (Fin N₀) ℝ) (hsym : P.transpose = P) :
    ∀ (n : ℕ) (hn : 1 ≤ n) (D : Fin n → Fin N₀ → ℝ),
      ∑ α : Fin n → Fin N₀, markovWalkProb P n α * ∏ i : Fin n, D i (α i) =
        ∑ x : Fin N₀, (Real.sqrt (N₀ : ℝ))⁻¹ * walkStepVec P n D x := by
  have hNpos : (0 : ℝ) < (N₀ : ℝ) := by positivity
  have hsqN : (Real.sqrt (N₀ : ℝ)) ^ 2 = (N₀ : ℝ) := Real.sq_sqrt hNpos.le
  -- Prove stronger vector identity by induction on `k`: for every `x : Fin N₀`,
  -- `∑_{α : Fin (k+1) → Fin N₀, α (last k) = x} markovWalkProb P (k+1) α * ∏ i, D i (α i) = (√N₀)⁻¹ * walkStepVec P (k+1) D x`
  have hvec : ∀ (k : ℕ) (D : Fin (k + 1) → Fin N₀ → ℝ) (x : Fin N₀),
      ∑ α ∈ Finset.univ.filter (fun α : Fin (k + 1) → Fin N₀ => α (Fin.last k) = x),
        markovWalkProb P (k + 1) α * ∏ i : Fin (k + 1), D i (α i) =
        (Real.sqrt (N₀ : ℝ))⁻¹ * walkStepVec P (k + 1) D x := by
    intro k
    induction k with
    | zero =>
      intro D x
      -- Only one function `α : Fin 1 → Fin N₀` has `α 0 = x`, namely `fun _ => x`
      have hfilt : Finset.univ.filter (fun α : Fin 1 → Fin N₀ => α (Fin.last 0) = x) =
          {fun _ => x} := by
        ext α
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h; funext i; fin_cases i; exact h
        · rintro rfl; rfl
      rw [hfilt, Finset.sum_singleton]
      simp only [markovWalkProb, walkStepVec]
      rw [Fin.prod_univ_one]
      have hinv : (Real.sqrt (N₀ : ℝ))⁻¹ * (Real.sqrt (N₀ : ℝ))⁻¹ = ((N₀ : ℝ)⁻¹) := by
        rw [← mul_inv, ← sq, hsqN]
      calc ((N₀ : ℝ)⁻¹) * D 0 x = ((Real.sqrt (N₀ : ℝ))⁻¹ * (Real.sqrt (N₀ : ℝ))⁻¹) * D 0 x := by rw [hinv]
        _ = (Real.sqrt (N₀ : ℝ))⁻¹ * (D 0 x * (Real.sqrt (N₀ : ℝ))⁻¹) := by ring
    | succ k ih =>
      intro D x
      -- Split `α : Fin (k + 2) → Fin N₀` into prefix `β : Fin (k + 1) → Fin N₀` (with `α (last (k+1)) = x`)
      have hbij : ∑ α ∈ Finset.univ.filter (fun α : Fin (k + 2) → Fin N₀ => α (Fin.last (k + 1)) = x),
            markovWalkProb P (k + 2) α * ∏ i : Fin (k + 2), D i (α i) =
          ∑ β : Fin (k + 1) → Fin N₀,
            (markovWalkProb P (k + 1) β * ∏ i : Fin (k + 1), D i.castSucc (β i)) *
              (P (β (Fin.last k)) x * D (Fin.last (k + 1)) x) := by
        refine Finset.sum_nbij (fun α i => α i.castSucc) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro α₁ hα₁ α₂ hα₂ heq
          have h1 : α₁ (Fin.last (k + 1)) = x := (Finset.mem_filter.mp (Finset.mem_coe.mp hα₁)).2
          have h2 : α₂ (Fin.last (k + 1)) = x := (Finset.mem_filter.mp (Finset.mem_coe.mp hα₂)).2
          funext i
          refine Fin.lastCases ?_ ?_ i
          · exact h1.trans h2.symm
          · intro j; exact congrFun heq j
        · intro β _
          refine ⟨Fin.snoc β x, Finset.mem_coe.mpr (by simp), ?_⟩
          ext i; simp
        · intro α hα
          have hx : α (Fin.last (k + 1)) = x := (Finset.mem_filter.mp hα).2
          simp only [markovWalkProb, Fin.prod_univ_castSucc, hx]
          ring
      rw [hbij]
      -- Group `β` by `y = β (Fin.last k)`
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun β : Fin (k + 1) → Fin N₀ => β (Fin.last k))
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      have hgroup : ∀ y : Fin N₀,
          ∑ β ∈ Finset.univ.filter (fun β : Fin (k + 1) → Fin N₀ => β (Fin.last k) = y),
            (markovWalkProb P (k + 1) β * ∏ i : Fin (k + 1), D i.castSucc (β i)) *
              (P (β (Fin.last k)) x * D (Fin.last (k + 1)) x) =
          ((Real.sqrt (N₀ : ℝ))⁻¹ * walkStepVec P (k + 1) (fun i => D i.castSucc) y) *
            (P x y * D (Fin.last (k + 1)) x) := by
        intro y
        have hPxy : P y x = P x y := by
          have := congrFun (congrFun hsym x) y
          simpa [Matrix.transpose_apply] using this
        have h1 : ∑ β ∈ Finset.univ.filter (fun β : Fin (k + 1) → Fin N₀ => β (Fin.last k) = y),
              (markovWalkProb P (k + 1) β * ∏ i : Fin (k + 1), D i.castSucc (β i)) *
                (P (β (Fin.last k)) x * D (Fin.last (k + 1)) x) =
            (∑ β ∈ Finset.univ.filter (fun β : Fin (k + 1) → Fin N₀ => β (Fin.last k) = y),
              markovWalkProb P (k + 1) β * ∏ i : Fin (k + 1), D i.castSucc (β i)) *
              (P x y * D (Fin.last (k + 1)) x) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun β hβ => ?_
          rw [(Finset.mem_filter.mp hβ).2, hPxy]
        rw [h1, ih (fun i => D i.castSucc) y]
      simp_rw [hgroup]
      simp only [walkStepVec, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
  intro n hn D
  cases n with
  | zero => omega
  | succ k =>
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun α : Fin (k + 1) → Fin N₀ => α (Fin.last k))
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun x _ => hvec k D x

/-! ### Part (c): Markov-Chain Converse -/

/-- **Theorem 3(c) (Exact Finite-Blocklength Markov-Chain Converse).**
    For any inner code `F_in : F → 𝔽₂^m` attaining minimum distance `d_in = wt(F_in(a^*))` at some
    `a^* ∈ F^×`, any `s' ∈ (0, 1)`, and any Markov chain on `F^×` with initial distribution `π₀`
    and stochastic transition matrix `P` having at most `d ≥ 1` nonzero entries per row, there
    exists `f ∈ (F^×)^n` such that
    `E_α[z(s')^{W_f(α)}] ≥ (d / (Q - 1)) * (z(s')^{d_in} / d)^n`. -/
theorem theorem3c_markov_converse {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m n d d_in : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (FinMap : F → Fin m → ZMod 2)
    (a_star : F) (ha_star : a_star ≠ 0) (hd_in : hammingWt (FinMap a_star) = d_in)
    {s' : ℝ} (hs'0 : 0 < s') (hs'1 : s' < 1)
    (π₀ : {x : F // x ≠ 0} → ℝ) (hπ₀_nn : ∀ x, 0 ≤ π₀ x)
    (hπ₀_sum : ∑ x : {x : F // x ≠ 0}, π₀ x = 1)
    (P : Matrix {x : F // x ≠ 0} {x : F // x ≠ 0} ℝ)
    (hP_nn : ∀ x y, 0 ≤ P x y) (hP_sum : ∀ x, ∑ y : {x : F // x ≠ 0}, P x y = 1)
    (hP_deg : ∀ x, (Finset.univ.filter (fun y : {x : F // x ≠ 0} => P x y ≠ 0)).card ≤ d) :
    let Q := Fintype.card F
    ∃ f : Fin n → {x : F // x ≠ 0},
      ((d : ℝ) / ((Q : ℝ) - 1)) * ((zParam s') ^ d_in / (d : ℝ)) ^ n ≤
        ∑ α : Fin n → {x : F // x ≠ 0},
          (π₀ (α ⟨0, hn⟩) * ∏ i : Fin (n - 1), P (α ⟨i.1, by omega⟩) (α ⟨i.1 + 1, by omega⟩)) *
            (zParam s') ^ concatWt FinMap (fun i => (α i).1) (fun i => (f i).1) := by
  intro Q
  have hQ2 : 2 ≤ Q := Fintype.one_lt_card
  have hQm1_pos : (0 : ℝ) < (Q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ2
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hz0 : 0 < zParam s' := div_pos (by linarith) (by linarith)
  -- Step 1: Pick `α₀ ∈ F^×` with `π₀ α₀ ≥ 1 / (Q - 1)`
  have hex0 : ∃ x₀ : {x : F // x ≠ 0}, ((Q : ℝ) - 1)⁻¹ ≤ π₀ x₀ := by
    by_contra hall
    push Not at hall
    have hlt : ∑ x : {x : F // x ≠ 0}, π₀ x < ∑ _x : {x : F // x ≠ 0}, ((Q : ℝ) - 1)⁻¹ :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨a_star, ha_star⟩⟩)
        (fun x _ => hall x)
    rw [hπ₀_sum, Finset.sum_const, Finset.card_univ, Fintype.card_subtype_compl,
      show Fintype.card {x : F // x = 0} = 1 from Fintype.card_unique, nsmul_eq_mul] at hlt
    have hcast : ((Q - 1 : ℕ) : ℝ) = (Q : ℝ) - 1 := Nat.cast_sub (by omega)
    rw [hcast, mul_inv_cancel₀ hQm1_pos.ne'] at hlt
    linarith
  obtain ⟨x₀, hx₀⟩ := hex0
  -- Step 2: For every `x ∈ F^×`, there exists `next x ∈ F^×` with `P x (next x) ≥ 1 / d`
  have hex_next : ∀ x : {x : F // x ≠ 0}, ∃ y : {x : F // x ≠ 0}, ((d : ℝ)⁻¹) ≤ P x y := by
    intro x
    set supp := Finset.univ.filter (fun y : {x : F // x ≠ 0} => P x y ≠ 0)
    have hsupp_ne : supp.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : ∑ y : {x : F // x ≠ 0}, P x y = 0 := by
        apply Finset.sum_eq_zero
        intro y _
        by_contra hne
        have : y ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hne⟩
        rw [hemp] at this; exact Finset.notMem_empty y this
      linarith [hP_sum x]
    have hsum_supp : ∑ y ∈ supp, P x y = 1 := by
      rw [← hP_sum x]
      apply Finset.sum_subset (Finset.subset_univ supp)
      intro y _ hnot
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hne⟩)
    by_contra hall
    push Not at hall
    have hlt : ∑ y ∈ supp, P x y < ∑ _y ∈ supp, ((d : ℝ)⁻¹) :=
      Finset.sum_lt_sum_of_nonempty hsupp_ne (fun y _ => hall y)
    rw [hsum_supp, Finset.sum_const, nsmul_eq_mul] at hlt
    have hcard_le : (supp.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hP_deg x
    have hle1 : (supp.card : ℝ) * ((d : ℝ)⁻¹) ≤ 1 := by
      calc (supp.card : ℝ) * ((d : ℝ)⁻¹) ≤ (d : ℝ) * ((d : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = 1 := mul_inv_cancel₀ hd_pos.ne'
    linarith
  choose next hnext using hex_next
  -- Step 3: Build trajectory `α_star : Fin n → F^×` by iterating `next` from `x₀`
  let α_star : Fin n → {x : F // x ≠ 0} := fun i => next^[i.1] x₀
  -- Define `f i := a_star * (α_star i)⁻¹`
  let f : Fin n → {x : F // x ≠ 0} := fun i =>
    ⟨a_star * (α_star i).1⁻¹, mul_ne_zero ha_star (inv_ne_zero (α_star i).2)⟩
  refine ⟨f, ?_⟩
  -- Lower bound the full sum by the single trajectory `α_star`
  have hsingle : (π₀ (α_star ⟨0, hn⟩) * ∏ i : Fin (n - 1),
        P (α_star ⟨i.1, by omega⟩) (α_star ⟨i.1 + 1, by omega⟩)) *
      (zParam s') ^ concatWt FinMap (fun i => (α_star i).1) (fun i => (f i).1) ≤
      ∑ α : Fin n → {x : F // x ≠ 0},
        (π₀ (α ⟨0, hn⟩) * ∏ i : Fin (n - 1), P (α ⟨i.1, by omega⟩) (α ⟨i.1 + 1, by omega⟩)) *
          (zParam s') ^ concatWt FinMap (fun i => (α i).1) (fun i => (f i).1) :=
    Finset.single_le_sum (fun α _ =>
      mul_nonneg (mul_nonneg (hπ₀_nn _) (Finset.prod_nonneg fun _ _ => hP_nn _ _))
        (pow_nonneg hz0.le _)) (Finset.mem_univ α_star)
  refine le_trans ?_ hsingle
  -- Evaluate `concatWt FinMap α_star f = n * d_in`
  have hwt : concatWt FinMap (fun i => (α_star i).1) (fun i => (f i).1) = n * d_in := by
    simp only [concatWt, f]
    have hpt : ∀ i : Fin n, hammingWt (FinMap ((α_star i).1 * (a_star * (α_star i).1⁻¹))) = d_in := by
      intro i
      have hmul : (α_star i).1 * (a_star * (α_star i).1⁻¹) = a_star := by
        rw [mul_left_comm, mul_inv_cancel₀ (α_star i).2, mul_one]
      rw [hmul, hd_in]
    simp [hpt]
  rw [hwt]
  -- Bound trajectory probability `≥ ((Q - 1)⁻¹) * (d⁻¹)^(n - 1) = (d / (Q - 1)) * (1 / d)^n`
  have hprob_ge : ((Q : ℝ) - 1)⁻¹ * ((d : ℝ)⁻¹) ^ (n - 1) ≤
      π₀ (α_star ⟨0, hn⟩) * ∏ i : Fin (n - 1), P (α_star ⟨i.1, by omega⟩) (α_star ⟨i.1 + 1, by omega⟩) := by
    have h0 : ((Q : ℝ) - 1)⁻¹ ≤ π₀ (α_star ⟨0, hn⟩) := by simpa [α_star] using hx₀
    have hprod : ((d : ℝ)⁻¹) ^ (n - 1) ≤
        ∏ i : Fin (n - 1), P (α_star ⟨i.1, by omega⟩) (α_star ⟨i.1 + 1, by omega⟩) := by
      have hprod_ge : ∀ (s : Finset (Fin (n - 1))) (g : Fin (n - 1) → ℝ),
          (∀ i ∈ s, ((d : ℝ)⁻¹) ≤ g i) → ((d : ℝ)⁻¹) ^ s.card ≤ ∏ i ∈ s, g i := by
        intro s g hg
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.card_insert_of_notMem ha, pow_succ', Finset.prod_insert ha]
          have ha_le : ((d : ℝ)⁻¹) ≤ g a := hg a (Finset.mem_insert_self a s)
          have hs_le : ((d : ℝ)⁻¹) ^ s.card ≤ ∏ i ∈ s, g i :=
            ih fun i hi => hg i (Finset.mem_insert_of_mem hi)
          exact mul_le_mul ha_le hs_le (by positivity) (le_trans (by positivity) ha_le)
      have h1 := hprod_ge Finset.univ
        (fun i => P (α_star ⟨i.1, by omega⟩) (α_star ⟨i.1 + 1, by omega⟩))
        (fun i _ => by
          have hstep : α_star ⟨i.1 + 1, by omega⟩ = next (α_star ⟨i.1, by omega⟩) := by
            simp only [α_star, Function.iterate_succ_apply']
          rw [hstep]
          exact hnext _)
      simpa using h1
    exact mul_le_mul h0 hprod (by positivity) (hπ₀_nn _)
  have halg : ((d : ℝ) / ((Q : ℝ) - 1)) * ((zParam s') ^ d_in / (d : ℝ)) ^ n =
      (((Q : ℝ) - 1)⁻¹ * ((d : ℝ)⁻¹) ^ (n - 1)) * (zParam s') ^ (n * d_in) := by
    rw [div_pow, ← pow_mul, mul_comm d_in n, inv_pow]
    have hdpow : (d : ℝ) ^ (n - 1) * (d : ℝ) = (d : ℝ) ^ n := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    field_simp [hQm1_pos.ne', hd_pos.ne']
    rw [← hdpow]; ring
  rw [halg]
  exact mul_le_mul_of_nonneg_right hprob_ge (pow_nonneg hz0.le _)

/-- **Theorem 3(c) (Asymptotic Rate Lower Bound — eq. `markov-converse`).**
    If `(d / (Q - 1)) * (z(s')^{d_in} / d)^n ≤ C₀ * (2^{ε m} * M(s'))^n` for all `n ≥ 1`,
    where `M(s') = (Q Z(s') - 1) / (Q - 1) < (Q / (Q - 1)) (1 + s')^{-m} (1 + E_{s'}(G))`,
    then `log₂ d / m > log₂(1 + s') - (d_in / m) log₂((1 + s') / (1 - s')) - log₂((Q / (Q - 1))(1 + E_{s'}(G))) / m - ε`. -/
theorem theorem3c_markov_converse_rate {k m d d_in : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (G : Matrix (Fin k) (Fin m) (ZMod 2))
    {s' ε C₀ : ℝ} (hs'0 : 0 < s') (hs'1 : s' < 1) (hC₀ : 0 < C₀)
    (hQ : 2 ≤ 2 ^ k)
    (hM_pos : 0 < (((2 : ℝ) ^ k) * ZVal G s' - 1) / (((2 : ℝ) ^ k) - 1))
    (hbound : ∀ᶠ n : ℕ in atTop,
      ((d : ℝ) / (((2 : ℝ) ^ k) - 1)) * ((zParam s') ^ d_in / (d : ℝ)) ^ n ≤
        C₀ * ((2 : ℝ) ^ (ε * (m : ℝ)) * ((((2 : ℝ) ^ k) * ZVal G s' - 1) / (((2 : ℝ) ^ k) - 1))) ^ n) :
    let Q : ℝ := (2 : ℝ) ^ k
    log2 (d : ℝ) / (m : ℝ) >
      log2 (1 + s') - ((d_in : ℝ) / (m : ℝ)) * log2 ((1 + s') / (1 - s')) -
        log2 ((Q / (Q - 1)) * (1 + EsVal G s')) / (m : ℝ) - ε := by
  intro Q
  have hQ_pos : 0 < Q := by positivity
  have hQm1_pos : 0 < Q - 1 := by
    have : (2 : ℝ) ≤ Q := by simp only [Q]; exact_mod_cast hQ
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hz0 : 0 < zParam s' := div_pos (by linarith) (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set M := (Q * ZVal G s' - 1) / (Q - 1)
  set R_val := (2 : ℝ) ^ (ε * (m : ℝ)) * M
  set L_val := (zParam s') ^ d_in / (d : ℝ)
  have hL_pos : 0 < L_val := div_pos (pow_pos hz0 _) hd_pos
  have hR_pos : 0 < R_val := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hM_pos
  -- The exponential bound beyond any fixed cutoff suffices.
  have hLR : L_val ≤ R_val := by
    by_contra hgt
    push Not at hgt
    have hrat : 1 < L_val / R_val := (one_lt_div hR_pos).mpr hgt
    -- `(L_val / R_val)^n → ∞`, contradicting `(L_val / R_val)^n ≤ C₀ * (Q - 1) / d`
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C₀ * (Q - 1) / (d : ℝ)) hrat
    obtain ⟨n₀, hlate⟩ := eventually_atTop.mp hbound
    have hbd := hlate (max n n₀) (le_max_right _ _)
    have hpow_ge : (L_val / R_val) ^ n ≤ (L_val / R_val) ^ (max n n₀) :=
      pow_le_pow_right₀ hrat.le (le_max_left n n₀)
    have hdiv_bd : (L_val / R_val) ^ (max n n₀) ≤ C₀ * (Q - 1) / (d : ℝ) := by
      rw [div_pow, div_le_iff₀ (pow_pos hR_pos _)]
      have hmul := mul_le_mul_of_nonneg_left hbd (div_pos hQm1_pos hd_pos).le
      have hsimp : (Q - 1) / (d : ℝ) * ((d : ℝ) / (Q - 1) * L_val ^ max n n₀) = L_val ^ max n n₀ := by
        field_simp [hQm1_pos.ne', hd_pos.ne']
      rw [hsimp] at hmul
      calc L_val ^ max n n₀ ≤ (Q - 1) / (d : ℝ) * (C₀ * R_val ^ max n n₀) := hmul
        _ = C₀ * (Q - 1) / (d : ℝ) * R_val ^ max n n₀ := by ring
    linarith
  -- Strict inequality `M < (Q / (Q - 1)) * U(s') * (1 + E_{s'}(G))` (since `-1 < 0` in numerator!)
  have hM_lt : M < (Q / (Q - 1)) * UParam m s' * (1 + EsVal G s') := by
    have hwalsh := lemma1_walsh_Z G (show 1 + s' ≠ 0 by linarith)
    simp only [M, hwalsh]
    rw [mul_assoc, div_mul_eq_mul_div]
    apply div_lt_div_of_pos_right _ hQm1_pos
    linarith
  have hL_lt : L_val < (2 : ℝ) ^ (ε * (m : ℝ)) * ((Q / (Q - 1)) * UParam m s' * (1 + EsVal G s')) :=
    lt_of_le_of_lt hLR (mul_lt_mul_of_pos_left hM_lt (Real.rpow_pos_of_pos (by norm_num) _))
  -- Take `log₂` of both sides and divide by `m`!
  have hlog_lt : log2 L_val <
      log2 ((2 : ℝ) ^ (ε * (m : ℝ)) * ((Q / (Q - 1)) * UParam m s' * (1 + EsVal G s'))) := by
    rw [log2, log2]
    exact div_lt_div_of_pos_right (Real.log_lt_log hL_pos hL_lt) hlog2
  have hE_nn : 0 ≤ EsVal G s' := EsVal_nonneg G hs'0.le
  have hlog_L : log2 L_val = -(d_in : ℝ) * log2 ((1 + s') / (1 - s')) - log2 (d : ℝ) := by
    rw [log2, log2, log2, Real.log_div (pow_pos hz0 _).ne' hd_pos.ne', Real.log_pow]
    have hlogz : Real.log (zParam s') = -Real.log ((1 + s') / (1 - s')) := by
      rw [zParam, ← Real.log_inv, inv_div]
    rw [hlogz]
    field_simp [hlog2.ne']
  have hlog_R : log2 ((2 : ℝ) ^ (ε * (m : ℝ)) * ((Q / (Q - 1)) * UParam m s' * (1 + EsVal G s'))) =
      ε * (m : ℝ) + log2 ((Q / (Q - 1)) * (1 + EsVal G s')) - (m : ℝ) * log2 (1 + s') := by
    have hU_pos : 0 < UParam m s' := by rw [UParam]; positivity
    have hrearr : (Q / (Q - 1)) * UParam m s' * (1 + EsVal G s') =
        ((Q / (Q - 1)) * (1 + EsVal G s')) * UParam m s' := by ring
    rw [hrearr, log2, Real.log_mul (by positivity) (by positivity),
      Real.log_rpow (by norm_num), Real.log_mul (by positivity) hU_pos.ne',
      UParam, Real.log_inv, Real.log_pow, log2, log2]
    field_simp [hlog2.ne']; ring
  rw [hlog_L, hlog_R] at hlog_lt
  rw [gt_iff_lt]
  have hdiv := div_lt_div_of_pos_right hlog_lt hm_pos
  have h1 : (-(d_in : ℝ) * log2 ((1 + s') / (1 - s')) - log2 (d : ℝ)) / (m : ℝ) =
      -((d_in : ℝ) / (m : ℝ)) * log2 ((1 + s') / (1 - s')) - log2 (d : ℝ) / (m : ℝ) := by ring
  have h2 : (ε * (m : ℝ) + log2 ((Q / (Q - 1)) * (1 + EsVal G s')) - (m : ℝ) * log2 (1 + s')) / (m : ℝ) =
      ε + log2 ((Q / (Q - 1)) * (1 + EsVal G s')) / (m : ℝ) - log2 (1 + s') := by
    field_simp [hm_pos.ne']
  linarith

end

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation
