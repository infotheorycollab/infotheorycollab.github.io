import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.Defs
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.CitedInputs
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Lemma 1: Stationary Reduction and Order-`r` Attainment

Formalization of Lemma 1 (`lem:stationary-reduction`) in `paper/binary-isi-capacity-bounds/main.tex`:
1. Two-sided Gaussian envelope `c₁ exp(-‖y‖²/σ²) ≤ P_Y(y) ≤ c₂ exp(-‖y‖²/(4σ²))` and
   integrable dominator for `|P_Y(y) log P_Y(y)|`, establishing continuity of `P ↦ I(X_0^m; Y_1^m)`.
2. `C_α(σ²) = sup_P J_α(P)` over all stationary binary processes `P`.
3. `C_{α,r}(σ²) = max_P J_α(P)` attained over stationary order-`r` binary Markov chains.
-/

noncomputable section

open scoped BigOperators
open Real Filter Topology Set MeasureTheory

namespace InfoTheory.PaperProofs.BinaryIsiCapacityBounds

/-! ### Part 1: Two-Sided Gaussian Envelope and Continuity on the Simplex -/

/-- Elementary quadratic envelope `‖y‖²/2 - m(1+|α|)² ≤ ‖y - D(x)‖² ≤ 2‖y‖² + 2m(1+|α|)²`. -/
lemma norm_sq_twoTapOut_bounds (α : ℝ) {m : ℕ} (x : Fin (m + 1) → Bool) (y : Fin m → ℝ) :
    (1 / 2 : ℝ) * (∑ j : Fin m, (y j) ^ 2) - (m : ℝ) * (1 + |α|) ^ 2 ≤
      ∑ j : Fin m, (y j - twoTapOut α x j) ^ 2 ∧
    ∑ j : Fin m, (y j - twoTapOut α x j) ^ 2 ≤
      2 * (∑ j : Fin m, (y j) ^ 2) + 2 * (m : ℝ) * (1 + |α|) ^ 2 := by
  have hpt : ∀ j : Fin m,
      (1 / 2 : ℝ) * (y j) ^ 2 - (1 + |α|) ^ 2 ≤ (y j - twoTapOut α x j) ^ 2 ∧
      (y j - twoTapOut α x j) ^ 2 ≤ 2 * (y j) ^ 2 + 2 * (1 + |α|) ^ 2 := by
    intro j
    have hd : (twoTapOut α x j) ^ 2 ≤ (1 + |α|) ^ 2 := by
      have h1 := twoTapOut_abs_le α x j
      have h2 : |twoTapOut α x j| ^ 2 ≤ (1 + |α|) ^ 2 := by nlinarith [abs_nonneg (twoTapOut α x j)]
      rwa [sq_abs] at h2
    constructor
    · nlinarith [sq_nonneg (y j - 2 * twoTapOut α x j)]
    · nlinarith [sq_nonneg (y j + twoTapOut α x j)]
  constructor
  · calc (1 / 2 : ℝ) * (∑ j : Fin m, (y j) ^ 2) - (m : ℝ) * (1 + |α|) ^ 2
        = ∑ j : Fin m, ((1 / 2 : ℝ) * (y j) ^ 2 - (1 + |α|) ^ 2) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ ≤ ∑ j : Fin m, (y j - twoTapOut α x j) ^ 2 :=
            Finset.sum_le_sum fun j _ => (hpt j).1
  · calc ∑ j : Fin m, (y j - twoTapOut α x j) ^ 2
        ≤ ∑ j : Fin m, (2 * (y j) ^ 2 + 2 * (1 + |α|) ^ 2) :=
            Finset.sum_le_sum fun j _ => (hpt j).2
      _ = 2 * (∑ j : Fin m, (y j) ^ 2) + 2 * (m : ℝ) * (1 + |α|) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            ring

/-- Lemma 1, Part 1 (two-sided Gaussian envelope): there exist uniform constants `c₁, c₂ > 0`
depending only on `(α, σ², m)` such that every output density `P_Y(y)` satisfies
`c₁ exp(-‖y‖²/σ²) ≤ P_Y(y) ≤ c₂ exp(-‖y‖²/(4σ²))`. -/
theorem lemma1_part1_gaussian_envelope (α σsq : ℝ) (m : ℕ) (hσ : 0 < σsq) :
    ∃ (c1 c2 : ℝ), 0 < c1 ∧ 0 < c2 ∧
      ∀ (p : BlockLaw m) (y : Fin m → ℝ),
        c1 * Real.exp (-(∑ j : Fin m, (y j) ^ 2) / σsq) ≤ outDensity α σsq p y ∧
        outDensity α σsq p y ≤ c2 * Real.exp (-(∑ j : Fin m, (y j) ^ 2) / (4 * σsq)) := by
  let Z := (2 * Real.pi * σsq) ^ (-(m : ℝ) / 2)
  have hZ : 0 < Z := Real.rpow_pos_of_pos (by positivity) _
  let c1 := Z * Real.exp (-(m : ℝ) * (1 + |α|) ^ 2 / σsq)
  let c2 := Z * Real.exp ((m : ℝ) * (1 + |α|) ^ 2 / (2 * σsq))
  refine ⟨c1, c2, by positivity, by positivity, fun p y => ?_⟩
  have hcomp : ∀ x : Fin (m + 1) → Bool,
      c1 * Real.exp (-(∑ j : Fin m, (y j) ^ 2) / σsq) ≤ condOutDensity α σsq x y ∧
      condOutDensity α σsq x y ≤ c2 * Real.exp (-(∑ j : Fin m, (y j) ^ 2) / (4 * σsq)) := by
    intro x
    obtain ⟨hlb, hub⟩ := norm_sq_twoTapOut_bounds α x y
    unfold condOutDensity
    constructor
    · calc c1 * Real.exp (-(∑ j : Fin m, (y j) ^ 2) / σsq)
          = Z * Real.exp ((-(m : ℝ) * (1 + |α|) ^ 2 - ∑ j : Fin m, (y j) ^ 2) / σsq) := by
              simp only [c1]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ Z * Real.exp (-(∑ j : Fin m, (y j - twoTapOut α x j) ^ 2) / (2 * σsq)) := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt hZ)
              apply Real.exp_le_exp.mpr
              rw [div_le_div_iff₀ hσ (by positivity)]
              nlinarith
    · calc Z * Real.exp (-(∑ j : Fin m, (y j - twoTapOut α x j) ^ 2) / (2 * σsq))
          ≤ Z * Real.exp (((m : ℝ) * (1 + |α|) ^ 2 - (1 / 2 : ℝ) * ∑ j : Fin m, (y j) ^ 2) / (2 * σsq)) := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt hZ)
              apply Real.exp_le_exp.mpr
              exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = c2 * Real.exp (-(∑ j : Fin m, (y j) ^ 2) / (4 * σsq)) := by
              simp only [c2]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  unfold outDensity
  constructor
  · calc c1 * Real.exp (-(∑ j : Fin m, (y j) ^ 2) / σsq)
        = (∑ x : Fin (m + 1) → Bool, p.prob x) *
            (c1 * Real.exp (-(∑ j : Fin m, (y j) ^ 2) / σsq)) := by rw [p.sum_one, one_mul]
      _ = ∑ x : Fin (m + 1) → Bool, p.prob x * (c1 * Real.exp (-(∑ j : Fin m, (y j) ^ 2) / σsq)) :=
            Finset.sum_mul _ _ _
      _ ≤ ∑ x : Fin (m + 1) → Bool, p.prob x * condOutDensity α σsq x y :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hcomp x).1 (p.nonneg x)
  · calc ∑ x : Fin (m + 1) → Bool, p.prob x * condOutDensity α σsq x y
        ≤ ∑ x : Fin (m + 1) → Bool, p.prob x * (c2 * Real.exp (-(∑ j : Fin m, (y j) ^ 2) / (4 * σsq))) :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hcomp x).2 (p.nonneg x)
      _ = (∑ x : Fin (m + 1) → Bool, p.prob x) *
            (c2 * Real.exp (-(∑ j : Fin m, (y j) ^ 2) / (4 * σsq))) :=
            (Finset.sum_mul _ _ _).symm
      _ = c2 * Real.exp (-(∑ j : Fin m, (y j) ^ 2) / (4 * σsq)) := by rw [p.sum_one, one_mul]

/-- Lemma 1, Part 1 (uniform log-entropy dominator): `|P_Y(y) log P_Y(y)|` is bounded uniformly
in `p : BlockLaw m` by `c₂ (C₃ + ‖y‖²/σ²) exp(-‖y‖²/(4σ²))`. -/
theorem lemma1_part1_integrand_bound (α σsq : ℝ) (m : ℕ) (hσ : 0 < σsq) :
    ∃ (c2 C3 : ℝ), 0 < c2 ∧ 0 ≤ C3 ∧
      ∀ (p : BlockLaw m) (y : Fin m → ℝ),
        |outDensity α σsq p y * Real.log (outDensity α σsq p y)| ≤
          c2 * (C3 + (∑ j : Fin m, (y j) ^ 2) / σsq) *
            Real.exp (-(∑ j : Fin m, (y j) ^ 2) / (4 * σsq)) := by
  obtain ⟨c1, c2, hc1, hc2, henv⟩ := lemma1_part1_gaussian_envelope α σsq m hσ
  let C3 := max |Real.log c1| |Real.log c2|
  refine ⟨c2, C3, hc2, le_trans (abs_nonneg _) (le_max_left _ _), fun p y => ?_⟩
  obtain ⟨hlb, hub⟩ := henv p y
  have hPy_pos : 0 < outDensity α σsq p y := lt_of_lt_of_le (by positivity) hlb
  have hnorm_nn : 0 ≤ ∑ j : Fin m, (y j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hlog_lb : Real.log c1 - (∑ j : Fin m, (y j) ^ 2) / σsq ≤ Real.log (outDensity α σsq p y) := by
    have h1 := Real.log_le_log (by positivity) hlb
    rw [Real.log_mul (ne_of_gt hc1) (ne_of_gt (Real.exp_pos _)), Real.log_exp, neg_div] at h1
    linarith
  have hlog_ub : Real.log (outDensity α σsq p y) ≤ Real.log c2 := by
    have h1 := Real.log_le_log hPy_pos hub
    rw [Real.log_mul (ne_of_gt hc2) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at h1
    have hneg : -(∑ j : Fin m, (y j) ^ 2) / (4 * σsq) ≤ 0 := by
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnorm_nn) (by positivity)
    linarith
  have habs_log : |Real.log (outDensity α σsq p y)| ≤ C3 + (∑ j : Fin m, (y j) ^ 2) / σsq := by
    rw [abs_le]
    have hc1_le : -C3 ≤ Real.log c1 := by
      have : |Real.log c1| ≤ C3 := le_max_left _ _
      linarith [neg_abs_le (Real.log c1)]
    have hc2_le : Real.log c2 ≤ C3 := le_trans (le_abs_self _) (le_max_right _ _)
    have hdiv_nn : 0 ≤ (∑ j : Fin m, (y j) ^ 2) / σsq := by positivity
    constructor <;> linarith
  rw [abs_mul, abs_of_pos hPy_pos]
  calc outDensity α σsq p y * |Real.log (outDensity α σsq p y)|
      ≤ (c2 * Real.exp (-(∑ j : Fin m, (y j) ^ 2) / (4 * σsq))) *
          (C3 + (∑ j : Fin m, (y j) ^ 2) / σsq) :=
        mul_le_mul hub habs_log (abs_nonneg _) (by positivity)
    _ = c2 * (C3 + (∑ j : Fin m, (y j) ^ 2) / σsq) *
          Real.exp (-(∑ j : Fin m, (y j) ^ 2) / (4 * σsq)) := by ring

/-- The Gaussian majorant for finite-block mutual information is integrable in every
block dimension, including dimension zero. -/
theorem gaussian_entropy_envelope_integrable (m : ℕ) {σsq : ℝ} (hσ : 0 < σsq) :
    Integrable (fun y : Fin m → ℝ =>
      (1 + (∑ j : Fin m, (y j) ^ 2) / σsq) *
        Real.exp (-(∑ j : Fin m, (y j) ^ 2) / (4 * σsq))) := by
  let b : ℝ := 1 / (8 * σsq)
  have hb : 0 < b := by dsimp [b]; positivity
  have hprod : Integrable (fun y : Fin m → ℝ => ∏ i : Fin m, Real.exp (-b * (y i) ^ 2)) := by
    rw [volume_pi]
    exact Integrable.fin_nat_prod (E := fun _ => ℝ)
      (f := fun _ z => Real.exp (-b * z ^ 2)) (fun _ => integrable_exp_neg_mul_sq hb)
  have hgauss : Integrable (fun y : Fin m → ℝ =>
      Real.exp (-(∑ j : Fin m, (y j) ^ 2) / (8 * σsq))) := by
    refine hprod.congr (Filter.Eventually.of_forall fun y => ?_)
    change (∏ i : Fin m, Real.exp (-b * (y i) ^ 2)) =
      Real.exp (-(∑ j : Fin m, (y j) ^ 2) / (8 * σsq))
    rw [← Real.exp_sum, ← Finset.mul_sum]
    congr 1
    dsimp [b]
    ring
  apply (hgauss.const_mul (8 : ℝ)).mono'
  · exact (show Continuous (fun y : Fin m → ℝ =>
        (1 + (∑ j : Fin m, (y j) ^ 2) / σsq) *
          Real.exp (-(∑ j : Fin m, (y j) ^ 2) / (4 * σsq))) from by fun_prop).aestronglyMeasurable
  refine Filter.Eventually.of_forall fun y => ?_
  let N := ∑ j : Fin m, (y j) ^ 2
  let u := N / (8 * σsq)
  have hN : 0 ≤ N := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hid : N / σsq = 8 * u := by dsimp [u]; ring
  have heid : -N / (4 * σsq) = -2 * u := by dsimp [u]; ring
  change ‖(1 + N / σsq) * Real.exp (-N / (4 * σsq))‖ ≤ 8 * Real.exp (-N / (8 * σsq))
  rw [Real.norm_of_nonneg (by positivity), hid, heid]
  calc
    (1 + 8 * u) * Real.exp (-2 * u) ≤ (8 * Real.exp u) * Real.exp (-2 * u) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp u]) (Real.exp_pos _).le
    _ = 8 * Real.exp (-N / (8 * σsq)) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      dsimp [u]
      ring

/-- Lemma 1, Part 1 (sequential continuity of `blockMI` on `BlockLaw m` via DCT). -/
theorem lemma1_part1_continuity (α σsq : ℝ) (m : ℕ) (hσ : 0 < σsq)
    (pseq : ℕ → BlockLaw m) (p : BlockLaw m)
    (hlim : ∀ x : Fin (m + 1) → Bool, Tendsto (fun k => (pseq k).prob x) atTop (𝓝 (p.prob x))) :
    Tendsto (fun k => blockMI α σsq (pseq k)) atTop (𝓝 (blockMI α σsq p)) := by
  obtain ⟨c2, C3, hc2, hC3, hbound⟩ := lemma1_part1_integrand_bound α σsq m hσ
  unfold blockMI outDiffEntropy
  apply Tendsto.sub_const
  apply Tendsto.neg
  let bound : (Fin m → ℝ) → ℝ := fun y =>
    (c2 * max C3 1) * ((1 + (∑ j : Fin m, (y j) ^ 2) / σsq) *
      Real.exp (-(∑ j : Fin m, (y j) ^ 2) / (4 * σsq)))
  have hbound_int : Integrable bound :=
    (gaussian_entropy_envelope_integrable m hσ).const_mul (c2 * max C3 1)
  refine tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
  · intro k
    have hcont : Continuous (fun y : Fin m → ℝ =>
        outDensity α σsq (pseq k) y * Real.log (outDensity α σsq (pseq k) y)) := by
      have hPy : Continuous (fun y : Fin m → ℝ => outDensity α σsq (pseq k) y) := by
        unfold outDensity condOutDensity
        fun_prop
      exact hPy.mul (hPy.log (fun y => by
        obtain ⟨c1, _, hc1, _, henv⟩ := lemma1_part1_gaussian_envelope α σsq m hσ
        exact ne_of_gt (lt_of_lt_of_le (by positivity) (henv (pseq k) y).1)))
    exact hcont.aestronglyMeasurable
  · intro k
    refine Filter.Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs]
    have h1 := hbound (pseq k) y
    have hnorm_nn : 0 ≤ (∑ j : Fin m, (y j) ^ 2) / σsq := by
      exact div_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _) (le_of_lt hσ)
    have hmax1 : 1 ≤ max C3 1 := le_max_right _ _
    have hmaxC : C3 ≤ max C3 1 := le_max_left _ _
    have hexp : 0 ≤ Real.exp (-(∑ j : Fin m, (y j) ^ 2) / (4 * σsq)) := (Real.exp_pos _).le
    have hlin : C3 + (∑ j : Fin m, (y j) ^ 2) / σsq ≤
        max C3 1 * (1 + (∑ j : Fin m, (y j) ^ 2) / σsq) := by nlinarith
    calc |outDensity α σsq (pseq k) y * Real.log (outDensity α σsq (pseq k) y)|
        ≤ c2 * (C3 + (∑ j : Fin m, (y j) ^ 2) / σsq) *
            Real.exp (-(∑ j : Fin m, (y j) ^ 2) / (4 * σsq)) := h1
      _ ≤ c2 * (max C3 1 * (1 + (∑ j : Fin m, (y j) ^ 2) / σsq)) *
            Real.exp (-(∑ j : Fin m, (y j) ^ 2) / (4 * σsq)) := by gcongr
      _ = bound y := by simp only [bound]; ring
  · refine Filter.Eventually.of_forall fun y => ?_
    have hPy_lim : Tendsto (fun k => outDensity α σsq (pseq k) y) atTop (𝓝 (outDensity α σsq p y)) := by
      unfold outDensity
      refine Finset.induction_on (Finset.univ : Finset (Fin (m + 1) → Bool)) ?_ ?_
      · simp
      · intro a s ha ih
        simp only [Finset.sum_insert ha]
        exact ((hlim a).mul_const _).add ih
    obtain ⟨c1, _, hc1, _, henv⟩ := lemma1_part1_gaussian_envelope α σsq m hσ
    have hPy_pos : 0 < outDensity α σsq p y := lt_of_lt_of_le (by positivity) (henv p y).1
    exact hPy_lim.mul (hPy_lim.log (ne_of_gt hPy_pos))

/-! ### Part 2: Unrestricted Stationary Reduction `C_α(σ²) = sup_P J_α(P)` -/

/-- Every stationary process has `J_α(P) ≤ C_α(σ²)`. -/
lemma infoRate_le_C_alpha (G : GallagerBlockInput) {α σsq : ℝ}
    (hα : α ≠ 0) (hσ : 0 < σsq) (P : StationaryProcess) :
    infoRate α σsq P ≤ C_alpha α σsq := by
  have hle : ∀ n : ℕ, infoRate α σsq P ≤ B_n α σsq (n + 1) / ((n + 1) : ℝ) := by
    intro n
    have hbdd : BddBelow (Set.range (fun k : ℕ => blockMI α σsq (P.marginal (k + 1)) / ((k + 1) : ℝ))) :=
      ⟨0, by rintro _ ⟨k, rfl⟩; exact div_nonneg (G.blockMI_nonneg α σsq _ hσ) (by positivity)⟩
    have hinf : infoRate α σsq P ≤ blockMI α σsq (P.marginal (n + 1)) / ((n + 1) : ℝ) :=
      ciInf_le hbdd n
    have hbn : blockMI α σsq (P.marginal (n + 1)) ≤ B_n α σsq (n + 1) :=
      G.blockMI_le_B_n α σsq _ hα hσ
    exact hinf.trans (div_le_div_of_nonneg_right hbn (by positivity))
  have hgap : ∀ n : ℕ, B_n α σsq (n + 1) / ((n + 1) : ℝ) ≤
      C_alpha α σsq + Real.log 2 / ((n + 1) : ℝ) := by
    intro n
    have hlow := G.sandwich_lower α σsq (n + 1) hα hσ (by omega)
    have hlog := G.B_n_le_log2 α σsq (n + 1) hα hσ
    push_cast at hlow hlog
    have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hn2 : (0 : ℝ) < (n + 1 : ℝ) + 1 := by positivity
    have hdiff : B_n α σsq (n + 1) / ((n + 1) : ℝ) - B_n α σsq (n + 1) / (((n + 1) : ℝ) + 1) =
        B_n α σsq (n + 1) / (((n + 1) : ℝ) * (((n + 1) : ℝ) + 1)) := by
      field_simp [ne_of_gt hn1, ne_of_gt hn2]; ring
    have hbound : B_n α σsq (n + 1) / (((n + 1) : ℝ) * (((n + 1) : ℝ) + 1)) ≤
        Real.log 2 / ((n + 1) : ℝ) := by
      calc B_n α σsq (n + 1) / (((n + 1) : ℝ) * (((n + 1) : ℝ) + 1))
          ≤ (((n + 1) : ℝ) * Real.log 2) / (((n + 1) : ℝ) * (((n + 1) : ℝ) + 1)) :=
            div_le_div_of_nonneg_right hlog (by positivity)
        _ = Real.log 2 / (((n + 1) : ℝ) + 1) := by field_simp [ne_of_gt hn1]
        _ ≤ Real.log 2 / ((n + 1) : ℝ) :=
            div_le_div_of_nonneg_left (le_of_lt (Real.log_pos (by norm_num))) hn1 (by linarith)
    linarith
  have hlim : Tendsto (fun n : ℕ => C_alpha α σsq + Real.log 2 / ((n + 1) : ℝ))
      atTop (𝓝 (C_alpha α σsq + 0)) := by
    apply Tendsto.const_add
    have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h1).const_mul (Real.log 2)
  simpa using ge_of_tendsto hlim (Filter.Eventually.of_forall fun n => (hle n).trans (hgap n))

/-- Lemma 1, Part 2: `C_α(σ²) = sup_P J_α(P)` over all stationary binary processes `P`. -/
theorem lemma1_part2_unrestricted (G : GallagerBlockInput) {α σsq : ℝ}
    (hα : α ≠ 0) (hσ : 0 < σsq) :
    C_alpha α σsq = sSup { v : ℝ | ∃ P : StationaryProcess, infoRate α σsq P = v } := by
  let S := { v : ℝ | ∃ P : StationaryProcess, infoRate α σsq P = v }
  have hne : S.Nonempty := ⟨infoRate α σsq iudProcess, iudProcess, rfl⟩
  have hbdd : BddAbove S := ⟨C_alpha α σsq, by rintro _ ⟨P, rfl⟩; exact infoRate_le_C_alpha G hα hσ P⟩
  apply le_antisymm
  · -- Lower bound: B_n/(n+1) ≤ sSup S and C_α ≤ B_n/n ≤ B_n/(n+1) + log 2 / n
    have hstep : ∀ n : ℕ, C_alpha α σsq ≤ sSup S + Real.log 2 / ((n + 1) : ℝ) := by
      intro n
      obtain ⟨P, hP⟩ := G.exists_phase_avg_stationary α σsq (n + 1) hα hσ (by omega)
      have hPsup : infoRate α σsq P ≤ sSup S := le_csSup hbdd ⟨P, rfl⟩
      have hup := G.sandwich_upper α σsq (n + 1) hα hσ (by omega)
      have hlog := G.B_n_le_log2 α σsq (n + 1) hα hσ
      push_cast at hP hup hlog
      have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      have hn2 : (0 : ℝ) < (n + 1 : ℝ) + 1 := by positivity
      have hdiff : B_n α σsq (n + 1) / ((n + 1) : ℝ) - B_n α σsq (n + 1) / (((n + 1) : ℝ) + 1) ≤
          Real.log 2 / ((n + 1) : ℝ) := by
        have hid : B_n α σsq (n + 1) / ((n + 1) : ℝ) - B_n α σsq (n + 1) / (((n + 1) : ℝ) + 1) =
            B_n α σsq (n + 1) / (((n + 1) : ℝ) * (((n + 1) : ℝ) + 1)) := by
          field_simp [ne_of_gt hn1, ne_of_gt hn2]; ring
        rw [hid]
        calc B_n α σsq (n + 1) / (((n + 1) : ℝ) * (((n + 1) : ℝ) + 1))
            ≤ (((n + 1) : ℝ) * Real.log 2) / (((n + 1) : ℝ) * (((n + 1) : ℝ) + 1)) :=
              div_le_div_of_nonneg_right hlog (by positivity)
          _ = Real.log 2 / (((n + 1) : ℝ) + 1) := by field_simp [ne_of_gt hn1]
          _ ≤ Real.log 2 / ((n + 1) : ℝ) :=
              div_le_div_of_nonneg_left (le_of_lt (Real.log_pos (by norm_num))) hn1 (by linarith)
      linarith
    have hlim : Tendsto (fun n : ℕ => sSup S + Real.log 2 / ((n + 1) : ℝ))
        atTop (𝓝 (sSup S + 0)) := by
      apply Tendsto.const_add
      have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h1).const_mul (Real.log 2)
    simpa using ge_of_tendsto hlim (Filter.Eventually.of_forall hstep)
  · exact csSup_le hne (by rintro _ ⟨P, rfl⟩; exact infoRate_le_C_alpha G hα hσ P)

/-! ### Part 3: Order-`r` Markov Stationary Reduction and Attainment -/

/-- Lemma 1, Part 3: for every `r ≥ 1`, `C_{α,r}(σ²)` is attained as the maximum of `J_α(P)`
over stationary time-homogeneous binary Markov chains of order `r`. -/
theorem lemma1_part3_markov_attainment (G : GallagerBlockInput) {α σsq : ℝ} {r : ℕ}
    (hα : α ≠ 0) (hσ : 0 < σsq) (hr : 1 ≤ r) :
    ∃ M_star : StationaryMarkov r,
      C_alpha_r α r σsq = infoRate α σsq M_star.process ∧
      ∀ M : StationaryMarkov r, infoRate α σsq M.process ≤ infoRate α σsq M_star.process := by
  obtain ⟨M_star, hmax⟩ := G.exists_stationary_markov_maximizer α σsq r hα hσ hr
  refine ⟨M_star, ?_, hmax⟩
  apply le_antisymm
  · unfold C_alpha_r
    have hne : { v : ℝ | ∃ M : HomogMarkov r, markovLimsupRate α σsq M = v }.Nonempty :=
      ⟨markovLimsupRate α σsq (allPlusHomogMarkov hr), allPlusHomogMarkov hr, rfl⟩
    apply csSup_le hne
    rintro _ ⟨M, rfl⟩
    obtain ⟨M_stat, hM⟩ := G.homog_markov_le_stationary α σsq M hα hσ
    exact hM.trans (hmax M_stat)
  · exact G.stationary_markov_le_C_r α σsq M_star hα hσ

end InfoTheory.PaperProofs.BinaryIsiCapacityBounds
