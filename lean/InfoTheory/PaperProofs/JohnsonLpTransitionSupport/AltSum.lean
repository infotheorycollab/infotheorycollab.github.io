import Mathlib

/-!
# Truncated alternating exponential sums with perturbed products

Generic real-analysis estimates used in the sign certification (Section IV).
-/

namespace InfoTheory.PaperProofs.JohnsonLpTransition

open Finset Filter Topology

/-- Truncated exponential `E_p(x) = Σ_{i ≤ p} x^i/i!`. -/
noncomputable def Ep (p : ℕ) (x : ℝ) : ℝ := ∑ i ∈ range (p + 1), x ^ i / (i.factorial : ℝ)

/-- Alternating sum of normalized products `Σ_{i ≤ p} (-1)^i (Π_{q<i} φ_q)/i!`. -/
noncomputable def altP (p : ℕ) (φ : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (p + 1), (-1 : ℝ) ^ i * (∏ q ∈ range i, φ q) / (i.factorial : ℝ)

lemma exp_sub_Ep_le {x : ℝ} {p : ℕ} (hx : |x| ≤ ((p : ℝ) + 2) / 2) :
    |Real.exp x - Ep p x| ≤ |x| ^ (p + 1) / ((p + 1).factorial : ℝ) * 2 := by
  have hx' : ‖(x : ℂ)‖ / ((p + 1).succ : ℝ) ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (by positivity)]
    push_cast; linarith
  have h := Complex.exp_bound' hx'
  have e : Complex.exp (x : ℂ) - ∑ m ∈ range (p + 1), (x : ℂ) ^ m / (m.factorial : ℂ) =
      ((Real.exp x - Ep p x : ℝ) : ℂ) := by
    unfold Ep; push_cast [Complex.ofReal_exp]; rfl
  rw [e, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

/-- Uniform convergence of `E_p` to `exp` on `[-F, F]`. -/
lemma Ep_unif (F : ℝ) (hF : 0 ≤ F) {ε : ℝ} (hε : 0 < ε) :
    ∃ P0 : ℕ, ∀ p, P0 ≤ p → ∀ x, |x| ≤ F → |Real.exp x - Ep p x| ≤ ε := by
  have ht := FloorSemiring.tendsto_pow_div_factorial_atTop (K := ℝ) F
  have hev := (ht.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  obtain ⟨M, hM⟩ := exists_nat_ge (2 * F)
  refine ⟨N + M, fun p hp x hx => ?_⟩
  have hx2 : |x| ≤ ((p : ℝ) + 2) / 2 := by
    have : (M : ℝ) ≤ p := by exact_mod_cast (show M ≤ p by omega)
    linarith
  refine (exp_sub_Ep_le hx2).trans ?_
  have h1 : |x| ^ (p + 1) ≤ F ^ (p + 1) := pow_le_pow_left₀ (abs_nonneg x) hx _
  have h2 := hN (p + 1) (by omega)
  have hf : (0 : ℝ) < ((p + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  calc |x| ^ (p + 1) / ((p + 1).factorial : ℝ) * 2 ≤ F ^ (p + 1) / ((p + 1).factorial : ℝ) * 2 := by
        gcongr
    _ ≤ ε / 2 * 2 := by gcongr
    _ = ε := by ring

/-- Products of perturbed factors. -/
lemma prod_sub_prod_le {M : ℝ} (hM : 1 ≤ M) (α β e : ℕ → ℝ) :
    ∀ i, (∀ q, q < i → 0 ≤ α q ∧ α q ≤ M ∧ 0 ≤ β q ∧ β q ≤ M ∧ |α q - β q| ≤ e q) →
      |∏ q ∈ range i, α q - ∏ q ∈ range i, β q| ≤ (∑ q ∈ range i, e q) * M ^ i := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro h
    have hi := ih (fun q hq => h q (by omega))
    obtain ⟨ha0, haM, hb0, hbM, he⟩ := h i (by omega)
    have hpb : |∏ q ∈ range i, β q| ≤ M ^ i := by
      rw [Finset.abs_prod]
      calc ∏ q ∈ range i, |β q| ≤ ∏ q ∈ range i, M := by
            refine Finset.prod_le_prod₀ (fun q _ => abs_nonneg _) (fun q hq => ?_)
            simp only [mem_range] at hq
            obtain ⟨_, _, hb0', hbM', _⟩ := h q (by omega)
            rw [abs_of_nonneg hb0']; exact hbM'
        _ = M ^ i := by simp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ]
    have hsplit : (∏ q ∈ range i, α q) * α i - (∏ q ∈ range i, β q) * β i =
        α i * ((∏ q ∈ range i, α q) - ∏ q ∈ range i, β q) + (α i - β i) * ∏ q ∈ range i, β q := by
      ring
    rw [hsplit]
    have he0 : 0 ≤ e i := le_trans (abs_nonneg _) he
    have hS0 : 0 ≤ ∑ q ∈ range i, e q := by
      apply Finset.sum_nonneg; intro q hq; simp only [mem_range] at hq
      obtain ⟨_, _, _, _, he'⟩ := h q (by omega)
      exact le_trans (abs_nonneg _) he'
    have hMi : 0 ≤ M ^ i := by positivity
    calc |α i * ((∏ q ∈ range i, α q) - ∏ q ∈ range i, β q) + (α i - β i) * ∏ q ∈ range i, β q|
        ≤ |α i| * |(∏ q ∈ range i, α q) - ∏ q ∈ range i, β q| +
          |α i - β i| * |∏ q ∈ range i, β q| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ M * ((∑ q ∈ range i, e q) * M ^ i) + e i * M ^ i := by
          rw [abs_of_nonneg ha0]
          gcongr
      _ ≤ (∑ q ∈ range i, e q + e i) * M ^ (i + 1) := by
          rw [pow_succ]
          have : e i * M ^ i ≤ e i * (M ^ i * M) := by
            apply mul_le_mul_of_nonneg_left _ he0
            nlinarith
          nlinarith

lemma succ_sq_le_four_pow (i : ℕ) : ((i : ℝ) + 1) ^ 2 ≤ 4 ^ i := by
  have h : i + 1 ≤ 2 ^ i := Nat.lt_two_pow_self
  have h' : ((i : ℝ) + 1) ≤ 2 ^ i := by exact_mod_cast h
  calc ((i : ℝ) + 1) ^ 2 ≤ (2 ^ i) ^ 2 := by gcongr
    _ = 4 ^ i := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

/-- Alternating product sums are close to `E_p(-u)` when the factors are close to `u`. -/
lemma altP_close {F : ℝ} (hF : 0 ≤ F) {p : ℕ} {u δ : ℝ} {φ : ℕ → ℝ} (hu0 : 0 ≤ u) (huF : u ≤ F)
    (hδ : 0 ≤ δ) (hφ : ∀ q, q < p → 0 ≤ φ q ∧ φ q ≤ F)
    (hclose : ∀ q, q < p → |φ q - u| ≤ δ * ((q : ℝ) + 1)) :
    |altP p φ - Ep p (-u)| ≤ δ * Real.exp (4 * max F 1) := by
  set M := max F 1 with hMdef
  have hM1 : 1 ≤ M := le_max_right _ _
  have hFM : F ≤ M := le_max_left _ _
  unfold altP Ep
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ i ∈ range (p + 1), |(-1 : ℝ) ^ i * (∏ q ∈ range i, φ q) / (i.factorial : ℝ) -
      (-u) ^ i / (i.factorial : ℝ)| ≤ δ * ((4 * M) ^ i / (i.factorial : ℝ)) := by
    intro i hi
    simp only [mem_range] at hi
    have hf : (0 : ℝ) < (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hrw : (-1 : ℝ) ^ i * (∏ q ∈ range i, φ q) / (i.factorial : ℝ) -
        (-u) ^ i / (i.factorial : ℝ) =
        (-1 : ℝ) ^ i * ((∏ q ∈ range i, φ q) - ∏ q ∈ range i, u) / (i.factorial : ℝ) := by
      rw [Finset.prod_const, Finset.card_range, neg_pow]; ring
    rw [hrw, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos hf]
    have hp := prod_sub_prod_le hM1 φ (fun _ => u) (fun q => δ * ((q : ℝ) + 1)) i
      (fun q hq => ⟨(hφ q (by omega)).1, (hφ q (by omega)).2.trans hFM, hu0, huF.trans hFM,
        hclose q (by omega)⟩)
    have hsum : ∑ q ∈ range i, δ * ((q : ℝ) + 1) ≤ δ * 4 ^ i := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hδ
      calc ∑ q ∈ range i, ((q : ℝ) + 1) ≤ ∑ q ∈ range i, ((i : ℝ) + 1) := by
            apply Finset.sum_le_sum; intro q hq; simp only [mem_range] at hq
            have : (q : ℝ) ≤ i := by exact_mod_cast hq.le
            linarith
        _ = (i : ℝ) * ((i : ℝ) + 1) := by simp; ring
        _ ≤ ((i : ℝ) + 1) ^ 2 := by nlinarith
        _ ≤ 4 ^ i := succ_sq_le_four_pow i
    rw [div_le_iff₀ hf, mul_div_assoc', div_mul_cancel₀ _ hf.ne']
    calc |(∏ q ∈ range i, φ q) - ∏ q ∈ range i, u| ≤ (∑ q ∈ range i, δ * ((q : ℝ) + 1)) * M ^ i := hp
      _ ≤ (δ * 4 ^ i) * M ^ i := by gcongr
      _ = δ * (4 * M) ^ i := by rw [mul_pow]; ring
  calc |∑ i ∈ range (p + 1), ((-1 : ℝ) ^ i * (∏ q ∈ range i, φ q) / (i.factorial : ℝ) -
        (-u) ^ i / (i.factorial : ℝ))|
      ≤ ∑ i ∈ range (p + 1), |(-1 : ℝ) ^ i * (∏ q ∈ range i, φ q) / (i.factorial : ℝ) -
        (-u) ^ i / (i.factorial : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range (p + 1), δ * ((4 * M) ^ i / (i.factorial : ℝ)) := Finset.sum_le_sum hterm
    _ = δ * ∑ i ∈ range (p + 1), (4 * M) ^ i / (i.factorial : ℝ) := by rw [Finset.mul_sum]
    _ ≤ δ * Real.exp (4 * M) := by
        apply mul_le_mul_of_nonneg_left _ hδ
        exact Real.sum_le_exp_of_nonneg (by positivity) _

/-- For large truncation order, perturbed alternating sums are bounded below by `exp(-F)/2`
minus the perturbation. -/
lemma altP_lower (F : ℝ) (hF : 0 ≤ F) :
    ∃ P0 : ℕ, ∀ p, P0 ≤ p → ∀ (u δ : ℝ) (φ : ℕ → ℝ), 0 ≤ u → u ≤ F → 0 ≤ δ →
      (∀ q, q < p → 0 ≤ φ q ∧ φ q ≤ F) → (∀ q, q < p → |φ q - u| ≤ δ * ((q : ℝ) + 1)) →
      Real.exp (-F) / 2 - δ * Real.exp (4 * max F 1) ≤ altP p φ := by
  obtain ⟨P0, hP0⟩ := Ep_unif F hF (show 0 < Real.exp (-F) / 2 by positivity)
  refine ⟨P0, fun p hp u δ φ hu0 huF hδ hφ hcl => ?_⟩
  have h1 := altP_close hF hu0 huF hδ hφ hcl
  have h2 := hP0 p hp (-u) (by rw [abs_neg, abs_of_nonneg hu0]; exact huF)
  have h3 : Real.exp (-F) ≤ Real.exp (-u) := Real.exp_le_exp.2 (by linarith)
  have := (abs_le.1 h1).1
  have := (abs_le.1 h2).2
  linarith

end InfoTheory.PaperProofs.JohnsonLpTransition
