import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Phi
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Transport

/-!
# Lemma 5 (residual correlation), cell form

Let `P` be a law of `(A_i, B_i) ∈ {±1}²` (a cell of the filtration) satisfying the cell inequality of
Lemma 4(c): for every law `Q ≪ P` with marginals `Q₁, Q₂`,
`D(Q₁‖P₁) + D(Q₂‖P₂) ≤ (1 + η) D(Q‖P)`.
(Divergences are in nats here; the bits form is equivalent after multiplying by `ln 2`.)
Then `|Cov(A_i,B_i)| ≤ η √(Var A_i · Var B_i) ≤ η`.
Signs: `false ↦ 1`, `true ↦ -1` (`sg`).
-/

namespace InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate

open Real

/-- Divergence in nats `Σ Q log(Q/P)` (meaningful for `Q ≪ P`). -/
noncomputable def klN {ι : Type*} [Fintype ι] (Q P : ι → ℝ) : ℝ :=
  ∑ x, Q x * Real.log (Q x / P x)

/-- First marginal of a law on `{±1}²`. -/
def mg1 (P : Bool × Bool → ℝ) (a : Bool) : ℝ := ∑ b, P (a, b)
/-- Second marginal. -/
def mg2 (P : Bool × Bool → ℝ) (b : Bool) : ℝ := ∑ a, P (a, b)

/-- The cell inequality of Lemma 4(c) (nats). -/
def CellIneq (η : ℝ) (P : Bool × Bool → ℝ) : Prop :=
  ∀ Q : Bool × Bool → ℝ, (∀ x, 0 ≤ Q x) → ∑ x, Q x = 1 → (∀ x, P x = 0 → Q x = 0) →
    klN (mg1 Q) (mg1 P) + klN (mg2 Q) (mg2 P) ≤ (1 + η) * klN Q P

/-- Divergence of a multiplicative perturbation: if `Q = P (1 + λ v)` with `1 + λ v > 0`, then
`D(Q‖P) = Σ P φ(λ v) + λ Σ P v`. -/
lemma klN_perturb {ι : Type*} [Fintype ι] (P v : ι → ℝ) (lam : ℝ)
    (hv : ∀ x, 0 < 1 + lam * v x) :
    klN (fun x => P x * (1 + lam * v x)) P
      = ∑ x, P x * phi (lam * v x) + lam * ∑ x, P x * v x := by
  unfold klN
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hP : P x = 0
  · simp [hP]
  · rw [show P x * (1 + lam * v x) / P x = 1 + lam * v x by field_simp]
    unfold phi; ring

/-- Upper bound on `Σ w φ(λ v)` from the Taylor bound. -/
lemma sum_phi_upper {ι : Type*} [Fintype ι] (w v : ι → ℝ) (lam M : ℝ) (hw : ∀ x, 0 ≤ w x)
    (hlam : 0 ≤ lam) (hM : ∀ x, |v x| ≤ M) (hsmall : ∀ x, |lam * v x| ≤ 1 / 2) :
    ∑ x, w x * phi (lam * v x) ≤ lam ^ 2 / 2 * ∑ x, w x * v x ^ 2 + lam ^ 3 * M ^ 3 * ∑ x, w x := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  have ht := phi_taylor (lam * v x) (hsmall x)
  have h1 : phi (lam * v x) ≤ (lam * v x) ^ 2 / 2 + |lam * v x| ^ 3 := by
    linarith [(abs_le.mp ht).2]
  have h2 : |lam * v x| ^ 3 ≤ lam ^ 3 * M ^ 3 := by
    rw [abs_mul, abs_of_nonneg hlam, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hM x) 3) (by positivity)
  have := mul_le_mul_of_nonneg_left (h1.trans (by linarith [h2] : (lam * v x) ^ 2 / 2 + |lam * v x| ^ 3
    ≤ (lam * v x) ^ 2 / 2 + lam ^ 3 * M ^ 3)) (hw x)
  nlinarith

/-- Lower bound on `Σ w φ(λ v)` from the Taylor bound. -/
lemma sum_phi_lower {ι : Type*} [Fintype ι] (w v : ι → ℝ) (lam M : ℝ) (hw : ∀ x, 0 ≤ w x)
    (hlam : 0 ≤ lam) (hM : ∀ x, |v x| ≤ M) (hsmall : ∀ x, |lam * v x| ≤ 1 / 2) :
    lam ^ 2 / 2 * ∑ x, w x * v x ^ 2 - lam ^ 3 * M ^ 3 * ∑ x, w x ≤ ∑ x, w x * phi (lam * v x) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro x _
  have ht := phi_taylor (lam * v x) (hsmall x)
  have h1 : (lam * v x) ^ 2 / 2 - |lam * v x| ^ 3 ≤ phi (lam * v x) := by
    linarith [(abs_le.mp ht).1]
  have h2 : |lam * v x| ^ 3 ≤ lam ^ 3 * M ^ 3 := by
    rw [abs_mul, abs_of_nonneg hlam, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hM x) 3) (by positivity)
  have := mul_le_mul_of_nonneg_left (le_trans (by linarith [h2] : (lam * v x) ^ 2 / 2 - lam ^ 3 * M ^ 3
    ≤ (lam * v x) ^ 2 / 2 - |lam * v x| ^ 3) h1) (hw x)
  nlinarith

lemma sum_bb (f : Bool × Bool → ℝ) :
    ∑ x, f x = f (true, true) + f (true, false) + f (false, true) + f (false, false) := by
  simp [Fintype.sum_prod_type, Fintype.sum_bool]; ring

lemma sum_b (f : Bool → ℝ) : ∑ x, f x = f true + f false := by
  simp [Fintype.sum_bool]

/-- If `A ≤ λ B` for every `λ ∈ (0, 1/8]`, then `A ≤ 0`. -/
lemma nonpos_of_forall_small (A B : ℝ) (h : ∀ lam : ℝ, 0 < lam → lam ≤ 1 / 8 → A ≤ lam * B) :
    A ≤ 0 := by
  by_contra hA
  push_neg at hA
  rcases le_or_gt B 0 with hB | hB
  · have := h (1 / 8) (by norm_num) le_rfl; nlinarith
  · set lam := min (1 / 8) (A / (2 * B))
    have hl0 : 0 < lam := lt_min (by norm_num) (by positivity)
    have hl1 : lam ≤ 1 / 8 := min_le_left _ _
    have hl2 : lam ≤ A / (2 * B) := min_le_right _ _
    have := h lam hl0 hl1
    have : lam * B ≤ A / 2 := by
      calc lam * B ≤ A / (2 * B) * B := mul_le_mul_of_nonneg_right hl2 hB.le
        _ = A / 2 := by field_simp
    linarith

/-- Two-term weighted Cauchy–Schwarz: `(u₁g₁ + u₂g₂)² ≤ (x₁u₁² + x₂u₂²)(g₁²/x₁ + g₂²/x₂)`. -/
lemma cs2 (x1 x2 u1 u2 g1 g2 : ℝ) (h1 : 0 < x1) (h2 : 0 < x2) :
    (u1 * g1 + u2 * g2) ^ 2 ≤ (x1 * u1 ^ 2 + x2 * u2 ^ 2) * (g1 ^ 2 / x1 + g2 ^ 2 / x2) := by
  have e : (x1 * u1 ^ 2 + x2 * u2 ^ 2) * (g1 ^ 2 / x1 + g2 ^ 2 / x2) - (u1 * g1 + u2 * g2) ^ 2
      = (x1 * u1 * g2 - x2 * u2 * g1) ^ 2 / (x1 * x2) := by
    field_simp; ring
  have : 0 ≤ (x1 * u1 * g2 - x2 * u2 * g1) ^ 2 / (x1 * x2) := by positivity
  linarith

/-- Perturbation identity for a marginal: if `m > 0` and `G = Σ_b P(a,b) F(a,b)`, then
`Σ_b P(a,b)(1 + λ F(a,b)) = m (1 + λ G/m)` where `m = Σ_b P(a,b)`. -/
lemma marg_perturb (m G lam : ℝ) (hm : m ≠ 0) : m + lam * G = m * (1 + lam * (G / m)) := by
  field_simp

/-- Lower bound for a perturbed binary marginal:
`D(m + λG ‖ m) ≥ λ²/2 · Σ G²/m - 64 λ³` when `|G| ≤ 4m`, `Σ G = 0`, `0 < λ ≤ 1/8`. -/
lemma marg_lower (m G : Bool → ℝ) (hm : ∀ z, 0 < m z) (hms : ∑ z, m z = 1)
    (hG : ∀ z, |G z| ≤ 4 * m z) (hGs : ∑ z, G z = 0) (lam : ℝ) (hl0 : 0 < lam) (hl1 : lam ≤ 1 / 8) :
    lam ^ 2 / 2 * (G true ^ 2 / m true + G false ^ 2 / m false) - lam ^ 3 * 4 ^ 3
      ≤ klN (fun z => m z + lam * G z) m := by
  let h : Bool → ℝ := fun z => G z / m z
  have hfun : (fun z => m z + lam * G z) = fun z => m z * (1 + lam * h z) := by
    funext z
    have hz := (hm z).ne'
    simp only [h]; field_simp <;> ring
  have hh4 : ∀ z, |h z| ≤ 4 := by
    intro z; simp only [h]
    rw [abs_div, abs_of_pos (hm z), div_le_iff₀ (hm z)]; exact hG z
  have hsm : ∀ z, |lam * h z| ≤ 1 / 2 := by
    intro z; rw [abs_mul, abs_of_pos hl0]
    have := mul_le_mul hl1 (hh4 z) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1 / 8); linarith
  have hp1 : ∀ z, 0 < 1 + lam * h z := by intro z; have := abs_le.mp (hsm z); linarith
  have k1 := klN_perturb m h lam hp1
  have hmh : ∑ z, m z * h z = 0 := by
    rw [← hGs]; apply Finset.sum_congr rfl; intro z _; simp only [h]
    field_simp [(hm z).ne']
  have k2 := sum_phi_lower m h lam 4 (fun z => (hm z).le) hl0.le hh4 hsm
  have hen : ∑ z, m z * h z ^ 2 = G true ^ 2 / m true + G false ^ 2 / m false := by
    rw [sum_b]; simp only [h]
    have h1 := (hm true).ne'; have h2 := (hm false).ne'
    field_simp <;> ring
  rw [hen, hms, mul_one] at k2
  rw [hfun, k1, hmh, mul_zero, add_zero]
  exact k2

/-- The limiting step of Lemma 5. -/
lemma cell_limit (S C η : ℝ) (hS : 0 < S) (hC : 0 ≤ C) (hη : 0 ≤ η)
    (h : ∀ lam : ℝ, 0 < lam → lam ≤ 1 / 8 →
      lam ^ 2 * (S + C) ^ 2 - 128 * lam ^ 3 ≤ (1 + η) * (lam ^ 2 * (S * (S + C)) + 64 * lam ^ 3)) :
    C ≤ η * S := by
  have hlim : (S + C) ^ 2 - (1 + η) * (S * (S + C)) ≤ 0 := by
    apply nonpos_of_forall_small _ (128 + 64 * (1 + η))
    intro lam hl0 hl1
    have h1 := h lam hl0 hl1
    have hl2 : 0 < lam ^ 2 := by positivity
    have e : lam ^ 2 * ((S + C) ^ 2 - (1 + η) * (S * (S + C))) - lam ^ 2 * (lam * (128 + 64 * (1 + η)))
        = (lam ^ 2 * (S + C) ^ 2 - 128 * lam ^ 3)
          - (1 + η) * (lam ^ 2 * (S * (S + C)) + 64 * lam ^ 3) := by ring
    have : lam ^ 2 * ((S + C) ^ 2 - (1 + η) * (S * (S + C)))
        ≤ lam ^ 2 * (lam * (128 + 64 * (1 + η))) := by linarith
    exact le_of_mul_le_mul_left this hl2
  have hSc : 0 < S + C := by linarith
  have e : (S + C) * ((S + C) - (1 + η) * S) = (S + C) ^ 2 - (1 + η) * (S * (S + C)) := by ring
  have : (S + C) * ((S + C) - (1 + η) * S) ≤ (S + C) * 0 := by rw [e, mul_zero]; exact hlim
  have := le_of_mul_le_mul_left this hSc
  linarith

set_option maxHeartbeats 2000000 in
/-- **Lemma 5 (cell form).**  If a law `P` of `(A_i, B_i)` on `{±1}²` satisfies the cell inequality
with parameter `η ≥ 0`, then `|Cov(A_i,B_i)| ≤ η √(Var A_i · Var B_i)`. -/
theorem residual_correlation (η : ℝ) (hη : 0 ≤ η) (P : Bool × Bool → ℝ) (hP : ∀ x, 0 ≤ P x)
    (hsum : ∑ x, P x = 1) (hcell : CellIneq η P) :
    let μ := ∑ x, P x * sg x.1
    let ν := ∑ x, P x * sg x.2
    let c := ∑ x, P x * (sg x.1 * sg x.2) - μ * ν
    |c| ≤ η * Real.sqrt ((1 - μ ^ 2) * (1 - ν ^ 2)) := by
  intro μ ν c
  obtain ⟨a, ha⟩ : ∃ a, P (true, true) = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, P (true, false) = b := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, P (false, true) = e := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := ha ▸ hP _
  have hb0 : 0 ≤ b := hb ▸ hP _
  have he0 : 0 ≤ e := he ▸ hP _
  have hs : a + b + e + P (false, false) = 1 := by rw [sum_bb, ha, hb, he] at hsum; exact hsum
  have hff : P (false, false) = 1 - a - b - e := by linarith
  have hf0 : 0 ≤ 1 - a - b - e := hff ▸ hP _
  have hμ : μ = 1 - 2 * a - 2 * b := by
    simp only [μ, sum_bb, sg]; simp; rw [ha, hb, he, hff]; ring
  have hν : ν = 1 - 2 * a - 2 * e := by
    simp only [ν, sum_bb, sg]; simp; rw [ha, hb, he, hff]; ring
  have hc : c = 4 * (a * (1 - a - b - e) - b * e) := by
    simp only [c, sum_bb, sg]; simp; rw [ha, hb, he, hff, hμ, hν]; ring
  have hVA : 1 - μ ^ 2 = 4 * (a + b) * (1 - a - b) := by rw [hμ]; ring
  have hVB : 1 - ν ^ 2 = 4 * (a + e) * (1 - a - e) := by rw [hν]; ring
  have hVA0 : 0 ≤ 1 - μ ^ 2 := by rw [hVA]; have : 0 ≤ 1 - a - b := by linarith
                                  positivity
  have hVB0 : 0 ≤ 1 - ν ^ 2 := by rw [hVB]; have : 0 ≤ 1 - a - e := by linarith
                                  positivity
  -- covariance Cauchy–Schwarz
  have hcs : c ^ 2 ≤ (1 - μ ^ 2) * (1 - ν ^ 2) := by
    rw [hc, hVA, hVB]
    have h1 : a * (1 - a - b - e) + b * e ≤ (a + b) * (1 - a - b) := by nlinarith
    have h2 : a * (1 - a - b - e) + b * e ≤ (a + e) * (1 - a - e) := by nlinarith
    have h0 : 0 ≤ a * (1 - a - b - e) + b * e := by positivity
    have := mul_le_mul h1 h2 h0 (by nlinarith)
    nlinarith [mul_nonneg ha0 hf0, mul_nonneg hb0 he0]
  set VA := 1 - μ ^ 2 with hVAdef
  set VB := 1 - ν ^ 2 with hVBdef
  rcases eq_or_lt_of_le (mul_nonneg hVA0 hVB0) with h0 | hpos
  · -- degenerate cell
    rw [← h0] at hcs ⊢
    have : c = 0 := by nlinarith [sq_nonneg c]
    rw [this]; simp
  -- nondegenerate cell: all marginals positive
  have hVApos : 0 < VA := by
    rcases eq_or_lt_of_le hVA0 with h | h
    · rw [← h] at hpos; simp at hpos
    · exact h
  have hVBpos : 0 < VB := by
    rcases eq_or_lt_of_le hVB0 with h | h
    · rw [← h] at hpos; simp at hpos
    · exact h
  have hab : 0 < a + b := by
    by_contra h; push_neg at h
    have h0 : a + b = 0 := by linarith
    rw [hVA, h0] at hVApos; simp at hVApos
  have hab' : 0 < 1 - a - b := by
    by_contra h; push_neg at h
    have h0 : 1 - a - b = 0 := by linarith
    rw [hVA, h0] at hVApos; simp at hVApos
  have hae : 0 < a + e := by
    by_contra h; push_neg at h
    have h0 : a + e = 0 := by linarith
    rw [hVB, h0] at hVBpos; simp at hVBpos
  have hae' : 0 < 1 - a - e := by
    by_contra h; push_neg at h
    have h0 : 1 - a - e = 0 := by linarith
    rw [hVB, h0] at hVBpos; simp at hVBpos
  have hμ1 : |μ| ≤ 1 := by rw [hμ, abs_le]; constructor <;> linarith
  have hν1 : |ν| ≤ 1 := by rw [hν, abs_le]; constructor <;> linarith
  -- the test direction
  set sA := Real.sqrt VA with hsA
  set sB := Real.sqrt VB with hsB
  have hsA2 : sA ^ 2 = VA := Real.sq_sqrt hVA0
  have hsB2 : sB ^ 2 = VB := Real.sq_sqrt hVB0
  have hsA0 : 0 < sA := Real.sqrt_pos.mpr hVApos
  have hsB0 : 0 < sB := Real.sqrt_pos.mpr hVBpos
  have hsA1 : sA ≤ 1 := by
    rw [hsA, Real.sqrt_le_one]; linarith [sq_nonneg μ]
  have hsB1 : sB ≤ 1 := by
    rw [hsB, Real.sqrt_le_one]; linarith [sq_nonneg ν]
  set S := sA * sB with hS
  have hSsqrt : Real.sqrt (VA * VB) = S := by rw [hS, hsA, hsB, Real.sqrt_mul hVA0]
  rw [hSsqrt]
  have hS0 : 0 < S := mul_pos hsA0 hsB0
  set ς : ℝ := if 0 ≤ c then 1 else -1 with hς
  have hςc : ς * c = |c| := by
    rw [hς]; split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · push_neg at h; rw [abs_of_neg h]; ring
  have hς2 : ς ^ 2 = 1 := by rw [hς]; split_ifs <;> norm_num
  have hς1 : |ς| ≤ 1 := by rw [hς]; split_ifs <;> norm_num
  set α := sB with hα
  set β := ς * sA with hβ
  let F : Bool × Bool → ℝ := fun x => α * (sg x.1 - μ) + β * (sg x.2 - ν)
  have hsg : ∀ z : Bool, |sg z| ≤ 1 := by intro z; cases z <;> simp [sg]
  have hF4 : ∀ x, |F x| ≤ 4 := by
    intro x
    have h1 : |sg x.1 - μ| ≤ 2 := by
      have := hsg x.1; rw [abs_le] at this hμ1 ⊢; constructor <;> linarith
    have h2 : |sg x.2 - ν| ≤ 2 := by
      have := hsg x.2; rw [abs_le] at this hν1 ⊢; constructor <;> linarith
    have hβ1 : |β| ≤ 1 := by
      rw [hβ, abs_mul, abs_of_pos hsA0]; nlinarith [abs_nonneg ς]
    have hα1 : |α| ≤ 1 := by rw [hα, abs_of_pos hsB0]; exact hsB1
    calc |F x| ≤ |α * (sg x.1 - μ)| + |β * (sg x.2 - ν)| := abs_add_le _ _
      _ = |α| * |sg x.1 - μ| + |β| * |sg x.2 - ν| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * 2 + 1 * 2 := by
          gcongr
      _ = 4 := by norm_num
  -- explicit values
  have hF_tt : F (true, true) = α * (-1 - μ) + β * (-1 - ν) := by simp [F, sg]
  have hF_tf : F (true, false) = α * (-1 - μ) + β * (1 - ν) := by simp [F, sg]
  have hF_ft : F (false, true) = α * (1 - μ) + β * (-1 - ν) := by simp [F, sg]
  have hF_ff : F (false, false) = α * (1 - μ) + β * (1 - ν) := by simp [F, sg]
  have hPF : ∑ x, P x * F x = 0 := by
    rw [sum_bb, hF_tt, hF_tf, hF_ft, hF_ff, ha, hb, he, hff, hμ, hν]; ring
  have hPF2 : ∑ x, P x * F x ^ 2 = 2 * S ^ 2 + 2 * S * |c| := by
    rw [sum_bb, hF_tt, hF_tf, hF_ft, hF_ff, ha, hb, he, hff]
    have key : a * (α * (-1 - μ) + β * (-1 - ν)) ^ 2 + b * (α * (-1 - μ) + β * (1 - ν)) ^ 2 +
        e * (α * (1 - μ) + β * (-1 - ν)) ^ 2 + (1 - a - b - e) * (α * (1 - μ) + β * (1 - ν)) ^ 2
        = α ^ 2 * VA + β ^ 2 * VB + 2 * (α * β) * c := by
      rw [hVAdef, hVBdef, hc, hμ, hν]; ring
    rw [key]
    have h1 : α ^ 2 * VA = S ^ 2 := by rw [hα, hS, mul_pow, hsB2, hsA2]; ring
    have h2 : β ^ 2 * VB = S ^ 2 := by rw [hβ, hS, mul_pow, mul_pow, hς2, hsB2, hsA2]; ring
    have h3 : α * β * c = S * |c| := by rw [hα, hβ, hS, ← hςc]; ring
    rw [h1, h2]; linear_combination 2 * h3
  -- marginal quantities
  set G1t := P (true, true) * F (true, true) + P (true, false) * F (true, false) with hG1t
  set G1f := P (false, true) * F (false, true) + P (false, false) * F (false, false) with hG1f
  set G2t := P (true, true) * F (true, true) + P (false, true) * F (false, true) with hG2t
  set G2f := P (true, false) * F (true, false) + P (false, false) * F (false, false) with hG2f
  have hm1t : mg1 P true = a + b := by simp [mg1, sum_b, ha, hb]
  have hm1f : mg1 P false = 1 - a - b := by simp [mg1, sum_b, he, hff] <;> ring
  have hm2t : mg2 P true = a + e := by simp [mg2, sum_b, ha, he]
  have hm2f : mg2 P false = 1 - a - e := by simp [mg2, sum_b, hb, hff] <;> ring
  -- Cauchy–Schwarz lower bounds on the marginal energies
  have hCS1 : (S + |c|) ^ 2 ≤ G1t ^ 2 / (a + b) + G1f ^ 2 / (1 - a - b) := by
    have hcs := cs2 (a + b) (1 - a - b) (α * (-1 - μ)) (α * (1 - μ)) G1t G1f hab hab'
    have hlin : α * (-1 - μ) * G1t + α * (1 - μ) * G1f = S ^ 2 + S * |c| := by
      rw [hG1t, hG1f, hF_tt, hF_tf, hF_ft, hF_ff, ha, hb, he, hff]
      have : α * (-1 - μ) * (a * (α * (-1 - μ) + β * (-1 - ν)) + b * (α * (-1 - μ) + β * (1 - ν)))
          + α * (1 - μ) * (e * (α * (1 - μ) + β * (-1 - ν))
            + (1 - a - b - e) * (α * (1 - μ) + β * (1 - ν)))
          = α ^ 2 * VA + α * β * c := by
        rw [hVAdef, hc, hμ, hν]; ring
      rw [this, show α ^ 2 * VA = S ^ 2 by rw [hα, hS, mul_pow, hsB2, hsA2]; ring,
        show α * β * c = S * |c| by rw [hα, hβ, hS, ← hςc]; ring]
    have hquad : (a + b) * (α * (-1 - μ)) ^ 2 + (1 - a - b) * (α * (1 - μ)) ^ 2 = S ^ 2 := by
      rw [show S ^ 2 = α ^ 2 * VA by rw [hα, hS, mul_pow, hsB2, hsA2]; ring, hVAdef, hμ]; ring
    rw [hlin, hquad] at hcs
    have : (S ^ 2 + S * |c|) ^ 2 = S ^ 2 * (S + |c|) ^ 2 := by ring
    rw [this] at hcs
    exact le_of_mul_le_mul_left hcs (by positivity)
  have hCS2 : (S + |c|) ^ 2 ≤ G2t ^ 2 / (a + e) + G2f ^ 2 / (1 - a - e) := by
    have hcs := cs2 (a + e) (1 - a - e) (β * (-1 - ν)) (β * (1 - ν)) G2t G2f hae hae'
    have hlin : β * (-1 - ν) * G2t + β * (1 - ν) * G2f = S ^ 2 + S * |c| := by
      rw [hG2t, hG2f, hF_tt, hF_tf, hF_ft, hF_ff, ha, hb, he, hff]
      have : β * (-1 - ν) * (a * (α * (-1 - μ) + β * (-1 - ν)) + e * (α * (1 - μ) + β * (-1 - ν)))
          + β * (1 - ν) * (b * (α * (-1 - μ) + β * (1 - ν))
            + (1 - a - b - e) * (α * (1 - μ) + β * (1 - ν)))
          = β ^ 2 * VB + α * β * c := by
        rw [hVBdef, hc, hμ, hν]; ring
      rw [this, show β ^ 2 * VB = S ^ 2 by rw [hβ, hS, mul_pow, mul_pow, hς2, hsB2, hsA2]; ring,
        show α * β * c = S * |c| by rw [hα, hβ, hS, ← hςc]; ring]
    have hquad : (a + e) * (β * (-1 - ν)) ^ 2 + (1 - a - e) * (β * (1 - ν)) ^ 2 = S ^ 2 := by
      rw [show S ^ 2 = β ^ 2 * VB by rw [hβ, hS, mul_pow, mul_pow, hς2, hsB2, hsA2]; ring,
        hVBdef, hν]; ring
    rw [hlin, hquad] at hcs
    have : (S ^ 2 + S * |c|) ^ 2 = S ^ 2 * (S + |c|) ^ 2 := by ring
    rw [this] at hcs
    exact le_of_mul_le_mul_left hcs (by positivity)
  -- the limiting argument
  apply cell_limit S |c| η hS0 (abs_nonneg c) hη
  intro lam hl0 hl1
  have hsmall : ∀ x, |lam * F x| ≤ 1 / 2 := by
    intro x; rw [abs_mul, abs_of_pos hl0]
    have := mul_le_mul hl1 (hF4 x) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1 / 8); linarith
  have hpos1 : ∀ x, 0 < 1 + lam * F x := by
    intro x; have := abs_le.mp (hsmall x); linarith
  let Q : Bool × Bool → ℝ := fun x => P x * (1 + lam * F x)
  have hQ0 : ∀ x, 0 ≤ Q x := fun x => mul_nonneg (hP x) (hpos1 x).le
  have hQs : ∑ x, Q x = 1 := by
    simp only [Q, mul_add, mul_one, Finset.sum_add_distrib]
    rw [hsum]
    have : ∑ x, P x * (lam * F x) = lam * ∑ x, P x * F x := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
    rw [this, hPF]; ring
  have hQac : ∀ x, P x = 0 → Q x = 0 := by intro x hx; simp [Q, hx]
  have hcellQ := hcell Q hQ0 hQs hQac
  -- joint divergence
  have hjoint : klN Q P ≤ lam ^ 2 * (S * (S + |c|)) + 64 * lam ^ 3 := by
    have h1 := klN_perturb P F lam hpos1
    rw [hPF, mul_zero, add_zero] at h1
    have h2 := sum_phi_upper P F lam 4 hP hl0.le hF4 hsmall
    rw [hsum, hPF2, mul_one] at h2
    have e : lam ^ 2 / 2 * (2 * S ^ 2 + 2 * S * |c|) + lam ^ 3 * 4 ^ 3
        = lam ^ 2 * (S * (S + |c|)) + 64 * lam ^ 3 := by ring
    show klN (fun x => P x * (1 + lam * F x)) P ≤ _
    linarith
  -- marginals
  have hFbd : ∀ x, |P x * F x| ≤ 4 * P x := by
    intro x; rw [abs_mul, abs_of_nonneg (hP x)]
    have := mul_le_mul_of_nonneg_left (hF4 x) (hP x); linarith
  let G1 : Bool → ℝ := fun z => P (z, true) * F (z, true) + P (z, false) * F (z, false)
  let G2 : Bool → ℝ := fun z => P (true, z) * F (true, z) + P (false, z) * F (false, z)
  have hm1P : ∀ z, mg1 P z = P (z, true) + P (z, false) := by intro z; simp [mg1, sum_b]
  have hm2P : ∀ z, mg2 P z = P (true, z) + P (false, z) := by intro z; simp [mg2, sum_b]
  have hmQ1 : mg1 Q = fun z => mg1 P z + lam * G1 z := by
    funext z; simp only [mg1, sum_b, Q, G1]; ring
  have hmQ2 : mg2 Q = fun z => mg2 P z + lam * G2 z := by
    funext z; simp only [mg2, sum_b, Q, G2]; ring
  have hm1pos : ∀ z, 0 < mg1 P z := by
    intro z; cases z
    · rw [hm1f]; exact hab'
    · rw [hm1t]; exact hab
  have hm2pos : ∀ z, 0 < mg2 P z := by
    intro z; cases z
    · rw [hm2f]; exact hae'
    · rw [hm2t]; exact hae
  have hm1s : ∑ z, mg1 P z = 1 := by rw [sum_b, hm1t, hm1f]; ring
  have hm2s : ∑ z, mg2 P z = 1 := by rw [sum_b, hm2t, hm2f]; ring
  have hG1bd : ∀ z, |G1 z| ≤ 4 * mg1 P z := by
    intro z; rw [hm1P]
    calc |G1 z| ≤ |P (z, true) * F (z, true)| + |P (z, false) * F (z, false)| := abs_add_le _ _
      _ ≤ 4 * P (z, true) + 4 * P (z, false) := add_le_add (hFbd _) (hFbd _)
      _ = 4 * (P (z, true) + P (z, false)) := by ring
  have hG2bd : ∀ z, |G2 z| ≤ 4 * mg2 P z := by
    intro z; rw [hm2P]
    calc |G2 z| ≤ |P (true, z) * F (true, z)| + |P (false, z) * F (false, z)| := abs_add_le _ _
      _ ≤ 4 * P (true, z) + 4 * P (false, z) := add_le_add (hFbd _) (hFbd _)
      _ = 4 * (P (true, z) + P (false, z)) := by ring
  have hPF' := hPF
  rw [sum_bb] at hPF'
  have hG1s : ∑ z, G1 z = 0 := by rw [sum_b]; simp only [G1]; linarith
  have hG2s : ∑ z, G2 z = 0 := by rw [sum_b]; simp only [G2]; linarith
  have k1 := marg_lower (mg1 P) G1 hm1pos hm1s hG1bd hG1s lam hl0 hl1
  have k2 := marg_lower (mg2 P) G2 hm2pos hm2s hG2bd hG2s lam hl0 hl1
  rw [← hmQ1] at k1
  rw [← hmQ2] at k2
  have e1 : G1 true ^ 2 / mg1 P true + G1 false ^ 2 / mg1 P false
      = G1t ^ 2 / (a + b) + G1f ^ 2 / (1 - a - b) := by
    rw [hm1t, hm1f]
  have e2 : G2 true ^ 2 / mg2 P true + G2 false ^ 2 / mg2 P false
      = G2t ^ 2 / (a + e) + G2f ^ 2 / (1 - a - e) := by
    rw [hm2t, hm2f]
  rw [e1] at k1
  rw [e2] at k2
  have hq1 := mul_le_mul_of_nonneg_left hCS1 (by positivity : (0:ℝ) ≤ lam ^ 2 / 2)
  have hq2 := mul_le_mul_of_nonneg_left hCS2 (by positivity : (0:ℝ) ≤ lam ^ 2 / 2)
  have h1η : (0:ℝ) ≤ 1 + η := by linarith
  have hJ := mul_le_mul_of_nonneg_left hjoint h1η
  have e3 : lam ^ 2 * (S + |c|) ^ 2 - 128 * lam ^ 3
      = (lam ^ 2 / 2 * (S + |c|) ^ 2 - lam ^ 3 * 4 ^ 3)
        + (lam ^ 2 / 2 * (S + |c|) ^ 2 - lam ^ 3 * 4 ^ 3) := by ring
  linarith

/-- Corollary of Lemma 5: `|Cov| ≤ η` (signs have variance at most one). -/
theorem residual_correlation_le (η : ℝ) (hη : 0 ≤ η) (P : Bool × Bool → ℝ) (hP : ∀ x, 0 ≤ P x)
    (hsum : ∑ x, P x = 1) (hcell : CellIneq η P) :
    |∑ x, P x * (sg x.1 * sg x.2) - (∑ x, P x * sg x.1) * (∑ x, P x * sg x.2)| ≤ η := by
  have h := residual_correlation η hη P hP hsum hcell
  simp only at h
  refine h.trans ?_
  have : Real.sqrt ((1 - (∑ x, P x * sg x.1) ^ 2) * (1 - (∑ x, P x * sg x.2) ^ 2)) ≤ 1 := by
    rw [Real.sqrt_le_one]
    have h1 := sq_nonneg (∑ x, P x * sg x.1)
    have h2 := sq_nonneg (∑ x, P x * sg x.2)
    rcases le_or_gt 0 (1 - (∑ x, P x * sg x.1) ^ 2) with h3 | h3
    · rcases le_or_gt 0 (1 - (∑ x, P x * sg x.2) ^ 2) with h4 | h4
      · nlinarith
      · nlinarith
    · rcases le_or_gt 0 (1 - (∑ x, P x * sg x.2) ^ 2) with h4 | h4
      · nlinarith
      · -- both variances negative cannot happen for laws, but the bound still needs care
        have hμ : |∑ x, P x * sg x.1| ≤ 1 := by
          rw [sum_bb]; simp only [sg]; simp
          have := hP (true, true); have := hP (true, false); have := hP (false, true)
          have := hP (false, false); rw [sum_bb] at hsum
          rw [abs_le]; constructor <;> linarith
        nlinarith [abs_le.mp hμ, sq_abs (∑ x, P x * sg x.1)]
  nlinarith

end InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate
