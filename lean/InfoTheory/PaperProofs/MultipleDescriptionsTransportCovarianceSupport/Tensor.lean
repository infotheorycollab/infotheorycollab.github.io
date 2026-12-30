import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.TensorCost

/-! Theorem 4. The Hessian bound is stated as an inequality on every tangent
vector, with explicit minimum over the active interaction orders. -/
noncomputable section
open InfoTheory.Bridge Real
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Tensor

variable {n : ℕ} {D p : ℝ}

def lower (D p : ℝ) (n : ℕ) :=
  (Finset.Icc 2 (max 2 n)).inf' (show (Finset.Icc 2 (max 2 n)).Nonempty from
    ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩⟩)
    (fun l => min ((Slice.rho D p)^l) ((Slice.corr D p)^(2*l) - (Slice.rho D p)^l))

theorem lower_pos (h : Slice D p) (n : ℕ) : 0 < lower D p n := by
  have ⟨hr,he,_⟩ := h.gap
  unfold lower
  rw [Finset.lt_inf'_iff]
  intro i hi
  have := (Finset.mem_Icc.mp hi).1
  rw [lt_min_iff,sub_pos,pow_mul]
  exact ⟨pow_pos hr i, pow_lt_pow_left₀ he hr.le (by omega)⟩

theorem lower_lt (h : Slice D p) (n : ℕ) : lower D p n < 1 := by
  have ⟨hr,he,hc,_⟩ := h.gap
  unfold lower
  rw [Finset.inf'_lt_iff]
  refine ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩, lt_of_le_of_lt (min_le_left _ _) ?_⟩
  nlinarith [he.trans hc]

theorem spectral_gap (h : Slice D p) {f : Block n → ℝ} (hf : tangent h.law f) :
    lower D p n * dot (iidDist h.law n) f f ≤ hessian h.law f := by
  refine mode_bound h.frame (lower_pos h n).le (lower_lt h n) ?_ hf
  intro l hl hl'
  exact Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨hl,hl'.trans (le_max_right 2 n)⟩)

def norm2 {A : Type*} [Fintype A] (P : ProbDist A) (f : A → ℝ) := sqrt (dot P f f)

theorem norm2_sq {A : Type*} [Fintype A] (P : ProbDist A) (f : A → ℝ) :
    norm2 P f ^ 2 = dot P f f := Real.sq_sqrt (dot_nonneg P f)

theorem norm2_zero {A : Type*} [Fintype A] {P : ProbDist A} (hp : full P) {f : A → ℝ}
    (h : dot P f f = 0) : f = 0 := by
  funext a
  have he := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ Finset.univ) => mul_nonneg (hp i).le (mul_self_nonneg (f i)))).mp h a
    (Finset.mem_univ _)
  have := (mul_eq_zero.mp he).resolve_left (hp a).ne'
  exact mul_self_eq_zero.mp this

theorem singleton_tangent (h : Slice D p) {f : Block 1 → ℝ} (hf : tangent h.law f) :
    f = 0 := by
  have he := hf.2 0 (fun a => f (fun _ => a))
  have hk (w : Block 1) : (fun _ : Fin 1 => w 0) = w := by
    funext i; rw [Subsingleton.elim i 0]
  simp only [hk] at he
  exact norm2_zero (product_full h.law_full) he

theorem shift_zero {A : Type*} [Fintype A] {P Q : ProbDist A} (hp : full P)
    (h : shift P Q = 0) : Q = P := by
  apply law_ext
  intro a
  have he := shift_eq hp Q a
  simpa [h] using he

theorem singleton_fixed (h : Slice D p) {Q : ProbDist (Block 1)} (hq : fixed h.law Q) :
    Q = iidDist h.law 1 :=
  shift_zero (product_full h.law_full) (singleton_tangent h (fixed_tangent hq h.law_full))

theorem uniform_bound {A : Type*} [Fintype A] [Nonempty A] {P : ProbDist A} (hp : full P) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : A → ℝ) (a : A), |f a| ≤ C * norm2 P f := by
  let m := Finset.univ.inf' Finset.univ_nonempty P.pmf
  have hm : 0 < m := by unfold m; rw [Finset.lt_inf'_iff]; exact fun a _ => hp a
  refine ⟨(sqrt m)⁻¹, by positivity, fun f a => ?_⟩
  rw [← div_eq_inv_mul, le_div_iff₀ (Real.sqrt_pos.mpr hm)]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, sq_abs, Real.sq_sqrt hm.le, mul_comm]
  calc
    _ ≤ P.pmf a * (f a * f a) := by
      rw [← sq]
      exact mul_le_mul_of_nonneg_right (Finset.inf'_le P.pmf (Finset.mem_univ a)) (sq_nonneg _)
    _ ≤ _ := Finset.single_le_sum
      (fun i _ => mul_nonneg (hp i).le (mul_self_nonneg (f i))) (Finset.mem_univ a)

theorem expansion (h : Slice D p) (n : ℕ) :
    ∃ C > 0, ∃ δ > 0, ∀ Q : ProbDist (Block n), fixed h.law Q →
      let U := iidDist h.law n
      let f := shift U Q
      norm2 U f < δ →
      |log 2 * (cost Q - cost U) - hessian h.law f / 2| ≤ C * norm2 U f ^ 3 := by
  obtain ⟨K,hK,hb⟩ := uniform_bound (product_full (n := n) h.law_full)
  refine ⟨4*K^3, by positivity, (1/2)/K, by positivity, fun Q hq ht => ?_⟩
  rw [mul_assoc, ← mul_pow]
  exact quadratic h hq (by rw [mul_comm]; exact (lt_div_iff₀ hK |>.mp ht).le) (hb _)

theorem strict_local (h : Slice D p) (n : ℕ) :
    ∃ δ > 0, ∀ Q : ProbDist (Block n), fixed h.law Q →
      Q ≠ iidDist h.law n →
      norm2 (iidDist h.law n) (shift (iidDist h.law n) Q) < δ →
      cost (iidDist h.law n) < cost Q := by
  obtain ⟨C,hC,δ,hδ,he⟩ := expansion h n
  have hg := lower_pos h n
  refine ⟨min δ (lower D p n/(2*C)), by positivity, fun Q hq hn ht => ?_⟩
  let U := iidDist h.law n
  let f := shift U Q
  have hf : 0 < dot U f f := (dot_nonneg U f).lt_of_ne fun e =>
    hn (shift_zero (product_full h.law_full) (norm2_zero (product_full h.law_full) e.symm))
  have h₁ := (abs_le.mp (he Q hq (lt_min_iff.mp ht).1)).1
  have h₂ := spectral_gap h (fixed_tangent hq h.law_full)
  have h₃ : norm2 U f * (2*C) < lower D p n :=
    (lt_div_iff₀ (by positivity : 0 < 2*C)).mp (lt_min_iff.mp ht).2
  have h₄ := mul_lt_mul_of_pos_right h₃ hf
  rw [← norm2_sq] at h₄
  change lower D p n * dot U f f ≤ hessian h.law f at h₂
  rw [← norm2_sq] at h₂
  change -(C * norm2 U f ^ 3) ≤ log 2 * (cost Q - cost U) - hessian h.law f / 2 at h₁
  by_contra! hbad
  linarith only [h₁,h₂,h₄,mul_nonpos_of_nonneg_of_nonpos Divergence.logtwo.le (sub_nonpos.mpr hbad)]

run_cmd do
  for result in [``lower_pos, ``spectral_gap, ``singleton_tangent, ``singleton_fixed, ``expansion,
      ``strict_local] do
    let extra := (← Lean.collectAxioms result).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Tensor
