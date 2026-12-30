import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.UpperPoisson
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.SmoothRule

/-!
# Gaussian-window achievability for randomized response (Theorem 5(3), upper bound)
-/

open scoped BigOperators ENNReal NNReal Matrix
open Set Filter Topology MeasureTheory ProbabilityTheory WithLp

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

/-- Real number as a one-dimensional Euclidean vector. -/
noncomputable def e1 (x : ℝ) : EuclideanSpace ℝ (Fin 1) := toLp 2 fun _ => x

/-- Standardized Bernoulli increment. -/
noncomputable def stInc (b σ : ℝ) (a : Bool) : EuclideanSpace ℝ (Fin 1) := e1 (((if a then 1 else 0) - b) / σ)

lemma sum_stInc {n : ℕ} (b σ : ℝ) (y : Fin n → Bool) :
    ∑ r, stInc b σ (y r) = e1 ((((∑ r, if y r = true then 1 else 0 : ℕ) : ℝ) - n * b) / σ) := by
  refine PiLp.ext fun i => ?_
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [stInc, e1]
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  push_cast
  simp

lemma bw_sum_mul (q : ℝ) (f : Bool → ℝ) : ∑ a, bw q a * f a = q * f true + (1 - q) * f false := by
  rw [Fintype.sum_bool]; simp [bw]

/-- Binomial expectations of standardized counts as pushforward integrals. -/
lemma lintegral_std {n : ℕ} {q b σ : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) {f : EuclideanSpace ℝ (Fin 1) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂(pushM (bw q) n fun y => ∑ r, stInc b σ (y r)) =
      ENNReal.ofReal (binE n q fun c => f (e1 ((c - n * b) / σ))) := by
  rw [lintegral_pushM]
  have hc := EE_count (q := bw q) (bw_sum q) true n fun c => f (e1 ((c - n * b) / σ))
  have hq : bw q true = q := by simp [bw]
  rw [hq] at hc
  rw [← hc, EE, ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (Finset.prod_nonneg fun r _ => bw_nonneg h0 h1 _) (hf _)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun r _ => bw_nonneg h0 h1 _), sum_stInc]

/-- Weak limit of standardized rare counts. -/
theorem std_weak {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) {q b : ℕ → ℝ} (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1)
    (hb0 : ∀ j, 0 < b j) (hb1 : ∀ j, b j ≤ 1) (hb : Tendsto b atTop (𝓝 0))
    (hσ : Tendsto (fun j => Real.sqrt (M j * b j)) atTop atTop) {x : ℝ}
    (hx : Tendsto (fun j => (M j : ℝ) * (q j - b j) / Real.sqrt (M j * b j)) atTop (𝓝 x)) :
    Tendsto (fun j => pushP (fun a => bw_nonneg (hq0 j) (hq1 j) a) (bw_sum (q j)) (M j)
      fun y => ∑ r, stInc (b j) (Real.sqrt (M j * b j)) (y r)) atTop
      (𝓝 (gNP (fun _ : Fin 1 => x) (1 : Matrix (Fin 1) (Fin 1) ℝ))) := by
  set σ : ℕ → ℝ := fun j => Real.sqrt (M j * b j) with hσd
  have hσi : Tendsto (fun j => 1 / σ j) atTop (𝓝 0) := hσ.const_div_atTop 1
  have hσ0 : ∀ j, 0 ≤ σ j := fun j => Real.sqrt_nonneg _
  have hsq : ∀ j, σ j ^ 2 = M j * b j := fun j => Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (hb0 j).le)
  refine tendsto_pushM_small hM (fun j a => bw_nonneg (hq0 j) (hq1 j) a) (fun j => bw_sum (q j)) hσi ?_ ?_
    Matrix.PosSemidef.one ?_
  · intro j a i
    simp only [stInc, e1]
    rw [abs_div, abs_of_nonneg (hσ0 j)]
    refine div_le_div_of_nonneg_right ?_ (hσ0 j)
    rw [abs_le]
    cases a
    · simp only [Bool.false_eq_true, if_false]; constructor <;> linarith [hb0 j, hb1 j]
    · simp only [if_true]; constructor <;> linarith [hb0 j, hb1 j]
  · intro i
    refine hx.congr fun j => ?_
    rw [bw_sum_mul]
    simp only [stInc, e1, if_true, Bool.false_eq_true, if_false]
    ring
  · intro i i'
    rw [Subsingleton.elim i i', Matrix.one_apply_eq]
    have h1 : Tendsto (fun j => 1 + (M j : ℝ) * (q j - b j) / σ j * (1 / σ j)) atTop (𝓝 1) := by
      have := (hx.mul hσi).const_add 1
      rwa [mul_zero, add_zero] at this
    -- `q = b (1 + h/σ)`
    have h2 : Tendsto (fun j => (1 + (M j : ℝ) * (q j - b j) / σ j * (1 / σ j)) * (1 - 2 * b j) + b j) atTop (𝓝 1) := by
      simpa using (h1.mul ((hb.const_mul 2).const_sub 1)).add hb
    refine h2.congr' ?_
    filter_upwards [hσ.eventually_gt_atTop 0] with j hj
    rw [bw_sum_mul]
    simp only [stInc, e1, if_true, Bool.false_eq_true, if_false]
    have hj' : 0 < σ j := hj
    have hMb := hsq j
    have hb' := (hb0 j).ne'
    have hM0 : (M j : ℝ) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hMb; exact hj'.ne' (by simpa using hMb)
    show _ = (M j : ℝ) * (q j * ((1 - b j) / σ j * ((1 - b j) / σ j)) + (1 - q j) * ((0 - b j) / σ j * ((0 - b j) / σ j)))
    have e : ∀ u : ℝ, u / σ j * (1 / σ j) = u / (M j * b j) := fun u => by rw [← hMb]; field_simp
    have e' : ∀ u v : ℝ, u / σ j * (v / σ j) = u * v / (M j * b j) := fun u v => by rw [← hMb]; field_simp
    rw [e, e', e']
    field_simp
    ring

/-- **Uniform Gaussian approximation** of bounded-action binomial risks. -/
theorem unif_gauss {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) {b d : ℕ → ℝ} (hb0 : ∀ j, 0 < b j) (hb1 : ∀ j, b j ≤ 1)
    (hd0 : ∀ᶠ j in atTop, 0 ≤ d j) (hb : Tendsto b atTop (𝓝 0))
    (hσ : Tendsto (fun j => Real.sqrt (M j * b j)) atTop atTop) {ζ B : ℝ} (hζ : 0 < ζ)
    {g : EuclideanSpace ℝ (Fin 1) → ℝ} (hgc : Continuous g) (hg : ∀ x, ζ ≤ g x ∧ g x ≤ B) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ h, 0 ≤ h → h ≤ B → ∫⁻ x, ENNReal.ofReal (phi h (g x)) ∂(gN (fun _ : Fin 1 => h) 1) ≤ ENNReal.ofReal C)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in atTop, ∀ p, 0 ≤ p → b j + d j * p ≤ 1 → (M j : ℝ) * d j / Real.sqrt (M j * b j) * p ≤ B →
      binE (M j) (b j + d j * p) (fun c => phi ((M j : ℝ) * d j / Real.sqrt (M j * b j) * p)
        (g (e1 ((c - M j * b j) / Real.sqrt (M j * b j))))) ≤ C + η := by
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨τ, hτ, hbad⟩ := extraction_of_frequently_atTop (hcon.and_eventually hd0)
  let S : ℕ → ℝ := fun j => (M j : ℝ) * d j / Real.sqrt (M j * b j)
  have hbad' : ∀ i, ∃ p, 0 ≤ p ∧ b (τ i) + d (τ i) * p ≤ 1 ∧ S (τ i) * p ≤ B ∧
      C + η < binE (M (τ i)) (b (τ i) + d (τ i) * p) (fun c => phi (S (τ i) * p)
        (g (e1 ((c - M (τ i) * b (τ i)) / Real.sqrt (M (τ i) * b (τ i)))))) := by
    intro i
    have h1 := (hbad i).1
    push Not at h1
    exact h1
  choose p hp0 hq1 hpB hlt using hbad'
  have hgpos : ∀ x, 0 < g x := fun x => hζ.trans_le (hg x).1
  have hB : 0 < B := (hgpos 0).trans_le (hg 0).2
  let H : ℕ → ℝ := fun i => S (τ i) * p i
  have hH0 : ∀ i, 0 ≤ H i := fun i => mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hbad i).2) (Real.sqrt_nonneg _)) (hp0 i)
  obtain ⟨x, hx, ψ, hψ, hψx⟩ := isCompact_Icc.tendsto_subseq (fun i => (⟨hH0 i, hpB i⟩ : H i ∈ Icc 0 B))
  let s : ℕ → ℕ := fun i => τ (ψ i)
  have hs : Tendsto s atTop atTop := hτ.tendsto_atTop.comp hψ.tendsto_atTop
  let q : ℕ → ℝ := fun i => b (s i) + d (s i) * p (ψ i)
  have hq0 : ∀ i, 0 ≤ q i := fun i => add_nonneg (hb0 _).le (mul_nonneg (hbad (ψ i)).2 (hp0 _))
  have hq1' : ∀ i, q i ≤ 1 := fun i => hq1 (ψ i)
  have hrate : Tendsto (fun i => (M (s i) : ℝ) * (q i - b (s i)) / Real.sqrt (M (s i) * b (s i))) atTop (𝓝 x) := by
    refine hψx.congr fun i => ?_
    simp only [Function.comp, q, H, S, s]; ring
  have hweak := std_weak (hM.comp hs) hq0 hq1' (fun i => hb0 (s i)) (fun i => hb1 (s i)) (hb.comp hs) (hσ.comp hs) hrate
  set D : ℝ := B ^ 2 / ζ with hD
  have hDb : ∀ h, 0 ≤ h → h ≤ B → ∀ y, 0 ≤ D - phi h (g y) := fun h h0 h1 y =>
    sub_nonneg.mpr (phi_box_le h0 h1 hζ (hg y).1 (hg y).2)
  have hfc : Continuous fun y => phi x (g y) := by
    have e : (fun y => phi x (g y)) = fun y => x * Real.log x - x * Real.log (g y) - x + g y := by
      funext y; exact phi_eq_log hx.1 (hgpos y)
    rw [e]
    have := hgc.log fun y => (hgpos y).ne'
    fun_prop
  have hF := lintegral_le_liminf_of_tendsto hweak (f := fun y => D - phi x (g y)) (continuous_const.sub hfc)
    fun y => hDb x hx.1 hx.2 y
  rw [coe_gNP] at hF
  -- replace the varying parameter by its limit
  let L : ℝ := |Real.log ζ| + |Real.log B| + 1
  have hdiff : Tendsto (fun i => |H (ψ i) * Real.log (H (ψ i)) - x * Real.log x| + |H (ψ i) - x| * L) atTop (𝓝 0) := by
    have h1 : Tendsto (fun i => |H (ψ i) * Real.log (H (ψ i)) - x * Real.log x|) atTop (𝓝 0) := by
      have := ((Real.continuous_mul_log.tendsto x).comp hψx).sub_const (x * Real.log x)
      rw [sub_self] at this; simpa using this.abs
    have h2 : Tendsto (fun i => |H (ψ i) - x| * L) atTop (𝓝 0) := by
      have := hψx.sub_const x
      rw [sub_self] at this; simpa using this.abs.mul_const L
    simpa using h1.add h2
  have hptw : ∀ i y, phi (H (ψ i)) (g y) ≤ phi x (g y) + (|H (ψ i) * Real.log (H (ψ i)) - x * Real.log x| + |H (ψ i) - x| * L) := by
    intro i y
    rw [phi_eq_log (hH0 _) (hgpos y), phi_eq_log hx.1 (hgpos y)]
    have hl : |Real.log (g y)| ≤ |Real.log ζ| + |Real.log B| := by
      have h1 := Real.log_le_log hζ (hg y).1
      have h2 := Real.log_le_log (hgpos y) (hg y).2
      rw [abs_le]; constructor
      · linarith [neg_abs_le (Real.log ζ), abs_nonneg (Real.log B)]
      · linarith [le_abs_self (Real.log B), abs_nonneg (Real.log ζ)]
    have h3 := le_abs_self (H (ψ i) * Real.log (H (ψ i)) - x * Real.log x)
    have h4 : -((H (ψ i) - x) * (Real.log (g y) + 1)) ≤ |H (ψ i) - x| * L := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact (abs_add_le _ _).trans (by rw [abs_one]; simp only [L]; linarith)
    linarith
  have hev : ∀ᶠ i in atTop, C + η / 2 < binE (M (s i)) (q i) fun c =>
      phi x (g (e1 ((c - M (s i) * b (s i)) / Real.sqrt (M (s i) * b (s i))))) := by
    filter_upwards [hdiff.eventually_lt_const (half_pos hη)] with i hi
    have h1 := hlt (ψ i)
    have h2 := binE_mono (n := M (s i)) (hq0 i) (hq1' i) fun c =>
      hptw i (e1 ((c - M (s i) * b (s i)) / Real.sqrt (M (s i) * b (s i))))
    rw [binE_add, binE_one] at h2
    simp only [s, q, H] at *
    linarith
  have hCD : C + η / 2 < D := by
    obtain ⟨i, hi⟩ := hev.exists
    refine hi.trans_le ?_
    calc _ ≤ binE (M (s i)) (q i) (fun _ => D) := binE_mono (hq0 i) (hq1' i) fun c =>
          phi_box_le hx.1 hx.2 hζ (hg _).1 (hg _).2
      _ = D := binE_one _ _ _
  have h1 : ∫⁻ y, ENNReal.ofReal (D - phi x (g y)) ∂(gN (fun _ : Fin 1 => x) 1) ≤ ENNReal.ofReal (D - C - η / 2) := by
    refine hF.trans (liminf_le_of_le (by isBoundedDefault) fun c hc => ?_)
    obtain ⟨i, hi, hi2⟩ := (hc.and hev).exists
    refine hi.trans ?_
    rw [coe_pushP]
    simp only [Function.comp]
    rw [lintegral_std (hq0 i) (hq1' i) fun y => hDb x hx.1 hx.2 y]
    refine ENNReal.ofReal_le_ofReal ?_
    set F : ℕ → ℝ := fun c => phi x (g (e1 ((c - M (s i) * b (s i)) / Real.sqrt (M (s i) * b (s i)))))
    have h2 : binE (M (s i)) (q i) (fun c => D - F c) = D - binE (M (s i)) (q i) F := by
      have := binE_add (M (s i)) (q i) (fun _ => D) (fun y => -1 * F y)
      rw [binE_const_mul, binE_one] at this
      have e : (fun y => D - F y) = fun y => D + -1 * F y := by funext y; ring
      rw [e, this]; ring
    show binE (M (s i)) (q i) (fun c => D - F c) ≤ _
    rw [h2]; linarith
  have h2 := hC x hx.1 hx.2
  have h3 : ENNReal.ofReal D ≤ ENNReal.ofReal (D - C - η / 2) + ENNReal.ofReal C := by
    refine le_trans (le_of_eq ?_) (add_le_add h1 h2)
    rw [← lintegral_add_left (by exact ((continuous_const.sub hfc).measurable).ennreal_ofReal)]
    have h4 : ∀ y, ENNReal.ofReal (D - phi x (g y)) + ENNReal.ofReal (phi x (g y)) = ENNReal.ofReal D := by
      intro y
      rw [← ENNReal.ofReal_add (hDb x hx.1 hx.2 y) (phi_nonneg hx.1 (hgpos y))]
      congr 1; ring
    simp only [h4]
    simp
  rw [← ENNReal.ofReal_add (by linarith) hC0, ENNReal.ofReal_le_ofReal_iff (by linarith)] at h3
  linarith

/-- Error constant in the Gaussian window. -/
noncomputable def C3 (ζ : ℝ) : ℝ := 2 + 384 * (2 / Real.sqrt ζ + 1)

lemma tail_alg {A h T σ c F : ℝ} (hA : 0 ≤ A) (hh : 1 ≤ h) (hT : 0 < T) (hTh : T ≤ h) (hσ : 1 ≤ σ)
    (hc : c ≤ A * (h * h)) (hc0 : 0 ≤ c) (hF0 : 0 ≤ F) (hF : F ≤ 3 * (2 + h / σ) ^ 2) :
    16 * c / h ^ 4 * F ≤ 384 * A * (1 / T + 1 / σ) := by
  have hh0 : 0 < h := by linarith
  have hσ0 : 0 < σ := by linarith
  have h1 : F ≤ 3 * (8 + 2 * (h / σ) ^ 2) := by nlinarith [sq_nonneg (2 - h / σ)]
  have h2 : 16 * c / h ^ 4 ≤ 16 * (A * (h * h)) / h ^ 4 := by gcongr
  have e : 16 * (A * (h * h)) / h ^ 4 * (3 * (8 + 2 * (h / σ) ^ 2)) = A * (384 * (1 / h ^ 2) + 96 * (1 / σ ^ 2)) := by
    field_simp; ring
  have q1 : 1 / h ^ 2 ≤ 1 / T := one_div_le_one_div_of_le hT (by nlinarith)
  have q2 : 1 / σ ^ 2 ≤ 1 / σ := one_div_le_one_div_of_le hσ0 (by nlinarith)
  have p2 : 0 < 1 / σ := by positivity
  have h3 : A * (384 * (1 / h ^ 2) + 96 * (1 / σ ^ 2)) ≤ A * (384 * (1 / T) + 384 * (1 / σ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hA
  have h4 := mul_le_mul h2 h1 hF0 (by positivity)
  rw [e] at h4
  linarith

/-- **Scalar risk of the one-stage Gaussian-window rule**. -/
theorem gauss_scalar {n : ℕ} {b d p σ : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (hp : 0 ≤ p) (hq : b + d * p ≤ 1)
    (hσ : σ = Real.sqrt (n * b)) (hσ1 : 1 ≤ σ) {ζ T V : ℝ} (hζ : 0 < ζ) (hζT : ζ ≤ T) (hT : 1 ≤ T) {g : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hg : ∀ x, ζ ≤ g x ∧ g x ≤ 2 * T)
    (hgV : n * d / σ * p ≤ 2 * T → binE n (b + d * p) (fun c => phi (n * d / σ * p) (g (e1 ((c - n * b) / σ)))) ≤ V) :
    (n * d / σ * p ≤ 2 * T → binE n (b + d * p) (fun c => phi (n * d / σ * p)
      (if (c - n * b) / σ ≤ T then g (e1 ((c - n * b) / σ)) else (c - n * b) / σ)) ≤ V + C3 ζ * (1 / T + 1 / σ)) ∧
    (2 * T < n * d / σ * p → binE n (b + d * p) (fun c => phi (n * d / σ * p)
      (if (c - n * b) / σ ≤ T then g (e1 ((c - n * b) / σ)) else (c - n * b) / σ)) ≤ C3 ζ * (1 / T + 1 / σ)) := by
  have hσ0 : 0 < σ := by linarith
  have hT0 : 0 < T := by linarith
  have hsq : σ ^ 2 = n * b := by rw [hσ]; exact Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) hb.le)
  have hq0 : 0 ≤ b + d * p := add_nonneg hb.le (mul_nonneg hd hp)
  set h : ℝ := n * d / σ * p with hh
  have hh0 : 0 ≤ h := by positivity
  have hnq : n * (b + d * p) = σ ^ 2 + σ * h := by rw [mul_add, ← hsq, hh]; field_simp
  set X : ℕ → ℝ := fun c => (c - n * b) / σ with hX
  have hXc : ∀ c : ℕ, X c - h = 1 / σ * ((c:ℝ) - n * (b + d * p)) := fun c => by
    rw [hnq]; simp only [hX]; rw [← hsq]; field_simp; ring
  have hsqm : binE n (b + d * p) (fun c => (X c - h) ^ 2) ≤ 1 + h / σ := by
    have e : (fun c : ℕ => (X c - h) ^ 2) = fun c : ℕ => 1 / σ ^ 2 * ((c:ℝ) - n * (b + d * p)) ^ 2 := by
      funext c; rw [hXc]; ring
    rw [e, binE_const_mul, binE_sq]
    have h1 : n * ((b + d * p) * (1 - (b + d * p))) ≤ n * (b + d * p) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _); nlinarith
    rw [hnq] at h1
    calc _ ≤ 1 / σ ^ 2 * (σ ^ 2 + σ * h) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by field_simp
  have hfour : binE n (b + d * p) (fun c => (X c - h) ^ 4) ≤ 3 * (2 + h / σ) ^ 2 := by
    have e : (fun c : ℕ => (X c - h) ^ 4) = fun c : ℕ => 1 / σ ^ 4 * ((c:ℝ) - n * (b + d * p)) ^ 4 := by
      funext c; rw [hXc]; ring
    rw [e, binE_const_mul]
    have h1 := binE_four_le (n := n) hq0 hq
    rw [hnq] at h1
    have h2 : (1 + (σ ^ 2 + σ * h)) ^ 2 ≤ (2 * σ ^ 2 + σ * h) ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2; nlinarith
    rw [hnq]
    calc _ ≤ 1 / σ ^ 4 * (3 * (2 * σ ^ 2 + σ * h) ^ 2) := mul_le_mul_of_nonneg_left (h1.trans (by linarith)) (by positivity)
      _ = _ := by field_simp
  have hCζ : 0 ≤ 2 / Real.sqrt ζ + 1 := by positivity
  constructor
  · intro hhT
    have hpt : ∀ c, phi h (if X c ≤ T then g (e1 (X c)) else X c) ≤ phi h (g (e1 (X c))) + 1 / T * (X c - h) ^ 2 := by
      intro c
      have h1 : 0 ≤ 1 / T * (X c - h) ^ 2 := by positivity
      split_ifs with h2
      · linarith
      · push Not at h2
        have hX0 : 0 < X c := by linarith
        have h3 := phi_nonneg hh0 (hζ.trans_le (hg (e1 (X c))).1)
        have h4 := phi_le_quad hh0 hX0
        have h5 : (h - X c) ^ 2 / X c ≤ 1 / T * (X c - h) ^ 2 := by
          rw [one_div_mul_eq_div]
          have : (h - X c) ^ 2 = (X c - h) ^ 2 := by ring
          rw [this]; exact div_le_div_of_nonneg_left (sq_nonneg _) hT0 h2.le
        linarith
    refine (binE_mono hq0 hq hpt).trans ?_
    rw [binE_add, binE_const_mul]
    have h1 := mul_le_mul_of_nonneg_left hsqm (by positivity : 0 ≤ 1 / T)
    have h2 : 1 / T * (1 + h / σ) ≤ 1 / T + 2 / σ := by
      have : 1 / T * (h / σ) ≤ 2 / σ := by
        rw [one_div_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) hσ0]; nlinarith
      linarith
    have h3 : 1 / T + 2 / σ ≤ C3 ζ * (1 / T + 1 / σ) := by
      have p1 : 0 < 1 / T := by positivity
      have p2 : 0 < 1 / σ := by positivity
      have : 2 / σ = 2 * (1 / σ) := by ring
      rw [this]; unfold C3; nlinarith [mul_nonneg hCζ p1.le, mul_nonneg hCζ p2.le]
    linarith [hgV hhT]
  · intro hhT
    have hh1 : 1 ≤ h := by linarith
    have hhp : 0 < h := by linarith
    have hs1 : 1 ≤ Real.sqrt h := Real.one_le_sqrt.mpr hh1
    have hss : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh0
    have hpt : ∀ c, phi h (if X c ≤ T then g (e1 (X c)) else X c) ≤
        2 / h * (X c - h) ^ 2 + 16 * crude ζ h h / h ^ 4 * (X c - h) ^ 4 := by
      intro c
      refine (phi_large_le (Z := X c) hζ hh1 ?_ ?_ ?_).trans (le_of_eq (by ring))
      · split_ifs with h2
        · exact (hg _).1
        · linarith
      · intro h2; rw [if_neg (by linarith)]
      · intro h2
        split_ifs with h3
        · exact (hg _).2.trans hhT.le
        · linarith
    refine (binE_mono hq0 hq hpt).trans ?_
    rw [binE_add, binE_const_mul, binE_const_mul]
    have hcr := crude_self_le hζ hh1
    have hcr0 := crude_nonneg (η := ζ) (B := h) (h := h) hh0 hh0
    have h1 : 2 / h * binE n (b + d * p) (fun c => (X c - h) ^ 2) ≤ 2 * (1 / T) + 2 * (1 / σ) := by
      calc _ ≤ 2 / h * (1 + h / σ) := mul_le_mul_of_nonneg_left hsqm (by positivity)
        _ = 2 * (1 / h) + 2 * (1 / σ) := by field_simp
        _ ≤ _ := by have := one_div_le_one_div_of_le hT0 (by linarith : T ≤ h); linarith
    have h2 : 16 * crude ζ h h / h ^ 4 * binE n (b + d * p) (fun c => (X c - h) ^ 4) ≤
        384 * (2 / Real.sqrt ζ + 1) * (1 / T + 1 / σ) := by
      exact tail_alg hCζ hh1 hT0 (by linarith) hσ1 (hcr.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by nlinarith) hh0) hCζ)) hcr0 (binE_nonneg hq0 hq fun c => by positivity) hfour
    have e : C3 ζ * (1 / T + 1 / σ) = 2 * (1 / T) + 2 * (1 / σ) + 384 * (2 / Real.sqrt ζ + 1) * (1 / T + 1 / σ) := by
      unfold C3; ring
    rw [e]; linarith

/-- Standard deviation of the false-report count and the resulting scale `H_{n,k}`. -/
noncomputable def sg (k : ℕ) (ε : ℝ) (n : ℕ) : ℝ := Real.sqrt (n * rrb k ε)
noncomputable def Hk (k : ℕ) (ε : ℝ) (n : ℕ) : ℝ := (n : ℝ) * rrd k ε / sg k ε n

section Scales
variable {k : ℕ} {N : ℕ → ℕ} {ε : ℕ → ℝ}

lemma rr_den_pos (hk : 1 ≤ k) (ε : ℝ) : 0 < Real.exp ε + k - 1 := by
  have hkr : (1:ℝ) ≤ k := by exact_mod_cast hk
  have := Real.exp_pos ε; linarith

lemma sg_tendsto (hk : 1 ≤ k) (hE : Tendsto (fun j => Real.exp (ε j)) atTop atTop)
    (hlam : Tendsto (fun j => (N j : ℝ) / Real.exp (ε j)) atTop atTop) :
    Tendsto (fun j => sg k (ε j) (N j)) atTop atTop := by
  refine Real.tendsto_sqrt_atTop.comp ?_
  have h1 := hlam.atTop_mul_pos one_pos (tendsto_Eratio hE ((k:ℝ) - 1))
  refine h1.congr fun j => ?_
  have h2 := (Real.exp_pos (ε j)).ne'
  have h3 := (rr_den_pos hk (ε j)).ne'
  have h4 : Real.exp (ε j) + (k - 1) ≠ 0 := by rw [← add_sub_assoc]; exact h3
  unfold rrb; field_simp; ring

/-- `H_{n,k} = √n (E - 1)/√(E + k - 1)`. -/
lemma Hk_eq (hk : 1 ≤ k) (ε : ℝ) {n : ℕ} (hn : 0 < n) :
    Hk k ε n = Real.sqrt n * (Real.exp ε - 1) / Real.sqrt (Real.exp ε + k - 1) := by
  have hj : (0:ℝ) < n := by exact_mod_cast hn
  have hden := rr_den_pos hk ε
  have h1 : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hj
  have h2 : 0 < Real.sqrt (Real.exp ε + k - 1) := Real.sqrt_pos.mpr hden
  have e1 : sg k ε n = Real.sqrt n / Real.sqrt (Real.exp ε + k - 1) := by
    simp only [sg, rrb]; rw [mul_one_div, Real.sqrt_div (Nat.cast_nonneg _)]
  have q2 : Real.exp ε + k - 1 = Real.sqrt (Real.exp ε + k - 1) * Real.sqrt (Real.exp ε + k - 1) :=
    (Real.mul_self_sqrt hden.le).symm
  have q3 : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt hj.le).symm
  rw [Hk, e1, rrd]
  generalize Real.sqrt (Real.exp ε + k - 1) = x at *
  generalize Real.sqrt (n : ℝ) = y at *
  rw [q2, q3]; field_simp

lemma Hn_div_Hk (hk : 1 ≤ k) (hN : Tendsto N atTop atTop) (hE : Tendsto (fun j => Real.exp (ε j)) atTop atTop) :
    Tendsto (fun j => Hn (ε j) (N j) / Hk k (ε j) (N j)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun j => Real.sqrt ((Real.exp (ε j) + (k - 1)) / Real.exp (ε j))) atTop (𝓝 1) := by
    have h2 := (tendsto_Eratio hE ((k:ℝ) - 1)).inv₀ one_ne_zero
    rw [inv_one] at h2
    have h3 := (Real.continuous_sqrt.tendsto 1).comp h2
    rw [Real.sqrt_one] at h3
    exact h3.congr fun j => by simp only [Function.comp, inv_div]
  refine h1.congr' ?_
  filter_upwards [hN.eventually_gt_atTop 0, hE.eventually_gt_atTop 1] with j h3 h4
  have hden := rr_den_pos hk (ε j)
  rw [Hk_eq hk _ h3, Hn, ← add_sub_assoc, Real.sqrt_div hden.le]
  have e1 : 0 < Real.sqrt (N j : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast h3)
  have e2 : 0 < Real.sqrt (Real.exp (ε j) + k - 1) := Real.sqrt_pos.mpr hden
  have e3 : 0 < Real.sqrt (Real.exp (ε j)) := Real.sqrt_pos.mpr (Real.exp_pos _)
  have e4 : Real.exp (ε j) - 1 ≠ 0 := by linarith
  field_simp

lemma Hk_tendsto (hk : 1 ≤ k) (hN : Tendsto N atTop atTop) (hE : Tendsto (fun j => Real.exp (ε j)) atTop atTop) :
    Tendsto (fun j => Hk k (ε j) (N j)) atTop atTop := by
  have h0 := (Hn_div_Hk hk hN hE).inv₀ one_ne_zero
  rw [inv_one] at h0
  have h1 := (Hn_tendsto hN hE).atTop_mul_pos one_pos h0
  refine h1.congr' ?_
  filter_upwards [(Hn_tendsto hN hE).eventually_gt_atTop 0] with j hj
  rw [inv_div]; field_simp

end Scales

/-- Smooth clipped near-optimal scalar Gaussian rule. -/
lemma exists_gauss_rule {ζ T : ℝ} (hζ : 0 < ζ) (hζT : ζ ≤ 2 * T) :
    ∃ g : EuclideanSpace ℝ (Fin 1) → ℝ, Continuous g ∧ (∀ x, ζ ≤ g x ∧ g x ≤ 2 * T) ∧
      ∀ h, 0 ≤ h → h ≤ 2 * T → ∫⁻ x, ENNReal.ofReal (phi h (g x)) ∂(gN (fun _ : Fin 1 => h) 1) ≤
        ENNReal.ofReal (V1 + 2 * ζ) := by
  obtain ⟨v, hvc, hvb, hvr⟩ := exists_smooth_rule (S := (1 : Matrix (Fin 1) (Fin 1) ℝ)) Matrix.PosDef.one hζ hζ hζT
  refine ⟨fun x => v x 0, hvc 0, fun x => hvb x 0, fun h h0 h1 => ?_⟩
  have h2 := hvr (fun _ => h) fun _ => ⟨h0, h1⟩
  have e : ∀ x, loss (fun _ : Fin 1 => h) (v x) = phi h (v x 0) := fun x => by simp [loss]
  simp only [e] at h2
  refine h2.trans (le_of_eq ?_)
  show V1e + _ + _ = _
  rw [← ofReal_V1, ← ENNReal.ofReal_add V1_pos.le hζ.le, ← ENNReal.ofReal_add (by have := V1_pos; linarith) (by positivity)]
  congr 1; simp; ring

/-- Finite-sample bound for one clipping level and threshold. -/
theorem rr_gauss_fin {k : ℕ} (hk : 1 ≤ k) {N : ℕ → ℕ} {ε : ℕ → ℝ} (hN : Tendsto N atTop atTop)
    (hE : Tendsto (fun j => Real.exp (ε j)) atTop atTop)
    (hlam : Tendsto (fun j => (N j : ℝ) / Real.exp (ε j)) atTop atTop) {ζ T : ℝ} (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hT : 1 ≤ T) :
    ∀ᶠ j in atTop, ENNReal.ofReal (Hk k (ε j) (N j)) * rrRisk k (ε j) (N j) ≤
      ENNReal.ofReal (((k:ℝ) - 1) * (V1 + 3 * ζ) + k * (C3 ζ * (1 / T + 1 / sg k (ε j) (N j)))) := by
  have hkr : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hT0 : 0 < T := by linarith
  have hb0 : ∀ j, 0 < rrb k (ε j) := fun j => one_div_pos.mpr (rr_den_pos hk _)
  have hbt := rrb_tendsto k hE
  have hd0 : ∀ᶠ j in atTop, 0 ≤ rrd k (ε j) := (rrd_tendsto hk hE).eventually_const_le one_pos
  have hσ := sg_tendsto (k := k) hk hE hlam
  obtain ⟨g, hgc, hg, hgC⟩ := exists_gauss_rule hζ (by linarith : ζ ≤ 2 * T)
  have hV0 : 0 ≤ V1 + 2 * ζ := by have := V1_pos; linarith
  let b' : ℕ → ℝ := fun j => min (rrb k (ε j)) 1
  have hbb : ∀ᶠ j in atTop, b' j = rrb k (ε j) := by
    filter_upwards [hbt.eventually_le_const one_pos] with j hj; exact min_eq_left hj
  have hσ' : Tendsto (fun j => Real.sqrt (N j * b' j)) atTop atTop := by
    refine hσ.congr' (hbb.mono fun j hj => ?_)
    show _ = Real.sqrt (N j * b' j)
    rw [hj]; rfl
  have hu := unif_gauss hN (b := b') (d := fun j => rrd k (ε j)) (fun j => lt_min (hb0 j) one_pos) (fun j => min_le_right _ _)
    hd0 (hbt.congr' (hbb.mono fun j hj => hj.symm)) hσ' hζ hgc hg hV0 hgC hζ
  filter_upwards [hu, hbb, hd0, hσ.eventually_ge_atTop 1, (Hk_tendsto hk hN hE).eventually_gt_atTop (2 * T * k)]
    with j h1 h2 h3 h4 h5
  rw [h2] at h1
  have hS0 : 0 < Hk k (ε j) (N j) := lt_trans (by positivity) h5
  refine rr_one_stage (k := k) (by omega) (ε j) (N j) hS0
    (fun c => if ((c:ℝ) - N j * rrb k (ε j)) / sg k (ε j) (N j) ≤ T then g (e1 (((c:ℝ) - N j * rrb k (ε j)) / sg k (ε j) (N j)))
      else ((c:ℝ) - N j * rrb k (ε j)) / sg k (ε j) (N j)) (fun c => ?_) fun p => ?_
  · split_ifs with h
    · exact hζ.trans_le (hg _).1
    · linarith
  · have hs := fun i => gauss_scalar (n := N j) (p := p.pmf i) (V := V1 + 3 * ζ) (σ := sg k (ε j) (N j)) (hb0 j) h3
      (p.nonneg i) (rr_le_one p i) rfl h4 hζ (by linarith) hT hg
      fun h8 => (h1 (p.pmf i) (p.nonneg i) (rr_le_one p i) h8).trans (by linarith)
    exact combine_gauss hk p (by have := V1_pos; linarith) h5 (fun i => (hs i).1) fun i => (hs i).2

theorem rr_gauss_step {k : ℕ} (hk : 1 ≤ k) {N : ℕ → ℕ} {ε : ℕ → ℝ} (hN : Tendsto N atTop atTop)
    (hE : Tendsto (fun j => Real.exp (ε j)) atTop atTop)
    (hlam : Tendsto (fun j => (N j : ℝ) / Real.exp (ε j)) atTop atTop) {ζ T : ℝ} (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hT : 1 ≤ T) :
    limsup (fun j => ENNReal.ofReal (Hn (ε j) (N j)) * rrRisk k (ε j) (N j)) atTop ≤
      ENNReal.ofReal (((k:ℝ) - 1) * (V1 + 3 * ζ) + k * (C3 ζ * (1 / T))) := by
  have hfin : ∀ᶠ j in atTop, ENNReal.ofReal (Hn (ε j) (N j)) * rrRisk k (ε j) (N j) ≤
      ENNReal.ofReal (Hn (ε j) (N j) / Hk k (ε j) (N j) *
        (((k:ℝ) - 1) * (V1 + 3 * ζ) + k * (C3 ζ * (1 / T + 1 / sg k (ε j) (N j))))) := by
    filter_upwards [rr_gauss_fin hk hN hE hlam hζ hζ1 hT, (Hk_tendsto hk hN hE).eventually_gt_atTop 0,
      (Hn_tendsto hN hE).eventually_gt_atTop 0] with j h7 hS0 h6
    have h8 : ENNReal.ofReal (Hn (ε j) (N j)) =
        ENNReal.ofReal (Hn (ε j) (N j) / Hk k (ε j) (N j)) * ENNReal.ofReal (Hk k (ε j) (N j)) := by
      rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hS0.ne']
    rw [h8, mul_assoc, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right h7 _
  have h1 : Tendsto (fun j => C3 ζ * (1 / T + 1 / sg k (ε j) (N j))) atTop (𝓝 (C3 ζ * (1 / T + 0))) :=
    (((sg_tendsto hk hE hlam).const_div_atTop 1).const_add _).const_mul _
  have hlim := (Hn_div_Hk hk hN hE).mul ((h1.const_mul (k:ℝ)).const_add (((k:ℝ) - 1) * (V1 + 3 * ζ)))
  rw [one_mul, add_zero] at hlim
  exact (limsup_le_limsup hfin).trans ((ENNReal.continuous_ofReal.tendsto _).comp hlim).limsup_eq.le

/-- **Gaussian-window upper bound for randomized response.** -/
theorem rr_upper_gauss {k : ℕ} (hk : 1 ≤ k) {N : ℕ → ℕ} {ε : ℕ → ℝ} (hN : Tendsto N atTop atTop)
    (hE : Tendsto (fun j => Real.exp (ε j)) atTop atTop)
    (hlam : Tendsto (fun j => (N j : ℝ) / Real.exp (ε j)) atTop atTop) :
    limsup (fun j => ENNReal.ofReal (Hn (ε j) (N j)) * rrRisk k (ε j) (N j)) atTop ≤ ((k - 1 : ℕ) : ℝ≥0∞) * V1e := by
  have hstep := fun (ζ : ℝ) (h1 : 0 < ζ) (h2 : ζ ≤ 1) (T : ℝ) (h3 : 1 ≤ T) => rr_gauss_step hk hN hE hlam h1 h2 h3
  set X := limsup (fun j => ENNReal.ofReal (Hn (ε j) (N j)) * rrRisk k (ε j) (N j)) atTop
  have s1 : ∀ ζ : ℝ, 0 < ζ → ζ ≤ 1 → X ≤ ENNReal.ofReal (((k:ℝ) - 1) * (V1 + 3 * ζ)) := by
    intro ζ h1 h2
    have h3 : Tendsto (fun T : ℝ => ((k:ℝ) - 1) * (V1 + 3 * ζ) + k * (C3 ζ * (1 / T))) atTop
        (𝓝 (((k:ℝ) - 1) * (V1 + 3 * ζ) + k * (C3 ζ * 0))) :=
      ((((tendsto_id.const_div_atTop 1).const_mul _).const_mul _).const_add _)
    rw [mul_zero, mul_zero, add_zero] at h3
    refine ge_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp h3) ?_
    filter_upwards [eventually_ge_atTop 1] with T hT
    exact hstep ζ h1 h2 T hT
  have h4 : Tendsto (fun n : ℕ => ((k:ℝ) - 1) * (V1 + 3 * (1 / ((n:ℝ) + 1)))) atTop (𝓝 (((k:ℝ) - 1) * (V1 + 3 * 0))) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 3).const_add V1 |>.const_mul _
  rw [mul_zero, add_zero] at h4
  have h5 : X ≤ ENNReal.ofReal (((k:ℝ) - 1) * V1) := by
    refine ge_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp h4) fun n => ?_
    refine s1 (1 / ((n:ℝ) + 1)) (by positivity) ?_
    rw [div_le_one (by positivity)]
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  refine h5.trans (le_of_eq ?_)
  have e : ((k:ℝ) - 1) = ((k - 1 : ℕ) : ℝ) := by push_cast [Nat.cast_sub hk]; ring
  rw [e, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ofReal_V1]

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
