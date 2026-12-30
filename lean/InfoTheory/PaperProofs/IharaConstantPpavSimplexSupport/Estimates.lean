import InfoTheory.PaperProofs.IharaConstantPpavSimplexSupport.DiagonalKernel
import InfoTheory.PaperProofs.IharaConstantPpavSimplexSupport.Rouche

/-!
# Reference Polynomials and Analytic Estimates (Proposition 2)

Proves Proposition 2 (`prop:estimates`):
For `q ≥ 2`, `prof : StrictInteriorProfile q`, and `a ∈ 𝒦`, let `L_{h,a}(z)` and `P_{h,a}(X)`
be the reference polynomials defined by the quantile nodes `u_j = (2j + 1)π / (2h)`. Then:
1. **Disk estimate:** For `h ≥ 0` and `‖z‖ ≤ r₀`, `E_{h,a}(z) := L_{h,a}(z) / H_a(z)^h - 1`
   is holomorphic on `{‖z‖ ≤ r₀}` with `E_{h,a}(0) = 0` and `‖E_{h,a}(z)‖ ≤ C₁ e^{-η h}`.
2. **Interval estimate:** For `h ≥ 1` and `v ∈ ℝ` with `θ = T_a(v)`,
   `c₂ · 2|cos(hv)| W_a(θ)^h ≤ |P_{h,a}(2s cos θ)| ≤ C₂ · 2|cos(hv)| W_a(θ)^h`,
   and for `h = 0`, `|P_{0,a}(2s cos θ)| = 1 ≤ 2 C₂ W_a(θ)^0`.
3. **Uniform exponential growth:** For all `θ ∈ ℝ`, `W_a(θ) ≥ e^λ = s^ε > 1`.
-/

noncomputable section

open Real Complex Filter Topology Metric Set Finset BigOperators MeasureTheory

namespace InfoTheory.PaperProofs.IharaConstantPpavSimplex

/-! ### Reference Polynomials and Constants -/

/-- Midpoint quantile nodes `u_j = (2j + 1)π / (2h)` for `0 ≤ j < 2h`. -/
def uNode (h j : ℕ) : ℝ := (2 * (j : ℝ) + 1) * Real.pi / (2 * (h : ℝ))

/-- Reference reciprocal polynomial `L_{h,a}(z) = ∏_{j=0}^{2h-1} (1 - s z e^{i T_a(u_j)})`. -/
def LRef (q : ℕ) (prof : StrictInteriorProfile q) (a : ℕ → ℝ) (h : ℕ) : Polynomial ℂ :=
  ∏ j ∈ Finset.range (2 * h),
    (1 - Polynomial.C ((Real.sqrt q : ℂ) *
      Complex.exp (Complex.I * (TMapReal q prof a (uNode h j) : ℂ))) * Polynomial.X)

/-- Reference real-root polynomial `P_{h,a}(X) = ∏_{j=0}^{h-1} (X - 2s cos(T_a(u_j)))`. -/
def PRef (q : ℕ) (prof : StrictInteriorProfile q) (a : ℕ → ℝ) (h : ℕ) : Polynomial ℝ :=
  ∏ j ∈ Finset.range h,
    (Polynomial.X - Polynomial.C (2 * Real.sqrt q * Real.cos (TMapReal q prof a (uNode h j))))

/-- Exponential decay rate `η = ρ(q, b) > 0` in Proposition 2(1). -/
def etaConst (q : ℕ) (prof : StrictInteriorProfile q) : ℝ := rhoStrip q prof

/-- Uniform growth exponent `λ = ε log(√q) > 0` in Proposition 2(3). -/
def lambdaConst (q : ℕ) (prof : StrictInteriorProfile q) : ℝ := prof.eps * Real.log (Real.sqrt q)

/-- Auxiliary constant `C₀ = 4 log 2 / (e ρ (1 - e^{-2ρ}))`. -/
def C0Const (q : ℕ) (prof : StrictInteriorProfile q) : ℝ :=
  4 * Real.log 2 / (Real.exp 1 * rhoStrip q prof * (1 - Real.exp (-2 * rhoStrip q prof)))

/-- Constant `C₁ = C₀ e^{C₀}` in Proposition 2(1). -/
def C1Const (q : ℕ) (prof : StrictInteriorProfile q) : ℝ :=
  C0Const q prof * Real.exp (C0Const q prof)

/-- Lower constant `c₂ = e^{-π M₂ / 2}` in Proposition 2(2). -/
def c2Const (q : ℕ) (prof : StrictInteriorProfile q) : ℝ :=
  Real.exp (-(Real.pi * M2 q prof / 2))

/-- Upper constant `C₂ = e^{π M₂ / 2}` in Proposition 2(2). -/
def C2Const (q : ℕ) (prof : StrictInteriorProfile q) : ℝ :=
  Real.exp (Real.pi * M2 q prof / 2)

/-- Relative error `E_{h,a}(z) = L_{h,a}(z) / H_a(z)^h - 1`. -/
def ERef (q : ℕ) (prof : StrictInteriorProfile q) (a : ℕ → ℝ) (h : ℕ) (z : ℂ) : ℂ :=
  (LRef q prof a h).eval z / HFunc prof.D₀ a z ^ h - 1

lemma etaConst_pos {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q) :
    0 < etaConst q prof := rhoStrip_pos hq prof

lemma lambdaConst_pos {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q) :
    0 < lambdaConst q prof := by
  unfold lambdaConst
  have hs_gt1 : 1 < Real.sqrt q := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num; exact_mod_cast (by omega : 1 < q)
  exact mul_pos prof.hslack (Real.log_pos hs_gt1)

lemma C0Const_pos {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q) :
    0 < C0Const q prof := by
  unfold C0Const
  have hρ : 0 < rhoStrip q prof := rhoStrip_pos hq prof
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < 1 - Real.exp (-2 * rhoStrip q prof) := by
    have : Real.exp (-2 * rhoStrip q prof) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  positivity

lemma C1Const_pos {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q) :
    0 < C1Const q prof := mul_pos (C0Const_pos hq prof) (Real.exp_pos _)

lemma c2Const_pos (q : ℕ) (prof : StrictInteriorProfile q) : 0 < c2Const q prof :=
  Real.exp_pos _

lemma C2Const_pos (q : ℕ) (prof : StrictInteriorProfile q) : 0 < C2Const q prof :=
  Real.exp_pos _

lemma C2Const_ge_one {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q) :
    1 ≤ C2Const q prof := by
  unfold C2Const
  exact Real.one_le_exp (by have := M2_pos hq prof; positivity)

/-! ### Algebraic Identities for `PRef` and `LRef` -/

lemma PRef_zero (q : ℕ) (prof : StrictInteriorProfile q) (a : ℕ → ℝ) :
    PRef q prof a 0 = 1 := by simp [PRef]

lemma LRef_zero (q : ℕ) (prof : StrictInteriorProfile q) (a : ℕ → ℝ) :
    LRef q prof a 0 = 1 := by simp [LRef]

lemma PRef_monic (q : ℕ) (prof : StrictInteriorProfile q) (a : ℕ → ℝ) (h : ℕ) :
    (PRef q prof a h).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _

lemma PRef_natDegree (q : ℕ) (prof : StrictInteriorProfile q) (a : ℕ → ℝ) (h : ℕ) :
    (PRef q prof a h).natDegree = h := by
  unfold PRef
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
  simp only [← Polynomial.C_mul, Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range,
    smul_eq_mul, mul_one]

lemma LRef_eval (q : ℕ) (prof : StrictInteriorProfile q) (a : ℕ → ℝ) (h : ℕ) (z : ℂ) :
    (LRef q prof a h).eval z = ∏ j ∈ Finset.range (2 * h),
      (1 - (Real.sqrt q : ℂ) * Complex.exp (Complex.I * (TMapReal q prof a (uNode h j) : ℂ)) * z) := by
  unfold LRef
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp

lemma LRef_eval_zero (q : ℕ) (prof : StrictInteriorProfile q) (a : ℕ → ℝ) (h : ℕ) :
    (LRef q prof a h).eval 0 = 1 := by
  rw [LRef_eval]; simp

lemma TMapReal_neg {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q)
    {a : ℕ → ℝ} (ha : prof.InBox a) (u : ℝ) :
    TMapReal q prof a (-u) = -TMapReal q prof a u := by
  have hprop := proposition_T_strip hq prof ha
  have huS : (u : ℂ) ∈ closedStrip (rhoStrip q prof) := by
    change |(u : ℂ).im| ≤ rhoStrip q prof; simp [(rhoStrip_pos hq prof).le]
  have hneg := hprop.2.2.2.2.2.1 (u : ℂ) huS
  unfold TMapReal
  rw [Complex.ofReal_neg, hneg, Complex.neg_re]

lemma TMapReal_two_pi_sub {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q)
    {a : ℕ → ℝ} (ha : prof.InBox a) (u : ℝ) :
    TMapReal q prof a (2 * Real.pi - u) = 2 * Real.pi - TMapReal q prof a u := by
  have harg : 2 * Real.pi - u = (-u) + 2 * Real.pi := by ring
  rw [harg, TMapReal_add_two_pi hq prof ha (-u), TMapReal_neg hq prof ha u]; ring

lemma uNode_reflect {h j : ℕ} (hj : j < h) :
    uNode h (2 * h - 1 - j) = 2 * Real.pi - uNode h j := by
  unfold uNode
  have hh : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub : ((2 * h - 1 - j : ℕ) : ℝ) = 2 * (h : ℝ) - 1 - (j : ℝ) := by
    have h1 : 1 + j ≤ 2 * h := by omega
    have h2 : j ≤ 2 * h - 1 := by omega
    rw [Nat.cast_sub h2, Nat.cast_sub (by omega : 1 ≤ 2 * h)]; push_cast; ring
  rw [hsub]; field_simp [hh]; ring

lemma LRef_eval_eq_prod_quad {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q)
    {a : ℕ → ℝ} (ha : prof.InBox a) (h : ℕ) (z : ℂ) :
    (LRef q prof a h).eval z = ∏ j ∈ Finset.range h,
      (1 - (2 * Real.sqrt q * Real.cos (TMapReal q prof a (uNode h j)) : ℂ) * z + (q : ℂ) * z ^ 2) := by
  rw [LRef_eval]
  have hsplit : Finset.range (2 * h) = Finset.range h ∪ Finset.Ico h (2 * h) := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range h) (Finset.Ico h (2 * h)) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
  rw [hsplit, Finset.prod_union hdisj]
  have hbij : ∏ j ∈ Finset.Ico h (2 * h),
      (1 - (Real.sqrt q : ℂ) * Complex.exp (Complex.I * (TMapReal q prof a (uNode h j) : ℂ)) * z) =
      ∏ j ∈ Finset.range h,
      (1 - (Real.sqrt q : ℂ) * Complex.exp (-(Complex.I * (TMapReal q prof a (uNode h j) : ℂ))) * z) := by
    refine Finset.prod_bij (fun j _ => 2 * h - 1 - j)
      (fun j hj => by simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega)
      (fun j1 hj1 j2 hj2 heq => by simp only [Finset.mem_Ico] at hj1 hj2; omega)
      (fun k hk => ⟨2 * h - 1 - k, by simp only [Finset.mem_range, Finset.mem_Ico] at hk ⊢; omega, by
        simp only [Finset.mem_range] at hk; omega⟩)
      (fun j hj => ?_)
    simp only [Finset.mem_Ico] at hj
    have hk : 2 * h - 1 - j < h := by omega
    have hu : uNode h j = 2 * Real.pi - uNode h (2 * h - 1 - j) := by
      have := uNode_reflect hk
      have hinv : 2 * h - 1 - (2 * h - 1 - j) = j := by omega
      rwa [hinv] at this
    rw [hu, TMapReal_two_pi_sub hq prof ha]
    have hexp : Complex.exp (Complex.I * ((2 * Real.pi - TMapReal q prof a (uNode h (2 * h - 1 - j)) : ℝ) : ℂ)) =
        Complex.exp (-(Complex.I * (TMapReal q prof a (uNode h (2 * h - 1 - j)) : ℂ))) := by
      push_cast
      have harg : Complex.I * (2 * (Real.pi : ℂ) - (TMapReal q prof a (uNode h (2 * h - 1 - j)) : ℂ)) =
          -(Complex.I * (TMapReal q prof a (uNode h (2 * h - 1 - j)) : ℂ)) + 2 * Real.pi * Complex.I := by ring
      rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp]
  rw [hbij, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  set θ : ℝ := TMapReal q prof a (uNode h j)
  have hsum_exp : Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ))) =
      2 * (Real.cos θ : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]
    have hm1 : (θ : ℂ) * Complex.I = Complex.I * (θ : ℂ) := mul_comm _ _
    have hm2 : -(θ : ℂ) * Complex.I = -(Complex.I * (θ : ℂ)) := by ring
    rw [hm1, hm2]; ring
  have hprod_exp : Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-(Complex.I * (θ : ℂ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hsq : (Real.sqrt q : ℂ) ^ 2 = (q : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg q), Complex.ofReal_natCast]
  calc (1 - (Real.sqrt q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * z) *
        (1 - (Real.sqrt q : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ))) * z)
      = 1 - (Real.sqrt q : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ)))) * z +
        (Real.sqrt q : ℂ) ^ 2 * (Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-(Complex.I * (θ : ℂ)))) * z ^ 2 := by ring
    _ = 1 - (Real.sqrt q : ℂ) * (2 * (Real.cos θ : ℂ)) * z + (q : ℂ) * 1 * z ^ 2 := by
        rw [hsum_exp, hprod_exp, hsq]
    _ = 1 - (2 * Real.sqrt q * Real.cos θ : ℂ) * z + (q : ℂ) * z ^ 2 := by ring

lemma LRef_eval_eq_z_pow_mul_PRef {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q)
    {a : ℕ → ℝ} (ha : prof.InBox a) (h : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (LRef q prof a h).eval z =
      z ^ h * ((PRef q prof a h).map (algebraMap ℝ ℂ)).eval (z⁻¹ + (q : ℂ) * z) := by
  rw [LRef_eval_eq_prod_quad hq prof ha h]
  unfold PRef
  rw [Polynomial.map_prod, Polynomial.eval_prod]
  have hpow : z ^ h = ∏ _j ∈ Finset.range h, z := by simp
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Complex.coe_algebraMap]
  push_cast
  field_simp [hz]; ring

lemma abs_PRef_eval_two_s_cos {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q)
    {a : ℕ → ℝ} (ha : prof.InBox a) (h : ℕ) (θ : ℝ) :
    |(PRef q prof a h).eval (2 * Real.sqrt q * Real.cos θ)| =
      (Real.sqrt q) ^ h * ∏ j ∈ Finset.range (2 * h),
        ‖Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (Complex.I * (TMapReal q prof a (uNode h j) : ℂ))‖ := by
  have hs_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr (by positivity)
  set z : ℂ := Complex.exp (-(Complex.I * (θ : ℂ))) / (Real.sqrt q : ℂ)
  have hz_ne : z ≠ 0 := div_ne_zero (Complex.exp_ne_zero _) (by exact_mod_cast hs_pos.ne')
  have hz_inv : z⁻¹ + (q : ℂ) * z = ((2 * Real.sqrt q * Real.cos θ : ℝ) : ℂ) := by
    have hsq : (q : ℂ) = (Real.sqrt q : ℂ) * (Real.sqrt q : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg q), Complex.ofReal_natCast]
    have h1 : z⁻¹ = (Real.sqrt q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
      simp only [z, inv_div]
      rw [div_eq_mul_inv, ← Complex.exp_neg, neg_neg]
    have h2 : (q : ℂ) * z = (Real.sqrt q : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ))) := by
      simp only [z]; rw [hsq]
      have hsne : (Real.sqrt q : ℂ) ≠ 0 := by exact_mod_cast hs_pos.ne'
      field_simp [hsne]
    rw [h1, h2, ← mul_add]
    have hsum : Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ))) =
        2 * (Real.cos θ : ℂ) := by
      rw [Complex.ofReal_cos, Complex.cos]
      have hm1 : (θ : ℂ) * Complex.I = Complex.I * (θ : ℂ) := mul_comm _ _
      have hm2 : -(θ : ℂ) * Complex.I = -(Complex.I * (θ : ℂ)) := by ring
      rw [hm1, hm2]; ring
    rw [hsum]; push_cast; ring
  have heval := LRef_eval_eq_z_pow_mul_PRef hq prof ha h hz_ne
  rw [hz_inv] at heval
  have hnorm_z : ‖z‖ = (Real.sqrt q)⁻¹ := by
    simp only [z, norm_div]
    have h1 : ‖Complex.exp (-(Complex.I * (θ : ℂ)))‖ = 1 := by
      rw [show -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [h1, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, one_div]
  have hmap_eval : ((PRef q prof a h).map (algebraMap ℝ ℂ)).eval ((2 * Real.sqrt q * Real.cos θ : ℝ) : ℂ) =
      (((PRef q prof a h).eval (2 * Real.sqrt q * Real.cos θ) : ℝ) : ℂ) := by
    simpa [Complex.coe_algebraMap] using
      Polynomial.eval_map_apply (f := algebraMap ℝ ℂ) (p := PRef q prof a h) (x := 2 * Real.sqrt q * Real.cos θ)
  have hnorm_eq := congrArg norm heval
  rw [norm_mul, norm_pow, hnorm_z, hmap_eval, Complex.norm_real, Real.norm_eq_abs] at hnorm_eq
  have hL_norm : ‖(LRef q prof a h).eval z‖ =
      ∏ j ∈ Finset.range (2 * h),
        ‖Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (Complex.I * (TMapReal q prof a (uNode h j) : ℂ))‖ := by
    rw [LRef_eval, norm_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hsne : (Real.sqrt q : ℂ) ≠ 0 := by exact_mod_cast hs_pos.ne'
    have hterm : 1 - (Real.sqrt q : ℂ) * Complex.exp (Complex.I * (TMapReal q prof a (uNode h j) : ℂ)) * z =
        Complex.exp (-(Complex.I * (θ : ℂ))) *
          (Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (Complex.I * (TMapReal q prof a (uNode h j) : ℂ))) := by
      simp only [z]
      rw [mul_sub, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      field_simp [hsne]
    rw [hterm, norm_mul]
    have h1 : ‖Complex.exp (-(Complex.I * (θ : ℂ)))‖ = 1 := by
      rw [show -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [h1, one_mul]
  rw [hL_norm] at hnorm_eq
  have hspow_ne : (Real.sqrt q) ^ h ≠ 0 := pow_ne_zero h hs_pos.ne'
  rw [inv_pow] at hnorm_eq
  field_simp [hspow_ne] at hnorm_eq ⊢
  linarith

/-- Product of unit-circle chords at the midpoint nodes `u_j = (2j+1)π/(2h)`:
`∏_{j=0}^{2h-1} ‖e^{iv} - e^{i u_j}‖ = 2 |cos(h v)|`. -/
lemma prod_norm_exp_I_sub_uNode {h : ℕ} (hh : 1 ≤ h) (v : ℝ) :
    ∏ j ∈ Finset.range (2 * h),
      ‖Complex.exp (Complex.I * (v : ℂ)) - Complex.exp (Complex.I * (uNode h j : ℂ))‖ =
      2 * |Real.cos ((h : ℝ) * v)| := by
  let P : Polynomial ℂ := Polynomial.X ^ (2 * h) + 1
  let Q : Polynomial ℂ := ∏ j ∈ Finset.range (2 * h),
    (Polynomial.X - Polynomial.C (Complex.exp (Complex.I * (uNode h j : ℂ))))
  have hQ_monic : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hP_monic : P.Monic := Polynomial.monic_X_pow_add_C 1 (by omega)
  have hQ_deg : Q.natDegree = 2 * h := by
    unfold Q; rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
    simp [Polynomial.natDegree_X_sub_C]
  have hP_deg : P.natDegree = 2 * h := by
    unfold P; exact Polynomial.natDegree_X_pow_add_C
  have hroot : ∀ j ∈ Finset.range (2 * h),
      P.IsRoot (Complex.exp (Complex.I * (uNode h j : ℂ))) := by
    intro j _
    simp only [Polynomial.IsRoot, P, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, ← Complex.exp_nat_mul]
    have hh_neC : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : ((2 * h : ℕ) : ℂ) * (Complex.I * (uNode h j : ℂ)) =
        (Real.pi : ℂ) * Complex.I + (j : ℂ) * (2 * Real.pi * Complex.I) := by
      unfold uNode; push_cast; field_simp [hh_neC]; ring
    rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    ring
  have hinj : Set.InjOn (fun j : ℕ => Complex.exp (Complex.I * (uNode h j : ℂ)))
      ↑(Finset.range (2 * h)) := by
    intro j1 hj1 j2 hj2 heq
    simp only [Finset.mem_coe, Finset.mem_range] at hj1 hj2
    dsimp only at heq
    have hsin0 : Real.sin ((uNode h j1 - uNode h j2) / 2) = 0 := by
      have hn := norm_exp_I_sub_exp_I (uNode h j1) (uNode h j2)
      rw [heq, sub_self, norm_zero] at hn
      exact abs_eq_zero.mp (by linarith)
    have hlt : |(uNode h j1 - uNode h j2) / 2| < Real.pi := by
      unfold uNode
      have hdiff : ((2 * (j1 : ℝ) + 1) * Real.pi / (2 * (h : ℝ)) -
          (2 * (j2 : ℝ) + 1) * Real.pi / (2 * (h : ℝ))) / 2 =
          ((j1 : ℝ) - (j2 : ℝ)) / (2 * (h : ℝ)) * Real.pi := by
        have hh_ne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hh_ne]; ring
      rw [hdiff, abs_mul, abs_of_pos Real.pi_pos, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (h : ℝ))]
      have habs : |(j1 : ℝ) - (j2 : ℝ)| < 2 * (h : ℝ) := by
        have hj1' : (j1 : ℝ) < 2 * (h : ℝ) := by exact_mod_cast hj1
        have hj2' : (j2 : ℝ) < 2 * (h : ℝ) := by exact_mod_cast hj2
        rw [abs_lt]; constructor <;> linarith
      calc |(j1 : ℝ) - (j2 : ℝ)| / (2 * (h : ℝ)) * Real.pi
          < 1 * Real.pi := by gcongr; rwa [div_lt_one (by positivity)]
        _ = Real.pi := one_mul _
    rw [Real.sin_eq_zero_iff] at hsin0
    obtain ⟨k, hk⟩ := hsin0
    have hk0 : k = 0 := by
      by_contra hkne
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
      have h2 : Real.pi ≤ |(k : ℝ) * Real.pi| := by
        rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
      rw [hk] at h2; linarith
    subst hk0; simp only [Int.cast_zero, zero_mul] at hk
    have hu_eq : uNode h j1 = uNode h j2 := by linarith
    unfold uNode at hu_eq
    have hh_ne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hj_eq : (j1 : ℝ) = (j2 : ℝ) := by
      have h' := congrArg (· * (2 * (h : ℝ))) hu_eq
      field_simp [hh_ne, hpi_ne] at h'
      linarith
    exact_mod_cast hj_eq
  have hdvd : Q ∣ P := by
    unfold Q
    exact Finset.prod_dvd_of_coprime
      (fun j1 hj1 j2 hj2 hne => Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (IsUnit.mk0 _ (sub_ne_zero.mpr (fun heq => hne (hinj hj1 hj2 heq)))))
      (fun j hj => Polynomial.dvd_iff_isRoot.mpr (hroot j hj))
  have hPQ : P = Q := by
    obtain ⟨R, hR⟩ := hdvd
    have hR_ne : R ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hR; exact hP_monic.ne_zero hR
    have hR_deg : R.natDegree = 0 := by
      have hdeg := congrArg Polynomial.natDegree hR
      rw [hP_deg, Polynomial.natDegree_mul hQ_monic.ne_zero hR_ne, hQ_deg] at hdeg
      omega
    have hR_lc : R.leadingCoeff = 1 := by
      have hlc := congrArg Polynomial.leadingCoeff hR
      rw [hP_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hQ_monic.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    have hR_one : R = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hR_deg]
      have : R.coeff 0 = 1 := by rw [← hR_deg, ← Polynomial.leadingCoeff, hR_lc]
      rw [this, map_one]
    rw [hR, hR_one, mul_one]
  have heval := congrArg (fun f => ‖f.eval (Complex.exp (Complex.I * (v : ℂ)))‖) hPQ.symm
  simp only [Q, P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_one, norm_prod] at heval
  rw [heval, ← Complex.exp_nat_mul]
  have hfac : Complex.exp (((2 * h : ℕ) : ℂ) * (Complex.I * (v : ℂ))) + 1 =
      Complex.exp (Complex.I * (((h : ℝ) * v : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * (((h : ℝ) * v : ℝ) : ℂ)) + Complex.exp (-(Complex.I * (((h : ℝ) * v : ℝ) : ℂ)))) := by
    rw [mul_add, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    congr 2; push_cast; ring
  have hnorm1 : ‖Complex.exp (Complex.I * (((h : ℝ) * v : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]
  rw [hfac, norm_mul, hnorm1, one_mul]
  have hsum : Complex.exp (Complex.I * (((h : ℝ) * v : ℝ) : ℂ)) +
      Complex.exp (-(Complex.I * (((h : ℝ) * v : ℝ) : ℂ))) = (2 * Real.cos ((h : ℝ) * v) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]
    have hm1 : (((h : ℝ) * v : ℝ) : ℂ) * Complex.I = Complex.I * (((h : ℝ) * v : ℝ) : ℂ) := mul_comm _ _
    have hm2 : -(((h : ℝ) * v : ℝ) : ℂ) * Complex.I = -(Complex.I * (((h : ℝ) * v : ℝ) : ℂ)) := by ring
    rw [hm1, hm2]; ring
  rw [hsum, show (2 * Real.cos ((h : ℝ) * v) : ℂ) = ((2 * Real.cos ((h : ℝ) * v) : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-! ### Proposition 2(3): Uniform Exponential Growth -/

/-- **Proposition 2(3) (`prop:estimates`, Uniform Exponential Growth):**
For all `a ∈ 𝒦` and `θ ∈ ℝ`, `W_a(θ) ≥ e^λ = s^ε > 1`. -/
theorem proposition_estimates_growth {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q)
    {a : ℕ → ℝ} (ha : prof.InBox a) (θ : ℝ) :
    1 < Real.exp (lambdaConst q prof) ∧
    Real.exp (lambdaConst q prof) = (Real.sqrt q) ^ prof.eps ∧
    Real.exp (lambdaConst q prof) ≤ WFunc q prof.D₀ a θ := by
  have hs_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr (by positivity)
  have hs_gt1 : 1 < Real.sqrt q := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num; exact_mod_cast (by omega : 1 < q)
  have hlogs_pos : 0 < Real.log (Real.sqrt q) := Real.log_pos hs_gt1
  have h1 : 1 < Real.exp (lambdaConst q prof) := Real.one_lt_exp_iff.mpr (lambdaConst_pos hq prof)
  have h2 : Real.exp (lambdaConst q prof) = (Real.sqrt q) ^ prof.eps := by
    unfold lambdaConst
    rw [Real.rpow_def_of_pos hs_pos, mul_comm]
  refine ⟨h1, h2, ?_⟩
  rw [← Real.log_le_log_iff (Real.exp_pos _) (by
    unfold WFunc; exact mul_pos hs_pos (norm_pos_iff.mpr (Complex.exp_ne_zero _))), Real.log_exp]
  unfold WFunc
  have hHne : HFunc prof.D₀ a (Complex.exp (Complex.I * (θ : ℂ)) / Real.sqrt q) ≠ 0 := Complex.exp_ne_zero _
  rw [Real.log_mul hs_pos.ne' (norm_pos_iff.mpr hHne).ne']
  unfold HFunc
  rw [Complex.norm_exp, Real.log_exp, Complex.re_sum]
  have hsum_ge : - ∑ d ∈ Finset.Icc 1 prof.D₀, a d * Real.log (1 + (Real.sqrt q) ^ (-(d : ℤ))) ≤
      ∑ d ∈ Finset.Icc 1 prof.D₀, (-(a d : ℂ) * Complex.log (1 - (Complex.exp (Complex.I * (θ : ℂ)) / Real.sqrt q) ^ d)).re := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have ha0 : 0 ≤ a d := (ha.1 d hd).1
    rw [show -((a d : ℂ)) * Complex.log (1 - (Complex.exp (Complex.I * (θ : ℂ)) / Real.sqrt q) ^ d) =
        (((-a d : ℝ) : ℂ)) * Complex.log (1 - (Complex.exp (Complex.I * (θ : ℂ)) / Real.sqrt q) ^ d) by push_cast; ring,
      Complex.re_ofReal_mul, Complex.log_re]
    have hnorm_le : ‖1 - (Complex.exp (Complex.I * (θ : ℂ)) / Real.sqrt q) ^ d‖ ≤
        1 + (Real.sqrt q) ^ (-(d : ℤ)) := by
      calc ‖1 - (Complex.exp (Complex.I * (θ : ℂ)) / Real.sqrt q) ^ d‖
          ≤ ‖(1 : ℂ)‖ + ‖(Complex.exp (Complex.I * (θ : ℂ)) / Real.sqrt q) ^ d‖ := norm_sub_le _ _
        _ = 1 + (Real.sqrt q) ^ (-(d : ℤ)) := by
            rw [norm_one, norm_pow, norm_div, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I,
              Complex.norm_real, Real.norm_of_nonneg hs_pos.le, one_div, inv_pow, zpow_neg, zpow_natCast]
    have hnorm_pos : 0 < ‖1 - (Complex.exp (Complex.I * (θ : ℂ)) / Real.sqrt q) ^ d‖ := by
      have hpow_lt1 : ‖(Complex.exp (Complex.I * (θ : ℂ)) / Real.sqrt q) ^ d‖ < 1 := by
        rw [norm_pow, norm_div, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I,
          Complex.norm_real, Real.norm_of_nonneg hs_pos.le, one_div]
        exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hs_gt1) (by omega)
      have htri := norm_sub_norm_le (1 : ℂ) ((Complex.exp (Complex.I * (θ : ℂ)) / Real.sqrt q) ^ d)
      rw [norm_one] at htri; linarith
    have hlog_le := Real.log_le_log hnorm_pos hnorm_le
    nlinarith
  have hlog_step : ∀ d ∈ Finset.Icc 1 prof.D₀,
      a d * Real.log (1 + (Real.sqrt q) ^ (-(d : ℤ))) ≤
      ((d : ℝ) * a d / ((Real.sqrt q) ^ d - 1)) * Real.log (Real.sqrt q) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have ha0 : 0 ≤ a d := (ha.1 d hd).1
    have hsd_gt1 : 1 < (Real.sqrt q) ^ d := one_lt_pow₀ hs_gt1 (by omega)
    have hsd_pos : 0 < (Real.sqrt q) ^ d := by positivity
    have h1 : Real.log (1 + (Real.sqrt q) ^ (-(d : ℤ))) ≤ (Real.sqrt q) ^ (-(d : ℤ)) :=
      Real.log_le_sub_one_of_pos (by positivity) |>.trans (by ring_nf; rfl)
    have h2 : 1 - (Real.sqrt q) ^ (-(d : ℤ)) ≤ (d : ℝ) * Real.log (Real.sqrt q) := by
      have hexp := Real.add_one_le_exp (-((d : ℝ) * Real.log (Real.sqrt q)))
      have heq : Real.exp (-((d : ℝ) * Real.log (Real.sqrt q))) = (Real.sqrt q) ^ (-(d : ℤ)) := by
        rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hs_pos, zpow_neg, zpow_natCast]
      rw [heq] at hexp; linarith
    have h3 : Real.log (1 + (Real.sqrt q) ^ (-(d : ℤ))) ≤
        (d : ℝ) / ((Real.sqrt q) ^ d - 1) * Real.log (Real.sqrt q) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < (Real.sqrt q) ^ d - 1)]
      have hmul : ((Real.sqrt q) ^ d - 1) * (Real.sqrt q) ^ (-(d : ℤ)) = 1 - (Real.sqrt q) ^ (-(d : ℤ)) := by
        rw [zpow_neg, zpow_natCast]; field_simp [hsd_pos.ne']
      calc Real.log (1 + (Real.sqrt q) ^ (-(d : ℤ))) * ((Real.sqrt q) ^ d - 1)
          ≤ (Real.sqrt q) ^ (-(d : ℤ)) * ((Real.sqrt q) ^ d - 1) :=
            mul_le_mul_of_nonneg_right h1 (by linarith)
        _ = 1 - (Real.sqrt q) ^ (-(d : ℤ)) := by linarith
        _ ≤ (d : ℝ) * Real.log (Real.sqrt q) := h2
    calc a d * Real.log (1 + (Real.sqrt q) ^ (-(d : ℤ)))
        ≤ a d * ((d : ℝ) / ((Real.sqrt q) ^ d - 1) * Real.log (Real.sqrt q)) :=
          mul_le_mul_of_nonneg_left h3 ha0
      _ = (d : ℝ) * a d / ((Real.sqrt q) ^ d - 1) * Real.log (Real.sqrt q) := by ring
  have hsum_le : ∑ d ∈ Finset.Icc 1 prof.D₀, a d * Real.log (1 + (Real.sqrt q) ^ (-(d : ℤ))) ≤
      (∑ d ∈ Finset.Icc 1 prof.D₀, (d : ℝ) * a d / ((Real.sqrt q) ^ d - 1)) * Real.log (Real.sqrt q) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum hlog_step
  have hbox_sum : ∑ d ∈ Finset.Icc 1 prof.D₀, (d : ℝ) * a d / ((Real.sqrt q) ^ d - 1) ≤ 1 - prof.eps := by
    have hle : ∑ d ∈ Finset.Icc 1 prof.D₀, (d : ℝ) * a d / ((Real.sqrt q) ^ d - 1) ≤
        ∑ d ∈ Finset.Icc 1 prof.D₀, (d : ℝ) * prof.b d / ((Real.sqrt q) ^ d - 1) := by
      refine Finset.sum_le_sum fun d hd => ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hsd_gt1 : 1 < (Real.sqrt q) ^ d := one_lt_pow₀ hs_gt1 (by omega)
      have hab := (ha.1 d hd).2
      gcongr
    have hslack := prof.hslack
    unfold StrictInteriorProfile.eps
    linarith [hle, hslack]
  unfold lambdaConst
  nlinarith

/-! ### Proposition 2(2): Interval Estimate via Midpoint Riemann Sum -/

private lemma FMap_add_int_mul_two_pi_est (q D₀ : ℕ) (a : ℕ → ℝ) (n : ℤ) (z : ℂ) :
    FMap q D₀ a (z + (n : ℂ) * (2 * Real.pi)) = FMap q D₀ a z + (n : ℂ) * (2 * Real.pi) := by
  have h2pi : ∀ w : ℂ, FMap q D₀ a (w + 2 * Real.pi) = FMap q D₀ a w + 2 * Real.pi :=
    fun w => (FMap_symmetries q D₀ a w).2.1
  refine Int.induction_on n (by simp) (fun m ih => ?_) (fun m ih => ?_)
  · have h1 : z + (((m : ℤ) + 1 : ℤ) : ℂ) * (2 * Real.pi) =
        (z + ((m : ℤ) : ℂ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
    rw [h1, h2pi, ih]; push_cast; ring
  · have h1 : z + ((-(m : ℤ) - 1 : ℤ) : ℂ) * (2 * Real.pi) + 2 * Real.pi =
        z + ((-(m : ℤ) : ℤ) : ℂ) * (2 * Real.pi) := by push_cast; ring
    have h2 := h2pi (z + ((-(m : ℤ) - 1 : ℤ) : ℂ) * (2 * Real.pi))
    rw [h1, ih] at h2
    linear_combination -h2 + (by push_cast; ring :
      (FMap q D₀ a z + ((-(m : ℤ) : ℤ) : ℂ) * (2 * Real.pi)) - 2 * Real.pi =
      FMap q D₀ a z + ((-(m : ℤ) - 1 : ℤ) : ℂ) * (2 * Real.pi))

/-- Midpoint Riemann sum error on a subinterval `[a, b]` for a `C¹` function with `|f'| ≤ M`. -/
private lemma midpoint_riemann_error {f : ℝ → ℝ} {M a b : ℝ} (hab : a ≤ b)
    (hf : ContDiff ℝ 1 f) (hM : ∀ x : ℝ, |deriv f x| ≤ M) :
    |(b - a) * f ((a + b) / 2) - ∫ x in a..b, f x| ≤ M * (b - a) ^ 2 / 4 := by
  set m : ℝ := (a + b) / 2
  have hconst : (b - a) * f m = ∫ _x in a..b, f m := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [hconst, ← intervalIntegral.integral_sub
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => f m) MeasureTheory.volume a b)
    (hf.continuous.intervalIntegrable a b)]
  have hlip : ∀ x : ℝ, |f m - f x| ≤ M * |x - m| := by
    intro x
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ) (f := f) (C := M)
      (fun y _ => hf.differentiable one_ne_zero y) (fun y _ => by simpa [Real.norm_eq_abs] using hM y)
      convex_univ (Set.mem_univ m) (Set.mem_univ x)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm (f x) (f m)] at hmvt
    exact hmvt
  have hnorm : ‖∫ x in a..b, (f m - f x)‖ ≤ ∫ x in a..b, M * |x - m| := by
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
    refine intervalIntegral.integral_mono_on hab
      (((continuous_const.sub hf.continuous).norm).intervalIntegrable a b)
      ((continuous_const.mul (continuous_abs.comp (continuous_id.sub continuous_const))).intervalIntegrable a b)
      fun x _ => by simpa [Real.norm_eq_abs] using hlip x
  have hint_abs : ∫ x in a..b, M * |x - m| = M * (b - a) ^ 2 / 4 := by
    rw [intervalIntegral.integral_const_mul]
    have hsplit : ∫ x in a..b, |x - m| = (∫ x in a..m, |x - m|) + (∫ x in m..b, |x - m|) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((continuous_abs.comp (continuous_id.sub continuous_const)).intervalIntegrable a m)
        ((continuous_abs.comp (continuous_id.sub continuous_const)).intervalIntegrable m b)).symm
    rw [hsplit]
    have ham : a ≤ m := by simp only [m]; linarith
    have hmb : m ≤ b := by simp only [m]; linarith
    have h1 : ∫ x in a..m, |x - m| = (b - a) ^ 2 / 8 := by
      have hcongr : ∫ x in a..m, |x - m| = ∫ x in a..m, (m - x) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le ham] at hx
        rw [abs_of_nonpos (by linarith [hx.2])]; ring
      have hid : IntervalIntegrable (fun x : ℝ => x) MeasureTheory.volume a m :=
        continuous_id.intervalIntegrable a m
      rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_const hid,
        intervalIntegral.integral_const, integral_id, smul_eq_mul]
      simp only [m]; ring
    have h2 : ∫ x in m..b, |x - m| = (b - a) ^ 2 / 8 := by
      have hcongr : ∫ x in m..b, |x - m| = ∫ x in m..b, (x - m) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le hmb] at hx
        rw [abs_of_nonneg (by linarith [hx.1])]
      have hid : IntervalIntegrable (fun x : ℝ => x) MeasureTheory.volume m b :=
        continuous_id.intervalIntegrable m b
      rw [hcongr, intervalIntegral.integral_sub hid intervalIntegrable_const,
        intervalIntegral.integral_const, integral_id, smul_eq_mul]
      simp only [m]; ring
    rw [h1, h2]; ring
  rw [Real.norm_eq_abs] at hnorm
  linarith

/-- **Proposition 2(2) (`prop:estimates`, Interval Estimate):**
For all `h ≥ 1`, `a ∈ 𝒦`, and `v ∈ ℝ` with `θ = T_a(v)`,
`c₂ · 2|cos(hv)| W_a(θ)^h ≤ |P_{h,a}(2s cos θ)| ≤ C₂ · 2|cos(hv)| W_a(θ)^h`. -/
theorem proposition_estimates_interval {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q)
    {a : ℕ → ℝ} (ha : prof.InBox a) {h : ℕ} (hh : 1 ≤ h) (v : ℝ) :
    let θ := TMapReal q prof a v
    c2Const q prof * (2 * |Real.cos ((h : ℝ) * v)|) * WFunc q prof.D₀ a θ ^ h ≤
      |(PRef q prof a h).eval (2 * Real.sqrt q * Real.cos θ)| ∧
    |(PRef q prof a h).eval (2 * Real.sqrt q * Real.cos θ)| ≤
      C2Const q prof * (2 * |Real.cos ((h : ℝ) * v)|) * WFunc q prof.D₀ a θ ^ h := by
  intro θ
  by_cases hnode : ∃ j ∈ Finset.range (2 * h),
      Complex.exp (Complex.I * (v : ℂ)) = Complex.exp (Complex.I * (uNode h j : ℂ))
  · -- At a node v ≡ u_j (mod 2π), both cos(hv) = 0 and P_{h,a}(2s cos θ) = 0!
    obtain ⟨j0, hj0, hveq⟩ := hnode
    have hcos0 : 2 * |Real.cos ((h : ℝ) * v)| = 0 := by
      rw [← prod_norm_exp_I_sub_uNode hh v]
      exact Finset.prod_eq_zero hj0 (by rw [hveq, sub_self, norm_zero])
    have hP0 : |(PRef q prof a h).eval (2 * Real.sqrt q * Real.cos θ)| = 0 := by
      rw [abs_PRef_eval_two_s_cos hq prof ha h θ]
      suffices hTeq : Complex.exp (Complex.I * (θ : ℂ)) =
          Complex.exp (Complex.I * (TMapReal q prof a (uNode h j0) : ℂ)) by
        rw [Finset.prod_eq_zero hj0 (by rw [hTeq, sub_self, norm_zero]), mul_zero]
      have hsin0 : Real.sin ((v - uNode h j0) / 2) = 0 := by
        have hn := norm_exp_I_sub_exp_I v (uNode h j0)
        rw [hveq, sub_self, norm_zero] at hn
        exact abs_eq_zero.mp (by linarith)
      rw [Real.sin_eq_zero_iff] at hsin0
      obtain ⟨k, hk⟩ := hsin0
      have hv_eq : v = uNode h j0 + (k : ℝ) * (2 * Real.pi) := by linarith
      have hTv : θ = TMapReal q prof a (uNode h j0) + (k : ℝ) * (2 * Real.pi) := by
        change TMapReal q prof a v = _; rw [hv_eq]
        exact TMapReal_add_int_mul_two_pi hq prof ha (uNode h j0) k
      rw [hTv]; push_cast
      have harg : Complex.I * ((TMapReal q prof a (uNode h j0) : ℂ) + (k : ℂ) * (2 * Real.pi)) =
          Complex.I * (TMapReal q prof a (uNode h j0) : ℂ) + (k : ℤ) * (2 * Real.pi * Complex.I) := by ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hcos0, hP0]; simp
  · -- Off the nodes: e^{iv} ≠ e^{i u_j} for all j ∈ range (2h)
    push Not at hnode
    have hC1 := lemma_diag_kernel_C1 hq prof ha v
    have hmean := lemma_diag_kernel_mean hq prof ha v
    have hPhi_sum_err :
        |(∑ j ∈ Finset.range (2 * h), diagKernel q prof a v (uNode h j)) -
          (h : ℝ) * Real.log ‖HFunc prof.D₀ a (Complex.exp (Complex.I * (θ : ℂ)) / Real.sqrt q)‖| ≤
        Real.pi * M2 q prof / 2 := by
      have hh_pos : (0 : ℝ) < (h : ℝ) := by positivity
      have hstep : ∀ j ∈ Finset.range (2 * h),
          |(Real.pi / (h : ℝ)) * diagKernel q prof a v (uNode h j) -
            ∫ u in ((j : ℝ) * Real.pi / (h : ℝ))..(((j + 1 : ℕ) : ℝ) * Real.pi / (h : ℝ)),
              diagKernel q prof a v u| ≤
          M2 q prof * (Real.pi / (h : ℝ)) ^ 2 / 4 := by
        intro j _
        set aj : ℝ := (j : ℝ) * Real.pi / (h : ℝ)
        set bj : ℝ := ((j + 1 : ℕ) : ℝ) * Real.pi / (h : ℝ)
        have hba : bj - aj = Real.pi / (h : ℝ) := by simp only [aj, bj]; push_cast; ring
        have hmid : (aj + bj) / 2 = uNode h j := by
          simp only [aj, bj, uNode]; push_cast; field_simp [hh_pos.ne']; ring
        have hle : aj ≤ bj := by linarith [show (0 : ℝ) < Real.pi / (h : ℝ) by positivity]
        have herr := midpoint_riemann_error hle hC1.2.1 hC1.2.2
        rwa [hba, hmid] at herr
      have hadj : ∑ j ∈ Finset.range (2 * h),
          ∫ u in ((j : ℝ) * Real.pi / (h : ℝ))..(((j + 1 : ℕ) : ℝ) * Real.pi / (h : ℝ)),
            diagKernel q prof a v u =
          ∫ u in (0 : ℝ)..(2 * Real.pi), diagKernel q prof a v u := by
        have hadj' := intervalIntegral.sum_integral_adjacent_intervals
          (μ := MeasureTheory.volume)
          (f := diagKernel q prof a v) (a := fun k : ℕ => (k : ℝ) * Real.pi / (h : ℝ)) (n := 2 * h)
          (fun k _ => hC1.2.1.continuous.intervalIntegrable _ _)
        have h0 : ((0 : ℕ) : ℝ) * Real.pi / (h : ℝ) = 0 := by simp
        have h2h : ((2 * h : ℕ) : ℝ) * Real.pi / (h : ℝ) = 2 * Real.pi := by
          push_cast; field_simp [hh_pos.ne']
        rw [h0, h2h] at hadj'
        exact hadj'
      have htot : |(Real.pi / (h : ℝ)) * (∑ j ∈ Finset.range (2 * h), diagKernel q prof a v (uNode h j)) -
          ∫ u in (0 : ℝ)..(2 * Real.pi), diagKernel q prof a v u| ≤
          (2 * (h : ℝ)) * (M2 q prof * (Real.pi / (h : ℝ)) ^ 2 / 4) := by
        rw [Finset.mul_sum, ← hadj, ← Finset.sum_sub_distrib]
        calc |∑ j ∈ Finset.range (2 * h), ((Real.pi / (h : ℝ)) * diagKernel q prof a v (uNode h j) -
                ∫ u in ((j : ℝ) * Real.pi / (h : ℝ))..(((j + 1 : ℕ) : ℝ) * Real.pi / (h : ℝ)),
                  diagKernel q prof a v u)|
            ≤ ∑ j ∈ Finset.range (2 * h), |(Real.pi / (h : ℝ)) * diagKernel q prof a v (uNode h j) -
                ∫ u in ((j : ℝ) * Real.pi / (h : ℝ))..(((j + 1 : ℕ) : ℝ) * Real.pi / (h : ℝ)),
                  diagKernel q prof a v u| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j ∈ Finset.range (2 * h), (M2 q prof * (Real.pi / (h : ℝ)) ^ 2 / 4) :=
                Finset.sum_le_sum hstep
          _ = (2 * (h : ℝ)) * (M2 q prof * (Real.pi / (h : ℝ)) ^ 2 / 4) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      have hint_val : ∫ u in (0 : ℝ)..(2 * Real.pi), diagKernel q prof a v u =
          Real.pi * Real.log ‖HFunc prof.D₀ a (Complex.exp (Complex.I * (θ : ℂ)) / Real.sqrt q)‖ := by
        have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
        have := congrArg (· * (2 * Real.pi)) hmean
        field_simp [hpi_ne] at this ⊢; linarith
      rw [hint_val] at htot
      have hfac : (Real.pi / (h : ℝ)) * (∑ j ∈ Finset.range (2 * h), diagKernel q prof a v (uNode h j)) -
          Real.pi * Real.log ‖HFunc prof.D₀ a (Complex.exp (Complex.I * (θ : ℂ)) / Real.sqrt q)‖ =
          (Real.pi / (h : ℝ)) * ((∑ j ∈ Finset.range (2 * h), diagKernel q prof a v (uNode h j)) -
            (h : ℝ) * Real.log ‖HFunc prof.D₀ a (Complex.exp (Complex.I * (θ : ℂ)) / Real.sqrt q)‖) := by
        field_simp [hh_pos.ne']
      rw [hfac, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / (h : ℝ))] at htot
      have hdiv := (le_div_iff₀' (by positivity : 0 < Real.pi / (h : ℝ))).mpr htot
      refine hdiv.trans_eq ?_
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hh_pos.ne', hpi_ne]; ring
    -- Relate |P_{h,a}(2s cos θ)| to 2|cos(hv)| * s^h * exp(∑ Φ(u_j))
    have hP_decomp : |(PRef q prof a h).eval (2 * Real.sqrt q * Real.cos θ)| =
        (2 * |Real.cos ((h : ℝ) * v)|) * (Real.sqrt q) ^ h *
          Real.exp (∑ j ∈ Finset.range (2 * h), diagKernel q prof a v (uNode h j)) := by
      rw [abs_PRef_eval_two_s_cos hq prof ha h θ, ← prod_norm_exp_I_sub_uNode hh v, Real.exp_sum]
      rw [mul_comm (∏ j ∈ Finset.range (2 * h), _) ((Real.sqrt q) ^ h), mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne := hnode j hj
      unfold diagKernel
      rw [if_neg hne]
      have hden_pos : 0 < ‖Complex.exp (Complex.I * (v : ℂ)) - Complex.exp (Complex.I * (uNode h j : ℂ))‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hnum_pos : 0 < ‖Complex.exp (Complex.I * (θ : ℂ)) -
          Complex.exp (Complex.I * (TMapReal q prof a (uNode h j) : ℂ))‖ := by
        refine norm_pos_iff.mpr (sub_ne_zero.mpr fun hTeq => hne ?_)
        have hsinT : Real.sin ((θ - TMapReal q prof a (uNode h j)) / 2) = 0 := by
          have hn := norm_exp_I_sub_exp_I θ (TMapReal q prof a (uNode h j))
          rw [hTeq, sub_self, norm_zero] at hn
          exact abs_eq_zero.mp (by linarith)
        rw [Real.sin_eq_zero_iff] at hsinT
        obtain ⟨k, hk⟩ := hsinT
        have hTv : TMapReal q prof a v = TMapReal q prof a (uNode h j) + (k : ℝ) * (2 * Real.pi) := by
          change θ = _; linarith
        have hFv : (FMap q prof.D₀ a (TMapReal q prof a v : ℂ)).re = v :=
          congrArg Complex.re (TMapReal_right_inv hq prof ha v)
        have hFu : (FMap q prof.D₀ a (TMapReal q prof a (uNode h j) : ℂ)).re = uNode h j :=
          congrArg Complex.re (TMapReal_right_inv hq prof ha (uNode h j))
        have hv_eq : v = uNode h j + (k : ℝ) * (2 * Real.pi) := by
          rw [← hFv, hTv]
          have hFshift := congrArg Complex.re
            (FMap_add_int_mul_two_pi_est q prof.D₀ a k (TMapReal q prof a (uNode h j) : ℂ))
          push_cast at hFshift ⊢
          simpa [hFu] using hFshift
        rw [hv_eq]; push_cast
        have harg : Complex.I * ((uNode h j : ℂ) + (k : ℂ) * (2 * Real.pi)) =
            Complex.I * (uNode h j : ℂ) + (k : ℤ) * (2 * Real.pi * Complex.I) := by ring
        rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [Real.exp_log (div_pos hnum_pos hden_pos), mul_div_cancel₀ _ hden_pos.ne']
    have hW_pow : WFunc q prof.D₀ a θ ^ h =
        (Real.sqrt q) ^ h * Real.exp ((h : ℝ) * Real.log ‖HFunc prof.D₀ a (Complex.exp (Complex.I * (θ : ℂ)) / Real.sqrt q)‖) := by
      unfold WFunc
      have hHne : HFunc prof.D₀ a (Complex.exp (Complex.I * (θ : ℂ)) / Real.sqrt q) ≠ 0 :=
        Complex.exp_ne_zero _
      rw [mul_pow, Real.exp_nat_mul, Real.exp_log (norm_pos_iff.mpr hHne)]
    rw [abs_le] at hPhi_sum_err
    have hlo : c2Const q prof * Real.exp ((h : ℝ) * Real.log ‖HFunc prof.D₀ a (Complex.exp (Complex.I * (θ : ℂ)) / Real.sqrt q)‖) ≤
        Real.exp (∑ j ∈ Finset.range (2 * h), diagKernel q prof a v (uNode h j)) := by
      unfold c2Const; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have hhi : Real.exp (∑ j ∈ Finset.range (2 * h), diagKernel q prof a v (uNode h j)) ≤
        C2Const q prof * Real.exp ((h : ℝ) * Real.log ‖HFunc prof.D₀ a (Complex.exp (Complex.I * (θ : ℂ)) / Real.sqrt q)‖) := by
      unfold C2Const; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have hnonneg : 0 ≤ (2 * |Real.cos ((h : ℝ) * v)|) * (Real.sqrt q) ^ h := by positivity
    rw [hP_decomp, hW_pow]
    constructor
    · calc c2Const q prof * (2 * |Real.cos ((h : ℝ) * v)|) *
            ((Real.sqrt q) ^ h * Real.exp ((h : ℝ) * Real.log ‖HFunc prof.D₀ a (Complex.exp (Complex.I * (θ : ℂ)) / Real.sqrt q)‖))
          = ((2 * |Real.cos ((h : ℝ) * v)|) * (Real.sqrt q) ^ h) *
            (c2Const q prof * Real.exp ((h : ℝ) * Real.log ‖HFunc prof.D₀ a (Complex.exp (Complex.I * (θ : ℂ)) / Real.sqrt q)‖)) := by ring
        _ ≤ ((2 * |Real.cos ((h : ℝ) * v)|) * (Real.sqrt q) ^ h) *
            Real.exp (∑ j ∈ Finset.range (2 * h), diagKernel q prof a v (uNode h j)) :=
            mul_le_mul_of_nonneg_left hlo hnonneg
    · calc ((2 * |Real.cos ((h : ℝ) * v)|) * (Real.sqrt q) ^ h) *
            Real.exp (∑ j ∈ Finset.range (2 * h), diagKernel q prof a v (uNode h j))
          ≤ ((2 * |Real.cos ((h : ℝ) * v)|) * (Real.sqrt q) ^ h) *
            (C2Const q prof * Real.exp ((h : ℝ) * Real.log ‖HFunc prof.D₀ a (Complex.exp (Complex.I * (θ : ℂ)) / Real.sqrt q)‖)) :=
            mul_le_mul_of_nonneg_left hhi hnonneg
        _ = C2Const q prof * (2 * |Real.cos ((h : ℝ) * v)|) *
            ((Real.sqrt q) ^ h * Real.exp ((h : ℝ) * Real.log ‖HFunc prof.D₀ a (Complex.exp (Complex.I * (θ : ℂ)) / Real.sqrt q)‖)) := by ring

/-! ### Proposition 2(1): Disk Estimate via Fourier Contour Shift on `S_ρ` -/

/-- `‖Complex.log (1 - w)‖ ≤ Real.log 2` for `‖w‖ ≤ 1/2`. -/
private lemma norm_log_one_sub_le_log_two {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖Complex.log (1 - w)‖ ≤ Real.log 2 := by
  have hw1 : ‖w‖ < 1 := lt_of_le_of_lt hw (by norm_num)
  have hsum := Complex.hasSum_taylorSeries_neg_log' hw1
  have hreal : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) (Real.log 2) := by
    have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := (1 / 2 : ℝ)) (by norm_num)
    have hlog2 : -Real.log (1 - (1 / 2 : ℝ)) = Real.log 2 := by
      have : (1 - (1 / 2 : ℝ)) = 2⁻¹ := by norm_num
      rw [this, Real.log_inv, neg_neg]
    rw [hlog2] at h
    convert h using 1
    ext n; push_cast; ring
  have hnorm_sum : HasSum (fun n : ℕ => ‖w ^ (n + 1) / ((n + 1 : ℕ) : ℂ)‖)
      (∑' n : ℕ, ‖w ^ (n + 1) / ((n + 1 : ℕ) : ℂ)‖) := by
    refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hreal.summable).hasSum
    rw [norm_div, norm_pow, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw _) (by positivity)
  calc ‖Complex.log (1 - w)‖ = ‖-Complex.log (1 - w)‖ := (norm_neg _).symm
    _ = ‖∑' n : ℕ, w ^ (n + 1) / ((n + 1 : ℕ) : ℂ)‖ := by
        have htsum : ∑' n : ℕ, w ^ (n + 1) / ((n + 1 : ℕ) : ℂ) = -Complex.log (1 - w) := by
          simpa [Nat.cast_add, Nat.cast_one] using hsum.tsum_eq
        rw [htsum]
    _ ≤ ∑' n : ℕ, ‖w ^ (n + 1) / ((n + 1 : ℕ) : ℂ)‖ := norm_tsum_le_tsum_norm hnorm_sum.summable
    _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
        refine hnorm_sum.summable.tsum_le_tsum (fun n => ?_) hreal.summable
        rw [norm_div, norm_pow, Complex.norm_natCast]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw _) (by positivity)
    _ = Real.log 2 := hreal.tsum_eq

/-- Root-of-unity midpoint sum:
`∑_{j=0}^{2h-1} exp(I * n * u_j) = if (2h : ℤ) ∣ n then 2h * (-1)^(n / (2h)) else 0`. -/
private lemma sum_exp_I_mul_uNode {h : ℕ} (hh : 1 ≤ h) (n : ℤ) :
    ∑ j ∈ Finset.range (2 * h), Complex.exp (Complex.I * (n : ℂ) * (uNode h j : ℂ)) =
      if (2 * (h : ℤ)) ∣ n then
        (2 * (h : ℂ)) * (-1 : ℂ) ^ (n / (2 * (h : ℤ)))
      else 0 := by
  have hh_ne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hh_neC : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set ζ : ℂ := Complex.exp (Complex.I * (n : ℂ) * ((Real.pi / (h : ℝ) : ℝ) : ℂ))
  set α : ℂ := Complex.exp (Complex.I * (n : ℂ) * ((Real.pi / (2 * (h : ℝ)) : ℝ) : ℂ))
  have hterm : ∀ j : ℕ, Complex.exp (Complex.I * (n : ℂ) * (uNode h j : ℂ)) = α * ζ ^ j := by
    intro j
    simp only [α, ζ, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; unfold uNode; push_cast; field_simp [hh_neC]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  by_cases hdvd : (2 * (h : ℤ)) ∣ n
  · rw [if_pos hdvd]
    obtain ⟨m, rfl⟩ := hdvd
    have hζ1 : ζ = 1 := by
      simp only [ζ]
      have harg : Complex.I * (((2 * (h : ℤ) * m : ℤ) : ℂ)) * ((Real.pi / (h : ℝ) : ℝ) : ℂ) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hh_neC]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hα : α = (-1 : ℂ) ^ m := by
      simp only [α]
      have harg : Complex.I * (((2 * (h : ℤ) * m : ℤ) : ℂ)) * ((Real.pi / (2 * (h : ℝ)) : ℝ) : ℂ) =
          (m : ℂ) * (Real.pi * Complex.I) := by push_cast; field_simp [hh_neC]
      rw [harg, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    have hdiv : (2 * (h : ℤ) * m) / (2 * (h : ℤ)) = m := Int.mul_ediv_cancel_left m (by omega)
    rw [hζ1, hα, hdiv]; simp [mul_comm]
  · rw [if_neg hdvd]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      apply hdvd
      refine ⟨m, ?_⟩
      have harg : Complex.I * (n : ℂ) * ((Real.pi / (h : ℝ) : ℝ) : ℂ) =
          ((n : ℝ) / (2 * (h : ℝ)) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hh_neC]
      rw [harg] at hm
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_pos.ne')) Complex.I_ne_zero
      have heq := mul_right_cancel₀ h2piI hm
      have hn_real : (n : ℝ) = (2 * (h : ℝ)) * (m : ℝ) := by
        have h1' : (n : ℝ) / (2 * (h : ℝ)) = (m : ℝ) := by
          have : (((n : ℝ) / (2 * (h : ℝ)) : ℝ) : ℂ) = (m : ℂ) := by push_cast at heq ⊢; exact heq
          exact_mod_cast this
        rw [div_eq_iff (by positivity : (2 * (h : ℝ)) ≠ 0)] at h1'
        linarith
      have : (n : ℤ) = 2 * (h : ℤ) * m := by exact_mod_cast hn_real
      exact this
    rw [geom_sum_eq hζ_ne]
    have hζ_pow : ζ ^ (2 * h) = 1 := by
      simp only [ζ, ← Complex.exp_nat_mul]
      have harg : ((2 * h : ℕ) : ℂ) * (Complex.I * (n : ℂ) * ((Real.pi / (h : ℝ) : ℝ) : ℂ)) =
          (n : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hh_neC]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [hζ_pow, sub_self, zero_div, mul_zero]

/-- Integral `∫₀^{2π} e^{imφ} cos(rφ) dφ = if m = r then π else 0` for `m, r ≥ 1`. -/
private lemma integral_exp_I_mul_cos {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * ((m : ℝ) * φ : ℝ)) * (Real.cos ((r : ℝ) * φ) : ℂ) =
      if m = r then (Real.pi : ℂ) else 0 := by
  have hexp : ∀ φ : ℝ,
      Complex.exp (Complex.I * ((m : ℝ) * φ : ℝ)) * (Real.cos ((r : ℝ) * φ) : ℂ) =
      ((Real.cos ((m : ℝ) * φ) * Real.cos ((r : ℝ) * φ) : ℝ) : ℂ) +
      ((Real.sin ((m : ℝ) * φ) * Real.cos ((r : ℝ) * φ) : ℝ) : ℂ) * Complex.I := by
    intro φ
    rw [mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  simp_rw [hexp]
  have hc1 : IntervalIntegrable (fun φ : ℝ => ((Real.cos ((m : ℝ) * φ) * Real.cos ((r : ℝ) * φ) : ℝ) : ℂ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (Complex.continuous_ofReal.comp (by fun_prop)).intervalIntegrable _ _
  have hc2 : IntervalIntegrable (fun φ : ℝ => ((Real.sin ((m : ℝ) * φ) * Real.cos ((r : ℝ) * φ) : ℝ) : ℂ) * Complex.I)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hc1 hc2, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  -- Imaginary part: ∫₀^{2π} sin(mφ) cos(rφ) dφ = 0
  have hsin_zero : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin ((m : ℝ) * φ) * Real.cos ((r : ℝ) * φ) = 0 := by
    have hprod : ∀ φ : ℝ, Real.sin ((m : ℝ) * φ) * Real.cos ((r : ℝ) * φ) =
        (1 / 2) * Real.sin (((m : ℝ) + (r : ℝ)) * φ) + (1 / 2) * Real.sin (((m : ℝ) - (r : ℝ)) * φ) := by
      intro φ
      have h1 := Real.sin_add ((m : ℝ) * φ) ((r : ℝ) * φ)
      have h2 := Real.sin_sub ((m : ℝ) * φ) ((r : ℝ) * φ)
      have ha : (m : ℝ) * φ + (r : ℝ) * φ = ((m : ℝ) + (r : ℝ)) * φ := by ring
      have hb : (m : ℝ) * φ - (r : ℝ) * φ = ((m : ℝ) - (r : ℝ)) * φ := by ring
      rw [ha] at h1; rw [hb] at h2; linarith
    simp_rw [hprod]
    have hf1 : IntervalIntegrable (fun φ : ℝ => (1 / 2 : ℝ) * Real.sin (((m : ℝ) + (r : ℝ)) * φ))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    have hf2 : IntervalIntegrable (fun φ : ℝ => (1 / 2 : ℝ) * Real.sin (((m : ℝ) - (r : ℝ)) * φ))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hf1 hf2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hint_sin : ∀ k : ℤ, ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin ((k : ℝ) * φ) = 0 := by
      intro k
      by_cases hk : k = 0
      · subst hk; simp
      · have hkne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
        have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
            HasDerivAt (fun t : ℝ => -Real.cos ((k : ℝ) * t) / (k : ℝ)) (Real.sin ((k : ℝ) * x)) x := by
          intro x _
          have h1 : HasDerivAt (fun t : ℝ => (k : ℝ) * t) (k : ℝ) x := by
            simpa using (hasDerivAt_id x).const_mul (k : ℝ)
          have h2 : HasDerivAt (fun t : ℝ => -Real.cos ((k : ℝ) * t)) (Real.sin ((k : ℝ) * x) * (k : ℝ)) x := by
            simpa [Function.comp_def] using ((Real.hasDerivAt_cos ((k : ℝ) * x)).comp x h1).fun_neg
          have h3 := h2.div_const (k : ℝ)
          rwa [mul_div_cancel_right₀ _ hkne] at h3
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
        have hper : Real.cos ((k : ℝ) * (2 * Real.pi)) = Real.cos 0 := by
          have harg : (k : ℝ) * (2 * Real.pi) = 0 + (k : ℤ) * (2 * Real.pi) := by ring
          rw [harg, Real.cos_add_int_mul_two_pi]
        simp [hper]
    have h1 := hint_sin ((m : ℤ) + (r : ℤ))
    have h2 := hint_sin ((m : ℤ) - (r : ℤ))
    push_cast at h1 h2
    rw [h1, h2]; ring
  rw [hsin_zero, Complex.ofReal_zero, zero_mul, add_zero]
  -- Real part: ∫₀^{2π} cos(mφ) cos(rφ) dφ = if m = r then π else 0
  have hcos_val : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * φ) * Real.cos ((r : ℝ) * φ) =
      if m = r then Real.pi else 0 := by
    have hprod : ∀ φ : ℝ, Real.cos ((m : ℝ) * φ) * Real.cos ((r : ℝ) * φ) =
        (1 / 2) * Real.cos (((m : ℝ) + (r : ℝ)) * φ) + (1 / 2) * Real.cos (((m : ℝ) - (r : ℝ)) * φ) := by
      intro φ
      have h1 := Real.cos_add ((m : ℝ) * φ) ((r : ℝ) * φ)
      have h2 := Real.cos_sub ((m : ℝ) * φ) ((r : ℝ) * φ)
      have ha : (m : ℝ) * φ + (r : ℝ) * φ = ((m : ℝ) + (r : ℝ)) * φ := by ring
      have hb : (m : ℝ) * φ - (r : ℝ) * φ = ((m : ℝ) - (r : ℝ)) * φ := by ring
      rw [ha] at h1; rw [hb] at h2; linarith
    simp_rw [hprod]
    have hg1 : IntervalIntegrable (fun φ : ℝ => (1 / 2 : ℝ) * Real.cos (((m : ℝ) + (r : ℝ)) * φ))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    have hg2 : IntervalIntegrable (fun φ : ℝ => (1 / 2 : ℝ) * Real.cos (((m : ℝ) - (r : ℝ)) * φ))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hg1 hg2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hint_cos : ∀ k : ℤ, ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * φ) =
        if k = 0 then 2 * Real.pi else 0 := by
      intro k
      by_cases hk : k = 0
      · subst hk; simp
      · rw [if_neg hk]
        have hkne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
        have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
            HasDerivAt (fun t : ℝ => Real.sin ((k : ℝ) * t) / (k : ℝ)) (Real.cos ((k : ℝ) * x)) x := by
          intro x _
          have h1 : HasDerivAt (fun t : ℝ => (k : ℝ) * t) (k : ℝ) x := by
            simpa using (hasDerivAt_id x).const_mul (k : ℝ)
          have h2 : HasDerivAt (fun t : ℝ => Real.sin ((k : ℝ) * t)) (Real.cos ((k : ℝ) * x) * (k : ℝ)) x := by
            simpa [Function.comp_def] using (Real.hasDerivAt_sin ((k : ℝ) * x)).comp x h1
          have h3 := h2.div_const (k : ℝ)
          rwa [mul_div_cancel_right₀ _ hkne] at h3
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
        have hper : Real.sin ((k : ℝ) * (2 * Real.pi)) = Real.sin 0 := by
          have harg : (k : ℝ) * (2 * Real.pi) = 0 + (k : ℤ) * (2 * Real.pi) := by ring
          rw [harg, Real.sin_add_int_mul_two_pi]
        simp [hper]
    have h1 := hint_cos ((m : ℤ) + (r : ℤ))
    have h2 := hint_cos ((m : ℤ) - (r : ℤ))
    have hsum_ne : (m : ℤ) + (r : ℤ) ≠ 0 := by omega
    rw [if_neg hsum_ne] at h1
    push_cast at h1 h2
    rw [h1, h2]
    by_cases hmr : m = r
    · subst hmr; simp
    · have hsub_ne : (m : ℤ) - (r : ℤ) ≠ 0 := by omega
      simp [hmr, hsub_ne]
  rw [hcos_val]
  split_ifs <;> simp

set_option maxHeartbeats 2000000 in
/-- **Proposition 2(1) (`prop:estimates`, Disk Estimate):**
For all `h : ℕ`, `a ∈ 𝒦`, and `‖z‖ ≤ r₀`, `E_{h,a}(0) = 0`, `E_{h,a}` is holomorphic on
`ball 0 (r0Disk q prof)` (in fact on `closedBall 0 (r0Disk q prof)`), and
`‖E_{h,a}(z)‖ ≤ C₁ e^{-η h}`. -/
theorem proposition_estimates_disk {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q)
    {a : ℕ → ℝ} (ha : prof.InBox a) (h : ℕ) :
    ERef q prof a h 0 = 0 ∧
    DifferentiableOn ℂ (ERef q prof a h) (Metric.closedBall (0 : ℂ) (r0Disk q prof)) ∧
    ∀ z ∈ Metric.closedBall (0 : ℂ) (r0Disk q prof),
      ‖ERef q prof a h z‖ ≤ C1Const q prof * Real.exp (-(etaConst q prof * (h : ℝ))) := by
  have hs_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr (by positivity)
  have hs_gt1 : 1 < Real.sqrt q := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num; exact_mod_cast (by omega : 1 < q)
  have hE0 : ERef q prof a h 0 = 0 := by
    have hH0 : HFunc prof.D₀ a 0 = 1 := by
      unfold HFunc
      have hsum0 : ∑ d ∈ Finset.Icc 1 prof.D₀, -(a d : ℂ) * Complex.log (1 - (0 : ℂ) ^ d) = 0 := by
        refine Finset.sum_eq_zero fun d hd => ?_
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        rw [zero_pow (by omega), sub_zero, Complex.log_one, mul_zero]
      rw [hsum0, Complex.exp_zero]
    unfold ERef; rw [LRef_eval_zero, hH0, one_pow, div_one, sub_self]
  have hH_diff : DifferentiableOn ℂ (HFunc prof.D₀ a) (Metric.closedBall (0 : ℂ) (r0Disk q prof)) := by
    intro z hz
    have hzn : ‖z‖ ≤ r0Disk q prof := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hlt1 : ‖z‖ < 1 := lt_of_le_of_lt hzn (lt_trans (r0Disk_lt_half hq prof) (by norm_num))
    unfold HFunc
    refine DifferentiableAt.differentiableWithinAt ?_
    refine DifferentiableAt.cexp ?_
    have hsum_diff : ∀ s : Finset ℕ, (∀ d ∈ s, 1 ≤ d) →
        DifferentiableAt ℂ (fun w : ℂ => ∑ d ∈ s, -(a d : ℂ) * Complex.log (1 - w ^ d)) z := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert d t hdt ih =>
        intro ht
        have hsum_eq : (fun w : ℂ => ∑ x ∈ insert d t, -(a x : ℂ) * Complex.log (1 - w ^ x)) =
            (fun w : ℂ => (-(a d : ℂ) * Complex.log (1 - w ^ d)) +
              ∑ x ∈ t, -(a x : ℂ) * Complex.log (1 - w ^ x)) := by
          ext w; exact Finset.sum_insert hdt
        rw [hsum_eq]
        have hd1 : 1 ≤ d := ht d (Finset.mem_insert_self d t)
        have hzd : ‖z ^ d‖ < 1 := by
          rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hlt1 (by omega)
        have hre : 0 < (1 - z ^ d).re := by
          simp only [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm (z ^ d)]
        have hsub_d : DifferentiableAt ℂ (fun w : ℂ => (1 : ℂ) - w ^ d) z :=
          (differentiableAt_const (1 : ℂ)).sub ((differentiableAt_id (𝕜 := ℂ)).pow d)
        have hterm : DifferentiableAt ℂ (fun w : ℂ => -(a d : ℂ) * Complex.log (1 - w ^ d)) z :=
          (hsub_d.clog (Or.inl hre)).const_mul _
        exact hterm.add (ih fun x hx => ht x (Finset.mem_insert_of_mem hx))
    exact hsum_diff (Finset.Icc 1 prof.D₀) fun d hd => (Finset.mem_Icc.mp hd).1
  have hE_diff : DifferentiableOn ℂ (ERef q prof a h) (Metric.closedBall (0 : ℂ) (r0Disk q prof)) := by
    unfold ERef
    exact (((LRef q prof a h).differentiable.differentiableOn).div
      (hH_diff.pow h) (fun z _ => pow_ne_zero h (Complex.exp_ne_zero _))).sub (differentiableOn_const 1)
  refine ⟨hE0, hE_diff, ?_⟩
  intro z hz
  by_cases hh0 : h = 0
  · subst hh0
    have hE_zero : ERef q prof a 0 z = 0 := by
      unfold ERef; rw [LRef_zero, Polynomial.eval_one, pow_zero, div_one, sub_self]
    rw [hE_zero, norm_zero]
    exact mul_nonneg (C1Const_pos hq prof).le (Real.exp_pos _).le
  have hh : 1 ≤ h := Nat.pos_of_ne_zero hh0
  have hzn : ‖z‖ ≤ r0Disk q prof := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hprop := proposition_T_strip hq prof ha
  have hρ_pos : 0 < rhoStrip q prof := rhoStrip_pos hq prof
  -- Define g(u) = log(1 - s z e^{i T_a(u)}) on S_ρ
  let g : ℂ → ℂ := fun u => Complex.log (1 - (Real.sqrt q : ℂ) * z * Complex.exp (Complex.I * TMap q prof a u))
  have hsz_bound : ∀ u ∈ closedStrip (rhoStrip q prof),
      ‖(Real.sqrt q : ℂ) * z * Complex.exp (Complex.I * TMap q prof a u)‖ ≤ 1 / 2 := by
    intro u hu
    have hTu : |((TMap q prof a u).im)| ≤ sigma2 q prof / 2 := (hprop.2.2.2.1 u hu).1
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, Complex.norm_exp]
    have him : (Complex.I * TMap q prof a u).re = -(TMap q prof a u).im := by simp
    rw [him]
    have hexp_le : Real.exp (-(TMap q prof a u).im) ≤ Real.exp (sigma2 q prof / 2) :=
      Real.exp_le_exp.mpr (by linarith [neg_abs_le (TMap q prof a u).im])
    have hr0_nonneg : 0 ≤ Real.sqrt q * r0Disk q prof := mul_nonneg hs_pos.le (r0Disk_pos hq prof).le
    calc Real.sqrt q * ‖z‖ * Real.exp (-(TMap q prof a u).im)
        ≤ Real.sqrt q * r0Disk q prof * Real.exp (sigma2 q prof / 2) := by
          gcongr
      _ = 1 / 2 := by
          unfold r0Disk
          have hene : Real.exp (sigma2 q prof / 2) ≠ 0 := (Real.exp_pos _).ne'
          have hexp_mul : Real.exp (-(sigma2 q prof / 2)) * Real.exp (sigma2 q prof / 2) = 1 := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          field_simp [hs_pos.ne', hene]
          linarith
  have hg_bound : ∀ u ∈ closedStrip (rhoStrip q prof), ‖g u‖ ≤ Real.log 2 := fun u hu =>
    norm_log_one_sub_le_log_two (hsz_bound u hu)
  have hg_diff : DifferentiableOn ℂ g (closedStrip (rhoStrip q prof)) := by
    intro u hu
    have hT_d : DifferentiableWithinAt ℂ (TMap q prof a) (closedStrip (rhoStrip q prof)) u := hprop.2.2.1 u hu
    have h1 : DifferentiableWithinAt ℂ (fun w => 1 - (Real.sqrt q : ℂ) * z * Complex.exp (Complex.I * TMap q prof a w))
        (closedStrip (rhoStrip q prof)) u :=
      (differentiableWithinAt_const (1 : ℂ)).sub
        ((Complex.differentiable_exp.differentiableAt.comp_differentiableWithinAt u
          (hT_d.const_mul Complex.I)).const_mul ((Real.sqrt q : ℂ) * z))
    have hre : 0 < (1 - (Real.sqrt q : ℂ) * z * Complex.exp (Complex.I * TMap q prof a u)).re := by
      have hle := hsz_bound u hu
      simp only [Complex.sub_re, Complex.one_re]
      linarith [Complex.re_le_norm ((Real.sqrt q : ℂ) * z * Complex.exp (Complex.I * TMap q prof a u))]
    have hlog_at : DifferentiableAt ℂ Complex.log
        (1 - (Real.sqrt q : ℂ) * z * Complex.exp (Complex.I * TMap q prof a u)) :=
      (Complex.hasDerivAt_log (Or.inl hre)).differentiableAt
    exact hlog_at.comp_differentiableWithinAt u h1
  have hg_per : ∀ u ∈ closedStrip (rhoStrip q prof), g (u + 2 * Real.pi) = g u := by
    intro u hu
    simp only [g, hprop.2.2.2.2.2.2.2.1 u hu]
    congr 3
    have harg : Complex.I * (TMap q prof a u + 2 * Real.pi) =
        Complex.I * TMap q prof a u + 2 * Real.pi * Complex.I := by ring
    rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  -- Define Fourier coefficients c_n = (1/(2π)) ∫₀^{2π} g(x) e^{-inx} dx
  let c : ℤ → ℂ := fun n =>
    (1 / (2 * (Real.pi : ℂ))) * ∫ x in (0 : ℝ)..(2 * Real.pi),
      g (x : ℂ) * Complex.exp (-(Complex.I * (n : ℂ) * (x : ℂ)))
  -- Contour shift bound: ‖c n‖ ≤ (log 2) * exp(-ρ |n|)
  have hc_bound : ∀ n : ℤ, ‖c n‖ ≤ Real.log 2 * Real.exp (-(rhoStrip q prof * |(n : ℝ)|)) := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0
      simp only [c, Int.cast_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one,
        abs_zero, Real.exp_zero]
      rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      have hint : ‖∫ x in (0 : ℝ)..(2 * Real.pi), g (x : ℂ)‖ ≤ Real.log 2 * (2 * Real.pi) := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.log 2)
          (a := 0) (b := 2 * Real.pi) (f := fun x : ℝ => g (x : ℂ))
          (fun x _ => hg_bound (x : ℂ) (by change |(x : ℂ).im| ≤ rhoStrip q prof; simp [hρ_pos.le]))
        rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h
        exact h
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      calc 1 / (2 * Real.pi) * ‖∫ x in (0 : ℝ)..(2 * Real.pi), g (x : ℂ)‖
          ≤ 1 / (2 * Real.pi) * (Real.log 2 * (2 * Real.pi)) := by gcongr
        _ = Real.log 2 := by field_simp [h2pi_pos.ne']
    · -- Shift contour vertically to y = -sgn(n) * ρ
      set y : ℝ := if 0 < n then -rhoStrip q prof else rhoStrip q prof
      have hy_abs : |y| = rhoStrip q prof := by
        simp only [y]; split_ifs <;> simp [abs_of_pos hρ_pos]
      have hny : (n : ℝ) * y = -(rhoStrip q prof * |(n : ℝ)|) := by
        simp only [y]
        split_ifs with hpos
        · have hn_pos : (0 : ℝ) < (n : ℝ) := Int.cast_pos.mpr hpos
          rw [abs_of_pos hn_pos]; ring
        · have hn_neg : (n : ℝ) < 0 := Int.cast_lt_zero.mpr (lt_of_le_of_ne (not_lt.mp hpos) hn0)
          rw [abs_of_neg hn_neg]; ring
      let F_n : ℂ → ℂ := fun u => g u * Complex.exp (-(Complex.I * (n : ℂ) * u))
      have hFn_diff : DifferentiableOn ℂ F_n (closedStrip (rhoStrip q prof)) :=
        hg_diff.mul ((Complex.differentiable_exp.comp
          ((differentiable_id.const_mul (Complex.I * (n : ℂ))).neg)).differentiableOn)
      have hrect_sub : Set.uIcc (0 : ℂ).re (((2 * Real.pi : ℝ) : ℂ) + (y : ℂ) * Complex.I).re ×ℂ
          Set.uIcc (0 : ℂ).im (((2 * Real.pi : ℝ) : ℂ) + (y : ℂ) * Complex.I).im ⊆ closedStrip (rhoStrip q prof) := by
        intro u hu
        change |u.im| ≤ rhoStrip q prof
        have him : u.im ∈ Set.uIcc (0 : ℝ) y := by simpa using hu.2
        rcases le_total 0 y with hy0 | hy0
        · rw [Set.uIcc_of_le hy0] at him
          rw [abs_of_nonneg hy0] at hy_abs
          rw [abs_of_nonneg him.1]; linarith [him.2, hy_abs]
        · rw [Set.uIcc_of_ge hy0] at him
          rw [abs_of_nonpos hy0] at hy_abs
          rw [abs_of_nonpos him.2]; linarith [him.1, hy_abs]
      have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F_n (0 : ℂ)
        (((2 * Real.pi : ℝ) : ℂ) + (y : ℂ) * Complex.I) (hFn_diff.mono hrect_sub)
      have hvert_cancel :
          (∫ t in (0 : ℝ)..y, F_n ((2 * Real.pi : ℂ) + (t : ℂ) * Complex.I)) =
          ∫ t in (0 : ℝ)..y, F_n ((t : ℂ) * Complex.I) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        have ht_mem : (t : ℂ) * Complex.I ∈ closedStrip (rhoStrip q prof) := by
          change |((t : ℂ) * Complex.I).im| ≤ rhoStrip q prof
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
            Complex.I_re, mul_zero, add_zero]
          rcases le_total 0 y with hy0 | hy0
          · rw [Set.uIcc_of_le hy0] at ht
            rw [abs_of_nonneg hy0] at hy_abs
            rw [abs_of_nonneg ht.1]; linarith [ht.2, hy_abs]
          · rw [Set.uIcc_of_ge hy0] at ht
            rw [abs_of_nonpos hy0] at hy_abs
            rw [abs_of_nonpos ht.2]; linarith [ht.1, hy_abs]
        simp only [F_n]
        rw [add_comm (2 * (Real.pi : ℂ)) ((t : ℂ) * Complex.I), hg_per _ ht_mem]
        congr 1
        have harg : -(Complex.I * (n : ℂ) * ((t : ℂ) * Complex.I + 2 * Real.pi)) =
            -(Complex.I * (n : ℂ) * ((t : ℂ) * Complex.I)) + ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; ring
        rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      have hshift : ∫ x in (0 : ℝ)..(2 * Real.pi), F_n (x : ℂ) =
          ∫ x in (0 : ℝ)..(2 * Real.pi), F_n ((x : ℂ) + (y : ℂ) * Complex.I) := by
        have hre_end : (((2 * Real.pi : ℝ) : ℂ) + (y : ℂ) * Complex.I).re = 2 * Real.pi := by simp
        have him_end : (((2 * Real.pi : ℝ) : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
        rw [Complex.zero_re, Complex.zero_im, hre_end, him_end] at hcauchy
        simp only [Complex.ofReal_zero, zero_mul, add_zero, zero_add, Complex.ofReal_mul,
          Complex.ofReal_ofNat] at hcauchy
        rw [hvert_cancel] at hcauchy
        linear_combination hcauchy
      have hc_eq : c n = (1 / (2 * (Real.pi : ℂ))) *
          ∫ x in (0 : ℝ)..(2 * Real.pi), F_n ((x : ℂ) + (y : ℂ) * Complex.I) := by
        simp only [c, F_n] at hshift ⊢; rw [hshift]
      rw [hc_eq, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      have hint : ‖∫ x in (0 : ℝ)..(2 * Real.pi), F_n ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          (Real.log 2 * Real.exp (-(rhoStrip q prof * |(n : ℝ)|))) * (2 * Real.pi) := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const
          (C := Real.log 2 * Real.exp (-(rhoStrip q prof * |(n : ℝ)|)))
          (a := 0) (b := 2 * Real.pi) (f := fun x : ℝ => F_n ((x : ℂ) + (y : ℂ) * Complex.I))
          (fun x _ => by
            simp only [F_n, norm_mul]
            have hmem : (x : ℂ) + (y : ℂ) * Complex.I ∈ closedStrip (rhoStrip q prof) := by
              change |((x : ℂ) + (y : ℂ) * Complex.I).im| ≤ rhoStrip q prof
              simp [hy_abs]
            have h1 := hg_bound _ hmem
            have h2 : ‖Complex.exp (-(Complex.I * (n : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)))‖ =
                Real.exp (-(rhoStrip q prof * |(n : ℝ)|)) := by
              rw [Complex.norm_exp]
              have hre : (-(Complex.I * (n : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))).re = (n : ℝ) * y := by
                simp
              rw [hre, hny]
            rw [h2]; exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
        rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h
        exact h
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      calc 1 / (2 * Real.pi) * ‖∫ x in (0 : ℝ)..(2 * Real.pi), F_n ((x : ℂ) + (y : ℂ) * Complex.I)‖
          ≤ 1 / (2 * Real.pi) * (Real.log 2 * Real.exp (-(rhoStrip q prof * |(n : ℝ)|)) * (2 * Real.pi)) := by gcongr
        _ = Real.log 2 * Real.exp (-(rhoStrip q prof * |(n : ℝ)|)) := by field_simp [h2pi_pos.ne']
  -- Compute c 0 = (1/2) * ∑ d ∈ Icc 1 D₀, -(a d) * log(1 - z^d)
  have hc0 : c 0 = (1 / 2 : ℂ) * ∑ d ∈ Finset.Icc 1 prof.D₀, -(a d : ℂ) * Complex.log (1 - z ^ d) := by
    simp only [c, Int.cast_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one]
    -- Change of variables u = F_a(φ) on [0, 2π]
    let FReal : ℝ → ℝ := fun φ => (FMap q prof.D₀ a (φ : ℂ)).re
    have hF0 : FReal 0 = 0 := by simp [FReal, (FMap_symmetries q prof.D₀ a 0).2.2.1]
    have hF2pi : FReal (2 * Real.pi) = 2 * Real.pi := by
      have h := (FMap_symmetries q prof.D₀ a 0).2.1
      rw [zero_add, (FMap_symmetries q prof.D₀ a 0).2.2.1, zero_add] at h
      simpa [FReal] using congrArg Complex.re h
    have hF_deriv : ∀ φ : ℝ, HasDerivAt FReal (fDensity q prof.D₀ a (φ : ℂ)).re φ := by
      intro φ
      have hlt : |(φ : ℂ).im| < 2 * sigma1 q := by simp [sigma1_pos hq]
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt φ ((hasDerivAt_FMap hq prof a (θ := (φ : ℂ)) hlt).comp_ofReal)
    have hF_deriv_cont : Continuous (fun φ : ℝ => (fDensity q prof.D₀ a (φ : ℂ)).re) :=
      Complex.continuous_re.comp (continuous_iff_continuousAt.mpr fun φ => by
        have hlt : |(φ : ℂ).im| < 2 * sigma1 q := by simp [sigma1_pos hq]
        exact (hasDerivAt_fDensity hq prof a hlt).continuousAt.comp Complex.continuous_ofReal.continuousAt)
    have hg_cont_real : Continuous (fun u : ℝ => g (u : ℂ)) :=
      continuous_iff_continuousAt.mpr fun x =>
        (hg_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn fun y _ => by
          change |(y : ℂ).im| ≤ rhoStrip q prof; simp [hρ_pos.le]).continuousAt Filter.univ_mem
    have hcov : ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ((fDensity q prof.D₀ a (φ : ℂ)).re : ℂ) * g (FReal φ : ℂ) =
        ∫ u in (0 : ℝ)..(2 * Real.pi), g (u : ℂ) := by
      have hcov_re : ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (fDensity q prof.D₀ a (φ : ℂ)).re * (g (FReal φ : ℂ)).re =
          ∫ u in (0 : ℝ)..(2 * Real.pi), (g (u : ℂ)).re := by
        have h := intervalIntegral.integral_comp_mul_deriv
          (g := fun u : ℝ => (g (u : ℂ)).re) (f := FReal) (f' := fun φ => (fDensity q prof.D₀ a (φ : ℂ)).re)
          (a := 0) (b := 2 * Real.pi) (fun φ _ => hF_deriv φ) hF_deriv_cont.continuousOn
          (Complex.continuous_re.comp hg_cont_real)
        rw [hF0, hF2pi] at h
        simpa [mul_comm] using h
      have hcov_im : ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (fDensity q prof.D₀ a (φ : ℂ)).re * (g (FReal φ : ℂ)).im =
          ∫ u in (0 : ℝ)..(2 * Real.pi), (g (u : ℂ)).im := by
        have h := intervalIntegral.integral_comp_mul_deriv
          (g := fun u : ℝ => (g (u : ℂ)).im) (f := FReal) (f' := fun φ => (fDensity q prof.D₀ a (φ : ℂ)).re)
          (a := 0) (b := 2 * Real.pi) (fun φ _ => hF_deriv φ) hF_deriv_cont.continuousOn
          (Complex.continuous_im.comp hg_cont_real)
        rw [hF0, hF2pi] at h
        simpa [mul_comm] using h
      have hF_cont : Continuous FReal := continuous_iff_continuousAt.mpr fun φ => (hF_deriv φ).continuousAt
      have hint_lhs : IntervalIntegrable (fun φ : ℝ => ((fDensity q prof.D₀ a (φ : ℂ)).re : ℂ) * g (FReal φ : ℂ))
          MeasureTheory.volume 0 (2 * Real.pi) :=
        ((Complex.continuous_ofReal.comp hF_deriv_cont).mul (hg_cont_real.comp hF_cont)).intervalIntegrable _ _
      have hint_rhs : IntervalIntegrable (fun u : ℝ => g (u : ℂ)) MeasureTheory.volume 0 (2 * Real.pi) :=
        hg_cont_real.intervalIntegrable _ _
      apply Complex.ext
      · rw [← Complex.reCLM_apply, ← Complex.reCLM_apply,
          ← Complex.reCLM.intervalIntegral_comp_comm hint_lhs,
          ← Complex.reCLM.intervalIntegral_comp_comm hint_rhs]
        simpa [Complex.reCLM_apply] using hcov_re
      · rw [← Complex.imCLM_apply, ← Complex.imCLM_apply,
          ← Complex.imCLM.intervalIntegral_comp_comm hint_lhs,
          ← Complex.imCLM.intervalIntegral_comp_comm hint_rhs]
        simpa [Complex.imCLM_apply] using hcov_im
    rw [← hcov]
    -- TMap(FReal φ) = φ
    have hTF : ∀ φ : ℝ, TMap q prof a (FReal φ : ℂ) = (φ : ℂ) := by
      intro φ
      have hreal : (FMap q prof.D₀ a (φ : ℂ)).im = 0 := by
        have h := TMapReal_right_inv hq prof ha (FReal φ)
        -- Use FMap_im_zero_of_real directly via FMap_symmetries? Actually TMapReal(FReal φ) = φ!
        have hF_im0 : ∀ x : ℝ, (FMap q prof.D₀ a (x : ℂ)).im = 0 := by
          intro x
          unfold FMap
          rw [Complex.sub_im, Complex.ofReal_im, zero_sub, neg_eq_zero, Complex.im_sum]
          refine Finset.sum_eq_zero fun d hd => ?_
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hsumm_c : Summable (fun k : ℕ =>
              ((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ)) / ((k + 1 : ℕ) : ℂ)) *
                Complex.sin ((d * (k + 1) : ℂ) * (x : ℂ))) := by
            refine Summable.of_norm_bounded (g := fun k : ℕ => (Real.sqrt q)⁻¹ ^ (k + 1))
              ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hs_gt1)).mul_left _ |>.congr fun k => by rw [← pow_succ'])
              fun k => ?_
            rw [norm_mul, norm_div, ← Complex.ofReal_zpow, Complex.norm_real,
              Real.norm_of_nonneg (zpow_nonneg hs_pos.le _), Complex.norm_natCast]
            have hsin : ‖Complex.sin ((d * (k + 1) : ℂ) * (x : ℂ))‖ ≤ 1 := by
              rw [show (d * (k + 1) : ℂ) * (x : ℂ) = (((d : ℝ) * ((k + 1 : ℕ) : ℝ) * x : ℝ) : ℂ) by push_cast; ring,
                ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
              exact Real.abs_sin_le_one _
            have hpow : (Real.sqrt q) ^ (-(d * (k + 1) : ℤ)) / ((k + 1 : ℕ) : ℝ) ≤ (Real.sqrt q)⁻¹ ^ (k + 1) := by
              calc _ ≤ (Real.sqrt q) ^ (-(d * (k + 1) : ℤ)) :=
                    div_le_self (zpow_nonneg hs_pos.le _) (by exact_mod_cast Nat.succ_pos k)
                _ ≤ (Real.sqrt q)⁻¹ ^ (k + 1) := by
                    rw [show -(d * (k + 1) : ℤ) = -((d * (k + 1) : ℕ) : ℤ) by push_cast; rfl,
              zpow_neg, zpow_natCast, ← inv_pow]
                    exact pow_le_pow_of_le_one (by positivity) (inv_lt_one_of_one_lt₀ hs_gt1).le
                      (Nat.le_mul_of_pos_left (k + 1) (by omega))
            exact (mul_le_of_le_one_right (div_nonneg (zpow_nonneg hs_pos.le _) (by positivity)) hsin).trans hpow
          rw [Complex.im_ofReal_mul]
          have him_tsum := (Complex.imCLM.hasSum hsumm_c.hasSum).tsum_eq
          change a d * Complex.imCLM _ = 0
          rw [← him_tsum]
          have hzero : ∀ k : ℕ, Complex.imCLM
              (((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ)) / ((k + 1 : ℕ) : ℂ)) *
                Complex.sin ((d * (k + 1) : ℂ) * (x : ℂ))) = 0 := by
            intro k
            change (((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ)) / ((k + 1 : ℕ) : ℂ)) *
              Complex.sin ((d * (k + 1) : ℂ) * (x : ℂ))).im = 0
            rw [← Complex.ofReal_zpow, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
              show (d * (k + 1) : ℂ) * (x : ℂ) = (((d : ℝ) * ((k + 1 : ℕ) : ℝ) * x : ℝ) : ℂ) by push_cast; ring,
              ← Complex.ofReal_sin, ← Complex.ofReal_mul, Complex.ofReal_im]
          simp_rw [hzero]; simp
        exact hF_im0 φ
      have hF_eq : (FReal φ : ℂ) = FMap q prof.D₀ a (φ : ℂ) :=
        Complex.ext (by simp [FReal]) (by simp [hreal])
      rw [hF_eq]
      exact hprop.2.2.2.2.1 (φ : ℂ)
        (by change |(φ : ℂ).im| ≤ sigma2 q prof / 2; simp only [Complex.ofReal_im, abs_zero]; linarith [sigma2_pos hq prof])
        (by change |(FMap q prof.D₀ a (φ : ℂ)).im| ≤ rhoStrip q prof; rw [hreal, abs_zero]; exact hρ_pos.le)
    have hsz_lt : ‖(Real.sqrt q : ℂ) * z‖ ≤ 1 / 2 := by
      have h := hsz_bound 0 (by change |(0 : ℂ).im| ≤ rhoStrip q prof; simp [hρ_pos.le])
      rw [hprop.2.2.2.2.2.2.2.2.1, mul_zero, Complex.exp_zero, mul_one] at h
      exact h
    -- Expand g(FReal φ) = log(1 - s z e^{iφ}) = - ∑' m, (s z)^{m+1}/(m+1) * e^{i(m+1)φ}
    have hg_series : ∀ φ : ℝ,
        ((fDensity q prof.D₀ a (φ : ℂ)).re : ℂ) * g (FReal φ : ℂ) =
        - ∑' m : ℕ, (((Real.sqrt q : ℂ) * z) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) *
          (Complex.exp (Complex.I * (((m + 1 : ℕ) : ℝ) * φ : ℝ)) * ((fDensity q prof.D₀ a (φ : ℂ)).re : ℂ)) := by
      intro φ
      have hnorm_lt1 : ‖(Real.sqrt q : ℂ) * z * Complex.exp (Complex.I * (φ : ℂ))‖ < 1 := by
        rw [norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact lt_of_le_of_lt hsz_lt (by norm_num)
      have hts := (Complex.hasSum_taylorSeries_neg_log' hnorm_lt1).tsum_eq
      have hg_val : g (FReal φ : ℂ) = - ∑' m : ℕ,
          (((Real.sqrt q : ℂ) * z) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) *
            Complex.exp (Complex.I * (((m + 1 : ℕ) : ℝ) * φ : ℝ)) := by
        simp only [g, hTF φ]
        have h1 : Complex.log (1 - (Real.sqrt q : ℂ) * z * Complex.exp (Complex.I * (φ : ℂ))) =
            - ∑' m : ℕ, ((Real.sqrt q : ℂ) * z * Complex.exp (Complex.I * (φ : ℂ))) ^ (m + 1) / ((m + 1 : ℕ) : ℂ) := by
          have hts' : ∑' m : ℕ, ((Real.sqrt q : ℂ) * z * Complex.exp (Complex.I * (φ : ℂ))) ^ (m + 1) / ((m + 1 : ℕ) : ℂ) =
              -Complex.log (1 - (Real.sqrt q : ℂ) * z * Complex.exp (Complex.I * (φ : ℂ))) := by
            simpa [Nat.cast_add, Nat.cast_one] using hts
          rw [hts', neg_neg]
        rw [h1]; congr 1; refine tsum_congr fun m => ?_
        rw [mul_pow, ← Complex.exp_nat_mul, mul_div_right_comm]
        congr 2; push_cast; ring
      rw [hg_val, mul_neg, ← tsum_mul_left]
      congr 1; refine tsum_congr fun m => by ring
    simp_rw [hg_series]
    rw [intervalIntegral.integral_neg]
    -- Uniformly dominated term-by-term integration over m : ℕ (for complex-valued functions)
    have hM_f : ∀ φ : ℝ, ‖((fDensity q prof.D₀ a (φ : ℂ)).re : ℂ)‖ ≤ 2 := by
      intro φ
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hb := fDensity_real_bounds hq prof ha φ
      have heps : 0 < prof.eps := prof.hslack
      rw [abs_le]; constructor <;> linarith
    have htsum_int : ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∑' m : ℕ, (((Real.sqrt q : ℂ) * z) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) *
          (Complex.exp (Complex.I * (((m + 1 : ℕ) : ℝ) * φ : ℝ)) * ((fDensity q prof.D₀ a (φ : ℂ)).re : ℂ)) =
        ∑' m : ℕ, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (((Real.sqrt q : ℂ) * z) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) *
            (Complex.exp (Complex.I * (((m + 1 : ℕ) : ℝ) * φ : ℝ)) * ((fDensity q prof.D₀ a (φ : ℂ)).re : ℂ)) := by
      let u : ℕ → ℝ → ℂ := fun m φ =>
        (((Real.sqrt q : ℂ) * z) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) *
          (Complex.exp (Complex.I * (((m + 1 : ℕ) : ℝ) * φ : ℝ)) * ((fDensity q prof.D₀ a (φ : ℂ)).re : ℂ))
      have hu_cont : ∀ m, Continuous (u m) := fun m =>
        continuous_const.mul ((Complex.continuous_exp.comp (by fun_prop)).mul
          (Complex.continuous_ofReal.comp hF_deriv_cont))
      have hu_bound : ∀ m φ, ‖u m φ‖ ≤ 2 * (1 / 2 : ℝ) ^ (m + 1) := by
        intro m φ
        simp only [u, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
        have h1 : ‖(Real.sqrt q : ℂ) * z‖ ^ (m + 1) / ((m + 1 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1) := by
          calc _ ≤ ‖(Real.sqrt q : ℂ) * z‖ ^ (m + 1) :=
                div_le_self (pow_nonneg (norm_nonneg _) _) (by exact_mod_cast Nat.succ_pos m)
            _ ≤ (1 / 2 : ℝ) ^ (m + 1) := pow_le_pow_left₀ (norm_nonneg _) hsz_lt _
        have h2 : ‖Complex.exp (Complex.I * (((m + 1 : ℕ) : ℝ) * φ : ℝ))‖ = 1 := by
          rw [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]
        rw [h2, one_mul, ← norm_mul]
        calc ‖(Real.sqrt q : ℂ) * z‖ ^ (m + 1) / ((m + 1 : ℕ) : ℝ) * ‖((fDensity q prof.D₀ a (φ : ℂ)).re : ℂ)‖
            ≤ (1 / 2 : ℝ) ^ (m + 1) * 2 := mul_le_mul h1 (hM_f φ) (norm_nonneg _) (by positivity)
          _ = 2 * (1 / 2 : ℝ) ^ (m + 1) := mul_comm _ _
      have hg_summ : Summable (fun m : ℕ => 2 * (1 / 2 : ℝ) ^ (m + 1)) :=
        ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 2 : ℝ) |>.congr fun m => by rw [← pow_succ']).mul_left 2
      let F : ℕ → ℝ → ℂ := fun N φ => ∑ m ∈ Finset.range N, u m φ
      have hF_meas : ∀ N, MeasureTheory.AEStronglyMeasurable (F N)
          (MeasureTheory.volume.restrict (Set.uIoc 0 (2 * Real.pi))) := by
        intro N
        have hc : Continuous (F N) := by
          unfold F; induction N with
          | zero => simp; exact continuous_const
          | succ k ih => simp only [Finset.sum_range_succ]; exact ih.add (hu_cont k)
        exact hc.aestronglyMeasurable
      have hF_bound : ∀ᶠ N in Filter.atTop, ∀ᵐ φ ∂MeasureTheory.volume, φ ∈ Set.uIoc 0 (2 * Real.pi) →
          ‖F N φ‖ ≤ ∑' m : ℕ, 2 * (1 / 2 : ℝ) ^ (m + 1) :=
        Filter.Eventually.of_forall fun N => ae_of_all _ fun φ _ =>
          (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m _ => hu_bound m φ).trans
            (hg_summ.sum_le_tsum (Finset.range N) fun _ _ => by positivity))
      have hF_lim : ∀ᵐ φ ∂MeasureTheory.volume, φ ∈ Set.uIoc 0 (2 * Real.pi) →
          Filter.Tendsto (fun N => F N φ) Filter.atTop (𝓝 (∑' m : ℕ, u m φ)) :=
        ae_of_all _ fun φ _ => (Summable.of_norm_bounded hg_summ fun m => hu_bound m φ).hasSum.tendsto_sum_nat
      have htend := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ => ∑' m : ℕ, 2 * (1 / 2 : ℝ) ^ (m + 1))
        (Filter.Eventually.of_forall hF_meas) hF_bound
        (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => ∑' m : ℕ, 2 * (1 / 2 : ℝ) ^ (m + 1))
          MeasureTheory.volume 0 (2 * Real.pi))
        hF_lim
      have hF_int : ∀ N, ∫ φ in (0 : ℝ)..(2 * Real.pi), F N φ =
          ∑ m ∈ Finset.range N, ∫ φ in (0 : ℝ)..(2 * Real.pi), u m φ := by
        intro N; unfold F; induction N with
        | zero => simp
        | succ k ih =>
          simp only [Finset.sum_range_succ]
          have hc : Continuous (fun φ => ∑ m ∈ Finset.range k, u m φ) := by
            clear ih; induction k with
            | zero => simp; exact continuous_const
            | succ j ihj => simp only [Finset.sum_range_succ]; exact ihj.add (hu_cont j)
          rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) ((hu_cont k).intervalIntegrable _ _), ih]
      simp_rw [hF_int] at htend
      have hsumm_int : Summable (fun m => ∫ φ in (0 : ℝ)..(2 * Real.pi), u m φ) := by
        refine Summable.of_norm_bounded (hg_summ.mul_left (2 * Real.pi)) fun m => ?_
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * (1 / 2 : ℝ) ^ (m + 1))
          (a := 0) (b := 2 * Real.pi) (f := u m) (fun φ _ => hu_bound m φ)
        rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h1
        linarith
      exact tendsto_nhds_unique htend hsumm_int.hasSum.tendsto_sum_nat
    rw [htsum_int]
    -- Evaluate each m-th Fourier integral ∫₀^{2π} e^{i(m+1)φ} f_a(φ) dφ
    have hcoeff_m : ∀ m : ℕ, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (((m + 1 : ℕ) : ℝ) * φ : ℝ)) * ((fDensity q prof.D₀ a (φ : ℂ)).re : ℂ) =
        -(Real.pi : ℂ) * ((Real.sqrt q : ℂ) ^ (-((m + 1 : ℕ) : ℤ))) *
          ∑ d ∈ Finset.Icc 1 prof.D₀, if d ∣ (m + 1) then ((d : ℝ) * a d : ℂ) else 0 := by
      intro m
      have hf_re : ∀ φ : ℝ, ((fDensity q prof.D₀ a (φ : ℂ)).re : ℂ) =
          1 - ∑ d ∈ Finset.Icc 1 prof.D₀, ((d : ℝ) * a d : ℂ) *
            ∑' k : ℕ, (((Real.sqrt q) ^ (-(d * (k + 1) : ℤ)) * Real.cos (((d * (k + 1) : ℕ) : ℝ) * φ) : ℝ) : ℂ) := by
        intro φ
        have hre_f : (fDensity q prof.D₀ a (φ : ℂ)).re =
            1 - ∑ d ∈ Finset.Icc 1 prof.D₀, (d : ℝ) * a d *
              ∑' k : ℕ, (Real.sqrt q) ^ (-(d * (k + 1) : ℤ)) * Real.cos (((d * (k + 1) : ℕ) : ℝ) * φ) := by
          unfold fDensity
          rw [Complex.sub_re, Complex.one_re, Complex.re_sum]
          congr 1; refine Finset.sum_congr rfl fun d hd => ?_
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hsumm_c : Summable (fun k : ℕ =>
              ((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ))) * Complex.cos ((d : ℂ) * ((k : ℂ) + 1) * (φ : ℂ))) := by
            refine Summable.of_norm_bounded (g := fun k : ℕ => (Real.sqrt q)⁻¹ ^ (k + 1))
              ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hs_gt1)).mul_left _ |>.congr fun k => by rw [← pow_succ'])
              fun k => ?_
            rw [norm_mul, ← Complex.ofReal_zpow, Complex.norm_real,
              Real.norm_of_nonneg (zpow_nonneg hs_pos.le _)]
            have hcos : ‖Complex.cos ((d : ℂ) * ((k : ℂ) + 1) * (φ : ℂ))‖ ≤ 1 := by
              rw [show (d : ℂ) * ((k : ℂ) + 1) * (φ : ℂ) = ((((d * (k + 1) : ℕ) : ℝ) * φ : ℝ) : ℂ) by push_cast; ring,
                ← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
              exact Real.abs_cos_le_one _
            have hpow : (Real.sqrt q) ^ (-(d * (k + 1) : ℤ)) ≤ (Real.sqrt q)⁻¹ ^ (k + 1) := by
              rw [show -(d * (k + 1) : ℤ) = -((d * (k + 1) : ℕ) : ℤ) by push_cast; rfl,
              zpow_neg, zpow_natCast, ← inv_pow]
              exact pow_le_pow_of_le_one (by positivity) (inv_lt_one_of_one_lt₀ hs_gt1).le
                (Nat.le_mul_of_pos_left (k + 1) (by omega))
            exact (mul_le_of_le_one_right (zpow_nonneg hs_pos.le _) hcos).trans hpow
          have hre_tsum := (Complex.reCLM.hasSum hsumm_c.hasSum).tsum_eq
          rw [show (d : ℂ) * (a d : ℂ) = (((d : ℝ) * a d : ℝ) : ℂ) by push_cast; ring,
            Complex.re_ofReal_mul]
          congr 1
          rw [← Complex.reCLM_apply, ← hre_tsum]; refine tsum_congr fun k => ?_
          rw [Complex.reCLM_apply, ← Complex.ofReal_zpow,
            show (d : ℂ) * ((k : ℂ) + 1) * (φ : ℂ) = ((((d * (k + 1) : ℕ) : ℝ) * φ : ℝ) : ℂ) by push_cast; ring,
            ← Complex.ofReal_cos, ← Complex.ofReal_mul, Complex.ofReal_re]
        rw [hre_f, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_sum]
        congr 1; refine Finset.sum_congr rfl fun d hd => ?_
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_natCast]
        congr 1
        have hsumm_r : Summable (fun k : ℕ =>
            (Real.sqrt q) ^ (-(d * (k + 1) : ℤ)) * Real.cos (((d * (k + 1) : ℕ) : ℝ) * φ)) := by
          refine Summable.of_norm_bounded (g := fun k : ℕ => (Real.sqrt q)⁻¹ ^ (k + 1))
            ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hs_gt1)).mul_left _ |>.congr fun k => by rw [← pow_succ'])
            fun k => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (zpow_nonneg hs_pos.le _)]
          have hpow : (Real.sqrt q) ^ (-(d * (k + 1) : ℤ)) ≤ (Real.sqrt q)⁻¹ ^ (k + 1) := by
            rw [show -(d * (k + 1) : ℤ) = -((d * (k + 1) : ℕ) : ℤ) by push_cast; rfl,
              zpow_neg, zpow_natCast, ← inv_pow]
            exact pow_le_pow_of_le_one (by positivity) (inv_lt_one_of_one_lt₀ hs_gt1).le
              (Nat.le_mul_of_pos_left (k + 1) (by omega))
          exact (mul_le_of_le_one_right (zpow_nonneg hs_pos.le _) (Real.abs_cos_le_one _)).trans hpow
        exact (Complex.ofRealCLM.hasSum hsumm_r.hasSum).tsum_eq.symm
      -- Integrate exp(I*(m+1)*φ) * (1 - ∑_d ...)
      have hexp0 : ∫ φ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (((m + 1 : ℕ) : ℝ) * φ : ℝ)) = 0 := by
        have hm_ne : (Complex.I * ((m + 1 : ℕ) : ℂ)) ≠ 0 :=
          mul_ne_zero Complex.I_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
        have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
            HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (((m + 1 : ℕ) : ℝ) * t : ℝ)) / (Complex.I * ((m + 1 : ℕ) : ℂ)))
              (Complex.exp (Complex.I * (((m + 1 : ℕ) : ℝ) * x : ℝ))) x := by
          intro x _
          have h1 : HasDerivAt (fun t : ℝ => Complex.I * (((m + 1 : ℕ) : ℝ) * t : ℝ))
              (Complex.I * ((m + 1 : ℕ) : ℂ)) x := by
            have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
            simpa [mul_assoc] using (h0.const_mul (Complex.I * ((m + 1 : ℕ) : ℂ)))
          have h2 := ((Complex.hasDerivAt_exp _).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x h1
          have h3 := h2.div_const (Complex.I * ((m + 1 : ℕ) : ℂ))
          have hval : (Complex.I * ((m + 1 : ℕ) : ℂ)) * Complex.exp (Complex.I * (((m + 1 : ℕ) : ℝ) * x : ℝ)) /
              (Complex.I * ((m + 1 : ℕ) : ℂ)) = Complex.exp (Complex.I * (((m + 1 : ℕ) : ℝ) * x : ℝ)) :=
            mul_div_cancel_left₀ _ hm_ne
          exact h3.congr_deriv hval
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((Complex.continuous_exp.comp (by fun_prop)).intervalIntegrable _ _)]
        have hper : Complex.exp (Complex.I * (((m + 1 : ℕ) : ℝ) * (2 * Real.pi) : ℝ)) =
            Complex.exp (Complex.I * (((m + 1 : ℕ) : ℝ) * (0 : ℝ) : ℝ)) := by
          push_cast; simp only [mul_zero, Complex.exp_zero]
          have harg : Complex.I * (((m : ℂ) + 1) * (2 * Real.pi)) =
              ((m + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
          rw [harg, Complex.exp_nat_mul_two_pi_mul_I]
        rw [hper, sub_self]
      have hper_d : ∀ d ∈ Finset.Icc 1 prof.D₀,
          ∫ φ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (Complex.I * (((m + 1 : ℕ) : ℝ) * φ : ℝ)) *
              (((d : ℝ) * a d : ℂ) *
                ∑' k : ℕ, (((Real.sqrt q) ^ (-(d * (k + 1) : ℤ)) * Real.cos (((d * (k + 1) : ℕ) : ℝ) * φ) : ℝ) : ℂ)) =
          (Real.pi : ℂ) * ((Real.sqrt q : ℂ) ^ (-((m + 1 : ℕ) : ℤ))) *
            (if d ∣ (m + 1) then ((d : ℝ) * a d : ℂ) else 0) := by
        intro d hd
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hrew : ∀ φ : ℝ,
            Complex.exp (Complex.I * (((m + 1 : ℕ) : ℝ) * φ : ℝ)) *
              (((d : ℝ) * a d : ℂ) *
                ∑' k : ℕ, (((Real.sqrt q) ^ (-(d * (k + 1) : ℤ)) * Real.cos (((d * (k + 1) : ℕ) : ℝ) * φ) : ℝ) : ℂ)) =
            ((d : ℝ) * a d : ℂ) *
              ∑' k : ℕ, ((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ))) *
                (Complex.exp (Complex.I * (((m + 1 : ℕ) : ℝ) * φ : ℝ)) * (Real.cos (((d * (k + 1) : ℕ) : ℝ) * φ) : ℂ)) := by
          intro φ
          rw [← mul_assoc, mul_comm (Complex.exp _) ((d : ℝ) * a d : ℂ), mul_assoc, ← tsum_mul_left]
          congr 1; refine tsum_congr fun k => by push_cast; ring
        simp_rw [hrew]
        rw [intervalIntegral.integral_const_mul]
        -- Dominated convergence for complex tsum over k
        let v : ℕ → ℝ → ℂ := fun k φ =>
          ((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ))) *
            (Complex.exp (Complex.I * (((m + 1 : ℕ) : ℝ) * φ : ℝ)) * (Real.cos (((d * (k + 1) : ℕ) : ℝ) * φ) : ℂ))
        have hv_cont : ∀ k, Continuous (v k) := fun k =>
          continuous_const.mul ((Complex.continuous_exp.comp (by fun_prop)).mul
            (Complex.continuous_ofReal.comp (Real.continuous_cos.comp (by fun_prop))))
        have hv_bound : ∀ k φ, ‖v k φ‖ ≤ (Real.sqrt q)⁻¹ ^ (k + 1) := by
          intro k φ
          simp only [v, norm_mul, ← Complex.ofReal_zpow, Complex.norm_real,
            Real.norm_of_nonneg (zpow_nonneg hs_pos.le _), Real.norm_eq_abs]
          rw [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, one_mul]
          have hpow : (Real.sqrt q) ^ (-(d * (k + 1) : ℤ)) ≤ (Real.sqrt q)⁻¹ ^ (k + 1) := by
            rw [show -(d * (k + 1) : ℤ) = -((d * (k + 1) : ℕ) : ℤ) by push_cast; rfl,
              zpow_neg, zpow_natCast, ← inv_pow]
            exact pow_le_pow_of_le_one (by positivity) (inv_lt_one_of_one_lt₀ hs_gt1).le
              (Nat.le_mul_of_pos_left (k + 1) (by omega))
          exact (mul_le_of_le_one_right (zpow_nonneg hs_pos.le _) (Real.abs_cos_le_one _)).trans hpow
        have hv_summ : Summable (fun k : ℕ => (Real.sqrt q)⁻¹ ^ (k + 1)) :=
          (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hs_gt1)).mul_left _ |>.congr fun k => by rw [← pow_succ']
        have htsum_k : ∫ φ in (0 : ℝ)..(2 * Real.pi), ∑' k : ℕ, v k φ =
            ∑' k : ℕ, ∫ φ in (0 : ℝ)..(2 * Real.pi), v k φ := by
          let F : ℕ → ℝ → ℂ := fun N φ => ∑ k ∈ Finset.range N, v k φ
          have hF_meas : ∀ N, MeasureTheory.AEStronglyMeasurable (F N)
              (MeasureTheory.volume.restrict (Set.uIoc 0 (2 * Real.pi))) := by
            intro N; have hc : Continuous (F N) := by
              unfold F; induction N with
              | zero => simp; exact continuous_const
              | succ j ih => simp only [Finset.sum_range_succ]; exact ih.add (hv_cont j)
            exact hc.aestronglyMeasurable
          have htend := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
            (fun _ => ∑' k : ℕ, (Real.sqrt q)⁻¹ ^ (k + 1))
            (Filter.Eventually.of_forall hF_meas)
            (Filter.Eventually.of_forall fun N => ae_of_all _ fun φ _ =>
              (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => hv_bound k φ).trans
                (hv_summ.sum_le_tsum (Finset.range N) fun _ _ => by positivity)))
            (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => ∑' k : ℕ, (Real.sqrt q)⁻¹ ^ (k + 1))
              MeasureTheory.volume 0 (2 * Real.pi))
            (ae_of_all _ fun φ _ => (Summable.of_norm_bounded hv_summ fun k => hv_bound k φ).hasSum.tendsto_sum_nat)
          have hF_int : ∀ N, ∫ φ in (0 : ℝ)..(2 * Real.pi), F N φ =
              ∑ k ∈ Finset.range N, ∫ φ in (0 : ℝ)..(2 * Real.pi), v k φ := by
            intro N; unfold F; induction N with
            | zero => simp
            | succ j ih =>
              simp only [Finset.sum_range_succ]
              have hc : Continuous (fun φ => ∑ k ∈ Finset.range j, v k φ) := by
                clear ih; induction j with
                | zero => simp; exact continuous_const
                | succ l ihl => simp only [Finset.sum_range_succ]; exact ihl.add (hv_cont l)
              rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) ((hv_cont j).intervalIntegrable _ _), ih]
          simp_rw [hF_int] at htend
          have hsumm_int : Summable (fun k => ∫ φ in (0 : ℝ)..(2 * Real.pi), v k φ) := by
            refine Summable.of_norm_bounded (hv_summ.mul_left (2 * Real.pi)) fun k => ?_
            have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := (Real.sqrt q)⁻¹ ^ (k + 1))
              (a := 0) (b := 2 * Real.pi) (f := v k) (fun φ _ => hv_bound k φ)
            rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h1; linarith
          exact tendsto_nhds_unique htend hsumm_int.hasSum.tendsto_sum_nat
        change ((d : ℝ) * a d : ℂ) * ∫ φ in (0 : ℝ)..(2 * Real.pi), ∑' k : ℕ, v k φ = _
        rw [htsum_k]
        have hterm_k : ∀ k : ℕ, ∫ φ in (0 : ℝ)..(2 * Real.pi), v k φ =
            if d * (k + 1) = m + 1 then (Real.pi : ℂ) * (Real.sqrt q : ℂ) ^ (-((m + 1 : ℕ) : ℤ)) else 0 := by
          intro k
          simp only [v]
          rw [intervalIntegral.integral_const_mul, integral_exp_I_mul_cos (Nat.succ_pos m) (Nat.mul_pos (by omega) (Nat.succ_pos k))]
          by_cases heq : d * (k + 1) = m + 1
          · rw [if_pos heq.symm, if_pos heq]
            have hpow_eq : -(d * (k + 1) : ℤ) = -((m + 1 : ℕ) : ℤ) := by exact_mod_cast congrArg Neg.neg (congrArg Nat.cast heq)
            rw [hpow_eq]; ring
          · rw [if_neg (Ne.symm heq), if_neg heq, mul_zero]
        simp_rw [hterm_k]
        by_cases hdvd : d ∣ (m + 1)
        · rw [if_pos hdvd]
          obtain ⟨k0, hk0⟩ := hdvd
          have hk0_pos : 1 ≤ k0 := by
            by_contra h0; push Not at h0; have : k0 = 0 := by omega
            subst this; simp at hk0
          have hiff : ∀ k : ℕ, d * (k + 1) = m + 1 ↔ k = k0 - 1 := fun k => by
            constructor
            · intro h; have : d * (k + 1) = d * k0 := h.trans hk0
              have := mul_left_cancel₀ (by omega : d ≠ 0) this; omega
            · intro h; rw [h, Nat.sub_add_cancel hk0_pos, hk0]
          simp_rw [hiff]
          rw [tsum_ite_eq]; ring
        · rw [if_neg hdvd, mul_zero]
          have hnone : ∀ k : ℕ, d * (k + 1) ≠ m + 1 := fun k h => hdvd ⟨k + 1, h.symm⟩
          simp [hnone]
      have hrew_all : ∀ φ : ℝ,
          Complex.exp (Complex.I * (((m + 1 : ℕ) : ℝ) * φ : ℝ)) * ((fDensity q prof.D₀ a (φ : ℂ)).re : ℂ) =
          Complex.exp (Complex.I * (((m + 1 : ℕ) : ℝ) * φ : ℝ)) -
          ∑ d ∈ Finset.Icc 1 prof.D₀, Complex.exp (Complex.I * (((m + 1 : ℕ) : ℝ) * φ : ℝ)) *
            (((d : ℝ) * a d : ℂ) *
              ∑' k : ℕ, (((Real.sqrt q) ^ (-(d * (k + 1) : ℤ)) * Real.cos (((d * (k + 1) : ℕ) : ℝ) * φ) : ℝ) : ℂ)) := by
        intro φ; rw [hf_re φ, mul_sub, mul_one, Finset.mul_sum]
      simp_rw [hrew_all]
      have hint_d : ∀ d ∈ Finset.Icc 1 prof.D₀, IntervalIntegrable
          (fun φ : ℝ => Complex.exp (Complex.I * (((m + 1 : ℕ) : ℝ) * φ : ℝ)) *
            (((d : ℝ) * a d : ℂ) *
              ∑' k : ℕ, (((Real.sqrt q) ^ (-(d * (k + 1) : ℤ)) * Real.cos (((d * (k + 1) : ℕ) : ℝ) * φ) : ℝ) : ℂ)))
          MeasureTheory.volume 0 (2 * Real.pi) := by
        intro d hd
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hcont_tsum : Continuous (fun φ : ℝ =>
            ∑' k : ℕ, (((Real.sqrt q) ^ (-(d * (k + 1) : ℤ)) * Real.cos (((d * (k + 1) : ℕ) : ℝ) * φ) : ℝ) : ℂ)) := by
          refine continuous_tsum (fun k => Complex.continuous_ofReal.comp (by fun_prop))
            ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hs_gt1)).mul_left _ |>.congr fun k => by rw [← pow_succ'])
            fun k φ => ?_
          rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (zpow_nonneg hs_pos.le _)]
          have hpow : (Real.sqrt q) ^ (-(d * (k + 1) : ℤ)) ≤ (Real.sqrt q)⁻¹ ^ (k + 1) := by
            rw [show -(d * (k + 1) : ℤ) = -((d * (k + 1) : ℕ) : ℤ) by push_cast; rfl,
              zpow_neg, zpow_natCast, ← inv_pow]
            exact pow_le_pow_of_le_one (by positivity) (inv_lt_one_of_one_lt₀ hs_gt1).le
              (Nat.le_mul_of_pos_left (k + 1) (by omega))
          exact (mul_le_of_le_one_right (zpow_nonneg hs_pos.le _) (Real.abs_cos_le_one _)).trans hpow
        exact ((Complex.continuous_exp.comp (by fun_prop)).mul (continuous_const.mul hcont_tsum)).intervalIntegrable _ _
      have hsum_out : ∀ s : Finset ℕ, (∀ d ∈ s, IntervalIntegrable
          (fun φ : ℝ => Complex.exp (Complex.I * (((m + 1 : ℕ) : ℝ) * φ : ℝ)) *
            (((d : ℝ) * a d : ℂ) *
              ∑' k : ℕ, (((Real.sqrt q) ^ (-(d * (k + 1) : ℤ)) * Real.cos (((d * (k + 1) : ℕ) : ℝ) * φ) : ℝ) : ℂ)))
          MeasureTheory.volume 0 (2 * Real.pi)) →
          IntervalIntegrable (fun φ : ℝ => ∑ d ∈ s, Complex.exp (Complex.I * (((m + 1 : ℕ) : ℝ) * φ : ℝ)) *
            (((d : ℝ) * a d : ℂ) *
              ∑' k : ℕ, (((Real.sqrt q) ^ (-(d * (k + 1) : ℤ)) * Real.cos (((d * (k + 1) : ℕ) : ℝ) * φ) : ℝ) : ℂ)))
            MeasureTheory.volume 0 (2 * Real.pi) ∧
          ∫ φ in (0 : ℝ)..(2 * Real.pi), ∑ d ∈ s, Complex.exp (Complex.I * (((m + 1 : ℕ) : ℝ) * φ : ℝ)) *
            (((d : ℝ) * a d : ℂ) *
              ∑' k : ℕ, (((Real.sqrt q) ^ (-(d * (k + 1) : ℤ)) * Real.cos (((d * (k + 1) : ℕ) : ℝ) * φ) : ℝ) : ℂ)) =
          ∑ d ∈ s, ∫ φ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (((m + 1 : ℕ) : ℝ) * φ : ℝ)) *
            (((d : ℝ) * a d : ℂ) *
              ∑' k : ℕ, (((Real.sqrt q) ^ (-(d * (k + 1) : ℤ)) * Real.cos (((d * (k + 1) : ℕ) : ℝ) * φ) : ℝ) : ℂ)) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert d t hdt ih =>
          intro ht
          have ⟨ht_int, ht_eq⟩ := ih fun x hx => ht x (Finset.mem_insert_of_mem hx)
          have hd_int := ht d (Finset.mem_insert_self d t)
          have hrew_ins : (fun φ : ℝ => ∑ x ∈ insert d t, Complex.exp (Complex.I * (((m + 1 : ℕ) : ℝ) * φ : ℝ)) *
              (((x : ℝ) * a x : ℂ) *
                ∑' k : ℕ, (((Real.sqrt q) ^ (-(x * (k + 1) : ℤ)) * Real.cos (((x * (k + 1) : ℕ) : ℝ) * φ) : ℝ) : ℂ))) =
              (fun φ : ℝ => Complex.exp (Complex.I * (((m + 1 : ℕ) : ℝ) * φ : ℝ)) *
                (((d : ℝ) * a d : ℂ) *
                  ∑' k : ℕ, (((Real.sqrt q) ^ (-(d * (k + 1) : ℤ)) * Real.cos (((d * (k + 1) : ℕ) : ℝ) * φ) : ℝ) : ℂ)) +
                ∑ x ∈ t, Complex.exp (Complex.I * (((m + 1 : ℕ) : ℝ) * φ : ℝ)) *
                (((x : ℝ) * a x : ℂ) *
                  ∑' k : ℕ, (((Real.sqrt q) ^ (-(x * (k + 1) : ℤ)) * Real.cos (((x * (k + 1) : ℕ) : ℝ) * φ) : ℝ) : ℂ))) := by
            ext φ; exact Finset.sum_insert hdt
          rw [hrew_ins, Finset.sum_insert hdt]
          exact ⟨hd_int.add ht_int, by rw [intervalIntegral.integral_add hd_int ht_int, ht_eq]⟩
      have ⟨hint_all, hsum_eq⟩ := hsum_out (Finset.Icc 1 prof.D₀) hint_d
      have hexp_int : IntervalIntegrable
          (fun φ : ℝ => Complex.exp (Complex.I * (((m + 1 : ℕ) : ℝ) * φ : ℝ)))
          MeasureTheory.volume 0 (2 * Real.pi) :=
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub hexp_int hint_all, hexp0, zero_sub, hsum_eq,
        Finset.sum_congr rfl fun d hd => hper_d d hd, ← Finset.mul_sum]; ring
    -- Plug hcoeff_m back into the tsum over m and re-sum by d ∈ Icc 1 D₀
    have hterm_m : ∀ m : ℕ, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (((Real.sqrt q : ℂ) * z) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) *
          (Complex.exp (Complex.I * (((m + 1 : ℕ) : ℝ) * φ : ℝ)) * ((fDensity q prof.D₀ a (φ : ℂ)).re : ℂ)) =
        -(Real.pi : ℂ) * ∑ d ∈ Finset.Icc 1 prof.D₀,
          if d ∣ (m + 1) then ((d : ℝ) * a d : ℂ) * (z ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) else 0 := by
      intro m
      rw [intervalIntegral.integral_const_mul, hcoeff_m m]
      have hsne : (Real.sqrt q : ℂ) ≠ 0 := by exact_mod_cast hs_pos.ne'
      have hcancel : ((Real.sqrt q : ℂ) * z) ^ (m + 1) * (Real.sqrt q : ℂ) ^ (-((m + 1 : ℕ) : ℤ)) =
          z ^ (m + 1) := by
        rw [mul_pow, zpow_neg, zpow_natCast]; field_simp [hsne]
      rw [show (((Real.sqrt q : ℂ) * z) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) *
            (-(Real.pi : ℂ) * (Real.sqrt q : ℂ) ^ (-((m + 1 : ℕ) : ℤ)) *
              ∑ d ∈ Finset.Icc 1 prof.D₀, if d ∣ (m + 1) then ((d : ℝ) * a d : ℂ) else 0) =
          -(Real.pi : ℂ) * ((((Real.sqrt q : ℂ) * z) ^ (m + 1) * (Real.sqrt q : ℂ) ^ (-((m + 1 : ℕ) : ℤ))) /
            ((m + 1 : ℕ) : ℂ) *
            ∑ d ∈ Finset.Icc 1 prof.D₀, if d ∣ (m + 1) then ((d : ℝ) * a d : ℂ) else 0) by ring,
        hcancel, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs <;> ring
    simp_rw [hterm_m]
    rw [tsum_mul_left]
    have hzn_lt1 : ‖z‖ < 1 := lt_of_le_of_lt hzn (lt_trans (r0Disk_lt_half hq prof) (by norm_num))
    have hsumm_d : ∀ d ∈ Finset.Icc 1 prof.D₀,
        Summable (fun m : ℕ => if d ∣ (m + 1) then ((d : ℝ) * a d : ℂ) * (z ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) else 0) := by
      intro d _
      refine Summable.of_norm_bounded (g := fun m : ℕ => ((d : ℝ) * |a d|) * ‖z‖ ^ (m + 1))
        (((summable_geometric_of_lt_one (norm_nonneg z) hzn_lt1).mul_left _ |>.congr fun m => by rw [← pow_succ']).mul_left _)
        fun m => ?_
      split_ifs
      · rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast,
          show ((d : ℝ) * a d : ℂ) = (((d : ℝ) * a d : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
        have h1 : ‖z‖ ^ (m + 1) / ((m + 1 : ℕ) : ℝ) ≤ ‖z‖ ^ (m + 1) :=
          div_le_self (pow_nonneg (norm_nonneg _) _) (by exact_mod_cast Nat.succ_pos m)
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      · rw [norm_zero]; positivity
    rw [Summable.tsum_finsetSum hsumm_d]
    have hsum_d_val : ∀ d ∈ Finset.Icc 1 prof.D₀,
        ∑' m : ℕ, (if d ∣ (m + 1) then ((d : ℝ) * a d : ℂ) * (z ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) else 0) =
        -(a d : ℂ) * Complex.log (1 - z ^ d) := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hzd_lt1 : ‖z ^ d‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hzn_lt1 (by omega)
      have hlog_d := (Complex.hasSum_taylorSeries_neg_log' hzd_lt1).tsum_eq
      -- Reindex m + 1 = d * (k + 1) via partial sums over range (d * N)
      have hreindex : ∑' m : ℕ, (if d ∣ (m + 1) then ((d : ℝ) * a d : ℂ) * (z ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) else 0) =
          ∑' k : ℕ, (a d : ℂ) * ((z ^ d) ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) := by
        have hpart : ∀ N : ℕ,
            ∑ m ∈ Finset.range (d * N),
              (if d ∣ (m + 1) then ((d : ℝ) * a d : ℂ) * (z ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) else 0) =
            ∑ k ∈ Finset.range N, (a d : ℂ) * ((z ^ d) ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) := by
          intro N
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun m _ => (m + 1) / d - 1) ?_ ?_ ?_ ?_
          · intro m hm
            simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
            obtain ⟨r, hr⟩ := hm.2
            have hr1 : 1 ≤ r := by
              by_contra h0; push Not at h0; have : r = 0 := by omega
              subst this; simp at hr
            have hdiv : (m + 1) / d = r := by rw [hr, Nat.mul_div_cancel_left r (by omega)]
            rw [hdiv]
            have hlt : d * r < d * N + 1 := by omega
            have hle : r ≤ N := by
              by_contra hgt; push Not at hgt
              have : d * (N + 1) ≤ d * r := Nat.mul_le_mul_left d hgt
              nlinarith
            omega
          · intro m1 hm1 m2 hm2 heq
            simp only [Finset.mem_filter, Finset.mem_range] at hm1 hm2
            obtain ⟨r1, hr1⟩ := hm1.2; obtain ⟨r2, hr2⟩ := hm2.2
            have hr1' : 1 ≤ r1 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hr1; omega
            have hr2' : 1 ≤ r2 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hr2; omega
            have hd1' : (m1 + 1) / d = r1 := by rw [hr1, Nat.mul_div_cancel_left r1 (by omega)]
            have hd2' : (m2 + 1) / d = r2 := by rw [hr2, Nat.mul_div_cancel_left r2 (by omega)]
            rw [hd1', hd2'] at heq
            have hr_eq : r1 = r2 := by omega
            subst hr_eq; omega
          · intro k hk
            simp only [Finset.mem_range] at hk
            refine ⟨d * (k + 1) - 1, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_range]
              have hpos : 1 ≤ d * (k + 1) := Nat.mul_pos (by omega) (Nat.succ_pos k)
              have hle : d * (k + 1) ≤ d * N := Nat.mul_le_mul_left d hk
              exact ⟨by omega, by rw [Nat.sub_add_cancel hpos]; exact ⟨k + 1, rfl⟩⟩
            · have hpos : 1 ≤ d * (k + 1) := Nat.mul_pos (by omega) (Nat.succ_pos k)
              rw [Nat.sub_add_cancel hpos, Nat.mul_div_cancel_left (k + 1) (by omega)]; omega
          · intro m hm
            simp only [Finset.mem_filter, Finset.mem_range] at hm
            obtain ⟨r, hr⟩ := hm.2
            have hr1 : 1 ≤ r := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hr; omega
            have hdiv : (m + 1) / d = r := by rw [hr, Nat.mul_div_cancel_left r (by omega)]
            rw [hdiv, Nat.sub_add_cancel hr1, hr, pow_mul, Nat.cast_mul]
            have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hr_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            push_cast; field_simp [hd_ne, hr_ne]
        have hsub : Filter.Tendsto (fun N : ℕ => d * N) Filter.atTop Filter.atTop := by
          rw [Filter.tendsto_atTop_atTop]
          intro b; exact ⟨b, fun n hn => by nlinarith⟩
        have ht1 := ((hsumm_d d hd).hasSum.tendsto_sum_nat).comp hsub
        have hsumm_rhs : Summable (fun k : ℕ => (a d : ℂ) * ((z ^ d) ^ (k + 1) / ((k + 1 : ℕ) : ℂ))) := by
          have hs := (Complex.hasSum_taylorSeries_neg_log' hzd_lt1).summable.mul_left (a d : ℂ)
          exact hs.congr fun k => by simp [Nat.cast_add, Nat.cast_one]
        have ht2 := hsumm_rhs.hasSum.tendsto_sum_nat
        have heq_fn : (fun N : ℕ => ∑ m ∈ Finset.range (d * N),
              (if d ∣ (m + 1) then ((d : ℝ) * a d : ℂ) * (z ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) else 0)) =
            (fun N : ℕ => ∑ k ∈ Finset.range N, (a d : ℂ) * ((z ^ d) ^ (k + 1) / ((k + 1 : ℕ) : ℂ))) :=
          funext hpart
        change Filter.Tendsto (fun N : ℕ => ∑ m ∈ Finset.range (d * N), _) Filter.atTop _ at ht1
        rw [heq_fn] at ht1
        exact tendsto_nhds_unique ht1 ht2
      have hlog_d' : ∑' k : ℕ, (z ^ d) ^ (k + 1) / ((k + 1 : ℕ) : ℂ) = -Complex.log (1 - z ^ d) := by
        simpa [Nat.cast_add, Nat.cast_one] using hlog_d
      rw [hreindex, tsum_mul_left, hlog_d']; ring
    rw [Finset.sum_congr rfl hsum_d_val]
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    field_simp [hpi_ne]
  -- Fourier inversion on AddCircle (2π) to express ∑_{j=0}^{2h-1} g(u_j) - 2h c_0
  haveI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hper_real : Function.Periodic (fun x : ℝ => g (x : ℂ)) (2 * Real.pi) := by
    intro x
    have hx : (x : ℂ) ∈ closedStrip (rhoStrip q prof) := by
      change |(x : ℂ).im| ≤ rhoStrip q prof; simp [hρ_pos.le]
    simpa [Complex.ofReal_add, Complex.ofReal_mul] using hg_per (x : ℂ) hx
  have hcont_real : Continuous (fun x : ℝ => g (x : ℂ)) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hg_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn fun y _ => by
        change |(y : ℂ).im| ≤ rhoStrip q prof; simp [hρ_pos.le]).continuousAt Filter.univ_mem
  let g_circ : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨hper_real.lift, hcont_real.quotient_lift _⟩
  have hg_circ_apply : ∀ x : ℝ, g_circ (x : AddCircle (2 * Real.pi)) = g (x : ℂ) := fun x =>
    Function.Periodic.lift_coe hper_real x
  have hfc_eq : ∀ n : ℤ, fourierCoeff g_circ n = c n := by
    intro n
    rw [fourierCoeff_eq_intervalIntegral _ n 0, zero_add]
    simp only [c, Complex.real_smul, one_div]
    rw [show (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = (2 * (Real.pi : ℂ))⁻¹ by push_cast; rfl]
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [hg_circ_apply x, fourier_coe_apply]
    simp only [smul_eq_mul]
    have harg : 2 * Real.pi * Complex.I * (-n : ℤ) * x / ((2 * Real.pi : ℝ) : ℂ) = -(Complex.I * (n : ℂ) * (x : ℂ)) := by
      have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
      push_cast; field_simp [h2pi]
    rw [harg, mul_comm]
  have hc_summ : Summable (fourierCoeff g_circ) := by
    refine Summable.of_norm_bounded (g := fun n : ℤ => Real.log 2 * Real.exp (-(rhoStrip q prof * |(n : ℝ)|))) ?_
      (fun n => by rw [hfc_eq n]; exact hc_bound n)
    have hgeom : Summable (fun k : ℕ => Real.log 2 * Real.exp (-(rhoStrip q prof)) ^ k) :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))).mul_left (Real.log 2)
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · refine hgeom.congr fun k => ?_
      rw [← Real.exp_nat_mul]; congr 2; simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]; ring
    · refine hgeom.congr fun k => ?_
      rw [← Real.exp_nat_mul]; congr 2; simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]; ring
  have hg_fourier : ∀ x : ℝ, HasSum (fun n : ℤ => c n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) (g (x : ℂ)) := by
    intro x
    have hs := has_pointwise_sum_fourier_series_of_summable hc_summ (x : AddCircle (2 * Real.pi))
    rw [hg_circ_apply x] at hs
    refine hs.congr_fun fun n => ?_
    rw [hfc_eq n, fourier_coe_apply, smul_eq_mul]
    congr 2
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
    push_cast; field_simp [h2pi]
  -- Sum over j ∈ Finset.range (2 * h)
  have hsum_g : HasSum (fun n : ℤ => c n * ∑ j ∈ Finset.range (2 * h), Complex.exp (Complex.I * (n : ℂ) * (uNode h j : ℂ)))
      (∑ j ∈ Finset.range (2 * h), g (uNode h j : ℂ)) := by
    have h := hasSum_sum fun j (_ : j ∈ Finset.range (2 * h)) => hg_fourier (uNode h j)
    refine h.congr_fun fun n => ?_
    rw [Finset.mul_sum]
  -- Bound ‖(∑ g(u_j)) - 2h c_0‖ ≤ C_0 e^{-ρ h}
  have hlog_diff_bound : ‖(∑ j ∈ Finset.range (2 * h), g (uNode h j : ℂ)) - (2 * (h : ℂ)) * c 0‖ ≤
      C0Const q prof * Real.exp (-(etaConst q prof * (h : ℝ))) := by
    have h0_term : c 0 * ∑ j ∈ Finset.range (2 * h), Complex.exp (Complex.I * (0 : ℂ) * (uNode h j : ℂ)) =
        (2 * (h : ℂ)) * c 0 := by simp [mul_comm]
    have hsub_sum : HasSum (fun n : ℤ => if n = 0 then (0 : ℂ) else
        c n * ∑ j ∈ Finset.range (2 * h), Complex.exp (Complex.I * (n : ℂ) * (uNode h j : ℂ)))
        ((∑ j ∈ Finset.range (2 * h), g (uNode h j : ℂ)) - (2 * (h : ℂ)) * c 0) := by
      have hsing : HasSum (fun n : ℤ => if n = 0 then (2 * (h : ℂ)) * c 0 else 0) ((2 * (h : ℂ)) * c 0) :=
        hasSum_ite_eq 0 _
      have hdiff := hsum_g.sub hsing
      refine hdiff.congr_fun fun n => ?_
      by_cases hn : n = 0
      · subst hn; simp only [Int.cast_zero, ↓reduceIte]; rw [h0_term, sub_self]
      · rw [if_neg hn, if_neg hn, sub_zero]
    -- Bound norm by 4 (log 2) h e^{-2ρh} / (1 - e^{-2ρh})
    have htail_pos : HasSum (fun m : ℕ => (4 * Real.log 2 * (h : ℝ)) * Real.exp (-(2 * rhoStrip q prof * (h : ℝ))) ^ (m + 1))
        (4 * Real.log 2 * (h : ℝ) * Real.exp (-(2 * rhoStrip q prof * (h : ℝ))) /
          (1 - Real.exp (-(2 * rhoStrip q prof * (h : ℝ))))) := by
      set r : ℝ := Real.exp (-(2 * rhoStrip q prof * (h : ℝ)))
      have hr0 : 0 ≤ r := (Real.exp_pos _).le
      have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [hρ_pos, show (0 : ℝ) < (h : ℝ) by positivity])
      have hg := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (4 * Real.log 2 * (h : ℝ) * r)
      have hg' : HasSum (fun m : ℕ => (4 * Real.log 2 * (h : ℝ)) * r ^ (m + 1))
          (4 * Real.log 2 * (h : ℝ) * r * (1 - r)⁻¹) :=
        hg.congr_fun fun m => by rw [pow_succ]; ring
      simpa [div_eq_mul_inv] using hg'
    -- Bound each nonzero multiple n = 2 h m
    have hnorm_le : ‖(∑ j ∈ Finset.range (2 * h), g (uNode h j : ℂ)) - (2 * (h : ℂ)) * c 0‖ ≤
        4 * Real.log 2 * (h : ℝ) * Real.exp (-(2 * rhoStrip q prof * (h : ℝ))) /
          (1 - Real.exp (-(2 * rhoStrip q prof * (h : ℝ)))) := by
      rw [← hsub_sum.tsum_eq]
      have hrew : ∀ n : ℤ,
          (if n = 0 then (0 : ℂ) else
            c n * ∑ j ∈ Finset.range (2 * h), Complex.exp (Complex.I * (n : ℂ) * (uNode h j : ℂ))) =
          if n ≠ 0 ∧ (2 * (h : ℤ)) ∣ n then
            c n * ((2 * (h : ℂ)) * (-1 : ℂ) ^ (n / (2 * (h : ℤ))))
          else 0 := by
        intro n
        rw [sum_exp_I_mul_uNode hh n]
        by_cases hn0 : n = 0
        · subst hn0; simp
        · by_cases hd : (2 * (h : ℤ)) ∣ n
          · simp [hn0, hd]
          · simp [hn0, hd]
      simp_rw [hrew]
      have hbound_n : ∀ n : ℤ,
          ‖if n ≠ 0 ∧ (2 * (h : ℤ)) ∣ n then
            c n * ((2 * (h : ℂ)) * (-1 : ℂ) ^ (n / (2 * (h : ℤ)))) else 0‖ ≤
          if n ≠ 0 ∧ (2 * (h : ℤ)) ∣ n then
            (2 * Real.log 2 * (h : ℝ)) * Real.exp (-(rhoStrip q prof * |(n : ℝ)|)) else 0 := by
        intro n
        split_ifs
        · have hfac_norm : ‖(2 * (h : ℂ)) * (-1 : ℂ) ^ (n / (2 * (h : ℤ)))‖ = 2 * (h : ℝ) := by
            rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, mul_one,
              norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
          rw [norm_mul, hfac_norm]
          calc ‖c n‖ * (2 * (h : ℝ))
              ≤ (Real.log 2 * Real.exp (-(rhoStrip q prof * |(n : ℝ)|))) * (2 * (h : ℝ)) :=
                mul_le_mul_of_nonneg_right (hc_bound n) (by positivity)
            _ = 2 * Real.log 2 * (h : ℝ) * Real.exp (-(rhoStrip q prof * |(n : ℝ)|)) := by ring
        · simp
      have hsumm_rhs : Summable (fun n : ℤ => if n ≠ 0 ∧ (2 * (h : ℤ)) ∣ n then
          (2 * Real.log 2 * (h : ℝ)) * Real.exp (-(rhoStrip q prof * |(n : ℝ)|)) else 0) := by
        have hdom : Summable (fun n : ℤ => (2 * Real.log 2 * (h : ℝ)) * Real.exp (-(rhoStrip q prof * |(n : ℝ)|))) := by
          have hgeom : Summable (fun k : ℕ => (2 * Real.log 2 * (h : ℝ)) * Real.exp (-(rhoStrip q prof)) ^ k) :=
            (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _
          rw [summable_int_iff_summable_nat_and_neg]
          exact ⟨hgeom.congr fun k => by rw [← Real.exp_nat_mul]; congr 2; simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]; ring,
            hgeom.congr fun k => by rw [← Real.exp_nat_mul]; congr 2; simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]; ring⟩
        exact Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
          (fun n => by split_ifs; exact le_rfl; positivity) hdom
      have htsum_rhs : ∑' n : ℤ, (if n ≠ 0 ∧ (2 * (h : ℤ)) ∣ n then
          (2 * Real.log 2 * (h : ℝ)) * Real.exp (-(rhoStrip q prof * |(n : ℝ)|)) else 0) =
          4 * Real.log 2 * (h : ℝ) * Real.exp (-(2 * rhoStrip q prof * (h : ℝ))) /
            (1 - Real.exp (-(2 * rhoStrip q prof * (h : ℝ)))) := by
        rw [tsum_int_eq_zero_add_tsum_pnat hsumm_rhs]
        simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add]
        have hsym : ∀ k : ℕ+, (if ((k : ℤ) ≠ 0 ∧ (2 * (h : ℤ)) ∣ (k : ℤ)) then
              (2 * Real.log 2 * (h : ℝ)) * Real.exp (-(rhoStrip q prof * |((k : ℤ) : ℝ)|)) else 0) +
            (if ((-(k : ℤ)) ≠ 0 ∧ (2 * (h : ℤ)) ∣ -(k : ℤ)) then
              (2 * Real.log 2 * (h : ℝ)) * Real.exp (-(rhoStrip q prof * |((-(k : ℤ)) : ℝ)|)) else 0) =
            if (2 * h) ∣ (k : ℕ) then
              (4 * Real.log 2 * (h : ℝ)) * Real.exp (-(rhoStrip q prof * ((k : ℕ) : ℝ))) else 0 := by
          intro k
          have hk0 : (k : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr k.ne_zero
          have hnk0 : -(k : ℤ) ≠ 0 := neg_ne_zero.mpr hk0
          have hdvd_iff : (2 * (h : ℤ)) ∣ (k : ℤ) ↔ (2 * h) ∣ (k : ℕ) := by
            rw [← Int.natCast_dvd_natCast]; push_cast; rfl
          have hdvd_neg : (2 * (h : ℤ)) ∣ -(k : ℤ) ↔ (2 * h) ∣ (k : ℕ) := by
            rw [dvd_neg, hdvd_iff]
          have habs_k : |(((k : ℕ) : ℤ) : ℝ)| = ((k : ℕ) : ℝ) := by
            rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (k : ℕ))]
          have habs_nk : |((-(k : ℤ)) : ℝ)| = ((k : ℕ) : ℝ) := by
            rw [abs_neg, habs_k]
          simp only [hk0, hnk0, ne_eq, not_false_eq_true, true_and, hdvd_iff, hdvd_neg, habs_k, habs_nk]
          split_ifs <;> ring
        have hsumm_p1 : Summable (fun k : ℕ+ => if ((k : ℤ) ≠ 0 ∧ (2 * (h : ℤ)) ∣ (k : ℤ)) then
            (2 * Real.log 2 * (h : ℝ)) * Real.exp (-(rhoStrip q prof * |((k : ℤ) : ℝ)|)) else 0) :=
          hsumm_rhs.comp_injective (fun a b hab => PNat.eq (Int.ofNat.inj hab))
        have hsumm_p2 : Summable (fun k : ℕ+ => if ((-(k : ℤ)) ≠ 0 ∧ (2 * (h : ℤ)) ∣ -(k : ℤ)) then
            (2 * Real.log 2 * (h : ℝ)) * Real.exp (-(rhoStrip q prof * |((-(k : ℤ)) : ℝ)|)) else 0) :=
          hsumm_rhs.comp_injective (fun a b hab => PNat.eq (Int.ofNat.inj (neg_inj.mp hab)))
        simp only [← ne_eq, Int.cast_neg]
        rw [← hsumm_p1.tsum_add hsumm_p2]
        have htsum_eq_nat : ∑' k : ℕ+,
            ((if ((k : ℤ) ≠ 0 ∧ (2 * (h : ℤ)) ∣ (k : ℤ)) then
                (2 * Real.log 2 * (h : ℝ)) * Real.exp (-(rhoStrip q prof * |((k : ℤ) : ℝ)|)) else 0) +
              (if ((-(k : ℤ)) ≠ 0 ∧ (2 * (h : ℤ)) ∣ -(k : ℤ)) then
                (2 * Real.log 2 * (h : ℝ)) * Real.exp (-(rhoStrip q prof * |((-(k : ℤ)) : ℝ)|)) else 0)) =
            ∑' n : ℕ, if (2 * h) ∣ (n + 1) then
              (4 * Real.log 2 * (h : ℝ)) * Real.exp (-(rhoStrip q prof * ((n + 1 : ℕ) : ℝ))) else 0 := by
          rw [tsum_congr hsym]
          exact Equiv.tsum_eq (Equiv.pnatEquivNat.symm) (fun k : ℕ+ =>
            if (2 * h) ∣ (k : ℕ) then
              (4 * Real.log 2 * (h : ℝ)) * Real.exp (-(rhoStrip q prof * ((k : ℕ) : ℝ))) else 0) |>.symm
        rw [htsum_eq_nat, ← htail_pos.tsum_eq]
        -- Reindex n + 1 = (2 * h) * (m + 1) via partial sums over range (2 * h * N)
        have hsumm_nat : Summable (fun n : ℕ => if (2 * h) ∣ (n + 1) then
            (4 * Real.log 2 * (h : ℝ)) * Real.exp (-(rhoStrip q prof * ((n + 1 : ℕ) : ℝ))) else 0) := by
          have h1 := (summable_int_iff_summable_nat_and_neg.mp hsumm_rhs).1
          have hdom : Summable (fun n : ℕ => (4 * Real.log 2 * (h : ℝ)) * Real.exp (-(rhoStrip q prof)) ^ (n + 1)) :=
            ((summable_geometric_of_lt_one (r := Real.exp (-(rhoStrip q prof)))
              (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith [hρ_pos]))).mul_left
              (Real.exp (-(rhoStrip q prof))) |>.congr fun n => by rw [← pow_succ']).mul_left _
          refine Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun n => ?_) hdom
          split_ifs
          · rw [← Real.exp_nat_mul]; apply le_of_eq; congr 2; ring
          · positivity
        have hpart : ∀ N : ℕ,
            ∑ n ∈ Finset.range (2 * h * N),
              (if (2 * h) ∣ (n + 1) then
                (4 * Real.log 2 * (h : ℝ)) * Real.exp (-(rhoStrip q prof * ((n + 1 : ℕ) : ℝ))) else 0) =
            ∑ m ∈ Finset.range N,
              (4 * Real.log 2 * (h : ℝ)) * Real.exp (-(2 * rhoStrip q prof * (h : ℝ))) ^ (m + 1) := by
          intro N
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun n _ => (n + 1) / (2 * h) - 1) ?_ ?_ ?_ ?_
          · intro n hn
            simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
            obtain ⟨r, hr⟩ := hn.2
            have hr1 : 1 ≤ r := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hr; omega
            have hdiv : (n + 1) / (2 * h) = r := by rw [hr, Nat.mul_div_cancel_left r (by omega)]
            rw [hdiv]
            have hle : r ≤ N := by
              by_contra hgt; push Not at hgt
              have : 2 * h * (N + 1) ≤ 2 * h * r := Nat.mul_le_mul_left (2 * h) hgt
              nlinarith
            omega
          · intro n1 hn1 n2 hn2 heq
            simp only [Finset.mem_filter, Finset.mem_range] at hn1 hn2
            obtain ⟨r1, hr1⟩ := hn1.2; obtain ⟨r2, hr2⟩ := hn2.2
            have hr1' : 1 ≤ r1 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hr1; omega
            have hr2' : 1 ≤ r2 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hr2; omega
            have hd1' : (n1 + 1) / (2 * h) = r1 := by rw [hr1, Nat.mul_div_cancel_left r1 (by omega)]
            have hd2' : (n2 + 1) / (2 * h) = r2 := by rw [hr2, Nat.mul_div_cancel_left r2 (by omega)]
            rw [hd1', hd2'] at heq
            have hr_eq : r1 = r2 := by omega
            subst hr_eq; omega
          · intro m hm
            simp only [Finset.mem_range] at hm
            refine ⟨2 * h * (m + 1) - 1, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_range]
              have hpos : 1 ≤ 2 * h * (m + 1) := Nat.mul_pos (by omega) (Nat.succ_pos m)
              have hle : 2 * h * (m + 1) ≤ 2 * h * N := Nat.mul_le_mul_left (2 * h) hm
              exact ⟨by omega, by rw [Nat.sub_add_cancel hpos]; exact ⟨m + 1, rfl⟩⟩
            · have hpos : 1 ≤ 2 * h * (m + 1) := Nat.mul_pos (by omega) (Nat.succ_pos m)
              rw [Nat.sub_add_cancel hpos, Nat.mul_div_cancel_left (m + 1) (by omega)]; omega
          · intro n hn
            simp only [Finset.mem_filter, Finset.mem_range] at hn
            obtain ⟨r, hr⟩ := hn.2
            have hr1 : 1 ≤ r := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hr; omega
            have hdiv : (n + 1) / (2 * h) = r := by rw [hr, Nat.mul_div_cancel_left r (by omega)]
            rw [hdiv, Nat.sub_add_cancel hr1, hr, ← Real.exp_nat_mul]
            congr 2; push_cast; ring
        have hsub : Filter.Tendsto (fun N : ℕ => 2 * h * N) Filter.atTop Filter.atTop := by
          rw [Filter.tendsto_atTop_atTop]
          intro b; exact ⟨b, fun n hn => by nlinarith⟩
        have ht1 := (hsumm_nat.hasSum.tendsto_sum_nat).comp hsub
        have ht2 := htail_pos.summable.hasSum.tendsto_sum_nat
        have heq_fn : (fun N : ℕ => ∑ n ∈ Finset.range (2 * h * N),
              (if (2 * h) ∣ (n + 1) then
                (4 * Real.log 2 * (h : ℝ)) * Real.exp (-(rhoStrip q prof * ((n + 1 : ℕ) : ℝ))) else 0)) =
            (fun N : ℕ => ∑ m ∈ Finset.range N,
              (4 * Real.log 2 * (h : ℝ)) * Real.exp (-(2 * rhoStrip q prof * (h : ℝ))) ^ (m + 1)) :=
          funext hpart
        change Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (2 * h * N), _) Filter.atTop _ at ht1
        rw [heq_fn] at ht1
        exact tendsto_nhds_unique ht1 ht2
      calc ‖∑' n : ℤ, if n ≠ 0 ∧ (2 * (h : ℤ)) ∣ n then
              c n * ((2 * (h : ℂ)) * (-1 : ℂ) ^ (n / (2 * (h : ℤ)))) else 0‖
          ≤ ∑' n : ℤ, ‖if n ≠ 0 ∧ (2 * (h : ℤ)) ∣ n then
              c n * ((2 * (h : ℂ)) * (-1 : ℂ) ^ (n / (2 * (h : ℤ)))) else 0‖ :=
            norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound_n hsumm_rhs)
        _ ≤ ∑' n : ℤ, (if n ≠ 0 ∧ (2 * (h : ℤ)) ∣ n then
              (2 * Real.log 2 * (h : ℝ)) * Real.exp (-(rhoStrip q prof * |(n : ℝ)|)) else 0) :=
            (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound_n hsumm_rhs).tsum_le_tsum hbound_n hsumm_rhs
        _ = 4 * Real.log 2 * (h : ℝ) * Real.exp (-(2 * rhoStrip q prof * (h : ℝ))) /
              (1 - Real.exp (-(2 * rhoStrip q prof * (h : ℝ)))) := htsum_rhs
    -- Bound 4 (log 2) h e^{-2ρh} / (1 - e^{-2ρh}) ≤ C_0 e^{-ρh}
    refine hnorm_le.trans ?_
    unfold C0Const etaConst
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hden1 : 0 < 1 - Real.exp (-2 * rhoStrip q prof) := by
      have : Real.exp (-2 * rhoStrip q prof) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    have hden_le : 1 - Real.exp (-2 * rhoStrip q prof) ≤ 1 - Real.exp (-(2 * rhoStrip q prof * (h : ℝ))) := by
      have h1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      have h2 : -(2 * rhoStrip q prof * (h : ℝ)) ≤ -2 * rhoStrip q prof := by nlinarith
      linarith [Real.exp_le_exp.mpr h2]
    have h_exp_bound : (h : ℝ) * Real.exp (-(rhoStrip q prof * (h : ℝ))) ≤ 1 / (Real.exp 1 * rhoStrip q prof) := by
      have h1 : rhoStrip q prof * (h : ℝ) ≤ Real.exp (rhoStrip q prof * (h : ℝ) - 1) := by
        linarith [Real.add_one_le_exp (rhoStrip q prof * (h : ℝ) - 1)]
      rw [Real.exp_sub, div_eq_mul_inv] at h1
      have h2 : rhoStrip q prof * (h : ℝ) * Real.exp 1 ≤ Real.exp (rhoStrip q prof * (h : ℝ)) := by
        have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos 1).le
        rwa [mul_assoc (Real.exp (rhoStrip q prof * (h : ℝ))), inv_mul_cancel₀ (Real.exp_pos 1).ne', mul_one] at this
      rw [le_div_iff₀ (by positivity : 0 < Real.exp 1 * rhoStrip q prof), Real.exp_neg]
      calc (h : ℝ) * (Real.exp (rhoStrip q prof * (h : ℝ)))⁻¹ * (Real.exp 1 * rhoStrip q prof)
          = (rhoStrip q prof * (h : ℝ) * Real.exp 1) * (Real.exp (rhoStrip q prof * (h : ℝ)))⁻¹ := by ring
        _ ≤ Real.exp (rhoStrip q prof * (h : ℝ)) * (Real.exp (rhoStrip q prof * (h : ℝ)))⁻¹ :=
            mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr (Real.exp_pos _).le)
        _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
    have hsplit_exp : Real.exp (-(2 * rhoStrip q prof * (h : ℝ))) =
        Real.exp (-(rhoStrip q prof * (h : ℝ))) * Real.exp (-(rhoStrip q prof * (h : ℝ))) := by
      rw [← Real.exp_add]; congr 1; ring
    have hrew_num : 4 * Real.log 2 * (h : ℝ) * Real.exp (-(2 * rhoStrip q prof * (h : ℝ))) =
        4 * Real.log 2 * ((h : ℝ) * Real.exp (-(rhoStrip q prof * (h : ℝ)))) *
          Real.exp (-(rhoStrip q prof * (h : ℝ))) := by rw [hsplit_exp]; ring
    calc 4 * Real.log 2 * (h : ℝ) * Real.exp (-(2 * rhoStrip q prof * (h : ℝ))) /
            (1 - Real.exp (-(2 * rhoStrip q prof * (h : ℝ))))
        ≤ 4 * Real.log 2 * ((h : ℝ) * Real.exp (-(rhoStrip q prof * (h : ℝ)))) * Real.exp (-(rhoStrip q prof * (h : ℝ))) /
            (1 - Real.exp (-2 * rhoStrip q prof)) := by
          rw [hrew_num]
          exact div_le_div_of_nonneg_left (by positivity) hden1 hden_le
      _ ≤ 4 * Real.log 2 * (1 / (Real.exp 1 * rhoStrip q prof)) * Real.exp (-(rhoStrip q prof * (h : ℝ))) /
            (1 - Real.exp (-2 * rhoStrip q prof)) := by gcongr
      _ = 4 * Real.log 2 / (Real.exp 1 * rhoStrip q prof * (1 - Real.exp (-2 * rhoStrip q prof))) *
            Real.exp (-(rhoStrip q prof * (h : ℝ))) := by
          have hne1 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
          have hne2 : rhoStrip q prof ≠ 0 := hρ_pos.ne'
          have hne3 : 1 - Real.exp (-2 * rhoStrip q prof) ≠ 0 := hden1.ne'
          field_simp [hne1, hne2, hne3]
  -- Exponentiate: E_{h,a}(z) = exp(∑ g(u_j) - 2h c_0) - 1
  have hE_exp : ERef q prof a h z =
      Complex.exp ((∑ j ∈ Finset.range (2 * h), g (uNode h j : ℂ)) - (2 * (h : ℂ)) * c 0) - 1 := by
    unfold ERef
    congr 1
    rw [Complex.exp_sub, Complex.exp_sum]
    have hnum : ∏ j ∈ Finset.range (2 * h), Complex.exp (g (uNode h j : ℂ)) = (LRef q prof a h).eval z := by
      rw [LRef_eval]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [g]
      have hne : 1 - (Real.sqrt q : ℂ) * z * Complex.exp (Complex.I * TMap q prof a (uNode h j : ℂ)) ≠ 0 := by
        have hle := hsz_bound (uNode h j : ℂ) (by change |((uNode h j : ℝ) : ℂ).im| ≤ rhoStrip q prof; simp [hρ_pos.le])
        intro h0; have : ‖(Real.sqrt q : ℂ) * z * Complex.exp (Complex.I * TMap q prof a (uNode h j : ℂ))‖ = 1 := by
          rw [← sub_eq_zero.mp h0, norm_one]
        linarith
      rw [Complex.exp_log hne]
      have hTeq : TMap q prof a (uNode h j : ℂ) = (TMapReal q prof a (uNode h j) : ℂ) :=
        Complex.ext (by simp [TMapReal]) (by simp [hprop.2.2.2.2.2.2.1 (uNode h j)])
      rw [hTeq]; ring
    have hden : Complex.exp ((2 * (h : ℂ)) * c 0) = HFunc prof.D₀ a z ^ h := by
      rw [hc0, show (2 * (h : ℂ)) * ((1 / 2 : ℂ) * ∑ d ∈ Finset.Icc 1 prof.D₀, -(a d : ℂ) * Complex.log (1 - z ^ d)) =
        (h : ℂ) * ∑ d ∈ Finset.Icc 1 prof.D₀, -(a d : ℂ) * Complex.log (1 - z ^ d) by ring,
        Complex.exp_nat_mul]
      rfl
    rw [hnum, hden]
  rw [hE_exp]
  set ζ : ℂ := (∑ j ∈ Finset.range (2 * h), g (uNode h j : ℂ)) - (2 * (h : ℂ)) * c 0
  have hC0_pos : 0 < C0Const q prof := C0Const_pos hq prof
  have heta_pos : 0 < etaConst q prof := etaConst_pos hq prof
  calc ‖Complex.exp ζ - 1‖ ≤ ‖ζ‖ * Real.exp ‖ζ‖ := norm_exp_sub_one_le ζ
    _ ≤ (C0Const q prof * Real.exp (-(etaConst q prof * (h : ℝ)))) *
          Real.exp (C0Const q prof * Real.exp (-(etaConst q prof * (h : ℝ)))) := by
        exact mul_le_mul hlog_diff_bound (Real.exp_le_exp.mpr hlog_diff_bound)
          (Real.exp_pos _).le (mul_nonneg hC0_pos.le (Real.exp_pos _).le)
    _ ≤ (C0Const q prof * Real.exp (-(etaConst q prof * (h : ℝ)))) * Real.exp (C0Const q prof) := by
        have h1 : Real.exp (-(etaConst q prof * (h : ℝ))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [heta_pos, Nat.cast_nonneg (α := ℝ) h])
        have h2 : C0Const q prof * Real.exp (-(etaConst q prof * (h : ℝ))) ≤ C0Const q prof :=
          mul_le_of_le_one_right hC0_pos.le h1
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) (mul_nonneg hC0_pos.le (Real.exp_pos _).le)
    _ = C1Const q prof * Real.exp (-(etaConst q prof * (h : ℝ))) := by unfold C1Const; ring

/-- **Proposition 2 (`prop:estimates`, combined statement):**
Bundles the disk estimate (1), interval estimate (2), and uniform exponential growth (3). -/
theorem proposition_estimates {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q)
    {a : ℕ → ℝ} (ha : prof.InBox a) :
    (∀ h : ℕ, ERef q prof a h 0 = 0 ∧
      DifferentiableOn ℂ (ERef q prof a h) (Metric.closedBall (0 : ℂ) (r0Disk q prof)) ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) (r0Disk q prof),
        ‖ERef q prof a h z‖ ≤ C1Const q prof * Real.exp (-(etaConst q prof * (h : ℝ)))) ∧
    (∀ (h : ℕ) (hh : 1 ≤ h) (v : ℝ),
      let θ := TMapReal q prof a v
      c2Const q prof * (2 * |Real.cos ((h : ℝ) * v)|) * WFunc q prof.D₀ a θ ^ h ≤
        |(PRef q prof a h).eval (2 * Real.sqrt q * Real.cos θ)| ∧
      |(PRef q prof a h).eval (2 * Real.sqrt q * Real.cos θ)| ≤
        C2Const q prof * (2 * |Real.cos ((h : ℝ) * v)|) * WFunc q prof.D₀ a θ ^ h) ∧
    (∀ θ : ℝ, |(PRef q prof a 0).eval (2 * Real.sqrt q * Real.cos θ)| = 1 ∧
      1 ≤ 2 * C2Const q prof * WFunc q prof.D₀ a θ ^ 0) ∧
    (∀ θ : ℝ, 1 < Real.exp (lambdaConst q prof) ∧
      Real.exp (lambdaConst q prof) = (Real.sqrt q) ^ prof.eps ∧
      Real.exp (lambdaConst q prof) ≤ WFunc q prof.D₀ a θ) := by
  refine ⟨fun h => proposition_estimates_disk hq prof ha h,
    fun h hh v => proposition_estimates_interval hq prof ha hh v,
    fun θ => ⟨by simp [PRef_zero], by simp; linarith [C2Const_ge_one hq prof]⟩,
    fun θ => proposition_estimates_growth hq prof ha θ⟩

end InfoTheory.PaperProofs.IharaConstantPpavSimplex
