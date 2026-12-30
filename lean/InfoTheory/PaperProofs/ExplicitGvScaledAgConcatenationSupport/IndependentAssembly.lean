import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateTheorem
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.FailureExponent
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.GenusWeightedTail
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateRounding
import Lean.Util.CollectAxioms

/-! The independent-multiplier tower bound at fixed inner parameters. -/

open Filter
open scoped Topology Classical

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- Fraction of nonzero-multiplier seeds with a word in either bad tail. -/
noncomputable def independentFailureFraction {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m n K g : ℕ} (iso : F ≃+ (Fin k → ZMod 2)) (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (C : AbstractAGCode F n K g) (δ : ℝ) : ℝ :=
  let W (α : Fin n → {x : F // x ≠ 0}) (f : Fin n → F) :=
    concatWt (fun a => innerEncode G (iso a)) (fun i => (α i).1) f
  let N := (n : ℝ) * (m : ℝ)
  (((Fintype.card F : ℝ) - 1) ^ n)⁻¹ *
    ((Finset.univ.filter (fun α : Fin n → {x : F // x ≠ 0} =>
      ∃ f ∈ C.code, f ≠ 0 ∧
        ((W α f : ℝ) ≤ δ * N ∨ (1 - δ) * N ≤ (W α f : ℝ)))).card : ℝ)

/-- Theorem 1(a) assembly at fixed parameters. A strict numerical tilt margin and
contraction of the genus-weighted binomial tail suffice for an eventual exponential
bound on the actual fraction of bad seeds along the tower. -/
theorem agTower_independentFailure_exponent_forall {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m : ℕ} (tower : AbstractAGTower F) (iso : F ≃+ (Fin k → ZMod 2))
    (G : Matrix (Fin k) (Fin m) (ZMod 2)) {s δ u ε : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hu0 : 0 < u) (hu1 : u < 1)
    (hgap : (Real.sqrt (Fintype.card F : ℝ) - 1)⁻¹ < u)
    (hdegree : u + (Real.sqrt (Fintype.card F : ℝ) - 1)⁻¹ < 1)
    (hsmallU : 1 < (Fintype.card F : ℝ) * UParam m s)
    (hsmallZ : ZVal G s < 1 - (Fintype.card F : ℝ)⁻¹)
    (hcontract :
      let γ := (Real.sqrt (Fintype.card F : ℝ) - 1)⁻¹
      (Fintype.card F : ℝ) ^ γ *
        (Real.exp 1 * ((Fintype.card F : ℝ) * UParam m s)⁻¹ / (u - γ)) ^ (u - γ) < 1)
    (hmargin : -(δ * (m : ℝ)) * Real.log (zParam s) + u * Real.log (Fintype.card F : ℝ) +
      Real.log (ZVal G s + (Fintype.card F : ℝ)⁻¹) < -(ε * (m : ℝ)) * Real.log 2) :
    ∀ᶠ i in atTop,
      Nonempty (AbstractAGCode F (tower.n i) ⌊u * (tower.n i : ℝ)⌋₊ (tower.g i)) ∧
      ∀ C : AbstractAGCode F (tower.n i) ⌊u * (tower.n i : ℝ)⌋₊ (tower.g i),
        independentFailureFraction iso G C δ ≤
          (2 : ℝ) ^ (-(ε * ((tower.n i : ℝ) * (m : ℝ)))) := by
  let Q : ℕ := Fintype.card F
  let γ := (Real.sqrt (Q : ℝ) - 1)⁻¹
  let Z := ZVal G s
  let U := UParam m s
  let M := ((Q : ℝ) * Z - 1) / ((Q : ℝ) - 1)
  let q := q0Param Q M
  let K (i : ℕ) := ⌊u * (tower.n i : ℝ)⌋₊
  let P (i : ℕ) := 2 * (1 + (Q : ℝ) ^ tower.g i * binTailGt (tower.n i) q (K i - tower.g i))
  have hQ2 : 2 ≤ Q := Fintype.one_lt_card
  have hQ2real : (2 : ℝ) ≤ Q := by exact_mod_cast hQ2
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hQm1 : (0 : ℝ) < (Q : ℝ) - 1 := by linarith
  have hZle : U ≤ Z := (lemma1_walsh_ineqs G hs0).1
  have hU : 0 < U := by dsimp [U, UParam]; positivity
  have hZ : 0 < Z := hU.trans_le hZle
  have hM : 0 < M := by
    unfold M
    apply div_pos _ hQm1
    change 1 < (Q : ℝ) * U at hsmallU
    linarith only [hsmallU, mul_le_mul_of_nonneg_left hZle hQ0.le]
  have hM' : M + ((Q : ℝ) - 1)⁻¹ < 1 := by
    change Z < 1 - (Q : ℝ)⁻¹ at hsmallZ
    have hprod := mul_lt_mul_of_pos_left hsmallZ hQ0
    rw [mul_sub, mul_one, mul_inv_cancel₀ hQ0.ne'] at hprod
    have heq : M + ((Q : ℝ) - 1)⁻¹ = ((Q : ℝ) * Z) / ((Q : ℝ) - 1) := by
      unfold M
      rw [← one_div, ← add_div]
      congr 1
      ring
    rw [heq, div_lt_one hQm1]
    exact hprod
  have hMlt : M < 1 := by linarith [inv_pos.mpr hQm1]
  have hq0 : 0 < q := q0Param_pos hQ2 hM hMlt
  have hq1 : q < 1 := q0Param_lt_one hQ2 hM hMlt
  have hqZ : q ≤ ((Q : ℝ) * U)⁻¹ := by
    unfold q q0Param
    rw [show Ztilde Q M = Z from Ztilde_M_eq_Z hQ2 Z]
    rw [← one_div]
    refine (div_le_div_of_nonneg_right (show 1 - M ≤ 1 by linarith) (by positivity)).trans ?_
    exact one_div_le_one_div_of_le (mul_pos hQ0 hU) (mul_le_mul_of_nonneg_left hZle hQ0.le)
  have hcontractActual : (Q : ℝ) ^ γ * (Real.exp 1 * q / (u - γ)) ^ (u - γ) < 1 := by
    have hgapPos : 0 < u - γ := sub_pos.mpr hgap
    have hle : Real.exp 1 * q / (u - γ) ≤ Real.exp 1 * ((Q : ℝ) * U)⁻¹ / (u - γ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hqZ (Real.exp_nonneg _)) hgapPos.le
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hle hgapPos.le)
      (Real.rpow_nonneg hQ0.le _)).trans_lt hcontract
  have htail := agTower_genusWeighted_tail_tendsto tower hu0.le hu1 hgap hq0 hq1 hcontractActual
  have hP : Tendsto P atTop (𝓝 2) := by
    simpa only [add_zero, mul_one] using ((tendsto_const_nhds (x := (1 : ℝ))).add htail).const_mul (2 : ℝ)
  have hPlo := (tendsto_order.1 hP).1 1 (by norm_num)
  have hPhi := (tendsto_order.1 hP).2 3 (by norm_num)
  have hPsize : ∀ᶠ i in atTop, 1 ≤ P i ∧ P i ≤ 3 * (tower.n i : ℝ) := by
    filter_upwards [hPlo, hPhi, tower.n_tendsto.eventually_ge_atTop 1] with i hlo hhi hni
    constructor <;> linarith
  have hPpos : ∀ᶠ i in atTop, 0 < P i := hPlo.mono fun _ h => zero_lt_one.trans h
  have hlogP := log_prefactor_div_tendsto tower.n_tendsto (by norm_num : (0 : ℝ) < 3) hPsize
  have hz : 0 < zParam s := div_pos (by linarith) (by linarith)
  have hZplus : 0 < Z + (Q : ℝ)⁻¹ := add_pos hZ (inv_pos.mpr hQ0)
  have hexponent := agTower_eventually_failure_exponent tower hu0.le m hz hZplus hPpos hlogP hmargin
  have hC := agTower_eventually_onePointCode tower hu0 hgap hdegree
  filter_upwards [hexponent, hC] with i hbound hi
  refine ⟨hi, ?_⟩
  intro C
  have hfinite := theorem1a_finite_failure iso G C hs0 hs1 hδ0 hδ1 hM hM'
  dsimp only at hfinite
  change independentFailureFraction iso G C δ ≤ _ at hfinite
  refine hfinite.trans ?_
  convert hbound using 1 <;> dsimp [P, K, q, M, Z, Q] <;> ring

/-- The independent failure bound holds for an outer code at each sufficiently large tower level. -/
theorem agTower_independentFailure_exponent {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m : ℕ} (tower : AbstractAGTower F) (iso : F ≃+ (Fin k → ZMod 2))
    (G : Matrix (Fin k) (Fin m) (ZMod 2)) {s δ u ε : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hu0 : 0 < u) (hu1 : u < 1)
    (hgap : (Real.sqrt (Fintype.card F : ℝ) - 1)⁻¹ < u)
    (hdegree : u + (Real.sqrt (Fintype.card F : ℝ) - 1)⁻¹ < 1)
    (hsmallU : 1 < (Fintype.card F : ℝ) * UParam m s)
    (hsmallZ : ZVal G s < 1 - (Fintype.card F : ℝ)⁻¹)
    (hcontract :
      let γ := (Real.sqrt (Fintype.card F : ℝ) - 1)⁻¹
      (Fintype.card F : ℝ) ^ γ *
        (Real.exp 1 * ((Fintype.card F : ℝ) * UParam m s)⁻¹ / (u - γ)) ^ (u - γ) < 1)
    (hmargin : -(δ * (m : ℝ)) * Real.log (zParam s) + u * Real.log (Fintype.card F : ℝ) +
      Real.log (ZVal G s + (Fintype.card F : ℝ)⁻¹) < -(ε * (m : ℝ)) * Real.log 2) :
    ∀ᶠ i in atTop,
      ∃ C : AbstractAGCode F (tower.n i) ⌊u * (tower.n i : ℝ)⌋₊ (tower.g i),
        independentFailureFraction iso G C δ ≤
          (2 : ℝ) ^ (-(ε * ((tower.n i : ℝ) * (m : ℝ)))) := by
  have h := agTower_independentFailure_exponent_forall tower iso G hs0 hs1 hδ0 hδ1
    hu0 hu1 hgap hdegree hsmallU hsmallZ hcontract hmargin
  filter_upwards [h] with i hi
  obtain ⟨⟨C⟩, hC⟩ := hi
  exact ⟨C, hC C⟩

/-- Choose the low-rate inner matrix once. The sufficient inequalities depend only
on the numeric inputs, and the resulting inner matrix works at all sufficiently
large tower indices. -/
theorem agTower_independentFailure_existsInner {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (tower : AbstractAGTower F) (iso : F ≃+ (Fin k → ZMod 2)) {s δ u ε : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hu0 : 0 < u) (hu1 : u < 1)
    (hgap : (Real.sqrt (Fintype.card F : ℝ) - 1)⁻¹ < u)
    (hdegree : u + (Real.sqrt (Fintype.card F : ℝ) - 1)⁻¹ < 1) :
    let Q : ℝ := Fintype.card F
    let U := UParam m s
    let B := (Q * U)⁻¹ + (Q - 1) * Real.exp (-2 * (k : ℝ))
    let γ := (Real.sqrt Q - 1)⁻¹
    B < 1 →
    1 < Q * U →
    U * (1 + B) < 1 - Q⁻¹ →
    Q ^ γ * (Real.exp 1 * (Q * U)⁻¹ / (u - γ)) ^ (u - γ) < 1 →
    -(δ * (m : ℝ)) * Real.log (zParam s) + u * Real.log Q +
      Real.log (U * (1 + B) + Q⁻¹) < -(ε * (m : ℝ)) * Real.log 2 →
      ∃ G : Matrix (Fin k) (Fin m) (ZMod 2),
        (∀ a : Fin k → ZMod 2, a ≠ 0 →
          (m : ℝ) * (1 / 2 - Real.sqrt ((k : ℝ) / (m : ℝ))) ≤ (hammingWt (innerEncode G a) : ℝ)) ∧
        ∀ᶠ i in atTop,
          ∃ C : AbstractAGCode F (tower.n i) ⌊u * (tower.n i : ℝ)⌋₊ (tower.g i),
            independentFailureFraction iso G C δ ≤
              (2 : ℝ) ^ (-(ε * ((tower.n i : ℝ) * (m : ℝ)))) := by
  intro Q U B γ hB hQU hUpper hContract hMargin
  have hQnat : Fintype.card F = 2 ^ k := by
    rw [Fintype.card_congr iso.toEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hQ : Q = (2 : ℝ) ^ k := by
    dsimp [Q]
    exact_mod_cast hQnat
  have hB' : ((2 : ℝ) ^ k * UParam m s)⁻¹ + ((2 : ℝ) ^ k - 1) * Real.exp (-2 * (k : ℝ)) < 1 := by
    simpa only [B, U, hQ] using hB
  obtain ⟨G, hE, hWeight⟩ := exists_inner_code_low_rate hk hm hs0 hB'
  have hE' : EsVal G s ≤ B := by simpa only [B, U, hQ] using hE
  have hU : 0 < U := by dsimp [U, UParam]; positivity
  have hZU : ZVal G s ≤ U * (1 + B) := by
    rw [lemma1_walsh_Z G (by linarith)]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hE') hU.le
  have hZ : 0 < ZVal G s := hU.trans_le (lemma1_walsh_ineqs G hs0).1
  have hQ0 : 0 < Q := by rw [hQ]; positivity
  have hlog :
      Real.log (ZVal G s + Q⁻¹) ≤ Real.log (U * (1 + B) + Q⁻¹) :=
    Real.log_le_log (by positivity) (add_le_add hZU le_rfl)
  have hMargin' :
      -(δ * (m : ℝ)) * Real.log (zParam s) + u * Real.log Q +
        Real.log (ZVal G s + Q⁻¹) < -(ε * (m : ℝ)) * Real.log 2 := by
    linarith only [hMargin, hlog]
  exact ⟨G, hWeight, agTower_independentFailure_exponent tower iso G hs0 hs1 hδ0 hδ1
    hu0 hu1 hgap hdegree hQU (hZU.trans_lt hUpper) hContract hMargin'⟩

/-- Separate the tilt exponent from the exact logarithmic cost of the
nonzero-symbol moment and the added `1/Q` term. -/
theorem lowRate_tilted_log_eq {Q δ s B : ℝ} (m : ℕ)
    (hQ : 0 < Q) (hs0 : 0 < s) (hs1 : s < 1) (hB : 0 ≤ B) :
    -(δ * (m : ℝ)) * Real.log (zParam s) + Real.log (UParam m s * (1 + B) + Q⁻¹) =
      (m : ℝ) * Real.log 2 * Bdelta δ s + Real.log (1 + B + (Q * UParam m s)⁻¹) := by
  let U := UParam m s
  have hU : 0 < U := by dsimp [U, UParam]; positivity
  have hsplus : 0 < 1 + s := by linarith
  have hsminus : 0 < 1 - s := by linarith
  have hc : 0 < 1 + B + (Q * U)⁻¹ := by positivity
  have hfactor : U * (1 + B) + Q⁻¹ = U * (1 + B + (Q * U)⁻¹) := by
    field_simp [hQ.ne', hU.ne']
    <;> ring
  have hlogU : Real.log U = -(m : ℝ) * Real.log (1 + s) := by
    dsimp only [U]
    rw [UParam, Real.log_inv, Real.log_pow]
    ring
  have hlogz : Real.log (zParam s) = Real.log (1 - s) - Real.log (1 + s) := by
    rw [zParam, Real.log_div hsminus.ne' hsplus.ne']
  change -(δ * (m : ℝ)) * Real.log (zParam s) + Real.log (U * (1 + B) + Q⁻¹) =
    (m : ℝ) * Real.log 2 * Bdelta δ s + Real.log (1 + B + (Q * U)⁻¹)
  rw [hfactor, Real.log_mul hU.ne' hc.ne', hlogU, hlogz]
  unfold Bdelta log2
  field_simp [(Real.log_pos (show (1 : ℝ) < 2 by norm_num)).ne']
  ring

/-- The two low-rate margin terms each costing at most `x^4/8` leave a strict
margin for the target exponent `x^4/2`. -/
theorem lowRate_margin_of_tilt_and_moment {δ s x Q B u : ℝ} {m : ℕ}
    (hx : 0 < x) (hm : 0 < m) (hQ : 0 < Q) (hs0 : 0 < s) (hs1 : s < 1) (hB : 0 ≤ B)
    (hRate : u * Real.log Q = (m : ℝ) * Real.log 2 * x ^ 2)
    (hTilt : Bdelta δ s ≤ -(x ^ 2 + x ^ 4) + x ^ 4 / 8)
    (hMoment : Real.log (1 + B + (Q * UParam m s)⁻¹) ≤ (m : ℝ) * Real.log 2 * x ^ 4 / 8) :
    -(δ * (m : ℝ)) * Real.log (zParam s) + u * Real.log Q +
      Real.log (UParam m s * (1 + B) + Q⁻¹) < -(x ^ 4 / 2 * (m : ℝ)) * Real.log 2 := by
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hscale : 0 < (m : ℝ) * Real.log 2 := mul_pos hmR hln
  have htiltMul := mul_le_mul_of_nonneg_left hTilt hscale.le
  have hslack : 0 < (m : ℝ) * Real.log 2 * x ^ 4 := mul_pos hscale (pow_pos hx 4)
  rw [add_right_comm, lowRate_tilted_log_eq m hQ hs0 hs1 hB, hRate]
  nlinarith only [htiltMul, hMoment, hslack]

/-- A cubic moment correction costs at most one eighth of the quartic
rate gap once the logarithmic inner dimension exceeds a fixed threshold. -/
theorem lowRate_log_moment_cost {x c k m C : ℝ}
    (hx : 0 < x) (hc : 0 < c)
    (hm : k / (c * x) ≤ m) (hk : 8 * c * C ≤ k * Real.log 2)
    {v : ℝ} (hv : 0 ≤ v) (hcost : v ≤ C * x ^ 3) :
    Real.log (1 + v) ≤ m * Real.log 2 * x ^ 4 / 8 := by
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log (1 + v) ≤ v := by
    linarith only [Real.log_le_sub_one_of_pos (show 0 < 1 + v by linarith only [hv])]
  have hc8 : 0 < 8 * c := by positivity
  have hC : C ≤ k * Real.log 2 / (8 * c) := by
    apply (le_div_iff₀ hc8).mpr
    nlinarith only [hk]
  have hLength : k ≤ m * (c * x) := (div_le_iff₀ (mul_pos hc hx)).mp hm
  have hLengthScale :
      (k * Real.log 2 / (8 * c)) * x ^ 3 ≤
        (m * (c * x) * Real.log 2 / (8 * c)) * x ^ 3 :=
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hLength hln.le) hc8.le)
      (pow_nonneg hx.le 3)
  calc
    _ ≤ v := hlog
    _ ≤ C * x ^ 3 := hcost
    _ ≤ (k * Real.log 2 / (8 * c)) * x ^ 3 :=
      mul_le_mul_of_nonneg_right hC (pow_nonneg hx.le 3)
    _ ≤ (m * (c * x) * Real.log 2 / (8 * c)) * x ^ 3 := hLengthScale
    _ = _ := by
      field_simp [hc.ne']
      <;> ring

/-- A rational tilt within `x^4` of the optimum loses no more than one
eighth of the quartic rate gap once the rate parameter is small. -/
theorem lowRate_roundedTilt_penalty {δ s x : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2)
    (hx0 : 0 ≤ x) (hsb : |s - (1 - 2 * δ)| ≤ x ^ 4)
    (hsmall : x ^ 4 ≤ (3 / 32 : ℝ) * Real.log 2)
    (hRate : RGV δ = x ^ 2 + x ^ 4) :
    Bdelta δ s ≤ -(x ^ 2 + x ^ 4) + x ^ 4 / 8 := by
  let b := 1 - 2 * δ
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsSq : s ^ 2 ≤ 1 / 4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs1) (show 0 ≤ (1 : ℝ) / 2 + s by positivity)]
  have hden : 0 < (1 - s ^ 2) * Real.log 2 := mul_pos (by linarith only [hsSq]) hln
  have hbase : (3 / 4 : ℝ) * Real.log 2 ≤ (1 - s ^ 2) * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by linarith only [hsSq]) hln.le
  have hSq : (s - b) ^ 2 ≤ x ^ 4 * x ^ 4 := by
    have h := pow_le_pow_left₀ (abs_nonneg (s - b)) hsb 2
    rw [sq_abs, pow_two (x ^ 4)] at h
    exact h
  have hcap := mul_le_mul_of_nonneg_right hsmall (pow_nonneg hx0 4)
  have hcost : (s - b) ^ 2 / ((1 - s ^ 2) * Real.log 2) ≤ x ^ 4 / 8 := by
    apply (div_le_iff₀ hden).mpr
    have h := mul_le_mul_of_nonneg_left hbase (show 0 ≤ x ^ 4 / 8 by positivity)
    nlinarith only [hSq, hcap, h]
  have htilt := Bdelta_sub_opt_le hδ0 (hδ1.trans (by norm_num))
    (show -1 < s by linarith only [hs0]) (hs1.trans_lt (by norm_num))
  have h := htilt.trans hcost
  rw [Bdelta_at_opt hδ0 hδ1, hRate] at h
  linarith only [h]

/-- The actual rounded inner rate is canceled by the chosen outer rate exactly. -/
theorem lowRate_logRate_eq {F : Type*} [Field F] [Fintype F] {k m : ℕ}
    (iso : F ≃+ (Fin k → ZMod 2)) (hk : 0 < k) (hm : 0 < m) (x : ℝ) :
    (x ^ 2 / ((k : ℝ) / (m : ℝ))) * Real.log (Fintype.card F : ℝ) =
      (m : ℝ) * Real.log 2 * x ^ 2 := by
  have hQ : Fintype.card F = 2 ^ k := by
    rw [Fintype.card_congr iso.toEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  rw [hQ, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, div_div_eq_mul_div]
  field_simp [hkR.ne', hmR.ne']
  <;> ring

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [
      ``independentFailureFraction, ``agTower_independentFailure_exponent_forall,
      ``agTower_independentFailure_exponent,
      ``agTower_independentFailure_existsInner, ``lowRate_tilted_log_eq,
      ``lowRate_margin_of_tilt_and_moment, ``lowRate_log_moment_cost,
      ``lowRate_roundedTilt_penalty, ``lowRate_logRate_eq] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
