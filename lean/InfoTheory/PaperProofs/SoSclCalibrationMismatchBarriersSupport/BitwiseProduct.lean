import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.Coarse
import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.Memoryless
import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.ProductBits

/-! Theorem 3(b): Universal product-measure bitwise KL bound on the actual
SO-SCL decoder over any discrete or continuous BMS channel. -/
noncomputable section
namespace InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.Prefix.Code.Binary
open MeasureTheory Real Filter
open scoped Classical

section
variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
  {n : ℕ} (B : Binary ν) {A : Set (Fin n)}
  (E : (Fin n → ZMod 2) ≃+ (Fin n → ZMod 2)) (d : Code A) {L : ℕ}

def boolOfZMod (z : ZMod 2) : Bool := decide (z = 1)
def zmodOfBool (b : Bool) : ZMod 2 := if b then 1 else 0

theorem zmod_bool (z : ZMod 2) : zmodOfBool (boolOfZMod z) = z := by
  fin_cases z <;> rfl

theorem bool_zmod (b : Bool) : boolOfZMod (zmodOfBool b) = b := by
  cases b <;> rfl

def encode (c : Info A) (j : Fin n) : Bool := boolOfZMod (E (d.fill c) j)

theorem encode_injective : Function.Injective (encode E d) := by
  intro c₁ c₂ h
  apply d.fill_injective
  apply E.injective
  funext j
  have hj := congrFun h j
  rw [← zmod_bool (E (d.fill c₁) j), ← zmod_bool (E (d.fill c₂) j)]
  exact congrArg zmodOfBool hj

def survWeight (_hL : 0 < L) (y : Fin n → Y) (c : Info A) : ℝ :=
  if c ∈ d.active (B.channel A E) L y n then B.wN E (d.fill c) y else 0

def bitPrior (y : Fin n → Y) (j : Fin n) (b : Bool) : ℝ :=
  B.w (zmodOfBool b) (y j)

omit [IsFiniteMeasure ν] in
theorem bitPrior_nonneg (y : Fin n → Y) (j : Fin n) (b : Bool) :
    0 ≤ B.bitPrior y j b := B.pos _ _

omit [IsFiniteMeasure ν] in
theorem bitPrior_sum (y : Fin n → Y) (j : Fin n) :
    (∑ b : Bool, B.bitPrior y j b) = 1 := by
  simp [bitPrior, zmodOfBool, add_comm, B.sum]

omit [IsFiniteMeasure ν] in
theorem wN_eq_prod (y : Fin n → Y) (c : Info A) :
    B.wN E (d.fill c) y = Bits.prod (B.bitPrior y) (encode E d c) := by
  unfold wN Bits.prod bitPrior encode
  apply Finset.prod_congr rfl
  intro j _
  rw [zmod_bool]

theorem surv_sum (hL : 0 < L) (y : Fin n → Y) :
    (∑ c : Info A, B.survWeight E d hL y c) = ((B.run E d hL).raw y).B := by
  change (∑ c : Info A, if c ∈ d.active (B.channel A E) L y n then
      (B.channel A E).density (d.fill c) y else 0) =
    ∑ c : Info A, Set.indicator ((B.run E d hL).survivor c)
      (fun y => (B.channel A E).density (d.fill c) y) y
  apply Finset.sum_congr rfl
  intro c _
  simp [Set.indicator, run, d.survivor_iff (B.channel A E) (B.measurableN A E) hL c y]

def bitRisk (hL : 0 < L) (y : Fin n → Y) : ℝ :=
  Bits.risk (encode E d) (fun c => B.wN E (d.fill c) y)
    (B.survWeight E d hL y) (B.bitPrior y) ((B.run E d hL).raw y)

theorem bitRisk_bounds (hL : 0 < L) (y : Fin n → Y) :
    0 ≤ B.bitRisk E d hL y ∧
    B.bitRisk E d hL y ≤ (n : ℝ) * ((B.run E d hL).raw y).coarseDensity +
      ((B.run E d hL).raw y).M * log (1 / ((B.run E d hL).raw y).M) := by
  have h := Bits.risk_bounds (encode E d) (encode_injective E d)
    (fun c => B.wN E (d.fill c) y) (B.survWeight E d hL y)
    (fun c => by
      unfold survWeight
      split
      · exact le_rfl
      · exact Finset.prod_nonneg fun _ _ => B.pos _ _)
    (fun c => by
      unfold survWeight
      split
      · exact Finset.prod_nonneg fun _ _ => B.pos _ _
      · exact le_rfl)
    (B.bitPrior y) (B.wN_eq_prod E d y) (B.bitPrior_nonneg y)
    (B.bitPrior_sum y) ((B.run E d hL).raw y) ((B.run E d hL).support y)
    (B.total E d hL y).symm (B.surv_sum E d hL y)
  unfold bitRisk
  simpa only [Fintype.card_fin] using h

theorem bitRisk_measurable (hL : 0 < L) : Measurable (B.bitRisk E d hL) := by
  unfold bitRisk Bits.risk Bits.bucket survWeight bitPrior
  have hT : Measurable (fun y => ((B.run E d hL).raw y).T) := by
    have : (fun y => ((B.run E d hL).raw y).T) = fun y => ∑ c : Info A, B.wN E (d.fill c) y :=
      funext (B.total E d hL)
    rw [this]
    exact Finset.measurable_sum _ fun c _ => B.measurableN A E (d.fill c)
  have hSurv (c : Info A) : Measurable (fun y =>
      if c ∈ d.active (B.channel A E) L y n then B.wN E (d.fill c) y else 0) :=
    Measurable.ite (d.active_measurable (B.channel A E) (B.measurableN A E) L n c)
      (B.measurableN A E (d.fill c)) measurable_const
  have hH : Measurable (fun y => ((B.run E d hL).raw y).H) := by
    change Measurable (fun y => ∑ i : Fin n, (B.run E d hL).released i y)
    apply Finset.measurable_sum
    intro i _
    have : (B.run E d hL).released i = fun y => ∑ c : Info A,
        if y ∈ d.cutAt (B.channel A E) L i c then
          (∑ r : Future A i, B.wN E (d.released i c r) y) /
          (Fintype.card (Future A i) : ℝ) else 0 :=
      funext (B.released_density E d hL i)
    rw [this]
    apply Finset.measurable_sum
    intro c _
    exact Measurable.ite ((d.scl (B.channel A E) (B.measurableN A E) hL).measurable i c)
      ((Finset.measurable_sum _ fun r _ => B.measurableN A E _).div_const _) measurable_const
  have hB : Measurable (fun y => ((B.run E d hL).raw y).B) := by
    have : (fun y => ((B.run E d hL).raw y).B) =
        fun y => ∑ c : Info A, if c ∈ d.active (B.channel A E) L y n then
          B.wN E (d.fill c) y else 0 := funext fun y => (B.surv_sum E d hL y).symm
    rw [this]
    exact Finset.measurable_sum _ fun c _ => hSurv c
  have hS : Measurable (fun y => ((B.run E d hL).raw y).S) := hB.add hH
  apply hT.mul
  apply Finset.measurable_sum
  intro j _
  apply Finset.measurable_sum
  intro b _
  unfold term
  have hnum1 : Measurable (fun y =>
      (∑ c : Info A, if encode E d c j = b then B.wN E (d.fill c) y else 0) /
      ((B.run E d hL).raw y).T) :=
    (Finset.measurable_sum _ fun c _ => by
      split
      · exact B.measurableN A E (d.fill c)
      · exact measurable_const).div hT
  have hnum2 : Measurable (fun y =>
      ((∑ c : Info A, if encode E d c j = b then
          (if c ∈ d.active (B.channel A E) L y n then B.wN E (d.fill c) y else 0) else 0) +
        ((B.run E d hL).raw y).H * B.w (zmodOfBool b) (y j)) /
      ((B.run E d hL).raw y).S) :=
    ((Finset.measurable_sum _ fun c _ => by
      split
      · exact hSurv c
      · exact measurable_const).add
      (hH.mul ((B.measurable _).comp (measurable_pi_apply j)))).div hS
  exact hnum1.mul (hnum1.div hnum2).log

theorem mul_log_inv_le_one {x : ℝ} (hx : 0 ≤ x) : x * log (1 / x) ≤ 1 := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · have h := log_le_sub_one_of_pos (one_div_pos.mpr hpos)
    have hmul := mul_le_mul_of_nonneg_left h hpos.le
    rw [mul_sub, mul_one_div_cancel hpos.ne', mul_one] at hmul
    linarith

theorem ref_isFiniteMeasure : IsFiniteMeasure (ref A ν) := by
  constructor
  rw [ref, product, smul_apply, smul_eq_mul, Measure.pi_univ]
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    (ENNReal.prod_lt_top fun _ _ => measure_lt_top ν Set.univ)

theorem bitRisk_integrable (hL : 0 < L) : Integrable (B.bitRisk E d hL) (ref A ν) := by
  have := ref_isFiniteMeasure (ν := ν) (A := A)
  let R := B.run E d hL
  have hdom : Integrable (fun y => (n : ℝ) * (R.raw y).coarseDensity + 1) (ref A ν) :=
    (R.iCoarse.const_mul (n : ℝ)).add (integrable_const 1)
  refine hdom.mono' (B.bitRisk_measurable E d hL).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  have hb := B.bitRisk_bounds E d hL y
  rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
  linarith [hb.2, mul_log_inv_le_one (R.raw y).hm]

/-- Theorem 3(b): Universal product-measure bitwise KL bound on all BMS channels
without any posterior-floor penalty. -/
theorem bitwise_kl_bound (hn : 0 < n) (hL : 0 < L) :
    let R := B.run E d hL
    let a := ∫ y, (R.raw y).M ∂ref A ν
    let coarseKL := ∫ y, (R.raw y).T * (R.raw y).coarse ∂ref A ν
    let Δ := (∫ y, B.bitRisk E d hL y ∂ref A ν) / (n : ℝ)
    Δ ≤ coarseKL + a * (1 - (Fintype.card A : ℝ) / (n : ℝ)) * log 2 + a * log (1 / a) / (n : ℝ) ∧
    coarseKL ≤ ∑ j, d.gainAt (B.channel A E) L j := by
  intro R a coarseKL Δ
  have := ref_isFiniteMeasure (ν := ν) (A := A)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have havg := Bits.average (fun y => (R.raw y).M) (B.bitRisk E d hL)
    (fun y => (R.raw y).coarseDensity) (n : ℝ)
    (fun y => (R.raw y).hm) R.densities.iM (B.bitRisk_integrable E d hL) R.iCoarse
    (fun y => (B.bitRisk_bounds E d hL y).2)
  have hcoarse_eq : (∫ y, (R.raw y).coarseDensity ∂ref A ν) = coarseKL := by
    simp_rw [← Mass.coarse_eq]; rfl
  rw [hcoarse_eq] at havg
  have h1 : Δ ≤ coarseKL + a * log ((ref A ν).real Set.univ / a) / (n : ℝ) := by
    unfold Δ
    rw [div_le_iff₀ hn_pos, add_mul, div_mul_cancel₀ _ hn_pos.ne', mul_comm coarseKL]
    exact havg
  have hK : Fintype.card A ≤ n := by
    simpa using Fintype.card_le_of_injective (fun i : A => i.val) Subtype.val_injective
  have hlog : a * log ((ref A ν).real Set.univ / a) / (n : ℝ) =
      a * (1 - (Fintype.card A : ℝ) / (n : ℝ)) * log 2 + a * log (1 / a) / (n : ℝ) := by
    have ha : 0 ≤ a := integral_nonneg fun y => (R.raw y).hm
    rcases ha.eq_or_lt with h0 | hpos
    · simp [← h0]
    · rw [B.ref_size A, log_div (by positivity) hpos.ne', log_pow,
        log_div one_ne_zero hpos.ne', log_one, zero_sub, Nat.cast_sub hK]
      field_simp [hn_pos.ne']
      ring
  constructor
  · rw [hlog] at h1; linarith
  · have hcb : coarseKL ≤ ∫ y, term (R.raw y).M (R.raw y).H ∂ref A ν := R.coarse_bound
    have hcf := d.coarse_fine (B.channel A E) (B.measurableN A E) hL
    dsimp only at hcf
    rw [d.fine_kl (B.channel A E) L (B.measurableN A E)] at hcf
    exact hcb.trans (hcf.trans (sub_le_self _ (Finset.sum_nonneg fun j _ =>
      d.charge_nn (B.channel A E) L j)))

end
end InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.Prefix.Code.Binary
