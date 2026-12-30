import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.DecodeForward
import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.GaussianSurplus

/-! The Gaussian optimization for the strengthened cutset bound. -/

noncomputable section

namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity

/-- The dimensionless relay strength set by the two power constraints. -/
def relayStrength (b P₁ P₂ : ℝ) : ℝ := b * Real.sqrt (P₂ / P₁)

/-- The variables in the Gaussian strengthened cutset optimization. -/
structure EgnTuple where
  sourcePower : ℝ
  relayPower : ℝ
  ρ : ℝ
  α : ℝ
  x : ℝ
  u : ℝ

namespace EgnTuple

/-- The residual source variance given the relay input. -/
def F (t : EgnTuple) : ℝ := (1 - t.ρ ^ 2) * t.sourcePower

/-- The part of the destination variance coherent with the relay. -/
def G (b : ℝ) (t : EgnTuple) : ℝ :=
  (t.ρ * Real.sqrt t.sourcePower + b * Real.sqrt t.relayPower) ^ 2

/-- The square root of the conditional source variance. -/
def w (t : EgnTuple) : ℝ := Real.sqrt (t.α * t.F)

/-- The logarithmic argument shared by the objective and feasibility bound. -/
def residual (a : ℝ) (t : EgnTuple) : ℝ := (a * t.w + t.u) ^ 2 + t.x

/-- The first branch of the feasibility bound. -/
def firstBound (a b : ℝ) (t : EgnTuple) : ℝ := (1 + t.F + t.G b) / (1 + a ^ 2 * t.F)

/-- The leading coefficient of the quadratic for the second branch. -/
def quadraticLead (a : ℝ) (t : EgnTuple) : ℝ := 1 + a ^ 2 * t.sourcePower

/-- The negative of the linear coefficient of the quadratic. -/
def quadraticLinear (a b : ℝ) (t : EgnTuple) : ℝ :=
  b ^ 2 * t.relayPower * a ^ 2 * t.F + t.F + t.G b + a ^ 2 * t.sourcePower + 2

/-- The quadratic whose larger root is the second branch. -/
def quadratic (a b : ℝ) (t : EgnTuple) (z : ℝ) : ℝ :=
  t.quadraticLead a * z ^ 2 - t.quadraticLinear a b * z + (1 + t.F + t.G b)

/-- The larger root used in the second branch of the feasibility bound. -/
def secondBound (a b : ℝ) (t : EgnTuple) : ℝ :=
  (t.quadraticLinear a b + Real.sqrt
    ((t.quadraticLinear a b) ^ 2 - 4 * t.quadraticLead a * (1 + t.F + t.G b))) /
      (2 * t.quadraticLead a)

/-- The Gaussian objective in nats, before division by two. -/
def objective (a : ℝ) (t : EgnTuple) : ℝ :=
  Real.log (1 + a ^ 2 * t.F) + Real.log (1 + t.w ^ 2) + Real.log t.x - Real.log (t.residual a)

/-- Feasibility, including both effective power constraints and both EGN branches. -/
def Feasible (a b P₁ P₂ : ℝ) (t : EgnTuple) : Prop :=
  t.sourcePower ∈ Set.Icc 0 P₁ ∧ t.relayPower ∈ Set.Icc 0 P₂ ∧
    t.ρ ∈ Set.Icc (-1) 1 ∧ t.α ∈ Set.Icc 0 1 ∧ t.x ∈ Set.Ioc 0 1 ∧
    t.u ^ 2 ≤ (1 - t.α) * (1 - t.x) ∧
    (1 + t.w ^ 2) / t.residual a ≤ min (t.firstBound a b) (t.secondBound a b)

theorem F_nonneg {t : EgnTuple} (hp : 0 ≤ t.sourcePower) (hρ : t.ρ ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ t.F := by
  have hρ' : |t.ρ| ≤ 1 := abs_le.mpr hρ
  unfold F
  exact mul_nonneg (sub_nonneg.mpr (by simpa only [sq_abs] using pow_le_one₀ (n := 2) (abs_nonneg t.ρ) hρ')) hp

theorem residual_pos {a : ℝ} {t : EgnTuple} (hx : 0 < t.x) : 0 < t.residual a :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) hx

theorem quadratic_at_one (a b : ℝ) (t : EgnTuple) :
    t.quadratic a b 1 = -(b ^ 2 * t.relayPower * a ^ 2 * t.F) := by
  unfold quadratic quadraticLead quadraticLinear
  ring

theorem le_secondBound_of_quadratic_nonpos {a b z : ℝ} {t : EgnTuple}
    (hp : 0 ≤ t.sourcePower) (hQ : t.quadratic a b z ≤ 0) : z ≤ t.secondBound a b := by
  let L := t.quadraticLead a
  let B := t.quadraticLinear a b
  have hL : 0 < L := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg _) hp)
  have hsquare : (2 * L * z - B) ^ 2 ≤ B ^ 2 - 4 * L * (1 + t.F + t.G b) := by
    change L * z ^ 2 - B * z + (1 + t.F + t.G b) ≤ 0 at hQ
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4 * L by positivity) hQ]
  have hroot := Real.sqrt_le_sqrt hsquare
  rw [Real.sqrt_sq_eq_abs] at hroot
  have hle := (le_abs_self (2 * L * z - B)).trans hroot
  change z ≤ (B + Real.sqrt (B ^ 2 - 4 * L * (1 + t.F + t.G b))) / (2 * L)
  apply (le_div_iff₀ (show 0 < 2 * L by positivity)).mpr
  linarith only [hle]

theorem F_add_G {t : EgnTuple} (b : ℝ) (h₁ : 0 ≤ t.sourcePower) (h₂ : 0 ≤ t.relayPower) :
    t.F + t.G b = t.sourcePower + b ^ 2 * t.relayPower +
      2 * t.ρ * b * (Real.sqrt t.sourcePower * Real.sqrt t.relayPower) := by
  unfold F G
  calc
    _ = (1 - t.ρ ^ 2) * t.sourcePower + t.ρ ^ 2 * (Real.sqrt t.sourcePower) ^ 2 +
        b ^ 2 * (Real.sqrt t.relayPower) ^ 2 +
        2 * t.ρ * b * (Real.sqrt t.sourcePower * Real.sqrt t.relayPower) := by ring
    _ = _ := by rw [Real.sq_sqrt h₁, Real.sq_sqrt h₂]; ring

/-- Rewriting the first EGN branch gives the destination bound with the additional log term. -/
theorem objective_le_destination_add_log {a b P₁ P₂ : ℝ} {t : EgnTuple}
    (ht : Feasible a b P₁ P₂ t) :
    t.objective a ≤ Real.log (1 + t.F + t.G b) + Real.log t.x := by
  rcases ht with ⟨hp, _, hρ, _, hx, _, hratio⟩
  have hB : 0 < 1 + a ^ 2 * t.F :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg _) (F_nonneg hp.1 hρ))
  have hR : 0 < t.residual a := residual_pos hx.1
  have hW : 0 < 1 + t.w ^ 2 := by positivity
  have h₁ : 0 < (1 + t.w ^ 2) / t.residual a := div_pos hW hR
  have h₂ : 0 < 1 + t.F + t.G b := by
    have hF := F_nonneg hp.1 hρ
    have hG : 0 ≤ t.G b := sq_nonneg _
    linarith
  have hineq := Real.log_le_log h₁ (hratio.trans (min_le_left _ _))
  unfold firstBound at hineq
  rw [Real.log_div hW.ne' hR.ne', Real.log_div h₂.ne' hB.ne'] at hineq
  unfold objective
  linarith only [hineq]

/-- The first objective after factoring the auxiliary conditional output variance. -/
theorem objective_eq_relay_add_surplus {a : ℝ} {t : EgnTuple} (hx : 0 < t.x) :
    t.objective a = Real.log (1 + a ^ 2 * t.F) +
      Real.log (1 + t.w ^ 2) - Real.log (1 + (a * t.w + t.u) ^ 2 / t.x) := by
  have hp : 0 < 1 + (a * t.w + t.u) ^ 2 / t.x :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (sq_nonneg _) hx.le)
  have hSplit : t.residual a = t.x * (1 + (a * t.w + t.u) ^ 2 / t.x) := by
    unfold residual
    rw [mul_add, mul_one, mul_div_cancel₀ _ hx.ne', add_comm]
  unfold objective
  rw [hSplit, Real.log_mul hx.ne' hp.ne']
  ring

/-- The surplus lemma removes the auxiliary terms from the weighted EGN objective. -/
theorem objective_le_weighted {a b P₁ P₂ μ : ℝ} {t : EgnTuple}
    (ha : 1 < a) (hμ : μ ∈ Set.Icc (0 : ℝ) (1 - 1 / a ^ 2))
    (ht : Feasible a b P₁ P₂ t) :
    t.objective a ≤ (1 - μ) * Real.log (1 + t.F + t.G b) + μ * Real.log (1 + a ^ 2 * t.F) := by
  have hA : 0 < a ^ 2 := pow_pos (by linarith) _
  have hInv : 0 < 1 / a ^ 2 := div_pos zero_lt_one hA
  have hμ₀ : 0 ≤ μ := hμ.1
  have hμ₁ : μ ≤ 1 - 1 / a ^ 2 := hμ.2
  have hR : 0 < 1 - μ := by linarith
  let r := Real.sqrt (1 - μ)
  have hr₂ : r ^ 2 = 1 - μ := Real.sq_sqrt hR.le
  have hr : r ∈ Set.Ioc (0 : ℝ) 1 := by
    exact ⟨Real.sqrt_pos.mpr hR,
      (sq_le_sq₀ (Real.sqrt_nonneg _) zero_le_one).mp (by rw [hr₂]; linarith)⟩
  have hLimit : 1 ≤ a ^ 2 * r ^ 2 := by
    rw [hr₂]
    have h₁ := (div_le_iff₀ hA).mp (show 1 / a ^ 2 ≤ 1 - μ by linarith)
    simpa only [mul_comm] using h₁
  have hDest := objective_le_destination_add_log ht
  rcases ht with ⟨hp, _, hρ, hα, hx, hu, _⟩
  have hRelay := objective_eq_relay_add_surplus (a := a) hx.1
  have hSurplus := (gaussian_surplus_bound (show 0 < a by linarith)
    (F_nonneg hp.1 hρ) hα hx hu hr).2.2 hLimit
  change r ^ 2 * Real.log t.x + (1 - r ^ 2) *
    (Real.log (1 + t.w ^ 2) - Real.log (1 + (a * t.w + t.u) ^ 2 / t.x)) ≤ 0 at hSurplus
  rw [hr₂, sub_sub_cancel] at hSurplus
  nlinarith only [mul_le_mul_of_nonneg_left hDest hR.le,
    congrArg (μ * ·) hRelay, hSurplus]

end EgnTuple

/-- The Gaussian strengthened cutset bound in bits per channel use. -/
def egnRate (a b P₁ P₂ : ℝ) : ℝ :=
  sSup ((fun t : EgnTuple ↦ t.objective a / (2 * Real.log 2)) ''
    {t | t.Feasible a b P₁ P₂})

theorem destinationSnr_relayStrength (b ρ : ℝ) {P₁ P₂ : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 ≤ P₂) :
    destinationSnr (relayStrength b P₁ P₂) ρ * P₁ =
      P₁ + b ^ 2 * P₂ + 2 * ρ * b * (Real.sqrt P₁ * Real.sqrt P₂) := by
  let s := relayStrength b P₁ P₂
  have hDiv : 0 ≤ P₂ / P₁ := div_nonneg hP₂ hP₁.le
  have hSqrt : Real.sqrt (P₂ / P₁) * Real.sqrt P₁ = Real.sqrt P₂ := by
    rw [← Real.sqrt_mul hDiv, div_mul_cancel₀ _ hP₁.ne']
  have hs₂ : s ^ 2 * P₁ = b ^ 2 * P₂ := calc
    _ = b ^ 2 * ((P₂ / P₁) * P₁) := by
      dsimp only [s, relayStrength]
      rw [mul_pow, Real.sq_sqrt hDiv, mul_assoc]
    _ = _ := by rw [div_mul_cancel₀ _ hP₁.ne']
  have hs₁ : s * P₁ = b * (Real.sqrt P₁ * Real.sqrt P₂) := calc
    _ = s * (Real.sqrt P₁) ^ 2 := by rw [Real.sq_sqrt hP₁.le]
    _ = b * (Real.sqrt P₁ * (Real.sqrt (P₂ / P₁) * Real.sqrt P₁)) := by
      dsimp only [s, relayStrength]
      ring
    _ = _ := by rw [hSqrt]
  change destinationSnr s ρ * P₁ = _
  calc
    _ = P₁ + s ^ 2 * P₁ + 2 * ρ * (s * P₁) := by unfold destinationSnr; ring
    _ = _ := by rw [hs₂, hs₁]; ring

/-- Restoring the full power constraints and taking the absolute correlation bounds both SNRs. -/
theorem egn_unequal_powers {a b P₁ P₂ : ℝ} {t : EgnTuple} (hb : 0 ≤ b) (hP₁ : 0 < P₁)
    (hp₁ : t.sourcePower ∈ Set.Icc 0 P₁) (hp₂ : t.relayPower ∈ Set.Icc 0 P₂)
    (hρ : t.ρ ∈ Set.Icc (-1 : ℝ) 1) :
    a ^ 2 * t.F ≤ relaySnr a |t.ρ| * P₁ ∧
      t.F + t.G b ≤ destinationSnr (relayStrength b P₁ P₂) |t.ρ| * P₁ := by
  have hP₂ := hp₂.1.trans hp₂.2
  have hρ' := abs_le.mpr hρ
  have hρsq : 0 ≤ 1 - t.ρ ^ 2 := by
    apply sub_nonneg.mpr
    simpa only [sq_abs] using pow_le_one₀ (n := 2) (abs_nonneg t.ρ) hρ'
  constructor
  · unfold EgnTuple.F relaySnr
    rw [sq_abs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hp₁.2 (mul_nonneg (sq_nonneg _) hρsq)
  · have hProduct : Real.sqrt t.sourcePower * Real.sqrt t.relayPower ≤
        Real.sqrt P₁ * Real.sqrt P₂ :=
      mul_le_mul (Real.sqrt_le_sqrt hp₁.2) (Real.sqrt_le_sqrt hp₂.2)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hCross : t.ρ * b * (Real.sqrt t.sourcePower * Real.sqrt t.relayPower) ≤
        |t.ρ| * b * (Real.sqrt P₁ * Real.sqrt P₂) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hb)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans
          (mul_le_mul_of_nonneg_left hProduct (mul_nonneg (abs_nonneg _) hb))
    rw [EgnTuple.F_add_G b hp₁.1 hp₂.1, destinationSnr_relayStrength b _ hP₁ hP₂]
    nlinarith only [hp₁.2, mul_le_mul_of_nonneg_left hp₂.2 (sq_nonneg b), hCross]

theorem egn_objectives_bddAbove {a b P₁ P₂ : ℝ} (hb : 0 ≤ b) (hP₁ : 0 < P₁) :
    BddAbove ((fun t : EgnTuple ↦ t.objective a / (2 * Real.log 2)) ''
      {t | t.Feasible a b P₁ P₂}) := by
  let s := relayStrength b P₁ P₂
  have hs : 0 ≤ s := mul_nonneg hb (Real.sqrt_nonneg _)
  refine ⟨gaussianRate (destinationSnr s 1 * P₁), ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have hObj := EgnTuple.objective_le_destination_add_log ht
  rcases ht with ⟨hp₁, hp₂, hρ, _, hx, _⟩
  have hB := (egn_unequal_powers (a := a) hb hP₁ hp₁ hp₂ hρ).2.trans
    (mul_le_mul_of_nonneg_right (destinationSnr_monotone hs (abs_le.mpr hρ)) hP₁.le)
  have hF := EgnTuple.F_nonneg hp₁.1 hρ
  have hG : 0 ≤ t.G b := sq_nonneg _
  have hlog := Real.log_le_log (show 0 < 1 + t.F + t.G b by linarith) (by linarith :
    1 + t.F + t.G b ≤ 1 + destinationSnr s 1 * P₁)
  have hxlog := Real.log_nonpos hx.1.le hx.2
  unfold gaussianRate
  exact div_le_div_of_nonneg_right (by linarith only [hObj, hlog, hxlog])
    (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))

/-- The EGN objective at an auxiliary which reveals the source and relay inputs. -/
theorem relay_gaussian_rate_le_egn {a b P₁ P₂ ρ : ℝ} (hb : 0 ≤ b) (hP₁ : 0 < P₁)
    (hP₂ : 0 ≤ P₂) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (hSnr : relaySnr a ρ ≤ destinationSnr (relayStrength b P₁ P₂) ρ) :
    gaussianRate (relaySnr a ρ * P₁) ≤ egnRate a b P₁ P₂ := by
  let t : EgnTuple := ⟨P₁, P₂, ρ, 0, 1, 0⟩
  have hρ' : t.ρ ∈ Set.Icc (-1 : ℝ) 1 := ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hρ.1, hρ.2⟩
  have hF := EgnTuple.F_nonneg (t := t) hP₁.le hρ'
  have hF₁ : a ^ 2 * t.F = relaySnr a ρ * P₁ := by
    change a ^ 2 * ((1 - ρ ^ 2) * P₁) = a ^ 2 * (1 - ρ ^ 2) * P₁
    ring
  have hG₁ : t.F + t.G b = destinationSnr (relayStrength b P₁ P₂) ρ * P₁ :=
    (EgnTuple.F_add_G (t := t) b hP₁.le hP₂).trans (destinationSnr_relayStrength b ρ hP₁ hP₂).symm
  have hw : t.w = 0 := by simp [t, EgnTuple.w]
  have hR : t.residual a = 1 := by simp [EgnTuple.residual, hw, t]
  have hQ : t.quadratic a b 1 ≤ 0 := by
    rw [EgnTuple.quadratic_at_one]
    exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg b) hP₂) (sq_nonneg a)) hF)
  have hB₁ : 1 ≤ t.firstBound a b := by
    unfold EgnTuple.firstBound
    apply (le_div_iff₀ (show 0 < 1 + a ^ 2 * t.F from
      add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg _) hF))).mpr
    rw [one_mul, hF₁, add_assoc, hG₁]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hSnr hP₁.le)
  have ht : t.Feasible a b P₁ P₂ := by
    refine ⟨⟨hP₁.le, le_rfl⟩, ⟨hP₂, le_rfl⟩, hρ', ?_, ?_, ?_, ?_⟩
    · norm_num [t]
    · norm_num [t]
    · norm_num [t]
    · simpa only [hR, hw, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero, div_one] using
        le_min hB₁ (EgnTuple.le_secondBound_of_quadratic_nonpos hP₁.le hQ)
  have hObj : t.objective a / (2 * Real.log 2) = gaussianRate (relaySnr a ρ * P₁) := by
    unfold EgnTuple.objective gaussianRate
    simp [hF₁, hw, hR, t]
  unfold egnRate
  rw [← hObj]
  exact le_csSup (egn_objectives_bddAbove hb hP₁) ⟨t, ht, rfl⟩

/-- The EGN clause of Theorem 1(a), stated for the full Gaussian optimization. -/
theorem egn_le_weighted_cut {a b P₁ P₂ μ : ℝ} (ha : 1 < a) (hb : 0 ≤ b) (hP₁ : 0 < P₁)
    (hP₂ : 0 ≤ P₂) (hμ : μ ∈ Set.Icc (0 : ℝ) (1 - 1 / a ^ 2)) :
    egnRate a b P₁ P₂ ≤ weightedCutRate a (relayStrength b P₁ P₂) P₁ μ := by
  have hμ' : μ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hμ.1, hμ.2.trans (sub_le_self _ (div_nonneg zero_le_one (sq_nonneg a)))⟩
  unfold egnRate
  apply csSup_le
  · let zeroTuple : EgnTuple := ⟨0, 0, 0, 0, 1, 0⟩
    refine ⟨_, zeroTuple, ?_, rfl⟩
    change zeroTuple.Feasible a b P₁ P₂
    norm_num [zeroTuple, EgnTuple.Feasible, EgnTuple.F, EgnTuple.G, EgnTuple.w,
      EgnTuple.residual, EgnTuple.firstBound, EgnTuple.secondBound, EgnTuple.quadraticLead,
      EgnTuple.quadraticLinear, hP₁.le, hP₂]
  · rintro _ ⟨t, ht, rfl⟩
    have hObj := EgnTuple.objective_le_weighted ha hμ ht
    rcases ht with ⟨hp₁, hp₂, hρ, _⟩
    obtain ⟨hRelay, hDest⟩ := egn_unequal_powers (a := a) hb hP₁ hp₁ hp₂ hρ
    have hF := EgnTuple.F_nonneg hp₁.1 hρ
    have hG : 0 ≤ t.G b := sq_nonneg _
    have hRelay' := Real.log_le_log (show 0 < 1 + a ^ 2 * t.F from
      add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg _) hF)) (by linarith :
      1 + a ^ 2 * t.F ≤ 1 + relaySnr a |t.ρ| * P₁)
    have hDest' := Real.log_le_log (show 0 < 1 + t.F + t.G b by linarith) (by linarith :
      1 + t.F + t.G b ≤ 1 + destinationSnr (relayStrength b P₁ P₂) |t.ρ| * P₁)
    have hd : 0 ≤ 2 * Real.log 2 := mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
    refine (div_le_div_of_nonneg_right (hObj.trans (add_le_add
      (mul_le_mul_of_nonneg_left hDest' (sub_nonneg.mpr hμ'.2))
      (mul_le_mul_of_nonneg_left hRelay' hμ'.1))) hd).trans ?_
    have hEq : ((1 - μ) * Real.log (1 + destinationSnr (relayStrength b P₁ P₂) |t.ρ| * P₁) +
        μ * Real.log (1 + relaySnr a |t.ρ| * P₁)) / (2 * Real.log 2) =
        weightedGaussianRate a (relayStrength b P₁ P₂) P₁ μ |t.ρ| := by
      unfold weightedGaussianRate gaussianRate
      ring
    rw [hEq]
    exact weighted_gaussian_le_weighted_cut (mul_nonneg hb (Real.sqrt_nonneg _)) hP₁.le hμ'
      ⟨abs_nonneg _, abs_le.mpr hρ⟩

/-- The sufficiency direction of the exact Gaussian strengthened cutset threshold. -/
theorem egn_eq_df_of_threshold {a b P₁ P₂ : ℝ} (ha : 1 < a) (hb : 0 ≤ b) (hP₁ : 0 < P₁)
    (hP₂ : 0 ≤ P₂) (hThreshold : relayStrength b P₁ P₂ ^ 2 ≤ thresholdSq a) :
    egnRate a b P₁ P₂ = decodeForwardRate a (relayStrength b P₁ P₂) P₁ := by
  let s := relayStrength b P₁ P₂
  have hs : 0 ≤ s := mul_nonneg hb (Real.sqrt_nonneg _)
  have hSat := hThreshold.trans (thresholdSq_lt_saturation ha).le
  have ⟨hρ, hCross, _⟩ := crossingCorrelation_spec ha hs hSat
  have hDf := decode_forward_at_crossing ha hs hSat hP₁.le
  have hμ₀ : 0 ≤ crossingWeight a s :=
    div_nonneg hs (add_nonneg hs (mul_nonneg (sq_nonneg _) hρ.1))
  have hμ₁ := (thresholdSq_iff_crossingWeight ha hs hSat).mp hThreshold
  apply le_antisymm
  · exact (egn_le_weighted_cut ha hb hP₁ hP₂ ⟨hμ₀, hμ₁⟩).trans_eq
      (weighted_cut_at_crossing ha hs hSat hP₁.le)
  · rw [hDf]
    exact relay_gaussian_rate_le_egn hb hP₁ hP₂ ⟨hρ.1, hρ.2.le⟩ hCross.le

end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
