import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.IdentificationSlope
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ShellWeights
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.RandomTilt
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.GallagerComparison

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

def gvRate (d : ℝ) := log 2-binEntropy d
def gvSlope (d : ℝ) := log ((1-d)/d)
def unitExponent (a d hi : ℝ) := gvRate d + ccExponent a d 1 -
  hi * (gvSlope d + |log (ccRow a d (1/2) 1 / ccRow a d a 1)|)

theorem word_change {m : ℕ} {d : ℝ} (hd : 0 < d ∧ d < 1) (u : Word m) :
    ((2:ℝ)^m)⁻¹ = rowProduct (1-d) d u *
      exp (-(m:ℝ)*gvRate d + (wordWeight u-m*d)*gvSlope d) := by
  have hp := sub_pos.mpr hd.2
  have hr := row_pos hp hd.1 u
  apply log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (mul_pos hr (exp_pos _)))
  rw [log_inv,log_pow,log_mul hr.ne' (exp_pos _).ne',log_exp,row_log hp hd.1]
  unfold gvRate gvSlope binEntropy
  rw [log_div hp.ne' hd.1.ne',log_div hd.1.ne' hp.ne']
  simp only [log_inv]
  ring

end
open Lean Elab Command in
run_cmd do
  let axioms ← Lean.collectAxioms ``word_change
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "word_change depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real Set
noncomputable section

theorem gv_center {p R : ℝ} (hp : 0 < p ∧ p < 1/2) (hR : 0 < R ∧ R < expurgatedRate p) :
    ∃ d ∈ Ioo (shellDistance p) (1/2), gvRate d = R ∧
      ∀ t ∈ Ioo (0:ℝ) (1/2), gvRate t = R → t = d := by
  obtain ⟨hd,hd',_⟩ := random_parameters hp
  have he : gvRate (1/2) = 0 := by simp [gvRate,one_div]
  have hf : Continuous gvRate := by unfold gvRate; fun_prop
  have h₀ : R < gvRate (shellDistance p) := hR.2
  obtain ⟨d,h,h'⟩ := intermediate_value_Icc' hd'.le hf.continuousOn
    (show R ∈ Icc (gvRate (1/2)) (gvRate (shellDistance p)) from
      ⟨he.le.trans hR.1.le,h₀.le⟩)
  refine ⟨d,⟨lt_of_le_of_ne h.1 (by rintro rfl; exact h₀.ne h'.symm),
    lt_of_le_of_ne h.2 (by rintro rfl; linarith [hR.1])⟩,h',?_⟩
  intro t ht ht'
  apply binEntropy_strictMonoOn.injOn
  · exact ⟨ht.1.le,by simpa only [one_div] using ht.2.le⟩
  · exact ⟨hd.le.trans h.1,by simpa only [one_div] using h.2⟩
  · unfold gvRate at ht' h'
    linarith

theorem gv_tangent {d : ℝ} (hd : 0 < d ∧ d < 1/2) :
    gvRate d < gvSlope d * (1/2-d) := by
  have hd' : 0 < d ∧ d < 1 := ⟨hd.1,by linarith [hd.2]⟩
  have hk := bern_pinsker (u:=1/2) (by norm_num) hd'
  have hp := sq_pos_of_pos (sub_pos.mpr hd.2)
  unfold bernCost at hk
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num,one_div,log_inv] at hk
  unfold gvRate gvSlope binEntropy
  rw [log_div (sub_pos.mpr hd'.2).ne' hd.1.ne']
  simp only [log_inv]
  linarith only [hk,hp]

theorem gv_slope_range {p d : ℝ} (hp : 0 < p ∧ p < 1/2)
    (hd : d ∈ Ioo (shellDistance p) (1/2)) : 0 < gvSlope d ∧ gvSlope d < bscB p := by
  obtain ⟨ha,hb⟩ := bsc_factor_range hp
  have hd' := (random_parameters hp).1.trans hd.1
  have ht := hd.1
  unfold shellDistance at ht
  rw [div_lt_iff₀ (by positivity)] at ht
  unfold gvSlope bscB
  refine ⟨log_pos ((one_lt_div hd').mpr (by linarith [hd.2])),?_⟩
  rw [← log_inv]
  apply log_lt_log (div_pos (by linarith [hd.2]) hd')
  rw [div_lt_iff₀ hd',← div_eq_inv_mul,lt_div_iff₀ ha]
  linarith

end
open Lean Elab Command in
run_cmd do
  for result in #[``gv_center,``gv_tangent,``gv_slope_range] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

def idAffinity (a : ℝ) := sqrt a*sqrt (1/2) + sqrt (1-a)*sqrt (1/2)

theorem idAffinity_bounds {a : ℝ} (ha : 0 < a ∧ a < 1) :
    1/2 ≤ idAffinity a ∧ idAffinity a ≤ 1 ∧ (2*a-1)^2/8 ≤ 1-idAffinity a := by
  let b := sqrt (a*(1-a))
  have h₀ := sub_pos.mpr ha.2
  have h₁ := ha.1
  have hb : b^2 = a*(1-a) := sq_sqrt (by positivity)
  have hn : 0 ≤ b := sqrt_nonneg _
  have hu : b ≤ 1/2 := by nlinarith [sq_nonneg (a-1/2)]
  have h : (idAffinity a)^2 = 1/2 + b := by
    unfold idAffinity b
    rw [← add_mul,mul_pow,add_sq,sq_sqrt h₁.le,sq_sqrt h₀.le,
      sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2),sqrt_mul h₁.le]
    ring
  have hp : 0 ≤ idAffinity a := by unfold idAffinity; positivity
  have h₂ : idAffinity a ≤ 1 := by nlinarith
  exact ⟨by nlinarith,h₂,by nlinarith [sq_nonneg (b-1/2),sq_nonneg (idAffinity a-1)]⟩

theorem unit_rows {a : ℝ} (ha : 0 < a ∧ a < 1) (d : ℝ) :
    ccRow a d a 1 = 1-d+d*idAffinity a ∧
    ccRow a d (1/2) 1 = d+(1-d)*idAffinity a := by
  have h₀ := sub_pos.mpr ha.2
  unfold ccRow ccTerm ccMix idAffinity
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num,show (1:ℝ)+1 = 2 by norm_num]
  simp only [← sqrt_eq_rpow,rpow_one]
  constructor <;> linarith only [sq_sqrt ha.1.le,sq_sqrt h₀.le,
    sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2),
    congrArg (fun x => d*x) (sq_sqrt ha.1.le),congrArg (fun x => d*x) (sq_sqrt h₀.le),
    congrArg (fun x => d*x) (sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2))]

theorem unit_moment {a d : ℝ} (ha : 0 < a ∧ a < 1) (hd : 0 < d ∧ d < 1) :
    d*(1-d)*(2*a-1)^2/4 ≤ ccExponent a d 1 ∧
    |log (ccRow a d (1/2) 1 / ccRow a d a 1)| ≤ log 2 := by
  obtain ⟨h₀,h₁,h₂⟩ := idAffinity_bounds ha
  obtain ⟨h₃,h₄⟩ := unit_rows ha d
  have hu : 1/2 ≤ ccRow a d a 1 ∧ ccRow a d a 1 ≤ 1 := by
    constructor <;> nlinarith [hd.1,hd.2]
  have hv : 1/2 ≤ ccRow a d (1/2) 1 ∧ ccRow a d (1/2) 1 ≤ 1 := by
    constructor <;> nlinarith [hd.1,hd.2]
  have hA := ccRow_pos ha hd ha 1
  have hB := ccRow_pos ha hd (b:=1/2) (by norm_num) 1
  constructor
  · unfold ccExponent
    have h := mul_le_mul_of_nonneg_left h₂ (mul_pos hd.1 (sub_pos.mpr hd.2)).le
    have hx := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hA) (sub_pos.mpr hd.2).le
    have hy := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hB) hd.1.le
    rw [h₃] at hx ⊢
    rw [h₄] at hy ⊢
    linarith only [h,hx,hy]
  · rw [log_div hB.ne' hA.ne']
    have hx := log_le_log (by norm_num) hu.1
    have hy := log_le_log (by norm_num) hv.1
    rw [one_div,log_inv] at hx hy
    exact abs_le.mpr ⟨by linarith [log_nonpos hA.le hu.2],by linarith [log_nonpos hB.le hv.2]⟩

end
open Lean Elab Command in
run_cmd do
  for result in #[``unit_moment,``idAffinity_bounds,``unit_rows] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

def gainCoefficient (p d : ℝ) := d*(1-d)*(1-2*p)^2/4

theorem unit_gain {p q d D : ℝ} (hp : 0 < p ∧ p < 1/2) (hq : 0 ≤ q ∧ q < 1/2)
    (hd : 0 < d ∧ d < 1) (hD : 0 < D)
    (h : D*(gvSlope d+log 2) < gainCoefficient p d/2) :
    gainCoefficient p d*(1-2*q)^2/2 ≤
      unitExponent (idPlus p q) d (D*(1-2*q)^2) - gvRate d := by
  obtain ⟨h₁,h₂⟩ := unit_moment (idPlus_range hp hq) hd
  rw [show 2*idPlus p q-1 = (1-2*p)*(1-2*q) by unfold idPlus; ring] at h₁
  have ht := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hD.le (sq_nonneg (1-2*q)))
  have hw := mul_le_mul_of_nonneg_right h.le (sq_nonneg (1-2*q))
  unfold gainCoefficient at hw ⊢
  unfold unitExponent
  linarith only [ht,hw,h₁]

end
open Lean Elab Command in
run_cmd do
  let axioms ← Lean.collectAxioms ``unit_gain
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "unit_gain depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
