import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.CapacityPrice
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.FourSymbolOrthant
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.GaussianRankOneMaxima
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowCompactMin
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowPriceUnique

/-! The restricted two-orthant dual at the four-symbol threshold. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open MeasureTheory Real Set
open scoped Topology

private noncomputable def largeMargins : Set (ℝ × ℝ) := Ici (3/2 : ℝ) ×ˢ Ici (3/2 : ℝ)

private theorem largeMargins_nonempty : largeMargins.Nonempty := by
  refine ⟨(3/2, 3/2), ?_⟩
  change ((3/2 : ℝ) ≤ 3/2) ∧ ((3/2 : ℝ) ≤ 3/2)
  exact ⟨le_rfl, le_rfl⟩

private theorem fourSymbolOrthantPayoff_reverse (a₁ a₂ : Fin 2 → ℝ) (y : Bool × Bool)
    (β price : ℝ) (t : ℝ × ℝ) :
    fourSymbolOrthantPayoff a₁ a₂ (!y.1,!y.2) β price t =
      fourSymbolOrthantPayoff a₁ a₂ y β price t := by
  have hInput : orthantInput a₁ a₂ (!y.1,!y.2) t = -orthantInput a₁ a₂ y t := by
    rcases y with ⟨y₁,y₂⟩
    cases y₁ <;> cases y₂ <;> funext i <;> fin_cases i <;>
      simp [orthantInput, inputOfMargins, outputSign] <;> ring
  have hSign : twoSignProduct (!y.1,!y.2) = twoSignProduct y := by
    rcases y with ⟨y₁,y₂⟩
    cases y₁ <;> cases y₂ <;> norm_num [twoSignProduct, outputSign]
  simp only [fourSymbolOrthantPayoff, hInput, hSign, inputPower, Pi.neg_apply, neg_sq]

private theorem bddBelow_fourSymbolOrthantPayoff (a₁ a₂ : Fin 2 → ℝ) (y : Bool × Bool)
    (β : ℝ) {price : ℝ} (hp : 0 ≤ price) :
    BddBelow (fourSymbolOrthantPayoff a₁ a₂ y β price '' largeMargins) := by
  refine ⟨-|β|, ?_⟩
  rintro _ ⟨t,_,rfl⟩
  have hs : |twoSignProduct y| = 1 := by
    rcases y with ⟨u,v⟩
    cases u <;> cases v <;> norm_num [twoSignProduct, outputSign]
  have hm (u : ℝ) : |gaussianSignMean u| ≤ 1 :=
    abs_le.mpr ⟨(gaussianSignMean_mem u).1.le, (gaussianSignMean_mem u).2.le⟩
  let q := β * twoSignProduct y * gaussianSignMean t.1 * gaussianSignMean t.2
  have hq : |q| ≤ |β| := by
    simp only [q, abs_mul, hs, mul_one]
    exact (mul_le_of_le_one_right (by positivity) (hm t.2)).trans
      (mul_le_of_le_one_right (abs_nonneg β) (hm t.1))
  have h₁ := gaussianConditionalEntropy_nonneg t.1
  have h₂ := gaussianConditionalEntropy_nonneg t.2
  have hpow := mul_nonneg hp (show 0 ≤ inputPower (orthantInput a₁ a₂ y t) from
    Finset.sum_nonneg fun i _ => sq_nonneg _)
  change -|β| ≤ gaussianConditionalEntropy t.1 + gaussianConditionalEntropy t.2 + q +
    price * inputPower (orthantInput a₁ a₂ y t)
  linarith only [neg_abs_le q, hq, h₁, h₂, hpow]

/-- The smaller infimum in the two representative receive orthants. -/
noncomputable def fourSymbolOrthantMin (a₁ a₂ : Fin 2 → ℝ) (β price : ℝ) : ℝ :=
  min (sInf (fourSymbolOrthantPayoff a₁ a₂ (true,true) β price '' largeMargins))
    (sInf (fourSymbolOrthantPayoff a₁ a₂ (true,false) β price '' largeMargins))

private theorem fourSymbolOrthantMin_le (a₁ a₂ : Fin 2 → ℝ) (y : Bool × Bool) (β : ℝ)
    {price : ℝ} (hp : 0 ≤ price) {t : ℝ × ℝ} (ht : t ∈ largeMargins) :
    fourSymbolOrthantMin a₁ a₂ β price ≤ fourSymbolOrthantPayoff a₁ a₂ y β price t := by
  have h₁ := csInf_le (bddBelow_fourSymbolOrthantPayoff a₁ a₂ (true,true) β hp)
    (mem_image_of_mem _ ht)
  have h₂ := csInf_le (bddBelow_fourSymbolOrthantPayoff a₁ a₂ (true,false) β hp)
    (mem_image_of_mem _ ht)
  have h₃ := fourSymbolOrthantPayoff_reverse a₁ a₂ (true,true) β price t
  have h₄ := fourSymbolOrthantPayoff_reverse a₁ a₂ (true,false) β price t
  rcases y with ⟨s,u⟩
  cases s <;> cases u
  · exact (min_le_left _ _).trans (h₁.trans_eq h₃.symm)
  · exact (min_le_right _ _).trans (h₂.trans_eq h₄.symm)
  · exact (min_le_right _ _).trans h₂
  · exact (min_le_left _ _).trans h₁

/-- The two-parameter objective obtained by minimizing within the two representative orthants. -/
noncomputable def fourSymbolDualObjective (a₁ a₂ : Fin 2 → ℝ) (P : ℝ) (z : ℝ × ℝ) : ℝ :=
  2 * log 2 + log (cosh z.1) + z.2 * P - fourSymbolOrthantMin a₁ a₂ z.1 z.2

private theorem fourSymbolOrthantMin_mix_le (a₁ a₂ : Fin 2 → ℝ) {u v : ℝ × ℝ}
    (hu : 0 ≤ u.2) (hv : 0 ≤ v.2) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    s * fourSymbolOrthantMin a₁ a₂ u.1 u.2 + t * fourSymbolOrthantMin a₁ a₂ v.1 v.2 ≤
      fourSymbolOrthantMin a₁ a₂ (s * u.1 + t * v.1) (s * u.2 + t * v.2) := by
  have h (y : Bool × Bool) :
      s * fourSymbolOrthantMin a₁ a₂ u.1 u.2 + t * fourSymbolOrthantMin a₁ a₂ v.1 v.2 ≤
        sInf (fourSymbolOrthantPayoff a₁ a₂ y (s * u.1 + t * v.1)
          (s * u.2 + t * v.2) '' largeMargins) := by
    apply le_csInf (largeMargins_nonempty.image _)
    rintro _ ⟨w, hw, rfl⟩
    refine (add_le_add
      (mul_le_mul_of_nonneg_left (fourSymbolOrthantMin_le a₁ a₂ y u.1 hu hw) hs)
      (mul_le_mul_of_nonneg_left (fourSymbolOrthantMin_le a₁ a₂ y v.1 hv hw) ht)).trans_eq ?_
    simp only [fourSymbolOrthantPayoff, fourSymbolEntropyPayoff]
    linear_combination (gaussianConditionalEntropy w.1 + gaussianConditionalEntropy w.2) * hst
  exact le_min (h (true, true)) (h (true, false))

/-- The restricted dual is convex in the reference bias and power price. -/
theorem convexOn_fourSymbolDualObjective (a₁ a₂ : Fin 2 → ℝ) (P : ℝ) :
    ConvexOn ℝ (univ ×ˢ Ici 0) (fourSymbolDualObjective a₁ a₂ P) := by
  refine ⟨convex_univ.prod (convex_Ici 0), ?_⟩
  intro u hu v hv s t hs ht hst
  have hlog := strictConvexOn_log_cosh.convexOn.2 (mem_univ u.1) (mem_univ v.1) hs ht hst
  have hmin := fourSymbolOrthantMin_mix_le a₁ a₂ hu.2 hv.2 hs ht hst
  change log (cosh (s * u.1 + t * v.1)) ≤ s * log (cosh u.1) + t * log (cosh v.1) at hlog
  change 2 * log 2 + log (cosh (s * u.1 + t * v.1)) + (s * u.2 + t * v.2) * P -
      fourSymbolOrthantMin a₁ a₂ (s * u.1 + t * v.1) (s * u.2 + t * v.2) ≤
    s * fourSymbolDualObjective a₁ a₂ P u + t * fourSymbolDualObjective a₁ a₂ P v
  unfold fourSymbolDualObjective
  nlinarith only [hlog, hmin, congrArg (fun r : ℝ => 2 * log 2 * r) hst]

theorem fourSymbolDual_strict_midpoint (a₁ a₂ : Fin 2 → ℝ) (P : ℝ) {u v : ℝ × ℝ}
    (hu : 0 ≤ u.2) (hv : 0 ≤ v.2) (hne : u.1 ≠ v.1) :
    fourSymbolDualObjective a₁ a₂ P ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) <
      (fourSymbolDualObjective a₁ a₂ P u + fourSymbolDualObjective a₁ a₂ P v) / 2 := by
  have ht : 0 < (1 / 2 : ℝ) := by norm_num
  have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hlog := strictConvexOn_log_cosh.2 (mem_univ u.1) (mem_univ v.1) hne ht ht hsum
  have hmin := fourSymbolOrthantMin_mix_le a₁ a₂ hu hv ht.le ht.le hsum
  change log (cosh ((1 / 2 : ℝ) * u.1 + (1 / 2 : ℝ) * v.1)) <
    (1 / 2 : ℝ) * log (cosh u.1) + (1 / 2 : ℝ) * log (cosh v.1) at hlog
  change 2 * log 2 + log (cosh ((1 / 2 : ℝ) * u.1 + (1 / 2 : ℝ) * v.1)) +
      ((1 / 2 : ℝ) * u.2 + (1 / 2 : ℝ) * v.2) * P -
        fourSymbolOrthantMin a₁ a₂ ((1 / 2 : ℝ) * u.1 + (1 / 2 : ℝ) * v.1)
          ((1 / 2 : ℝ) * u.2 + (1 / 2 : ℝ) * v.2) <
    (fourSymbolDualObjective a₁ a₂ P u + fourSymbolDualObjective a₁ a₂ P v) / 2
  unfold fourSymbolDualObjective
  nlinarith only [hlog, hmin]

private theorem achievable_information_le_fourSymbolDualObjective {a₁ a₂ : Fin 2 → ℝ}
    (hd : twoRowDet a₁ a₂ ≠ 0) {P : ℝ} (hP : 0 ≤ P)
    {μ : ProbabilityMeasure (Fin 2 → ℝ)} (hμ : μ ∈ powerFeasible 2 P)
    (hm : ∀ x ∈ μ.toMeasure.support, absoluteMargins a₁ a₂ x ∈ largeMargins)
    (z : ℝ × ℝ) (hprice : 0 ≤ z.2) :
    gaussianMimoInformation ![a₁, a₂] μ ≤ fourSymbolDualObjective a₁ a₂ P z := by
  have hM : ∀ᵐ x ∂μ.toMeasure, twoDualPayoff a₁ a₂ z.1 z.2 x ≤
      2 * log 2 - fourSymbolOrthantMin a₁ a₂ z.1 z.2 := by
    filter_upwards [μ.toMeasure.support_mem_ae] with x hx
    have h := fourSymbolOrthantMin_le a₁ a₂ (receiveSigns a₁ a₂ x) z.1 hprice (hm x hx)
    rw [fourSymbolOrthantPayoff_eq_dual a₁ a₂ hd,
      orthantInput_receiveSigns_absoluteMargins a₁ a₂ hd] at h
    linarith only [h]
  have h := twoDualPayoff_information_upper_ae a₁ a₂ hP hprice hμ hM
  unfold fourSymbolDualObjective
  linarith only [h]

private theorem fourSymbolDual_contact {a₁ a₂ : Fin 2 → ℝ} (hd : twoRowDet a₁ a₂ ≠ 0)
    {P p q : ℝ} (hP : 0 < P) (hp₀ : 0 < p) (hq : 0 ≤ q)
    (hp : GaussianPowerSupergradient ![a₁, a₂] P p)
    {μ : ProbabilityMeasure (Fin 2 → ℝ)} (hμ : μ ∈ powerFeasible 2 P)
    (hC : gaussianMimoInformation ![a₁, a₂] μ = gaussianMimoCapacity ![a₁, a₂] P)
    (hm : ∀ x ∈ μ.toMeasure.support, absoluteMargins a₁ a₂ x ∈ largeMargins)
    (hmin : fourSymbolDualObjective a₁ a₂ P (logOdds (twoOutputCorrelation a₁ a₂ μ), q) =
      gaussianMimoCapacity ![a₁, a₂] P) :
    ∀ x ∈ μ.toMeasure.support, ∀ y,
      absoluteMargins a₁ a₂ y ∈ largeMargins →
        twoDualPayoff a₁ a₂ (logOdds (twoOutputCorrelation a₁ a₂ μ)) q y ≤
          twoDualPayoff a₁ a₂ (logOdds (twoOutputCorrelation a₁ a₂ μ)) q x := by
  let C := gaussianMimoCapacity ![a₁, a₂] P
  let b := logOdds (twoOutputCorrelation a₁ a₂ μ)
  let F := twoDualPayoff a₁ a₂ b q
  let M := C - q * P - log (cosh b)
  have hbound (y : Fin 2 → ℝ) (hy : absoluteMargins a₁ a₂ y ∈ largeMargins) : F y ≤ M := by
    have h := fourSymbolOrthantMin_le a₁ a₂ (receiveSigns a₁ a₂ y) b hq hy
    rw [fourSymbolOrthantPayoff_eq_dual a₁ a₂ hd, orthantInput_receiveSigns_absoluteMargins a₁ a₂ hd] at h
    change fourSymbolOrthantMin a₁ a₂ b q ≤ 2 * log 2 - F y at h
    change 2 * log 2 + log (cosh b) + q * P - fourSymbolOrthantMin a₁ a₂ b q = C at hmin
    dsimp only [M]
    linarith only [h, hmin]
  have hfull := (twoRow_full_power_and_unique_price a₁ a₂ hP hp₀ hp hμ hC).1
  obtain ⟨hint, _⟩ := (powerFeasible_iff hP.le μ).mp hμ
  have hpEq := (twoDualPayoff_optimal a₁ a₂ hP.le hp₀.le hp hμ hC).2
  let G := fun x : Fin 2 → ℝ => C - p * P - log (cosh b) + (p - q) * inputPower x
  have hae : F =ᵐ[μ.toMeasure] G := by
    filter_upwards [μ.toMeasure.support_mem_ae] with x hx
    have h := hpEq x hx
    change twoDualPayoff a₁ a₂ b p x = C - p * P - log (cosh b) at h
    unfold twoDualPayoff at h
    unfold G F twoDualPayoff
    linear_combination h
  have hG : Integrable G μ.toMeasure := (integrable_const _).add (hint.const_mul _)
  have hF : Integrable F μ.toMeasure := hG.congr hae.symm
  have hmean : ∫ x, F x ∂μ.toMeasure = M := by
    rw [integral_congr_ae hae]
    change (∫ x : Fin 2 → ℝ, (C - p * P - log (cosh b)) + (p - q) * inputPower x ∂μ.toMeasure) = M
    rw [integral_add (integrable_const _) (hint.const_mul _), integral_const_mul, hfull]
    simp only [integral_const, probReal_univ, one_smul, M]
    ring
  let gap := fun x => M - F x
  have hgap : Integrable gap μ.toMeasure := (integrable_const _).sub hF
  have hnon : 0 ≤ᵐ[μ.toMeasure] gap := by
    filter_upwards [μ.toMeasure.support_mem_ae] with x hx
    exact sub_nonneg.mpr (hbound x (hm x hx))
  have hzero : ∫ x, gap x ∂μ.toMeasure = 0 := by
    unfold gap
    rw [integral_sub (integrable_const _) hF, hmean]
    simp only [integral_const, probReal_univ, one_smul, sub_self]
  have hEq := (integral_eq_zero_iff_of_nonneg_ae hnon hgap).mp hzero
  have hclosed : IsClosed {x : Fin 2 → ℝ | gap x = 0} :=
    isClosed_eq (continuous_const.sub (continuous_twoDualPayoff a₁ a₂ b q)) continuous_const
  intro x hx y hy
  have h : gap x = 0 := μ.toMeasure.support_subset_of_isClosed hclosed hEq hx
  exact (hbound y hy).trans_eq (sub_eq_zero.mp h)

/-- At a localized optimizer, capacity equality for the restricted dual fixes both parameters. -/
theorem fourSymbolDual_unique_pair {a₁ a₂ : Fin 2 → ℝ} (hd : twoRowDet a₁ a₂ ≠ 0)
    {P p : ℝ} (hP : 0 < P) (hp₀ : 0 < p)
    (hp : GaussianPowerSupergradient ![a₁, a₂] P p)
    {μ : ProbabilityMeasure (Fin 2 → ℝ)} (hμ : μ ∈ powerFeasible 2 P)
    (hC : gaussianMimoInformation ![a₁, a₂] μ = gaussianMimoCapacity ![a₁, a₂] P)
    (hm : ∀ x ∈ μ.toMeasure.support,
      (3/2 : ℝ) < |rowReadout a₁ x| ∧ (3/2 : ℝ) < |rowReadout a₂ x|)
    (hstar : fourSymbolDualObjective a₁ a₂ P (logOdds (twoOutputCorrelation a₁ a₂ μ), p) =
      gaussianMimoCapacity ![a₁, a₂] P)
    {z : ℝ × ℝ} (hz : 0 ≤ z.2)
    (hval : fourSymbolDualObjective a₁ a₂ P z = gaussianMimoCapacity ![a₁, a₂] P) :
    z = (logOdds (twoOutputCorrelation a₁ a₂ μ), p) := by
  let b := logOdds (twoOutputCorrelation a₁ a₂ μ)
  let w : ℝ × ℝ := (b, p)
  have hM (x : Fin 2 → ℝ) (hx : x ∈ μ.toMeasure.support) : absoluteMargins a₁ a₂ x ∈ largeMargins :=
    ⟨(hm x hx).1.le, (hm x hx).2.le⟩
  have hb : z.1 = b := by
    by_contra hne
    have hlt := fourSymbolDual_strict_midpoint a₁ a₂ P hz hp₀.le (show z.1 ≠ w.1 from hne)
    have hle := achievable_information_le_fourSymbolDualObjective hd hP.le hμ hM
      ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • w) (by change 0 ≤ (1/2 : ℝ) * z.2 + (1/2 : ℝ) * p; positivity)
    change fourSymbolDualObjective a₁ a₂ P w = _ at hstar
    rw [hval, hstar] at hlt
    rw [hC] at hle
    linarith only [hlt, hle]
  have hzval : fourSymbolDualObjective a₁ a₂ P (b, z.2) =
      gaussianMimoCapacity ![a₁, a₂] P := by
    rw [← hb]
    exact hval
  have hne : μ.toMeasure ≠ 0 := by
    intro h
    have hu : μ.toMeasure univ = 1 := measure_univ
    simp [h] at hu
  obtain ⟨x, hx⟩ := μ.toMeasure.nonempty_support hne
  have hpos : 0 < inputPower x := inputPower_pos_of_nonzero fun h => by
    have hmargin := (hm x hx).1
    norm_num [h, rowReadout] at hmargin
  have hpMax : IsLocalMax (fun t : ℝ => twoDualPayoff a₁ a₂ b p (t • x)) 1 := by
    obtain ⟨hu, he⟩ := twoDualPayoff_optimal a₁ a₂ hP.le hp₀.le hp hμ hC
    exact Filter.Eventually.of_forall fun t => by
      simpa only [one_smul] using (hu (t • x)).trans_eq (he x hx).symm
  have hqMax : IsLocalMax (fun t : ℝ => twoDualPayoff a₁ a₂ b z.2 (t • x)) 1 := by
    have hcont (a : Fin 2 → ℝ) : Continuous (fun t : ℝ => |rowReadout a (t • x)|) := by
      simp_rw [rowReadout_smul]
      fun_prop
    have h₁ : {t : ℝ | (3/2 : ℝ) < |rowReadout a₁ (t • x)|} ∈ 𝓝 (1 : ℝ) :=
      (isOpen_lt continuous_const (hcont a₁)).mem_nhds (by simpa only [mem_setOf_eq, one_smul] using (hm x hx).1)
    have h₂ : {t : ℝ | (3/2 : ℝ) < |rowReadout a₂ (t • x)|} ∈ 𝓝 (1 : ℝ) :=
      (isOpen_lt continuous_const (hcont a₂)).mem_nhds (by simpa only [mem_setOf_eq, one_smul] using (hm x hx).2)
    change ∀ᶠ t in 𝓝 (1 : ℝ), _ ≤ _
    filter_upwards [h₁, h₂] with t ht₁ ht₂
    simpa only [one_smul] using
      fourSymbolDual_contact hd hP hp₀ hz hp hμ hC hM hzval x hx (t • x)
        ⟨(show (3/2 : ℝ) < |rowReadout a₁ (t • x)| from ht₁).le,
          (show (3/2 : ℝ) < |rowReadout a₂ (t • x)| from ht₂).le⟩
  exact Prod.ext hb (twoRow_stationary_price_eq a₁ a₂ x hpos hqMax hpMax)

/-- The optimal reference and supergradient give equality in the restricted dual. -/
theorem fourSymbolDual_at_optimal_pair {a₁ a₂ : Fin 2 → ℝ} (hd : twoRowDet a₁ a₂ ≠ 0)
    {P price : ℝ} (hP : 0 ≤ P) (hp₀ : 0 ≤ price)
    (hp : GaussianPowerSupergradient ![a₁, a₂] P price)
    {μ : ProbabilityMeasure (Fin 2 → ℝ)} (hμ : μ ∈ powerFeasible 2 P)
    (hC : gaussianMimoInformation ![a₁, a₂] μ = gaussianMimoCapacity ![a₁, a₂] P)
    (hM : ∀ x ∈ μ.toMeasure.support, absoluteMargins a₁ a₂ x ∈ Ici (3/2 : ℝ) ×ˢ Ici (3/2 : ℝ)) :
    fourSymbolDualObjective a₁ a₂ P (logOdds (twoOutputCorrelation a₁ a₂ μ), price) =
      gaussianMimoCapacity ![a₁, a₂] P := by
  let C := gaussianMimoCapacity ![a₁, a₂] P
  let b := logOdds (twoOutputCorrelation a₁ a₂ μ)
  have hupper := achievable_information_le_fourSymbolDualObjective hd hP hμ hM (b, price) hp₀
  rw [hC] at hupper
  refine le_antisymm ?_ hupper
  have hK := (twoDualPayoff_optimal a₁ a₂ hP hp₀ hp hμ hC).1
  let M := 2 * log 2 - (C - price * P - log (cosh b))
  have hL (y : Bool × Bool) : M ≤ sInf (fourSymbolOrthantPayoff a₁ a₂ y b price '' largeMargins) := by
    apply le_csInf (largeMargins_nonempty.image _)
    rintro _ ⟨t,_,rfl⟩
    rw [fourSymbolOrthantPayoff_eq_dual a₁ a₂ hd]
    exact sub_le_sub_left (hK _) _
  have h : M ≤ fourSymbolOrthantMin a₁ a₂ b price := le_min (hL (true,true)) (hL (true,false))
  change 2 * log 2 + log (cosh b) + price * P - fourSymbolOrthantMin a₁ a₂ b price ≤ C
  dsimp only [M] at h
  linarith only [h]

/-- Minimizing the two-orthant objective over the stated box gives capacity. -/
theorem fourSymbolDual_minimum {a₁ a₂ : Fin 2 → ℝ}
    (hd : twoRowDet a₁ a₂ ≠ 0)
    {P : ℝ} (hP : 12 * inverseGramTrace a₁ a₂ ≤ P) :
    let B := Icc (-(12/100 : ℝ)) (12/100) ×ˢ Icc 0 (2 * log 2 / P)
    IsLeast (fourSymbolDualObjective a₁ a₂ P '' B) (gaussianMimoCapacity ![a₁, a₂] P) := by
  let C := gaussianMimoCapacity ![a₁, a₂]
  let J := fourSymbolDualObjective a₁ a₂ P
  let B := Icc (-(12/100 : ℝ)) (12/100) ×ˢ Icc 0 (2 * log 2 / P)
  have hPt : 0 < P := (mul_pos (by norm_num : (0 : ℝ) < 12) (inverseGramTrace_pos hd)).trans_le hP
  obtain ⟨μ,hμ,hC⟩ := gaussianMimoCapacity_attained ![a₁,a₂] hPt.le
  obtain ⟨price,hp₀,hp⟩ := gaussianMimoCapacity_has_supergradient ![a₁,a₂] hPt
  obtain ⟨_,hb,_,hMargins⟩ := fourSymbol_localization hd hP hp₀ hp hμ hC
  let b := logOdds (twoOutputCorrelation a₁ a₂ μ)
  let z := (b,price)
  have hz : z ∈ B := ⟨abs_le.mp hb.le,
    ⟨hp₀, twoRowSupergradient_le a₁ a₂ hPt hp⟩⟩
  have hMs (x : Fin 2 → ℝ) (hx : x ∈ μ.toMeasure.support) : absoluteMargins a₁ a₂ x ∈ largeMargins :=
    ⟨(hMargins x hx).1.le,(hMargins x hx).2.le⟩
  have hupper (w : ℝ×ℝ) (hw : w ∈ B) : C P ≤ J w := by
    change gaussianMimoCapacity ![a₁, a₂] P ≤ fourSymbolDualObjective a₁ a₂ P w
    rw [← hC]
    exact achievable_information_le_fourSymbolDualObjective hd hPt.le hμ hMs w hw.2.1
  have hJ : J z = C P := fourSymbolDual_at_optimal_pair hd hPt.le hp₀ hp hμ hC hMs
  change IsLeast (J '' B) (C P)
  refine ⟨⟨z, hz, hJ⟩, ?_⟩
  rintro a ⟨w, hw, hwa⟩
  exact (hupper w hw).trans_eq hwa

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``convexOn_fourSymbolDualObjective, ``fourSymbolDual_strict_midpoint,
      ``fourSymbolDual_unique_pair, ``fourSymbolDual_at_optimal_pair, ``fourSymbolDual_minimum] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
