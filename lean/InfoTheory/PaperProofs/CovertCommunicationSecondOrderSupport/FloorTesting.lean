import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.FloorAverage

/-! Detection-floor converse for total variation and both missed-detection testing conventions. The deterministic test reserves the recognition union's null mass by increasing the Gaussian threshold. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem floor_tv (B : DMC Bool Y) (W : DMC Bool Z)
    (hb : ∀ y, 0 < B.trans false y) (hw : ∀ z, 0 < W.trans false z)
    (hd : 0 < klNats (dmcRow B true) (dmcRow B false))
    (he : klNats (dmcRow B true) (dmcRow B false) = klNats (dmcRow W true) (dmcRow W false))
    (hvb : 0 < binaryVariance B) (hv : 0 < binaryVariance W)
    (hp : 0 < chiSqDivergence (dmcRow W true) (dmcRow W false))
    {ε A : ℝ} (hε : 0 < ε) (hε' : ε < 1) (ha : 0 < A) (t₀ : ℝ) :
    let D := klNats (dmcRow B true) (dmcRow B false)
    let b := √(binaryVariance B)*gaussQinv (1-ε)
    let χ := chiSqDivergence (dmcRow W true) (dmcRow W false)
    ∃ C > 0, ∀ᶠ x : ℝ in atTop, ∀ {n M : ℕ} {δ : ℝ},
      KeylessMeasure B W ε n (fun R => finiteTV R.pmf (iidDist (dmcRow W false) n).pmf ≤ δ) M →
      x ≤ A*√n → 4*x ≤ n → log M = binaryRate D (binaryVariance B) ε x →
      ∀ t : ℝ, t₀ ≤ t → t ≤ √x →
      stdNormalCDF t - floorSelf b (binaryVariance W) x * stdNormalCDF (t-x*√χ/√n) ≤ δ+C/√x := by
  intro D b χ
  obtain ⟨C,hC,h⟩ := floor_average B W hb hw hd he hvb hv hp hε hε' ha t₀
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [h] with x hx n M δ hcode hx' hn hm t ht ht'
  obtain ⟨R,hR,hr⟩ := hx _ hcode hx' hn hm
  obtain ⟨T,hN,hT⟩ := hr t ht ht'
  let N := iidDist (dmcRow W false) n
  have hu : eventMass N T - eventMass R T ≤ δ := by
    change finiteTV R.pmf N.pmf ≤ δ at hR
    rw [finiteTV_eq_null_shortfall] at hR
    rw [eventMass,eventMass,← sum_sub_distrib]
    refine le_trans ?_ hR
    exact le_trans (sum_le_sum fun z _ => le_max_left _ (0:ℝ))
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => le_max_right _ _))
  change _ ≤ eventMass N T at hN
  rw [mul_div_assoc 2 C]
  linarith only [hu,hN,hT]

theorem floor_md (B : DMC Bool Y) (W : DMC Bool Z)
    (hb : ∀ y, 0 < B.trans false y) (hw : ∀ z, 0 < W.trans false z)
    (hd : 0 < klNats (dmcRow B true) (dmcRow B false))
    (he : klNats (dmcRow B true) (dmcRow B false) = klNats (dmcRow W true) (dmcRow W false))
    (hvb : 0 < binaryVariance B) (hv : 0 < binaryVariance W)
    (hp : 0 < chiSqDivergence (dmcRow W true) (dmcRow W false))
    {ε A : ℝ} (hε : 0 < ε) (hε' : ε < 1) (ha : 0 < A)
    {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    let D := klNats (dmcRow B true) (dmcRow B false)
    let b := √(binaryVariance B)*gaussQinv (1-ε)
    let χ := chiSqDivergence (dmcRow W true) (dmcRow W false)
    let t := gaussQinv α
    ∃ C > 0, ∀ᶠ x : ℝ in atTop, ∀ {n M : ℕ} {δ : ℝ} (r : Bool),
      KeylessMeasure B W ε n (fun R => 1-α-δ ≤ testingBeta r α (iidDist (dmcRow W false) n) R) M →
      x ≤ A*√n → 4*x ≤ n → log M = binaryRate D (binaryVariance B) ε x →
      1-α-δ ≤ floorSelf b (binaryVariance W) x * stdNormalCDF (t-x*√χ/√n)+C/√x := by
  intro D b χ t
  obtain ⟨C,hC,h⟩ := floor_average B W hb hw hd he hvb hv hp hε hε' ha t
  let p := gaussianPdf1D 1 (|t|+1)
  have hpos : 0 < p := gaussianPdf1D_pos (by norm_num) _
  let J := C/p
  have hJ : 0 < J := div_pos hC hpos
  have heq : p*J = C := mul_div_cancel₀ _ hpos.ne'
  refine ⟨C+J,by positivity,?_⟩
  filter_upwards [h,Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop J),
    Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop (|t|+1))]
    with x hx hj hj' n M δ r hcode hx' hn hm
  have hx0 := hJ.trans_le hj
  have h1 : t ≤ t+J/√x := le_add_of_nonneg_right (by positivity)
  have h2 : t+J/√x ≤ |t|+1 := add_le_add (le_abs_self _) ((div_le_one hx0).mpr hj)
  have h3 : p*((t+J/√x)-t) ≤ stdNormalCDF (t+J/√x)-stdNormalCDF t :=
    (normalCDF_increment_bounds h1 (by linarith [neg_le_abs t] : -(|t|+1) ≤ t) h2).1
  rw [add_sub_cancel_left,← mul_div_assoc,heq] at h3
  obtain ⟨R,hR,hr⟩ := hx _ hcode hx' hn hm
  obtain ⟨T,hN,hT⟩ := hr _ h1 (h2.trans hj')
  let N := iidDist (dmcRow W false) n
  have ht : stdNormalCDF t = 1-α := gaussQinv_cdf hα hα'
  have hle : eventMass N Tᶜ ≤ α := by
    have hc : eventMass N Tᶜ = 1-eventMass N T := by
      rw [eq_sub_iff_add_eq,eventMass,eventMass,add_comm,sum_add_sum_compl,N.sum_one]
    change _ ≤ eventMass N T at hN
    linarith only [hc,hN,h3,ht]
  have hh : 1-α-δ ≤ betaAlpha α N.pmf R.pmf := by
    change 1-α-δ ≤ testingBeta r α N R at hR
    cases r with
    | false => exact hR
    | true => exact hR.trans (randomizedBeta_le_deterministic _ _ _ hα.le)
  have hmass : 1-α-δ ≤ eventMass R T := by
    refine hh.trans (csInf_le ?_ ?_)
    · refine ⟨0,?_⟩
      rintro _ ⟨f,_,rfl⟩
      exact sum_nonneg fun z _ => by split <;> first | exact R.nonneg _ | exact le_rfl
    · refine ⟨fun z => decide (z ∈ T),?_,?_⟩
      · rw [eventMass,show Tᶜ = univ.filter (fun z => z ∉ T) by ext; simp,sum_filter] at hle
        simpa only [decide_eq_true_eq,ite_not] using hle
      · rw [eventMass,show T = univ.filter (fun z => z ∈ T) by ext; simp]
        simp [sum_filter]
  have hinc : stdNormalCDF (t+J/√x-x*√χ/√n) ≤ stdNormalCDF (t-x*√χ/√n)+J/√x :=
    floor_cdf_upper (by positivity) (by linarith)
  have ha0 : 0 < floorSelf b (binaryVariance W) x := (multiTesting_range _).1
  have ha1 : floorSelf b (binaryVariance W) x ≤ 1 := (multiTesting_range _).2.le
  rw [add_div]
  linarith only [hmass,hT,mul_le_mul_of_nonneg_left hinc ha0.le,
    mul_le_mul_of_nonneg_right ha1 (show 0 ≤ J/√x by positivity)]

end
open Lean in
run_cmd do
  for decl in [``floor_tv,
      ``floor_md] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
