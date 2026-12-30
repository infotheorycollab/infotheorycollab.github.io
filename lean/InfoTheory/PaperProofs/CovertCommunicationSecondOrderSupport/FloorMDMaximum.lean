import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.FloorMDCritical

/-! Theorem 5(2). Upper bound on the attained, operational one-key message maximum for both conventions at the exact missed-detection floor. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem keyless_md_floor (r : Bool) (B : DMC Bool Y) (W : DMC Bool Z)
    (hb : ∀ y, 0 < B.trans false y) (hw : ∀ z, 0 < W.trans false z)
    (hd : 0 < klNats (dmcRow B true) (dmcRow B false))
    (he : klNats (dmcRow B true) (dmcRow B false) = klNats (dmcRow W true) (dmcRow W false))
    (hvb : 0 < binaryVariance B) (hv : 0 < binaryVariance W)
    (hne : dmcRow W true ≠ dmcRow W false)
    {ε α : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hα : 0 < α) (hα' : α < 1) :
    let b := √(binaryVariance B)*gaussQinv (1-ε)
    let a := stdNormalCDF (b/√(binaryVariance W))
    let δ := (1-α)*(1-a)
    ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      let S := {M | KeylessMeasure B W ε n
        (fun R => 1-α-δ ≤ testingBeta r α (iidDist (dmcRow W false) n) R) M}
      IsGreatest S (sSup S) ∧
        log ((sSup S : ℕ) : ℝ) ≤ C*(n:ℝ)^(1/3:ℝ)*(log n)^(2/3:ℝ) := by
  intro b a δ
  let D := klNats (dmcRow B true) (dmcRow B false)
  let χ := chiSqDivergence (dmcRow W true) (dmcRow W false)
  let t := gaussQinv α
  let g := (t-gaussQinv (α+δ))/√χ
  let cover := fun (n : ℕ) (R : ProbDist (Fin n → Z)) =>
    1-α-δ ≤ testingBeta r α (iidDist (dmcRow W false) n) R
  have hp : 0 < χ := chi_pos_of_ne _ _ hw hne
  have hD : 0 < D := hd
  have ha : 0 < a := (multiTesting_range _).1
  have ha' : a < 1 := (multiTesting_range _).2
  have hδ : 0 < δ := mul_pos (sub_pos.mpr hα') (sub_pos.mpr ha')
  have hδ' : δ < 1-α := by unfold δ; linarith only [mul_pos (sub_pos.mpr hα') ha]
  have hg : 0 < g := div_pos (multiShell_md_threshold hα hδ hδ').1 (sqrt_pos.mpr hp)
  obtain ⟨L,hL,hkey⟩ := keyedMD_thirdOrder r petrov_berryEsseen_finite petrov_berryEsseen_finite
    B W hb hw hne hd hε hε' hα hδ hδ'
  obtain ⟨A,hA,hinv⟩ := floor_inverse hd hvb hg cover
    ⟨L,hL,hkey.mono fun n hn => ⟨hn.1,hn.2.1⟩⟩
  obtain ⟨C,hC,hmd⟩ := floor_md B W hb hw hd he hvb hv hp hε hε' hA hα hα'
  obtain ⟨K,hK,hc⟩ := floor_md_cubic hv hA hp hC b t
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hmd.and (eventually_ge_atTop 1))
  let U := D+|b|+1
  let H := |binaryRate D (binaryVariance B) ε N|+1
  let J := max H (U*K^(2/3:ℝ))
  have hU : 0 < U := by unfold U; positivity
  have hH : 0 < H := by unfold H; positivity
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨J,lt_max_of_lt_left hH,?_⟩
  filter_upwards [hinv,ht.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1] with n hi hl hn
  let S := {M | KeylessMeasure B W ε n (cover n) M}
  let M := sSup S
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn'
  have hl0 := zero_lt_one.trans_le hl
  have hN0 : cover n (iidDist (dmcRow W false) n) := by
    let P := iidDist (dmcRow W false) n
    have htv : finiteTV P.pmf P.pmf ≤ δ := by simpa [finiteTV] using hδ.le
    change 1-α-δ ≤ testingBeta r α P P
    cases r
    · exact betaAlpha_ge_of_finiteTV P P hα.le htv
    · exact randomizedBeta_ge_of_finiteTV P P hα.le htv
  have hm : IsGreatest S M := floor_maximum B W hε.le hε' hN0
  refine ⟨hm,?_⟩
  change log M ≤ J*(n:ℝ)^(1/3:ℝ)*(log n)^(2/3:ℝ)
  by_cases h : binaryRate D (binaryVariance B) ε N ≤ log M
  swap
  · have hJ : H ≤ J := le_max_left _ _
    have hh : log M ≤ H := (not_le.mp h).le.trans
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
    exact hh.trans (hJ.trans ((le_mul_of_one_le_right (hH.le.trans hJ)
      (one_le_rpow hn' (by norm_num : (0:ℝ) ≤ 1/3))).trans
      (le_mul_of_one_le_right (mul_nonneg (hH.le.trans hJ) (by positivity))
        (one_le_rpow hl (by norm_num)))))
  obtain ⟨x,hx,hxm⟩ := binaryRate_exists_ge hd (hN N le_rfl).2 h
  obtain ⟨hu,hx1⟩ := hN x hx
  obtain ⟨hx',hxn⟩ := hi M hm.1 x hx1 hxm
  have hs := hu r hm.1 hx' hxn hxm
  have hcal : 1-α-δ = stdNormalCDF (b/√(binaryVariance W))*stdNormalCDF t := by
    rw [show stdNormalCDF t = 1-α from gaussQinv_cdf hα hα']
    change 1-α-(1-α)*(1-a) = a*(1-α)
    ring
  rw [hcal] at hs
  have hx0 := zero_le_one.trans hx1
  have hscale := floor_md_scale hx0 hn0 hl0 hK (hc hx1 hl (by linarith) hx' hs)
  have hrate : log M ≤ U*x := hxm.trans_le (floor_rate_bounds hd hvb hx1).2
  refine hrate.trans ((mul_le_mul_of_nonneg_left hscale hU.le).trans ?_)
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (by positivity)) (by positivity)

end
open Lean in
run_cmd do
  for decl in [``keyless_md_floor] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
