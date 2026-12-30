import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ModerateInverse

/-! Deterministic likelihood cutoff. A weight within n^(1/4) below any inverse of the true rate suffices. No upper weight truncation is needed. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem moderate_cutoff {A D V a H k c : ℝ} (hA : 0 < A) (hd : 0 < D) (hv : 0 < V)
    (ha : a ≤ 1/4) (hH : 0 < H) (hk : 0 < k) (hc : k < c) (U ε : ℝ) :
    ∃ B > 0, ∀ᶠ n : ℕ in atTop, ∀ x w : ℝ,
      1 ≤ x → A*√n ≤ x + H*moderateGap a n → x-w ≤ (n:ℝ)^(1/4:ℝ) →
      B*√n ≤ w ∧ k*√(A*V)*((n:ℝ)^(1/4:ℝ)*√(log n)) +
        binaryRate D U ε x + (n:ℝ)^(1/4:ℝ) ≤ w*D + √(w*V)*(c*√(log n)) := by
  obtain ⟨u,hu,hu'⟩ := exists_between hc
  have hc0 := hk.trans hc
  have hu0 := hk.trans hu
  let ρ := u/c
  have hp : 0 < ρ := div_pos hu0 hc0
  have hp' : ρ < 1 := (div_lt_one hc0).mpr hu'
  let B := ρ^2 * A
  have hb : 0 < B := by unfold B; positivity
  have hdiff : 0 < A-B := by unfold B; exact sub_pos.mpr (mul_lt_of_lt_one_left hA (by nlinarith))
  let b := √U*gaussQinv (1-ε)
  let L := |b|+1
  have hL : 0 < L := by unfold L; positivity
  let G := (D+L+1)/√B + L
  have hG : 0 < G := by unfold G; positivity
  let J := (c-k/ρ)*√V
  have hJ : 0 < J := by
    apply mul_pos _ (sqrt_pos.mpr hv)
    apply sub_pos.mpr
    rw [div_lt_iff₀ hp,show c*ρ = u from mul_div_cancel₀ _ hc0.ne']
    exact hu
  let q := fun n : ℕ => (n:ℝ)^(1/4:ℝ)
  have hq : Tendsto q atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => √(log n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have ht : Tendsto (fun n : ℕ => log n/q n) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/4)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  refine ⟨B,hb,?_⟩
  filter_upwards [hq.eventually (eventually_ge_atTop ((2*H+1)/(A-B))),
    hl.eventually (eventually_ge_atTop (G/J)),ht.eventually (gt_mem_nhds zero_lt_one),
    eventually_gt_atTop 1] with n h1 h2 h3 hn x w hx hgap hw
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans hn'
  have hqn : 0 < q n := by unfold q; positivity
  have hqs : √(√n) = q n := by
    unfold q
    rw [sqrt_eq_rpow,sqrt_eq_rpow,← Real.rpow_mul hn0.le]; norm_num
  have he : (q n)^2 = √n := by rw [← hqs,sq_sqrt (sqrt_nonneg _)]
  have hgn : moderateGap a n ≤ 2*q n := by
    have h := (div_lt_iff₀ hqn).mp h3
    have ha' : (n:ℝ)^a ≤ q n := Real.rpow_le_rpow_of_exponent_le hn'.le ha
    unfold moderateGap
    linarith only [ha',h]
  change x-w ≤ q n at hw
  have hlow : B*√n ≤ w := by
    have hx' := mul_le_mul_of_nonneg_right ((div_le_iff₀ hdiff).mp h1) hqn.le
    rw [mul_right_comm (q n),← pow_two,he] at hx'
    linarith only [hx',hw,hgap,mul_le_mul_of_nonneg_left hgn hH.le]
  refine ⟨hlow,?_⟩
  have hw0 := (show 0 < B*√n by positivity).trans_le hlow
  have hroot := sqrt_le_sqrt hlow
  rw [sqrt_mul hb.le,hqs] at hroot
  have hqr : q n ≤ √w/√B := (le_div_iff₀ (sqrt_pos.mpr hb)).mpr (by rw [mul_comm]; exact hroot)
  have hx' : √x ≤ √w+q n := by
    apply sqrt_le_iff.mpr
    have hq1 : 1 ≤ q n := Real.one_le_rpow hn'.le (by norm_num)
    refine ⟨by positivity,?_⟩
    nlinarith only [hw,hq1,sq_sqrt hw0.le,mul_pos (sqrt_pos.mpr hw0) hqn]
  have hrate : binaryRate D U ε x + q n ≤ w*D + G*√w := by
    have hlog := log_le_sub_one_of_pos (sqrt_pos.mpr (zero_lt_one.trans_le hx))
    rw [log_sqrt (zero_le_one.trans hx)] at hlog
    have h := mul_le_mul_of_nonneg_left hqr (by positivity : 0 ≤ D+L+1)
    rw [← mul_div_assoc,← div_mul_eq_mul_div] at h
    have hterm := mul_le_mul_of_nonneg_left hx' hL.le
    change D*x + b*√x + (if 0 < U then (1:ℝ)/2 else 0)*log x + q n ≤ _
    unfold G L
    unfold L at h hterm
    split <;> linarith only [hlog,h,hterm,mul_le_mul_of_nonneg_left hw hd.le,
      mul_le_mul_of_nonneg_right (le_abs_self b) (sqrt_nonneg x),sqrt_nonneg x]
  have hkey : k*√(A*V)*q n ≤ k/ρ*√(w*V) := by
    rw [sqrt_mul hw0.le,sqrt_mul hA.le]
    rw [show √B = ρ*√A by unfold B; rw [sqrt_mul (sq_nonneg _),sqrt_sq hp.le]] at hroot
    have h := mul_le_mul_of_nonneg_left hroot (show 0 ≤ k*√V by positivity)
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    linarith only [h]
  have hu'' := mul_le_mul_of_nonneg_right ((div_le_iff₀ hJ).mp h2) (sqrt_nonneg w)
  unfold J at hu''
  have h := mul_le_mul_of_nonneg_right hkey (sqrt_nonneg (log n))
  rw [sqrt_mul hw0.le] at h ⊢
  change k*√(A*V)*(q n*√(log n)) + binaryRate D U ε x + q n ≤ _
  linarith only [hu'',h,hrate]

end
open Lean in
run_cmd do
  for decl in [``moderate_cutoff] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
