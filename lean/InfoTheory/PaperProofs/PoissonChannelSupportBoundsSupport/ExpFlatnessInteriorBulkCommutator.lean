import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.DigammaBulkAssembly

/-!
# Localizing a normalized Poisson commutator on arbitrary root windows
-/

open scoped Topology
open Filter Finset

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- A fixed fractional window containing the root cutoff captures the
weighted commutator up to an error of order the reciprocal root width. -/
theorem fractional_commutator_localized (hρ : DigammaInfDivInput) {lam₀ l a b r L : ℝ}
    (hlam : 0 ≤ lam₀) (hl : 0 ≤ l) (hla : l < a) (hab : a ≤ b) (hbr : b < r)
    (hr : r < 1) (hL : 0 ≤ L) :
    ∃ R₀ C : ℝ, 1 ≤ R₀ ∧ 0 < C ∧
      ∀ {A : ℝ}, 1 ≤ A → ∀ (opt : ShamaiOptimizer lam₀ A) {R : ℝ}, R₀ ≤ R →
        ∀ (S : Finset ℕ), (∀ y : ℕ, y ∈ S ↔ l * R ≤ rootCoord (y : ℝ) ∧ rootCoord (y : ℝ) ≤ r * R) →
          ∀ (ξ : ℝ → ℝ), (∀ s t, |ξ s - ξ t| ≤ L * |s - t|) →
            (∀ s t, s ≤ a → t ≤ a → ξ s = ξ t) →
            (∀ s t, b ≤ s → b ≤ t → ξ s = ξ t) →
            |∑' y : ℕ, commutatorOp hρ opt (fun t => ξ (rootCoord t / R)) y * opt.logRatio y| ≤
              (C / R) * ((∑ y ∈ S, digammaWeight y * |opt.logRatio y|) + 1) := by
  classical
  obtain ⟨K, hK, hg⟩ := rescaledLogRatio_quad_bound hlam
  obtain ⟨J, hJ, hcomm⟩ := abs_commutatorOp_le
  have hb : 0 < b := (hl.trans_lt hla).trans_le hab
  let β := min ((a - l) ^ 2 / 8) ((r - b) ^ 2 / 16)
  have hβ : 0 < β := lt_min (by positivity [sub_pos.mpr hla]) (by positivity [sub_pos.mpr hbr])
  have ht' : ∀ᶠ u : ℝ in atTop, u ^ 6 * Real.exp (-β * u ^ 2) ≤ 1 := by
    have ht2 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 β hβ).comp
      (tendsto_pow_atTop (show (2 : ℕ) ≠ 0 by norm_num) : Tendsto (fun t : ℝ => t ^ 2) atTop atTop)
    have he := ht2.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [he] with u hu
    change (u ^ 2) ^ (3 : ℝ) * Real.exp (-β * u ^ 2) ≤ 1 at hu
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul] at hu
    exact hu
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 ht'
  let R₀ := max 1 (max (1 / b) R₁)
  let C := J * L * (1 + 100000008 * K) + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨R₀, C, le_max_left _ _, hC, ?_⟩
  intro A hA opt R hR₀ S hS ξ hLip hconst₁ hconst₂
  have hRle : 1 ≤ R := (le_max_left _ _).trans hR₀
  have hR : 0 < R := zero_lt_one.trans_le hRle
  have hbr₁ : 1 ≤ b * R := by
    rw [mul_comm b R, ← div_le_iff₀ hb]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans hR₀
  have hdecay := hR₁ R (((le_max_right _ _).trans (le_max_right _ _)).trans hR₀)
  let F := fun y : ℕ => commutatorOp hρ opt (fun t => ξ (rootCoord t / R)) y * opt.logRatio y
  let D := fun y : ℕ => distToIcc (rootCoord (y : ℝ)) (a * R) (b * R)
  let P := fun y : ℕ => digammaWeight y * |opt.logRatio y|
  let G := fun y : ℕ => if b * R + (r - b) * R ≤ rootCoord (y : ℝ) then
    digammaWeight y * (1 + (y : ℝ)) ^ 2 *
      Real.exp (-((rootCoord (y : ℝ) - b * R) ^ 2) / 8) else 0
  let U := fun y : ℕ => if y ∈ Finset.range (Nat.floor (R ^ 2) + 1) then
    4 * R ^ 4 * Real.exp (-β * R ^ 2) else 0
  let PS := fun y : ℕ => if y ∈ S then P y else 0
  have hF (y : ℕ) : |F y| ≤ (J * L / R) * P y * Real.exp (-(D y ^ 2) / 8) := by
    dsimp [F, D, P]
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right
      (hcomm hρ hlam (zero_lt_one.trans_le hA) opt hL hab hR hLip hconst₁ hconst₂ y)
      (abs_nonneg _)).trans_eq (by ring)
  obtain ⟨hGs, hGbd⟩ := tail_weighted_quad_gauss_le hbr₁ (show 0 ≤ (r - b) * R by positivity [sub_pos.mpr hbr])
  have hGnn (y : ℕ) : 0 ≤ G y := by dsimp [G]; split_ifs <;> positivity [digammaWeight_pos y]
  have hUnn (y : ℕ) : 0 ≤ U y := by dsimp [U]; split_ifs <;> positivity
  have hPSnn (y : ℕ) : 0 ≤ PS y := by dsimp [PS, P]; split_ifs <;> positivity [digammaWeight_pos y]
  have hUs : Summable U := summable_of_ne_finset_zero (s := Finset.range (Nat.floor (R ^ 2) + 1))
    (fun y hy => if_neg hy)
  have hPSs : Summable PS := summable_of_ne_finset_zero (s := S) (fun y hy => if_neg hy)
  have hcoeff : 0 ≤ J * L / R := by positivity
  have hmajor (y : ℕ) : |F y| ≤ (J * L / R) * (PS y + K * (U y + G y)) := by
    by_cases hy : y ∈ S
    · have hi : PS y = P y := if_pos hy
      rw [hi]
      refine (hF y).trans ((mul_le_of_le_one_right (by positivity [digammaWeight_pos y])
        (Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg (D y)]))).trans ?_)
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hK.le (add_nonneg (hUnn y) (hGnn y)))) hcoeff
    have hp : PS y = 0 := if_neg hy
    rw [hp, zero_add]
    by_cases hlo : rootCoord (y : ℝ) < l * R
    · have hD : (a - l) * R ≤ D y := by
        change _ ≤ distToIcc _ _ _
        exact (by nlinarith only [hlo] : (a - l) * R ≤ a * R - rootCoord (y : ℝ)).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      have hexp : Real.exp (-(D y ^ 2) / 8) ≤ Real.exp (-β * R ^ 2) := by
        apply Real.exp_le_exp.mpr
        have he := pow_le_pow_left₀ (show 0 ≤ (a - l) * R by positivity [sub_pos.mpr hla]) hD 2
        have hb := mul_le_mul_of_nonneg_right (min_le_left ((a - l) ^ 2 / 8) ((r - b) ^ 2 / 16)) (sq_nonneg R)
        dsimp [β]
        nlinarith only [he, hb]
      have hr₀ : rootCoord (y : ℝ) ≤ R := hlo.le.trans
        (mul_le_of_le_one_left hR.le (by linarith only [hla, hab, hbr, hr]))
      unfold rootCoord at hr₀
      have hsquare := pow_le_pow_left₀ (show 0 ≤ 2 * Real.sqrt (y : ℝ) by positivity) hr₀ 2
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg y)] at hsquare
      have hyR : (y : ℝ) ≤ R ^ 2 := by nlinarith only [hsquare, sq_nonneg R]
      have hmem : y ∈ Finset.range (Nat.floor (R ^ 2) + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor hyR))
      have hUy : U y = 4 * R ^ 4 * Real.exp (-β * R ^ 2) := if_pos hmem
      have hpoly : (1 + (y : ℝ)) ^ 2 ≤ 4 * R ^ 4 := by
        calc _ ≤ (2 * R ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by nlinarith only [hyR, hRle]) 2
          _ = _ := by ring
      have hq₁ : digammaWeight y ≤ 1 := by
        rcases Nat.eq_zero_or_pos y with rfl | hy₀
        · simp [digammaWeight]
        · exact (digammaWeight_le_poissonPmf_diag hy₀).trans (poissonPmf_le_one (Nat.cast_nonneg y) y)
      have hpy : P y ≤ K * (4 * R ^ 4) := by
        dsimp [P]
        exact (mul_le_mul hq₁ ((hg hA opt y).trans (mul_le_mul_of_nonneg_left hpoly hK.le))
          (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      calc
        _ ≤ (J * L / R) * P y * Real.exp (-(D y ^ 2) / 8) := hF y
        _ ≤ (J * L / R) * (K * (4 * R ^ 4)) * Real.exp (-β * R ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpy hcoeff) hexp (Real.exp_pos _).le (by positivity)
        _ = (J * L / R) * (K * U y) := by rw [hUy]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hGnn y)) hK.le) hcoeff
    · have hroot : r * R < rootCoord (y : ℝ) :=
        lt_of_not_ge (fun hy' => hy ((hS y).mpr ⟨not_lt.mp hlo, hy'⟩))
      have hrge : b * R + (r - b) * R ≤ rootCoord (y : ℝ) := by linarith only [hroot]
      have hD : rootCoord (y : ℝ) - b * R ≤ D y := (le_max_right _ _).trans (le_max_right _ _)
      have hexp : Real.exp (-(D y ^ 2) / 8) ≤ Real.exp (-((rootCoord (y : ℝ) - b * R) ^ 2) / 8) := by
        have hh : 0 ≤ rootCoord (y : ℝ) - b * R := by
          have h := mul_le_mul_of_nonneg_right hbr.le hR.le
          linarith only [h, hroot]
        exact Real.exp_le_exp.mpr (by linarith only [pow_le_pow_left₀ hh hD 2])
      have hp' : P y ≤ digammaWeight y * (K * (1 + (y : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left (hg hA opt y) (digammaWeight_pos y).le
      calc
        _ ≤ (J * L / R) * P y * Real.exp (-(D y ^ 2) / 8) := hF y
        _ ≤ (J * L / R) * (digammaWeight y * (K * (1 + (y : ℝ)) ^ 2)) *
            Real.exp (-((rootCoord (y : ℝ) - b * R) ^ 2) / 8) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hp' hcoeff) hexp (Real.exp_pos _).le (by positivity [digammaWeight_pos y])
        _ = (J * L / R) * (K * G y) := by dsimp [G]; rw [if_pos hrge]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hUnn y)) hK.le) hcoeff
  have hUsum : (∑' y, U y) ≤ 8 := by
    have hsum : (∑' y, U y) = ((Nat.floor (R ^ 2) + 1 : ℕ) : ℝ) *
        (4 * R ^ 4 * Real.exp (-β * R ^ 2)) := by
      rw [tsum_eq_sum (s := Finset.range (Nat.floor (R ^ 2) + 1)) (fun y hy => if_neg hy)]
      exact (Finset.sum_congr rfl (fun y hy => if_pos hy)).trans (by simp [nsmul_eq_mul])
    have hN : ((Nat.floor (R ^ 2) + 1 : ℕ) : ℝ) ≤ 2 * R ^ 2 := by
      push_cast; nlinarith only [Nat.floor_le (sq_nonneg R), hRle]
    rw [hsum]
    exact (mul_le_mul_of_nonneg_right hN (by positivity)).trans (by nlinarith only [hdecay])
  have hGsum : (∑' y, G y) ≤ 100000000 := by
    have hpow : (b * R) ^ 4 ≤ R ^ 6 :=
      (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left hR.le (hbr.le.trans hr.le)) 4).trans
      (pow_le_pow_right₀ hRle (by norm_num))
    have hexp : Real.exp (-(((r - b) * R) ^ 2) / 16) ≤ Real.exp (-β * R ^ 2) := by
      have h := mul_le_mul_of_nonneg_right (min_le_right ((a - l) ^ 2 / 8) ((r - b) ^ 2 / 16)) (sq_nonneg R)
      exact Real.exp_le_exp.mpr (by dsimp [β]; nlinarith only [h])
    refine hGbd.trans ?_
    nlinarith only [mul_le_mul hpow hexp (Real.exp_pos _).le (pow_nonneg hR.le 6), hdecay]
  have hsumPS : (∑' y, PS y) = ∑ y ∈ S, P y := by
    rw [tsum_eq_sum (s := S) (fun y hy => if_neg hy)]
    exact Finset.sum_congr rfl fun y hy => if_pos hy
  have henv := (hPSs.add ((hUs.add hGs).mul_left K)).mul_left (J * L / R)
  have hFs := henv.of_nonneg_of_le (fun y => abs_nonneg (F y)) hmajor
  have hsum := hFs.tsum_le_tsum hmajor henv
  rw [tsum_mul_left, Summable.tsum_add hPSs ((hUs.add hGs).mul_left K), tsum_mul_left,
    Summable.tsum_add hUs hGs, hsumPS] at hsum
  have hnorm : |∑' y, F y| ≤ ∑' y, |F y| := by
    simp only [← Real.norm_eq_abs] at hFs ⊢
    exact norm_tsum_le_tsum_norm hFs
  have hpnn := Finset.sum_nonneg fun y (_ : y ∈ S) => (show 0 ≤ P y by dsimp [P]; positivity [digammaWeight_pos y])
  refine (hnorm.trans hsum).trans ?_
  have ht1 : K * ((∑' y, U y) + (∑' y, G y)) ≤ K * 100000008 :=
    mul_le_mul_of_nonneg_left (by linarith only [hUsum, hGsum]) hK.le
  calc
    _ ≤ (J * L / R) * ((∑ y ∈ S, P y) + K * 100000008) := by
      exact mul_le_mul_of_nonneg_left (add_le_add_right ht1 _) hcoeff
    _ ≤ (C / R) * ((∑ y ∈ S, P y) + 1) := by
      let p := ∑ y ∈ S, P y
      change (J * L / R) * (p + K * 100000008) ≤ (C / R) * (p + 1)
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hR.le
      dsimp [C]
      have hp : 0 ≤ p := hpnn
      nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hJ.le hL) hK.le) hp,
        mul_nonneg hJ.le hL, hp]

run_cmd do
  let declaration := ``fractional_commutator_localized
  let extra := (← Lean.collectAxioms declaration).filter
    (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
  unless extra.isEmpty do
    throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
