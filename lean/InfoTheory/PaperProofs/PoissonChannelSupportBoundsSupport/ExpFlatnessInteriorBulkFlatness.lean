import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorBulkEnergy
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorBulkLogMass
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorBulkRatio

/-!
# Unweighted flatness on every fixed fractional Poisson count interval
-/

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private noncomputable def fractionalRootWindow (R l r : ℝ) : Finset ℕ :=
  (Finset.range (Nat.floor (R ^ 2) + 1)).filter
    (fun y : ℕ => l * R ≤ rootCoord (y : ℝ) ∧ rootCoord (y : ℝ) ≤ r * R)

private theorem mem_fractionalRootWindow {R l r : ℝ} (hR : 0 ≤ R) (hr : r ≤ 1) {y : ℕ} :
    y ∈ fractionalRootWindow R l r ↔ l * R ≤ rootCoord (y : ℝ) ∧ rootCoord (y : ℝ) ≤ r * R := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_, h⟩⟩
  have hroot : rootCoord (y : ℝ) ≤ R := h.2.trans (mul_le_of_le_one_left hR hr)
  unfold rootCoord at hroot
  have hsq := pow_le_pow_left₀ (show 0 ≤ 2 * Real.sqrt (y : ℝ) by positivity) hroot 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg y)] at hsq
  exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor (by nlinarith only [hsq, sq_nonneg R])))

private theorem root_window_reference_mass_le {l r R : ℝ} (hl : 0 < l) (hR : 1 ≤ R)
    (hc : 2 ≤ l * R) : ∑ y ∈ fractionalRootWindow R l r, digammaWeight y ≤ 8 * R / l := by
  let S := fractionalRootWindow R l r
  have hR₀ := zero_lt_one.trans_le hR
  have hpt (y : ℕ) (hy : y ∈ S) : digammaWeight y ≤ 4 / (l * R) := by
    have hlow := (Finset.mem_filter.mp hy).2.1
    have hy₀ : 0 < y := by
      by_contra! hy'
      have hyz : y = 0 := by omega
      subst y
      simp only [rootCoord, Nat.cast_zero, Real.sqrt_zero, mul_zero] at hlow
      linarith only [hc, hlow]
    have hdiv : l * R ≤ 2 * (1 + Real.sqrt (y : ℝ)) := by unfold rootCoord at hlow; linarith only [hlow]
    calc
      _ ≤ 2 / (1 + Real.sqrt (y : ℝ)) := (digammaWeight_le_poissonPmf_diag hy₀).trans (poissonPmf_diag_le y)
      _ ≤ _ := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [hdiv]
  have hn : (S.card : ℝ) ≤ 2 * R ^ 2 := by
    have hcard : S.card ≤ Nat.floor (R ^ 2) + 1 :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_range (Nat.floor (R ^ 2) + 1))
    have hcard' : (S.card : ℝ) ≤ (Nat.floor (R ^ 2) : ℝ) + 1 := by exact_mod_cast hcard
    nlinarith only [hcard', Nat.floor_le (sq_nonneg R), hR]
  calc
    _ ≤ ∑ _y ∈ S, 4 / (l * R) := Finset.sum_le_sum hpt
    _ = (S.card : ℝ) * (4 / (l * R)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * R ^ 2) * (4 / (l * R)) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by field_simp [hl.ne', hR₀.ne']; ring

/-- Two nested bumps give a vanishing symmetrized divergence sum on any
fixed compact fractional root window. -/
theorem fractional_root_symKL_le (hρ : DigammaInfDivInput) {lam₀ u v : ℝ}
    (hlam : 0 ≤ lam₀) (hu : 0 < u) (huv : u ≤ v) (hv : v < 1) :
    ∃ R₀ D : ℝ, 1 ≤ R₀ ∧ 0 < D ∧
      ∀ {A : ℝ}, 1 ≤ A → ∀ opt : ShamaiOptimizer lam₀ A,
        let R := 2 * Real.sqrt (A + lam₀)
        R₀ ≤ R → ∀ V : Finset ℕ,
        (∀ y ∈ V, u * R ≤ rootCoord (y : ℝ) ∧ rootCoord (y : ℝ) ≤ v * R) →
        ∑ y ∈ V, symKL (opt.rescaledQ y) (digammaWeight y) ≤ D / Real.sqrt R := by
  let l₂ := u / 4
  let a₂ := u / 2
  let b₂ := (2 * v + 1) / 3
  let r₂ := (v + 2) / 3
  let l₁ := u / 16
  let a₁ := u / 8
  let b₁ := (r₂ + 1) / 2
  let r₁ := (b₁ + 1) / 2
  have hl₁ : 0 < l₁ := by dsimp [l₁]; positivity
  have hl₂ : 0 < l₂ := by dsimp [l₂]; positivity
  have ha₁ : 0 < a₁ := by dsimp [a₁]; positivity
  have hla₁ : l₁ < a₁ := by dsimp [l₁, a₁]; linarith
  have hal : a₁ < l₂ := by dsimp [a₁, l₂]; linarith
  have hlr : l₂ ≤ r₂ := by dsimp [l₂, r₂]; linarith
  have hr₁ : r₁ < 1 := by dsimp [r₁, b₁, r₂]; linarith
  have hr₂ : r₂ < 1 := by dsimp [r₂]; linarith
  have hr'b : r₂ < b₁ := by dsimp [b₁]; linarith
  have hbr : b₁ < r₁ := by dsimp [r₁, b₁]; linarith
  have hlr₁ : l₁ ≤ r₁ := hla₁.le.trans (hal.le.trans (hlr.trans (hr'b.le.trans hbr.le)))
  have hla₂ : l₂ < a₂ := by dsimp [l₂, a₂]; linarith
  have hau : a₂ < u := by dsimp [a₂]; linarith
  have hvb : v < b₂ := by dsimp [b₂]; linarith
  have hb'r : b₂ < r₂ := by dsimp [b₂, r₂]; linarith
  obtain ⟨Tlog, K, hTlog, hK, hlog⟩ := fractional_root_log_mass_le hlam hl₁ hlr₁ hr₁
  obtain ⟨T₁, C₁, hT₁, hC₁, hpass₁⟩ := fractional_bump_energy_le hρ hlam hl₁.le hla₁ hal hlr hr'b hbr hr₁
  obtain ⟨T₂, C₂, hT₂, hC₂, hpass₂⟩ := fractional_bump_energy_le hρ hlam hl₂.le hla₂ hau huv hvb hb'r hr₂
  let Tdark := 2 * Real.sqrt (lam₀ / a₁ ^ 2)
  let R₀ := max (max Tlog T₁) (max T₂ (max Tdark (2 / l₂)))
  let M := C₁ * (K + 1)
  let G := 2 * M + Real.sqrt (16 * M / l₂)
  have hM : 0 < M := by dsimp [M]; positivity
  have hG : 0 < G := by dsimp [G]; positivity
  refine ⟨R₀, C₂ * (G + 1), hTlog.trans ((le_max_left _ _).trans (le_max_left _ _)), by positivity, ?_⟩
  intro A hA opt R hR₀ V hV
  let B := A + lam₀
  have hB : 0 < B := by dsimp [B]; linarith
  have hR : 0 < R := by dsimp [R]; positivity
  have hTlog' : Tlog ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hR₀
  have hR₁ : 1 ≤ R := hTlog.trans hTlog'
  have hRdark : Tdark ≤ R := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hR₀
  have hdark : lam₀ ≤ a₁ ^ 2 * B := by
    have hs := pow_le_pow_left₀ (show 0 ≤ Tdark by dsimp [Tdark]; positivity) hRdark 2
    dsimp [Tdark, R] at hs
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hs
    have hdiv : lam₀ / a₁ ^ 2 ≤ B := by dsimp [B]; linarith only [hs]
    exact (mul_comm B (a₁ ^ 2)) ▸ (div_le_iff₀ (sq_pos_of_pos ha₁)).mp hdiv
  have hdark₂ : lam₀ ≤ a₂ ^ 2 * B := hdark.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ ha₁.le (hal.le.trans hla₂.le) 2) hB.le)
  have hlow : 2 ≤ l₂ * R := by
    rw [mul_comm l₂ R, ← div_le_iff₀ hl₂]
    exact ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hR₀
  let S₁ := fractionalRootWindow R l₁ r₁
  let S₂ := fractionalRootWindow R l₂ r₂
  let logMass (S : Finset ℕ) := ∑ y ∈ S, digammaWeight y * |opt.logRatio y|
  have hS₁ (y : ℕ) : y ∈ S₁ ↔ l₁ * R ≤ rootCoord (y : ℝ) ∧ rootCoord (y : ℝ) ≤ r₁ * R :=
    mem_fractionalRootWindow hR.le hr₁.le
  have hS₂ (y : ℕ) : y ∈ S₂ ↔ l₂ * R ≤ rootCoord (y : ℝ) ∧ rootCoord (y : ℝ) ≤ r₂ * R :=
    mem_fractionalRootWindow hR.le hr₂.le
  have hlog₁ : logMass S₁ ≤ K * R := hlog (zero_lt_one.trans_le hA) opt hTlog' S₁ (fun y hy => (hS₁ y).mp hy)
  have hJ₁ := hpass₁ hA opt (((le_max_right _ _).trans (le_max_left _ _)).trans hR₀) hdark
    S₁ S₂ hS₁ (fun y hy => (hS₂ y).mp hy)
  have hJ2 : (∑ y ∈ S₂, symKL (opt.rescaledQ y) (digammaWeight y)) ≤ M := by
    refine hJ₁.trans ?_
    change C₁ / R * (logMass S₁ + 1) ≤ C₁ * (K + 1)
    have h := mul_le_mul_of_nonneg_left (show logMass S₁ + 1 ≤ (K + 1) * R by linarith only [hlog₁, hR₁])
      (show 0 ≤ C₁ / R by positivity)
    exact h.trans_eq (by field_simp [hR.ne'])
  have hmass : (∑ y ∈ S₂, digammaWeight y) ≤ 8 * R / l₂ := root_window_reference_mass_le hl₂ hR₁ hlow
  have hlog₂ : logMass S₂ ≤ G * Real.sqrt R := by
    have hlog₂ := weighted_abs_logRatio_sum_le_of_symKL hlam (zero_lt_one.trans_le hA) hM.le opt S₂ hJ2
    have hroot : Real.sqrt (2 * M * ∑ y ∈ S₂, digammaWeight y) ≤ Real.sqrt (16 * M / l₂) * Real.sqrt R := by
      rw [← Real.sqrt_mul (show 0 ≤ 16 * M / l₂ by positivity)]
      exact Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left hmass (by positivity)).trans_eq (by ring))
    have hsqrtR : 1 ≤ Real.sqrt R := Real.one_le_sqrt.mpr hR₁
    change logMass S₂ ≤ (2 * M + Real.sqrt (16 * M / l₂)) * Real.sqrt R
    nlinarith only [hlog₂, hroot, mul_le_mul_of_nonneg_left hsqrtR (show 0 ≤ 2 * M by positivity)]
  have hpass := hpass₂ hA opt (((le_max_left _ _).trans (le_max_right _ _)).trans hR₀) hdark₂ S₂ V hS₂ hV
  refine hpass.trans ?_
  have hG' : logMass S₂ + 1 ≤ (G + 1) * Real.sqrt R := by
    linarith only [hlog₂, Real.one_le_sqrt.mpr hR₁]
  have hr : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  refine (mul_le_mul_of_nonneg_left hG' (by positivity : 0 ≤ C₂ / R)).trans_eq ?_
  apply (eq_div_iff hr.ne').mpr
  calc C₂ / R * ((G + 1) * Real.sqrt R) * Real.sqrt R =
      C₂ / R * (G + 1) * (Real.sqrt R * Real.sqrt R) := by ring
    _ = _ := by rw [Real.mul_self_sqrt hR.le]; field_simp

/-- The relative rescaled output error tends uniformly to zero on every
fixed compact fractional interval strictly between zero and the peak. -/
theorem fractional_bulk_rescaled_ratio_eventually_le (hρ : DigammaInfDivInput)
    {lam₀ a b ε : ℝ} (hlam : 0 ≤ lam₀) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (hε : 0 < ε) :
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ {A : ℝ}, 1 ≤ A → B₀ ≤ A + lam₀ → ∀ opt : ShamaiOptimizer lam₀ A,
      ∀ y₀ : ℕ, a * (A + lam₀) ≤ (y₀ : ℝ) → (y₀ : ℝ) ≤ b * (A + lam₀) →
      |opt.rescaledQ y₀ / digammaWeight y₀ - 1| ≤ ε := by
  let u := Real.sqrt a / 2
  let v := (1 + Real.sqrt b) / 2
  have hb₀ : 0 < b := ha.trans_le hab
  have hu : 0 < u := by dsimp [u]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hvs : Real.sqrt b < 1 := by rw [Real.sqrt_lt' zero_lt_one]; simpa using hb
  have hv₁ : v < 1 := by dsimp [v]; linarith
  have huv : u ≤ v := by
    dsimp [u, v]
    linarith only [Real.sqrt_le_sqrt hab]
  have hua : u ^ 2 ≤ a := by
    dsimp [u]; rw [div_pow, Real.sq_sqrt ha.le]; linarith
  have hbv : b < v ^ 2 := by
    have h := pow_lt_pow_left₀ (show Real.sqrt b < v by dsimp [v]; linarith)
      (Real.sqrt_nonneg b) (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt hb₀.le] at h
  obtain ⟨T, D, hT, hD, hsym⟩ := fractional_root_symKL_le hρ hlam hu huv hv₁
  obtain ⟨M, hM, hdom⟩ := exists_global_dom_const
  obtain ⟨cq, hcq, hqb⟩ := digammaWeight_ge_inv_one_add_sqrt
  obtain ⟨K, hK, hKbd⟩ := rescaledQ_ratio_succ_diff_le
  let L := K / u
  let q₀ := cq / 2
  let τ := q₀ * ε ^ 3 / (8 * M * L)
  have hM₀ : 0 < M := zero_lt_one.trans hM
  have hL : 0 < L := by dsimp [L]; positivity
  have hq₀ : 0 < q₀ := by dsimp [q₀]; positivity
  have hτ : 0 < τ := by dsimp [τ]; positivity
  let X₀ := max (max 1 (1 / u))
    (max (max T ((D / τ + 1) ^ 2) / 2) (ε / (2 * L * (v ^ 2 - b))))
  have hX₀ : 1 ≤ X₀ := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨X₀ ^ 2, one_le_pow₀ hX₀, ?_⟩
  intro A hA hB opt y₀ hylo hyhi
  let B := A + lam₀
  let X := Real.sqrt B
  let R := 2 * X
  have hB₀ : 0 < B := by dsimp [B]; linarith
  have hX : 0 < X := Real.sqrt_pos.mpr hB₀
  have hR : 0 < R := by dsimp [R]; positivity
  have hXsq : X ^ 2 = B := Real.sq_sqrt hB₀.le
  have hXge : X₀ ≤ X := (Real.le_sqrt (zero_le_one.trans hX₀) hB₀.le).mpr hB
  have hX₁ := hX₀.trans hXge
  have hXu : 1 ≤ u * X := by
    rw [mul_comm u X, ← div_le_iff₀ hu]
    exact ((le_max_right _ _).trans (le_max_left _ _)).trans hXge
  have hRT : max T ((D / τ + 1) ^ 2) ≤ R := by
    change max T ((D / τ + 1) ^ 2) ≤ 2 * X
    rw [mul_comm 2 X, ← div_le_iff₀ (show (0 : ℝ) < 2 by norm_num)]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans hXge
  have hspace : ε * X / (2 * L) ≤ (v ^ 2 - b) * B := by
    have h := ((le_max_right _ _).trans (le_max_right _ _)).trans hXge
    change ε / (2 * L * (v ^ 2 - b)) ≤ X at h
    have hm := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity [sub_pos.mpr hbv])).mp h) hX.le
    rw [div_le_iff₀ (show 0 < 2 * L by positivity), ← hXsq]
    nlinarith only [hm]
  let S := fractionalRootWindow R u v
  have hS (y : ℕ) : y ∈ S ↔ u * R ≤ rootCoord (y : ℝ) ∧ rootCoord (y : ℝ) ≤ v * R :=
    mem_fractionalRootWindow hR.le hv₁.le
  have hSy (y : ℕ) (hy : y ∈ S) : u * X ≤ Real.sqrt (y : ℝ) ∧ Real.sqrt (y : ℝ) ≤ v * X := by
    obtain ⟨h₁, h₂⟩ := (hS y).mp hy
    unfold rootCoord at h₁ h₂
    dsimp [R] at h₁ h₂
    constructor <;> nlinarith only [h₁, h₂]
  have hpos := opt.rescaledQ_pos hlam (zero_lt_one.trans_le hA)
  refine relative_output_error_le_of_small_block hX hM.le hq₀ hL hε hpos digammaWeight_pos
    (hdom hlam (zero_lt_one.trans_le hA) opt) S y₀ ?_ ?_ ?_ ?_
  · intro y hy
    have hroot := (hSy y hy).2.trans (mul_le_of_le_one_left hX.le hv₁.le)
    calc q₀ / X = cq / (2 * X) := by dsimp [q₀]; ring
      _ ≤ cq / (1 + Real.sqrt (y : ℝ)) :=
        div_le_div_of_nonneg_left hcq.le (by positivity) (by linarith only [hroot, hX₁])
      _ ≤ digammaWeight y := hqb y
  · intro y hy _
    have hlow := (hSy y hy).1
    have hs := pow_le_pow_left₀ (show 0 ≤ (1 : ℝ) by norm_num) (hXu.trans hlow) 2
    rw [Real.sq_sqrt (Nat.cast_nonneg y)] at hs
    have hy₁_real : (1 : ℝ) ≤ y := by linarith only [hs]
    have hy₁ : 1 ≤ y := by exact_mod_cast hy₁_real
    have hstep := hKbd hlam (zero_lt_one.trans_le hA) opt hy₁
    exact hstep.trans ((div_le_div_of_nonneg_left hK.le (by positivity : 0 < u * X) hlow).trans_eq (by dsimp [L]; rw [div_mul_eq_div_div]))
  · intro y hy
    have hy₁ : a * B ≤ (y : ℝ) := (show a * B ≤ (y₀ : ℝ) from hylo).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hy).1)
    have hy₂ : (y : ℝ) ≤ v ^ 2 * B := by
      have hcast : (y : ℝ) ≤ (y₀ : ℝ) + (Nat.floor (ε * X / (2 * L)) : ℝ) := by
        exact_mod_cast (Finset.mem_Icc.mp hy).2
      have hf := Nat.floor_le (show 0 ≤ ε * X / (2 * L) by positivity)
      change (y₀ : ℝ) ≤ b * B at hyhi
      nlinarith only [hcast, hf, hspace, hyhi]
    apply (hS y).mpr
    unfold rootCoord
    dsimp [R]
    have hlow : u * X ≤ Real.sqrt (y : ℝ) := (Real.le_sqrt (by positivity) (Nat.cast_nonneg y)).mpr (by
      rw [mul_pow, hXsq]
      exact (mul_le_mul_of_nonneg_right hua hB₀.le).trans hy₁)
    have hhigh : Real.sqrt (y : ℝ) ≤ v * X := Real.sqrt_le_iff.mpr ⟨by positivity, by rw [mul_pow, hXsq]; exact hy₂⟩
    constructor <;> nlinarith only [hlow, hhigh]
  · have hJ := hsym hA opt ((le_max_left _ _).trans hRT) S (fun y hy => (hS y).mp hy)
    refine hJ.trans_lt ?_
    have hs : D / τ + 1 ≤ Real.sqrt R :=
      (Real.le_sqrt (by positivity) hR.le).mpr ((le_max_right _ _).trans hRT)
    have hd : D / τ < Real.sqrt R := by linarith only [hs]
    have hm := (div_lt_iff₀ hτ).mp hd
    exact (div_lt_iff₀ (Real.sqrt_pos.mpr hR)).mpr (by linarith only [hm])

run_cmd do
  for declaration in #[``fractional_root_symKL_le, ``fractional_bulk_rescaled_ratio_eventually_le] do
    let extra := (← Lean.collectAxioms declaration).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
