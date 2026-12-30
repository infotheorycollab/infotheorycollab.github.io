import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaStationarity

/-! # The exact Krawczyk boxes and the printed parameter intervals -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

set_option maxRecDepth 4000

/-- The exact rational center of the four-dimensional single-auxiliary box. -/
noncomputable def fjOptimizerCenter (i : Fin 4) : ℝ :=
  (![1899541071104318420906016725920504, 7770212940013706296469226203840865,
    2369858280302781113101300440290833, 8832457440171964276055004475353115] : Fin 4 → ℝ) i / 10 ^ 34

/-- The exact rational center of the six-dimensional zero-weight box. -/
noncomputable def fgkOptimizerCenter (i : Fin 6) : ℝ :=
  (![1731364536730636063765266150647774, 7931315808307996667916480141150878,
    7764473310138594434162174286176492, 2315410233447750932870451890739258,
    8857441562744197633487238800890681, 7679885103426581973351995480235801] : Fin 6 → ℝ) i / 10 ^ 34

/-- The exact rational center of the six-dimensional positive-weight box. -/
noncomputable def fgkWeightedOptimizerCenter (i : Fin 6) : ℝ :=
  (![1730467336792762509713234357137952, 7930383575764052684323241686350808,
    7764456603584789023924117579455944, 2315151418995840865452279449145826,
    8857298837415034140752420730830687, 7704539345573205349745942358935441] : Fin 6 → ℝ) i / 10 ^ 34

noncomputable def optimizerBoxRadius : ℝ := 1 / 10 ^ 22
noncomputable def optimizerBoxScale : ℝ := 2 ^ 160

/-- The downward-rounded endpoint of the Krawczyk box. -/
noncomputable def optimizerBoxLower {n : ℕ} (center : Fin n → ℝ) (i : Fin n) : ℝ :=
  (⌊(center i - optimizerBoxRadius) * optimizerBoxScale⌋ : ℝ) / optimizerBoxScale

/-- The upward-rounded endpoint of the Krawczyk box. -/
noncomputable def optimizerBoxUpper {n : ℕ} (center : Fin n → ℝ) (i : Fin n) : ℝ :=
  (⌈(center i + optimizerBoxRadius) * optimizerBoxScale⌉ : ℝ) / optimizerBoxScale

/-- The interval program rounds both ends of the rational radius outwards at scale `2^160`. -/
noncomputable def optimizerBox {n : ℕ} (center : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Set.Icc (optimizerBoxLower center) (optimizerBoxUpper center)

/-- Every exact Newton center belongs to its outward-rounded box. -/
theorem optimizerBox_center_mem {n : ℕ} (c : Fin n → ℝ) : c ∈ optimizerBox c := by
  have hs : 0 < optimizerBoxScale := by norm_num [optimizerBoxScale]
  have hr : 0 ≤ optimizerBoxRadius := by norm_num [optimizerBoxRadius]
  constructor
  · intro i
    unfold optimizerBoxLower
    exact ((div_le_iff₀ hs).mpr (Int.floor_le _)).trans (sub_le_self _ hr)
  · intro i
    unfold optimizerBoxUpper
    exact (le_add_of_nonneg_right hr).trans ((le_div_iff₀ hs).mpr (Int.le_ceil _))

private theorem optimizerBox_coordinate_bounds {n : ℕ} {z c : Fin n → ℝ} (hz : z ∈ optimizerBox c) (i : Fin n) :
    c i - optimizerBoxRadius - 1 / optimizerBoxScale < z i ∧
      z i < c i + optimizerBoxRadius + 1 / optimizerBoxScale := by
  have hs : 0 < optimizerBoxScale := by norm_num [optimizerBoxScale]
  have hc : 1 / optimizerBoxScale * optimizerBoxScale = 1 := div_mul_cancel₀ _ hs.ne'
  have hLower : c i - optimizerBoxRadius - 1 / optimizerBoxScale <
      (⌊(c i - optimizerBoxRadius) * optimizerBoxScale⌋ : ℝ) / optimizerBoxScale := by
    apply (lt_div_iff₀ hs).mpr
    rw [sub_mul, hc]
    linarith only [Int.lt_floor_add_one ((c i - optimizerBoxRadius) * optimizerBoxScale)]
  have hUpper : (⌈(c i + optimizerBoxRadius) * optimizerBoxScale⌉ : ℝ) / optimizerBoxScale <
      c i + optimizerBoxRadius + 1 / optimizerBoxScale := by
    apply (div_lt_iff₀ hs).mpr
    calc (⌈(c i + optimizerBoxRadius) * optimizerBoxScale⌉ : ℝ) <
        (c i + optimizerBoxRadius) * optimizerBoxScale + 1 := Int.ceil_lt_add_one _
      _ = (c i + optimizerBoxRadius + 1 / optimizerBoxScale) * optimizerBoxScale := by
        symm
        rw [add_mul, hc]
  exact ⟨hLower.trans_le (hz.1 i), (hz.2 i).trans_lt hUpper⟩

/-- The rational-radius maximum-norm ball stays inside the exact outward-rounded box. -/
theorem mem_optimizerBox_of_norm_le {n : ℕ} {z c : Fin n → ℝ}
    (hz : ‖z - c‖ ≤ optimizerBoxRadius) : z ∈ optimizerBox c := by
  have hs : 0 < optimizerBoxScale := by norm_num [optimizerBoxScale]
  have hCoord (i : Fin n) : |z i - c i| ≤ optimizerBoxRadius := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using (norm_le_pi_norm (z - c) i).trans hz
  constructor
  · intro i
    unfold optimizerBoxLower
    have hBound := abs_le.mp (hCoord i)
    exact ((div_le_iff₀ hs).mpr (Int.floor_le _)).trans (by linarith only [hBound.1])
  · intro i
    unfold optimizerBoxUpper
    have hBound := abs_le.mp (hCoord i)
    exact (by linarith only [hBound.2] : z i ≤ c i + optimizerBoxRadius).trans
      ((le_div_iff₀ hs).mpr (Int.le_ceil _))

/-- Outward rounding expands the maximum-norm radius by less than one grid unit. -/
theorem optimizerBox_norm_le {n : ℕ} {z c : Fin n → ℝ} (hz : z ∈ optimizerBox c) :
    ‖z - c‖ ≤ optimizerBoxRadius + 1 / optimizerBoxScale := by
  have hRadius : 0 ≤ optimizerBoxRadius + 1 / optimizerBoxScale := by
    norm_num [optimizerBoxRadius, optimizerBoxScale]
  refine (pi_norm_le_iff_of_nonneg hRadius).mpr fun i => ?_
  have h := optimizerBox_coordinate_bounds hz i
  simp only [Real.norm_eq_abs, Pi.sub_apply, abs_le]
  exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

/-- Every point in the certified single-auxiliary box has its crossover in the printed interval. -/
theorem fjOptimizerBox_alpha_mem {z : Fin 4 → ℝ} (hz : z ∈ optimizerBox fjOptimizerCenter) :
    z 0 ∈ Set.Icc (189954107110431 / 10 ^ 15 : ℝ) (189954107110432 / 10 ^ 15) := by
  have h := optimizerBox_coordinate_bounds hz 0
  norm_num [fjOptimizerCenter, optimizerBoxRadius, optimizerBoxScale] at h ⊢
  exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

/-- The zero-weight two-auxiliary box lies within both printed row-probability intervals. -/
theorem fgkOptimizerBox_rows_mem {z : Fin 6 → ℝ} (hz : z ∈ optimizerBox fgkOptimizerCenter) :
    z 0 ∈ Set.Icc (173136453673063 / 10 ^ 15 : ℝ) (173136453673064 / 10 ^ 15) ∧
      z 1 ∈ Set.Icc (793131580830799 / 10 ^ 15 : ℝ) (793131580830800 / 10 ^ 15) := by
  have h₀ := optimizerBox_coordinate_bounds hz 0
  have h₁ := optimizerBox_coordinate_bounds hz 1
  norm_num [fgkOptimizerCenter, optimizerBoxRadius, optimizerBoxScale] at h₀ h₁ ⊢
  exact ⟨⟨by linarith only [h₀.1], by linarith only [h₀.2]⟩,
    ⟨by linarith only [h₁.1], by linarith only [h₁.2]⟩⟩

/-- At the printed positive weight, the Krawczyk box implies the two reported parameter intervals. -/
theorem fgkWeightedOptimizerBox_rows_mem {z : Fin 6 → ℝ} (hz : z ∈ optimizerBox fgkWeightedOptimizerCenter) :
    z 0 ∈ Set.Icc (173046733679276 / 10 ^ 15 : ℝ) (173046733679277 / 10 ^ 15) ∧
      z 1 ∈ Set.Icc (793038357576405 / 10 ^ 15 : ℝ) (793038357576406 / 10 ^ 15) := by
  have h₀ := optimizerBox_coordinate_bounds hz 0
  have h₁ := optimizerBox_coordinate_bounds hz 1
  norm_num [fgkWeightedOptimizerCenter, optimizerBoxRadius, optimizerBoxScale] at h₀ h₁ ⊢
  exact ⟨⟨by linarith only [h₀.1], by linarith only [h₀.2]⟩,
    ⟨by linarith only [h₁.1], by linarith only [h₁.2]⟩⟩

/-- The four-dimensional box lies inside the domain for the single-auxiliary
derivatives and satisfies the strict order required by the outer chord. -/
theorem fjOptimizerBox_open_and_ordered {z : Fin 4 → ℝ} (hz : z ∈ optimizerBox fjOptimizerCenter) :
    (∀ i, z i ∈ Set.Ioo (0 : ℝ) 1) ∧ z 2 < 1 / 2 ∧ 1 / 2 < z 1 ∧ z 1 < z 3 := by
  have h₀ := optimizerBox_coordinate_bounds hz 0
  have h₁ := optimizerBox_coordinate_bounds hz 1
  have h₂ := optimizerBox_coordinate_bounds hz 2
  have h₃ := optimizerBox_coordinate_bounds hz 3
  norm_num [fjOptimizerCenter, optimizerBoxScale, optimizerBoxRadius] at h₀ h₁ h₂ h₃
  refine ⟨fun i => ?_, by linarith only [h₂.2], by linarith only [h₁.1], by linarith only [h₁.2, h₃.1]⟩
  fin_cases i
  · exact (show z 0 ∈ Set.Ioo 0 1 from ⟨by linarith only [h₀.1], by linarith only [h₀.2]⟩)
  · exact (show z 1 ∈ Set.Ioo 0 1 from ⟨by linarith only [h₁.1], by linarith only [h₁.2]⟩)
  · exact (show z 2 ∈ Set.Ioo 0 1 from ⟨by linarith only [h₂.1], by linarith only [h₂.2]⟩)
  · exact (show z 3 ∈ Set.Ioo 0 1 from ⟨by linarith only [h₃.1], by linarith only [h₃.2]⟩)

/-- Both six-dimensional boxes satisfy the strict derivative domains, distinct
auxiliary rows, outer chord ordering, and middle ray condition. -/
theorem fgkOptimizerBox_open_and_ordered (weighted : Bool) {z : Fin 6 → ℝ}
    (hz : z ∈ optimizerBox (if weighted then fgkWeightedOptimizerCenter else fgkOptimizerCenter)) :
    (∀ i, z i ∈ Set.Ioo (0 : ℝ) 1) ∧ z 0 < z 1 ∧ z 3 < 1 / 2 ∧
      1 / 2 < z 2 ∧ z 2 < z 4 ∧ 1 / 2 < z 5 := by
  have h₀ := optimizerBox_coordinate_bounds hz 0
  have h₁ := optimizerBox_coordinate_bounds hz 1
  have h₂ := optimizerBox_coordinate_bounds hz 2
  have h₃ := optimizerBox_coordinate_bounds hz 3
  have h₄ := optimizerBox_coordinate_bounds hz 4
  have h₅ := optimizerBox_coordinate_bounds hz 5
  cases weighted <;> norm_num [fgkOptimizerCenter, fgkWeightedOptimizerCenter, optimizerBoxScale,
    optimizerBoxRadius] at h₀ h₁ h₂ h₃ h₄ h₅
  all_goals
    refine ⟨fun i => ?_, by linarith only [h₀.2, h₁.1], by linarith only [h₃.2],
      by linarith only [h₂.1], by linarith only [h₂.2, h₄.1], by linarith only [h₅.1]⟩
    fin_cases i
    · exact (show z 0 ∈ Set.Ioo 0 1 from ⟨by linarith only [h₀.1], by linarith only [h₀.2]⟩)
    · exact (show z 1 ∈ Set.Ioo 0 1 from ⟨by linarith only [h₁.1], by linarith only [h₁.2]⟩)
    · exact (show z 2 ∈ Set.Ioo 0 1 from ⟨by linarith only [h₂.1], by linarith only [h₂.2]⟩)
    · exact (show z 3 ∈ Set.Ioo 0 1 from ⟨by linarith only [h₃.1], by linarith only [h₃.2]⟩)
    · exact (show z 4 ∈ Set.Ioo 0 1 from ⟨by linarith only [h₄.1], by linarith only [h₄.2]⟩)
    · exact (show z 5 ∈ Set.Ioo 0 1 from ⟨by linarith only [h₅.1], by linarith only [h₅.2]⟩)

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.optimizerBox_center_mem,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.mem_optimizerBox_of_norm_le,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.optimizerBox_norm_le,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fjOptimizerBox_alpha_mem,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fgkOptimizerBox_rows_mem,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fgkWeightedOptimizerBox_rows_mem,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fjOptimizerBox_open_and_ordered,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fgkOptimizerBox_open_and_ordered] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
