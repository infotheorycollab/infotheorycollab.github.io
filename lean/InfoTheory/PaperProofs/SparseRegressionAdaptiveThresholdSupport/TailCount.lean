import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.ScoreUniform

/-! Proposition 1(b), second half: the uniform law of the counting process `N(x)`. -/

open MeasureTheory ProbabilityTheory Real Filter Finset
open scoped Topology

noncomputable section

namespace InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold

open InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {n p : ℕ}

/-- Number of coordinates of `g` at or above `τ`. -/
def normalCount {ι : Type*} [Fintype ι] (g : ι → ℝ) (τ : ℝ) : ℕ := by
  classical exact #{j | τ ≤ g j}

/-- The paper's counting process `N(x) = #{j ∈ S : W_j ≥ b - x/√ℓ}`. -/
def tailCount (k : ℕ) (S : Finset (Fin p)) (ω : Sample n p) (x : ℝ) : ℕ := by
  classical exact #{j ∈ S | parB p k - x/√(parEll p k) ≤ initialScore k S ω j}

theorem normalCount_anti {ι : Type*} [Fintype ι] (g : ι → ℝ) : Antitone (normalCount g) := by
  classical
  intro s t hst
  unfold normalCount
  exact card_le_card (monotone_filter_right _ fun j _ h => hst.trans h)

/-- Chebyshev's inequality for the number of exceedances of iid standard normals. -/
theorem count_chebyshev {ι : Type*} [Fintype ι] (τ : ℝ) {θ : ℝ} (hθ : 0 < θ)
    (hq : 0 < (Fintype.card ι : ℝ) * standardGaussianTail τ) :
    (stdPi ι).real {g | θ * (Fintype.card ι * standardGaussianTail τ) ≤
      |(normalCount g τ : ℝ) - Fintype.card ι * standardGaussianTail τ|} ≤
      (θ^2 * (Fintype.card ι * standardGaussianTail τ))⁻¹ := by
  classical
  set q := standardGaussianTail τ with hqd
  let f : ℝ → ℝ := (Set.Ici τ).indicator fun _ => 1
  have hfm : MemLp f 2 (gaussianReal 0 1) :=
    memLp_indicator_const (μ := gaussianReal 0 1) 2 (measurableSet_Ici (a := τ)).nullMeasurableSet (1:ℝ)
      (Or.inr (measure_ne_top _ _))
  have hfmeas : Measurable f := measurable_const.indicator measurableSet_Ici
  have hfint : ∫ x, f x ∂(gaussianReal 0 1) = q := by
    rw [integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_one]
    rfl
  have hfvar : Var[f; gaussianReal 0 1] ≤ q := by
    refine (variance_le_expectation_sq hfmeas.aestronglyMeasurable).trans (le_of_eq ?_)
    rw [← hfint]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Pi.pow_apply, f, Set.indicator]
    split_ifs <;> norm_num
  let X : (ι → ℝ) → ℝ := ∑ j, fun g => f (g j)
  have hX (g : ι → ℝ) : X g = normalCount g τ := by
    simp only [X, Finset.sum_apply, f, Set.indicator, Set.mem_Ici, normalCount]
    rw [Finset.sum_boole]
  have hcomp (j : ι) : MemLp (fun g : ι → ℝ => f (g j)) 2 (stdPi ι) :=
    hfm.comp_measurePreserving (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) j)
  have hXm : MemLp X 2 (stdPi ι) := memLp_finsetSum' _ fun j _ => hcomp j
  have hvar : Var[X; stdPi ι] ≤ Fintype.card ι * q := by
    have h := variance_sum_pi (μ := fun _ : ι => gaussianReal 0 1) (X := fun _ => f) fun _ => hfm
    change Var[X; stdPi ι] = _ at h
    rw [h, sum_const, card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left hfvar (Nat.cast_nonneg _)
  have hmean : ∫ g, X g ∂(stdPi ι) = Fintype.card ι * q := by
    have h1 (j : ι) : ∫ g, f (g j) ∂(stdPi ι) = q := by
      have hp := measurePreserving_eval (fun _ : ι => gaussianReal 0 1) j
      rw [← hfint, ← hp.map_eq]
      exact (integral_map hp.measurable.aemeasurable hfmeas.aestronglyMeasurable).symm
    have h2 : (fun g => X g) = fun g => ∑ j, f (g j) := by funext g; simp [X]
    rw [h2, integral_finsetSum _ fun j _ => (hcomp j).integrable one_le_two]
    simp [h1]
  have hc : 0 < θ * (Fintype.card ι * q) := mul_pos hθ hq
  have hch := meas_ge_le_variance_div_sq hXm hc
  have hset : {g : ι → ℝ | θ * (Fintype.card ι * q) ≤ |(normalCount g τ : ℝ) - Fintype.card ι * q|} =
      {g | θ * (Fintype.card ι * q) ≤ |X g - ∫ g, X g ∂(stdPi ι)|} := by
    ext g; rw [Set.mem_setOf_eq, Set.mem_setOf_eq, hmean, hX]
  rw [hset]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hch).trans ?_
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))]
  rw [div_le_iff₀ (by positivity)]
  refine hvar.trans (le_of_eq ?_)
  field_simp

/-- The grid point `y_i = -2 + iθ`. -/
def gridPoint (θ : ℝ) (i : ℕ) : ℝ := -2 + i*θ

/-- The grid has points up to `2 ln ℓ + 3`. -/
def gridSize (θ : ℝ) (p k : ℕ) : ℕ := ⌊(2 * log (parEll p k) + 5)/θ⌋₊ + 1

theorem gridPoint_mem {θ : ℝ} (hθ : 0 < θ) {p k i : ℕ} (hl : 1 ≤ parEll p k)
    (hi : i < gridSize θ p k) : gridPoint θ i ∈ Set.Icc (-2) (2 * log (parEll p k) + 3) := by
  have h0 : 0 ≤ log (parEll p k) := log_nonneg hl
  have h1 : (i:ℝ) ≤ (2 * log (parEll p k) + 5)/θ :=
    (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hi)).trans (Nat.floor_le (by positivity))
  rw [le_div_iff₀ hθ] at h1
  unfold gridPoint
  constructor
  · nlinarith [Nat.cast_nonneg (α := ℝ) i]
  · linarith

/-- All grid counts are within a factor `1 ± θ` of their means. -/
def GridEvent (θ c : ℝ) (k : ℕ) (σ : ℝ) (S : Finset (Fin p)) : Set (Sample n p) :=
  {ω | ∀ i < gridSize θ p k, |(normalCount (scoreNoise σ S ω) (cutoff (parEll p k) c (gridPoint θ i)) : ℝ) -
    k * standardGaussianTail (cutoff (parEll p k) c (gridPoint θ i))| <
      θ * (k * standardGaussianTail (cutoff (parEll p k) c (gridPoint θ i)))}

theorem cascadeParameter_pos (c : ℝ) : 0 < cascadeParameter c := by
  unfold cascadeParameter; positivity

theorem parA_pos {p k : ℕ} (hL : 0 < parL p k) (hl : 0 < parEll p k) : 0 < parA p k := by
  unfold parA; positivity

theorem gridEvent_compl_le {θ c σ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1/2) (hσ : 0 < σ) (hn : 0 < n) {k : ℕ}
    (hk : 0 < k) (hL : 0 < parL p k) (hl : 1 ≤ parEll p k)
    (hm : ∀ x ∈ Set.Icc (-2) (2 * log (parEll p k) + 3),
      |standardGaussianTail (cutoff (parEll p k) c x) / (parA p k * cascadeParameter c * exp x) - 1| ≤ θ)
    {S : Finset (Fin p)} (hS : S.card = k) :
    (regressionMeasure n p σ).real (GridEvent (n := n) θ c k σ S)ᶜ ≤
      (2 * exp 2 / (θ^2 * cascadeParameter c * (1 - exp (-θ)))) / (k * parA p k) := by
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have ha := parA_pos hL (by linarith : 0 < parEll p k)
  have hH := cascadeParameter_pos c
  have hcard : (Fintype.card S : ℝ) = k := by rw [Fintype.card_coe, hS]
  set q : ℕ → ℝ := fun i => standardGaussianTail (cutoff (parEll p k) c (gridPoint θ i)) with hq
  have hqlow (i : ℕ) (hi : i < gridSize θ p k) :
      parA p k * cascadeParameter c * exp (gridPoint θ i) / 2 ≤ q i := by
    have h1 := (abs_le.mp (hm _ (gridPoint_mem hθ hl hi))).1
    have hpos : 0 < parA p k * cascadeParameter c * exp (gridPoint θ i) := by positivity
    have h2 : 1/2 ≤ q i / (parA p k * cascadeParameter c * exp (gridPoint θ i)) := by
      simp only [hq]; linarith
    rw [le_div_iff₀ hpos] at h2
    linarith
  have hterm (i : ℕ) (hi : i < gridSize θ p k) :
      (regressionMeasure n p σ).real (scoreNoise σ S ⁻¹' {g | θ * (Fintype.card S * q i) ≤
        |(normalCount g (cutoff (parEll p k) c (gridPoint θ i)) : ℝ) - Fintype.card S * q i|}) ≤
      (2 * exp 2 / (θ^2 * cascadeParameter c)) / (k * parA p k) * (exp (-θ))^i := by
    have hlow := hqlow i hi
    have hpos : 0 < parA p k * cascadeParameter c * exp (gridPoint θ i) / 2 := by positivity
    have hq0 : 0 < q i := hpos.trans_le hlow
    refine (real_preimage_le (scoreNoise_preserving hσ hn S) _).trans ?_
    refine (count_chebyshev _ hθ (by rw [hcard]; exact mul_pos hkR hq0)).trans ?_
    rw [hcard]
    have e1 : (exp (-θ))^i = exp (-2) / exp (gridPoint θ i) := by
      rw [← exp_nat_mul, ← exp_sub]; congr 1; unfold gridPoint; ring
    have e2 : exp 2 * exp (-2) = 1 := by rw [← exp_add]; norm_num
    calc (θ^2 * (k * q i))⁻¹ ≤ (θ^2 * (k * (parA p k * cascadeParameter c * exp (gridPoint θ i) / 2)))⁻¹ := by
          gcongr
      _ = _ := by
          rw [e1]
          field_simp
          linear_combination (-1:ℝ) * e2
  have hsub : (GridEvent (n := n) θ c k σ S)ᶜ ⊆ ⋃ i ∈ range (gridSize θ p k),
      scoreNoise σ S ⁻¹' {g | θ * (Fintype.card S * q i) ≤
        |(normalCount g (cutoff (parEll p k) c (gridPoint θ i)) : ℝ) - Fintype.card S * q i|} := by
    intro ω hω
    simp only [GridEvent, Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_lt] at hω
    obtain ⟨i, hi, h⟩ := hω
    refine Set.mem_biUnion (mem_range.mpr hi) ?_
    simp only [Set.mem_preimage, Set.mem_setOf_eq, hcard]
    exact h
  have hr0 : 0 ≤ exp (-θ) := (exp_pos _).le
  have hr1 : exp (-θ) < 1 := by rw [exp_lt_one_iff]; linarith
  calc _ ≤ _ := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ _ := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ range (gridSize θ p k),
        (2 * exp 2 / (θ^2 * cascadeParameter c)) / (k * parA p k) * (exp (-θ))^i :=
        sum_le_sum fun i hi => hterm i (mem_range.mp hi)
    _ = (2 * exp 2 / (θ^2 * cascadeParameter c)) / (k * parA p k) *
        ∑ i ∈ range (gridSize θ p k), (exp (-θ))^i := by rw [mul_sum]
    _ ≤ (2 * exp 2 / (θ^2 * cascadeParameter c)) / (k * parA p k) * (1 - exp (-θ))⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← tsum_geometric_of_lt_one hr0 hr1]
        exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ fun i _ => pow_nonneg hr0 i
    _ = _ := by
        have : 0 < 1 - exp (-θ) := by linarith
        field_simp

theorem gridEvent_whp {k : ℕ → ℕ} (h : Regime k) {α : ℝ} (c : ℝ) {θ : ℝ} (hθ : 0 < θ)
    (hθ1 : θ ≤ 1/2) : Whp k (fun p => sampleSize c p (k p)) (noiseLevel α)
      (fun p S => GridEvent θ c (k p) (noiseLevel α p) S) := by
  have e1 : Tendsto (fun p => (2 * exp 2 / (θ^2 * cascadeParameter c * (1 - exp (-θ)))) /
      (k p * parA p (k p))) atTop (𝓝 0) := tendsto_const_nhds.div_atTop h.large
  refine Whp.of_bound e1 ?_
  filter_upwards [h.k_pos, h.L_top.eventually_ge_atTop 1, h.ell_top.eventually_ge_atTop 1,
    sampleSize_large h.L_top h.k_pos c, eventually_ge_atTop 1, mills_uniform h.L_top c hθ]
    with p hk hL hl hn hp hm S hS
  have hkR : (1:ℝ) ≤ k p := by exact_mod_cast hk
  have hn0 : (0:ℝ) < sampleSize c p (k p) := by nlinarith
  exact gridEvent_compl_le hθ hθ1 (noiseLevel_pos α hp) (by exact_mod_cast hn0) hk (by linarith) hl hm hS

/-- Pathwise sandwich `N_g(x - 2θ) ≤ N(x) ≤ N_g(x + 2θ)`. -/
theorem tailCount_sandwich {k : ℕ} {c σ θ : ℝ} {S : Finset (Fin p)} {ω : Sample n p}
    (hl : 0 < parEll p k)
    (hμ : |parMu n k - (parB p k - √(parEll p k + c))| ≤ θ/√(parEll p k))
    (hW : ∀ j : S, |initialScore k S ω j.1 - (parMu n k + scoreNoise σ S ω j)| ≤ θ/√(parEll p k)) (x : ℝ) :
    normalCount (scoreNoise σ S ω) (cutoff (parEll p k) c (x - 2*θ)) ≤ tailCount k S ω x ∧
    tailCount k S ω x ≤ normalCount (scoreNoise σ S ω) (cutoff (parEll p k) c (x + 2*θ)) := by
  classical
  have hsl : 0 < √(parEll p k) := sqrt_pos.mpr hl
  have hcount : tailCount k S ω x =
      #{j : S | parB p k - x/√(parEll p k) ≤ initialScore k S ω j.1} := by
    unfold tailCount
    have h := Finset.card_map (s := ({j : S | parB p k - x/√(parEll p k) ≤ initialScore k S ω j.1} :
      Finset S)) (Function.Embedding.subtype (· ∈ S))
    rw [← h]
    congr 1
    ext j
    simp only [mem_filter, Finset.mem_map, mem_univ, true_and, Function.Embedding.subtype_apply,
      Subtype.exists, exists_and_left, exists_prop]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨j, h2, h1, rfl⟩
    · rintro ⟨i, h1, h2, rfl⟩; exact ⟨h2, h1⟩
  have e (s : ℝ) : cutoff (parEll p k) c (x + s) =
      √(parEll p k + c) - x/√(parEll p k) - s/√(parEll p k) := by unfold cutoff; ring
  have e1 : cutoff (parEll p k) c (x - 2*θ) =
      √(parEll p k + c) - x/√(parEll p k) + 2*(θ/√(parEll p k)) := by unfold cutoff; ring
  have e2 : cutoff (parEll p k) c (x + 2*θ) =
      √(parEll p k + c) - x/√(parEll p k) - 2*(θ/√(parEll p k)) := by unfold cutoff; ring
  have hμ' := abs_le.mp hμ
  rw [hcount]
  unfold normalCount
  constructor
  · refine card_le_card (monotone_filter_right _ fun j _ h => ?_)
    have h1 := abs_le.mp (hW j)
    rw [e1] at h
    linarith [h1.1, hμ'.1]
  · refine card_le_card (monotone_filter_right _ fun j _ h => ?_)
    have h1 := abs_le.mp (hW j)
    rw [e2]
    linarith [h1.2, hμ'.2]

/-- Elementary constants: `(1+θ)² e^{3θ} ≤ 1 + 10θ` and `1 - 5θ ≤ (1-θ)² e^{-3θ}`. -/
theorem theta_constants {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1/10) :
    (1+θ)^2 * exp (3*θ) ≤ 1 + 10*θ ∧ 1 - 5*θ ≤ (1-θ)^2 * exp (-(3*θ)) := by
  constructor
  · have h2 : 1 + θ ≤ exp θ := by linarith [add_one_le_exp θ]
    have h3 : (1+θ)^2 * exp (3*θ) ≤ exp (5*θ) := by
      calc _ ≤ (exp θ)^2 * exp (3*θ) := by gcongr
        _ = _ := by rw [← exp_nat_mul, ← exp_add]; congr 1; push_cast; ring
    refine h3.trans ?_
    have h4 : |5*θ| ≤ 1 := by rw [abs_of_pos (by positivity)]; linarith
    have h5 := abs_le.mp (abs_exp_sub_one_sub_id_le h4)
    nlinarith
  · have h2 : 1 - 3*θ ≤ exp (-(3*θ)) := by linarith [add_one_le_exp (-(3*θ))]
    calc 1 - 5*θ ≤ (1-θ)^2 * (1 - 3*θ) := by nlinarith [sq_nonneg θ, pow_pos h0 3]
      _ ≤ _ := by gcongr

/-- Pathwise conclusion: score approximation, grid concentration, and Mills asymptotics give the
relative error bound for every `x` in the window. -/
theorem tailCount_relative {k : ℕ} {c σ θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1/10) {S : Finset (Fin p)}
    {ω : Sample n p} (hk : 0 < k) (hL : 0 < parL p k) (hl : 1 ≤ parEll p k)
    (hμ : |parMu n k - (parB p k - √(parEll p k + c))| ≤ θ/√(parEll p k))
    (hW : ∀ j : S, |initialScore k S ω j.1 - (parMu n k + scoreNoise σ S ω j)| ≤ θ/√(parEll p k))
    (hG : ω ∈ GridEvent θ c k σ S)
    (hm : ∀ x ∈ Set.Icc (-2) (2 * log (parEll p k) + 3),
      |standardGaussianTail (cutoff (parEll p k) c x) / (parA p k * cascadeParameter c * exp x) - 1| ≤ θ)
    {x : ℝ} (hx : x ∈ Set.Icc (-1) (2 * log (parEll p k) + 2)) :
    (tailCount k S ω x : ℝ) ≤ (1 + 10*θ) * (k * parA p k * cascadeParameter c * exp x) ∧
    (1 - 5*θ) * (k * parA p k * cascadeParameter c * exp x) ≤ tailCount k S ω x := by
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have ha := parA_pos hL (by linarith : 0 < parEll p k)
  have hH := cascadeParameter_pos c
  have hsl : 0 < √(parEll p k) := sqrt_pos.mpr (by linarith)
  obtain ⟨hlow, hup⟩ := tailCount_sandwich (by linarith) hμ hW x
  obtain ⟨A, hA⟩ : ∃ A, A = (k : ℝ) * parA p k * cascadeParameter c := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  rw [← hA]
  -- the count at a grid point
  have hgrid (i : ℕ) (hi : i < gridSize θ p k) :
      (normalCount (scoreNoise σ S ω) (cutoff (parEll p k) c (gridPoint θ i)) : ℝ) ≤
        (1+θ)^2 * (A * exp (gridPoint θ i)) ∧
      (1-θ)^2 * (A * exp (gridPoint θ i)) ≤
        (normalCount (scoreNoise σ S ω) (cutoff (parEll p k) c (gridPoint θ i)) : ℝ) := by
    have h1 := abs_lt.mp (hG i hi)
    have h2 := abs_le.mp (hm _ (gridPoint_mem hθ hl hi))
    set q := standardGaussianTail (cutoff (parEll p k) c (gridPoint θ i))
    set E := parA p k * cascadeParameter c * exp (gridPoint θ i) with hE
    have hE0 : 0 < E := by positivity
    have h3 : q ≤ (1+θ)*E := by
      have : q/E ≤ 1+θ := by linarith [h2.2]
      rwa [div_le_iff₀ hE0] at this
    have h4 : (1-θ)*E ≤ q := by
      have : 1-θ ≤ q/E := by linarith [h2.1]
      rwa [le_div_iff₀ hE0] at this
    have h5 : A * exp (gridPoint θ i) = k * E := by rw [hA, hE]; ring
    have h6 : 0 ≤ 1-θ := by linarith
    rw [h5]
    constructor
    · calc _ ≤ (1+θ)*(k * q) := by linarith [h1.2]
        _ ≤ (1+θ)*(k * ((1+θ)*E)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hkR.le) (by linarith)
        _ = _ := by ring
    · calc _ = (1-θ)*(k * ((1-θ)*E)) := by ring
        _ ≤ (1-θ)*(k * q) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hkR.le) h6
        _ ≤ _ := by linarith [h1.1]
  -- bracketing by the grid
  have hbr (y : ℝ) (hy0 : -2 ≤ y) (hy1 : y + θ ≤ 2*log (parEll p k) + 3) :
      ∃ i, gridPoint θ i ≤ y ∧ y ≤ gridPoint θ (i+1) ∧ gridPoint θ (i+1) ≤ y + θ ∧
        i + 1 < gridSize θ p k := by
    have hy2 : 0 ≤ (y+2)/θ := div_nonneg (by linarith) hθ.le
    have f1 := Nat.floor_le hy2
    rw [le_div_iff₀ hθ] at f1
    have f2 := (Nat.lt_floor_add_one ((y+2)/θ)).le
    rw [div_le_iff₀ hθ] at f2
    refine ⟨⌊(y+2)/θ⌋₊, ?_, ?_, ?_, ?_⟩
    · unfold gridPoint; linarith
    · unfold gridPoint; push_cast; linarith
    · unfold gridPoint; push_cast; linarith
    · unfold gridSize
      refine Nat.succ_lt_succ_iff.mpr (Nat.lt_of_succ_le (Nat.le_floor ?_))
      rw [le_div_iff₀ hθ]
      push_cast; linarith
  have hanti := normalCount_anti (scoreNoise σ S ω)
  have hcut (u v : ℝ) (huv : u ≤ v) : cutoff (parEll p k) c v ≤ cutoff (parEll p k) c u := by
    unfold cutoff
    exact sub_le_sub_left (div_le_div_of_nonneg_right huv hsl.le) _
  have hc := theta_constants hθ hθ1
  have hAx : 0 < A * exp x := by positivity
  constructor
  · obtain ⟨i, -, h2, h3, h4⟩ := hbr (x + 2*θ) (by linarith [hx.1]) (by linarith [hx.2])
    have h5 : exp (gridPoint θ (i+1)) ≤ exp (x + 3*θ) := exp_le_exp.mpr (by linarith)
    calc (tailCount k S ω x : ℝ) ≤ _ := Nat.cast_le.mpr (hup.trans (hanti (hcut _ _ h2)))
      _ ≤ (1+θ)^2 * (A * exp (gridPoint θ (i+1))) := (hgrid _ h4).1
      _ ≤ (1+θ)^2 * (A * exp (x + 3*θ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hA0.le) (sq_nonneg _)
      _ = ((1+θ)^2 * exp (3*θ)) * (A * exp x) := by rw [exp_add]; ring
      _ ≤ (1 + 10*θ) * (A * exp x) := mul_le_mul_of_nonneg_right hc.1 hAx.le
  · obtain ⟨i, h1, h2, h3, h4⟩ := hbr (x - 2*θ) (by linarith [hx.1]) (by linarith [hx.2])
    have h6 : gridPoint θ (i+1) = gridPoint θ i + θ := by unfold gridPoint; push_cast; ring
    have h5 : exp (x - 3*θ) ≤ exp (gridPoint θ i) := exp_le_exp.mpr (by linarith)
    calc (1 - 5*θ) * (A * exp x) ≤ ((1-θ)^2 * exp (-(3*θ))) * (A * exp x) :=
          mul_le_mul_of_nonneg_right hc.2 hAx.le
      _ = (1-θ)^2 * (A * exp (x - 3*θ)) := by rw [sub_eq_add_neg x, exp_add]; ring
      _ ≤ (1-θ)^2 * (A * exp (gridPoint θ i)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hA0.le) (sq_nonneg _)
      _ ≤ _ := (hgrid _ (by omega)).2
      _ ≤ _ := Nat.cast_le.mpr ((hanti (hcut _ _ h1)).trans hlow)

/-- Proposition 1(b), (19): `sup_{x ∈ [-1, 2 ln ℓ + 2]} |N(x)/(ka H(c) e^x) - 1| → 0` in
probability, uniformly over the supports. -/
theorem tail_count_uniform {k : ℕ → ℕ} (h : Regime k) {α : ℝ} (hα : 0 < α) (c : ℝ) {ε : ℝ}
    (hε : 0 < ε) : Whp k (fun p => sampleSize c p (k p)) (noiseLevel α)
      (fun p S => {ω | ∀ x ∈ Set.Icc (-1) (2 * log (parEll p (k p)) + 2),
        |(tailCount (k p) S ω x : ℝ) / (k p * parA p (k p) * cascadeParameter c * exp x) - 1| ≤ ε}) := by
  set θ := min (1/10) (ε/10) with hθd
  have hθ : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ1 : θ ≤ 1/10 := min_le_left _ _
  have hθ2 : 10*θ ≤ ε := by have := min_le_right (1/10) (ε/10); linarith
  refine ((score_uniform_approx h hα c hθ).inter (gridEvent_whp h (α := α) c hθ (by linarith))).mono ?_
  have hmu := (mu_shift h.L_top h.k_pos c).eventually (Metric.ball_mem_nhds 0 hθ)
  filter_upwards [h.k_pos, h.L_top.eventually_ge_atTop 1, h.ell_top.eventually_ge_atTop 1,
    mills_uniform h.L_top c hθ, hmu] with p hk hL hl hm hmu S hS ω hω x hx
  obtain ⟨hW, hG⟩ := hω
  have hkR : (0:ℝ) < k p := by exact_mod_cast hk
  have ha := parA_pos (by linarith : 0 < parL p (k p)) (by linarith : 0 < parEll p (k p))
  have hH := cascadeParameter_pos c
  have hsl : 0 < √(parEll p (k p)) := sqrt_pos.mpr (by linarith)
  have hlog : 0 ≤ log (parEll p (k p)) := log_nonneg hl
  have hμ : |parMu (sampleSize c p (k p)) (k p) - (parB p (k p) - √(parEll p (k p) + c))| ≤
      θ/√(parEll p (k p)) := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos hsl] at hmu
    rw [le_div_iff₀ hsl, mul_comm]
    exact hmu.le
  obtain ⟨hU0, hL0⟩ := tailCount_relative hθ hθ1 hk (by linarith) hl hμ hW hG hm hx
  have hAx : 0 < (k p : ℝ) * parA p (k p) * cascadeParameter c * exp x := by positivity
  have hU := hU0.trans (mul_le_mul_of_nonneg_right (by linarith : 1 + 10*θ ≤ 1 + ε) hAx.le)
  have hLo := (mul_le_mul_of_nonneg_right (by linarith : 1 - ε ≤ 1 - 5*θ) hAx.le).trans hL0
  rw [abs_le]
  constructor
  · have := (le_div_iff₀ hAx).mpr hLo
    linarith
  · have := (div_le_iff₀ hAx).mpr hU
    linarith

end InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold
