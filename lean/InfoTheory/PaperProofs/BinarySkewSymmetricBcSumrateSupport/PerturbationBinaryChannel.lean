import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationPhi
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationContinuity
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.CoopAndMartonAlgebraic
import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.AsymReduction

/-! # Output entropy and its derivative on the space of binary broadcast channels -/

open scoped BigOperators Topology
open Filter

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Bridge

/-- A binary broadcast channel is a pair of laws on the two receiver outputs. -/
abbrev BinaryBroadcastRows := Bool → ChartLaw (Bool × Bool)

def BinaryBroadcastRows.toChannel (R : BinaryBroadcastRows) : BroadcastChannel Bool Bool Bool where
  trans x y := (ChartLaw.toProbDist (R x)).pmf y
  nonneg x y := (ChartLaw.toProbDist (R x)).nonneg y
  sum_one x := (ChartLaw.toProbDist (R x)).sum_one

def binaryBroadcastRows (T : BroadcastChannel Bool Bool Bool) : BinaryBroadcastRows :=
  fun x => ProbDist.toChartLaw { pmf := T.trans x, nonneg := T.nonneg x, sum_one := T.sum_one x }

@[simp] theorem binaryBroadcastRows_toChannel (T : BroadcastChannel Bool Bool Bool) :
    BinaryBroadcastRows.toChannel (binaryBroadcastRows T) = T := by
  cases T
  rfl

private def yTrue (T : BroadcastChannel Bool Bool Bool) (x : Bool) : ℝ :=
  T.trans x (true, true) + T.trans x (true, false)

private def zTrue (T : BroadcastChannel Bool Bool Bool) (x : Bool) : ℝ :=
  T.trans x (true, true) + T.trans x (false, true)

private theorem yTrue_unit (T : BroadcastChannel Bool Bool Bool) (x : Bool) :
    yTrue T x ∈ Set.Icc (0 : ℝ) 1 := by
  have h := T.sum_one x
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at h
  unfold yTrue
  exact ⟨add_nonneg (T.nonneg _ _) (T.nonneg _ _),
    by linarith only [h, T.nonneg x (false, true), T.nonneg x (false, false)]⟩

private theorem zTrue_unit (T : BroadcastChannel Bool Bool Bool) (x : Bool) :
    zTrue T x ∈ Set.Icc (0 : ℝ) 1 := by
  have h := T.sum_one x
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at h
  unfold zTrue
  exact ⟨add_nonneg (T.nonneg _ _) (T.nonneg _ _),
    by linarith only [h, T.nonneg x (true, false), T.nonneg x (false, false)]⟩

private def probOutputTrue (r : Bool → ℝ) (p : ℝ) : ℝ := (1 - p) * r false + p * r true

private lemma probOutputTrue_unit {r : Bool → ℝ} (h : ∀ x, r x ∈ Set.Icc (0 : ℝ) 1)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) : probOutputTrue r p ∈ Set.Icc (0 : ℝ) 1 := by
  unfold probOutputTrue
  refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hp.2) (h false).1) (mul_nonneg hp.1 (h true).1), ?_⟩
  linarith only [mul_le_mul_of_nonneg_left (h false).2 (sub_nonneg.mpr hp.2),
    mul_le_mul_of_nonneg_left (h true).2 hp.1]

/-- The weighted entropy of the two marginal receiver outputs as a scalar
function of the probability of transmitting a one. -/
noncomputable def binaryOutputEntropyValue (T : BroadcastChannel Bool Bool Bool) (α p : ℝ) : ℝ :=
  α * binaryEntropy (probOutputTrue (yTrue T) p) + (1 - α) * binaryEntropy (probOutputTrue (zTrue T) p)

private lemma entropy_bool_eq_of_true (P : ProbDist Bool) :
    shannonEntropy P = binaryEntropy (P.pmf true) := by
  have hSum := P.sum_one
  rw [Fintype.sum_bool] at hSum
  unfold shannonEntropy binaryEntropy
  rw [Fintype.sum_bool, show P.pmf false = 1 - P.pmf true by linarith]

/-- The scalar output entropy agrees with the actual receiver marginals. -/
theorem broadcastOutputEntropy_binary_eq (T : BroadcastChannel Bool Bool Bool) (α : ℝ) (p : ProbDist Bool) :
    broadcastOutputEntropy T α p = binaryOutputEntropyValue T α (p.pmf true) := by
  have hSum := p.sum_one
  rw [Fintype.sum_bool] at hSum
  have hf : p.pmf false = 1 - p.pmf true := by linarith
  let Q := (T.joint p).snd
  have hY : (Q.map Prod.fst).pmf true = probOutputTrue (yTrue T) (p.pmf true) := by
    simp [Q, ProbDist.map, ProbDist.snd, DMC.joint, probOutputTrue, yTrue,
      Fintype.sum_prod_type, hf]
    ring
  have hZ : (Q.map Prod.snd).pmf true = probOutputTrue (zTrue T) (p.pmf true) := by
    simp [Q, ProbDist.map, ProbDist.snd, DMC.joint, probOutputTrue, zTrue,
      Fintype.sum_prod_type, hf]
    ring
  unfold broadcastOutputEntropy binaryOutputEntropyValue
  change α * shannonEntropy (Q.map Prod.fst) + (1 - α) * shannonEntropy (Q.map Prod.snd) = _
  rw [entropy_bool_eq_of_true, entropy_bool_eq_of_true, hY, hZ]

private lemma binaryEntropy_affine_concave (r : Bool → ℝ) (h : ∀ x, r x ∈ Set.Icc (0 : ℝ) 1) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun p => binaryEntropy (probOutputTrue r p)) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hArg : probOutputTrue r (a * x + b * y) =
      a * probOutputTrue r x + b * probOutputTrue r y := by
    dsimp [probOutputTrue]
    linear_combination -(r false) * hab
  simp only [smul_eq_mul, hArg]
  exact concaveOn_binaryEntropy.2 (probOutputTrue_unit h hx) (probOutputTrue_unit h hy) ha hb hab

/-- At each unit weight the binary output-entropy term is concave on the prior interval. -/
theorem concaveOn_binaryOutputEntropyValue (T : BroadcastChannel Bool Bool Bool)
    {α : ℝ} (hα : α ∈ Set.Icc 0 1) : ConcaveOn ℝ (Set.Icc 0 1) (binaryOutputEntropyValue T α) :=
  ((binaryEntropy_affine_concave (yTrue T) (yTrue_unit T)).smul hα.1).add
    ((binaryEntropy_affine_concave (zTrue T) (zTrue_unit T)).smul (sub_nonneg.mpr hα.2))

private lemma hasDerivAt_probOutputTrue (r : Bool → ℝ) (p : ℝ) :
    HasDerivAt (probOutputTrue r) (r true - r false) p := by
  have hEq : probOutputTrue r = fun t => r false + t * (r true - r false) := by
    funext t
    unfold probOutputTrue
    ring
  rw [hEq]
  simpa only [id_eq, one_mul] using ((hasDerivAt_id p).mul_const (r true - r false)).const_add (r false)

private noncomputable def entropySlope (r : Bool → ℝ) (p : ℝ) : ℝ :=
  log2 ((1 - probOutputTrue r p) / probOutputTrue r p) * (r true - r false)

/-- The slope used for the binary tilt, expressed in channel row coordinates. -/
noncomputable def binaryOutputEntropySlope (T : BroadcastChannel Bool Bool Bool) (α p : ℝ) : ℝ :=
  α * entropySlope (yTrue T) p + (1 - α) * entropySlope (zTrue T) p

/-- When both receiver output laws are fully supported, the scalar slope is the actual derivative. -/
theorem hasDerivAt_binaryOutputEntropyValue (T : BroadcastChannel Bool Bool Bool) (α p : ℝ)
    (hY : probOutputTrue (yTrue T) p ∈ Set.Ioo 0 1)
    (hZ : probOutputTrue (zTrue T) p ∈ Set.Ioo 0 1) :
    HasDerivAt (binaryOutputEntropyValue T α) (binaryOutputEntropySlope T α p) p := by
  have h₁ := (hasDerivAt_binaryEntropy hY.1 hY.2).comp p (hasDerivAt_probOutputTrue (yTrue T) p)
  have h₂ := (hasDerivAt_binaryEntropy hZ.1 hZ.2).comp p (hasDerivAt_probOutputTrue (zTrue T) p)
  exact (h₁.const_mul α).add (h₂.const_mul (1 - α))

private theorem continuous_probOutputTrue {Θ : Type*} [TopologicalSpace Θ]
    (r : Θ → Bool → ℝ) (p : Θ → ℝ) (hr : ∀ x, Continuous (fun t => r t x)) (hp : Continuous p) :
    Continuous (fun t => probOutputTrue (r t) (p t)) :=
  ((continuous_const.sub hp).mul (hr false)).add (hp.mul (hr true))

/-- The output-entropy tilt varies continuously at parameters with positive
probabilities for both output symbols at each receiver. -/
theorem continuousAt_binaryOutputEntropySlope {Θ : Type*} [TopologicalSpace Θ]
    (T : Θ → BroadcastChannel Bool Bool Bool) (α p : Θ → ℝ) (center : Θ)
    (hT : ∀ x y, Continuous (fun t => (T t).trans x y)) (hα : Continuous α) (hp : Continuous p)
    (hY : probOutputTrue (yTrue (T center)) (p center) ∈ Set.Ioo 0 1)
    (hZ : probOutputTrue (zTrue (T center)) (p center) ∈ Set.Ioo 0 1) :
    ContinuousAt (fun t => binaryOutputEntropySlope (T t) (α t) (p t)) center := by
  have hSlope (r : Θ → Bool → ℝ) (hr : ∀ x, Continuous (fun t => r t x))
      (hAt : probOutputTrue (r center) (p center) ∈ Set.Ioo 0 1) :
      ContinuousAt (fun t => entropySlope (r t) (p t)) center := by
    let f (t : Θ) := probOutputTrue (r t) (p t)
    have hf : Continuous f := continuous_probOutputTrue r p hr hp
    have hRatio : ContinuousAt (fun t => (1 - f t) / f t) center :=
      (continuousAt_const.sub hf.continuousAt).div hf.continuousAt hAt.1.ne'
    have hPos : 0 < (1 - f center) / f center := div_pos (sub_pos.mpr hAt.2) hAt.1
    let ratio (t : Θ) := (1 - f t) / f t
    have hLogAt : ContinuousAt Real.log (ratio center) :=
      Real.continuousAt_log hPos.ne'
    have hComp : ContinuousAt (fun t : Θ => Real.log (ratio t)) center :=
      ContinuousAt.comp' (f := ratio) (g := Real.log) hLogAt hRatio
    have hLog : ContinuousAt (fun t => log2 ((1 - f t) / f t)) center :=
      hComp.div_const (Real.log 2)
    exact hLog.mul ((hr true).sub (hr false)).continuousAt
  have h₁ := hSlope (fun t => yTrue (T t)) (fun x => (hT x (true, true)).add (hT x (true, false))) hY
  have h₂ := hSlope (fun t => zTrue (T t)) (fun x => (hT x (true, true)).add (hT x (false, true))) hZ
  exact (hα.continuousAt.mul h₁).add ((continuous_const.sub hα).continuousAt.mul h₂)

private lemma bssc_yTrue (x : Bool) : yTrue binarySkewSymmetricBC x = if x then 1 / 2 else 0 := by
  cases x <;> norm_num [yTrue, binarySkewSymmetricBC]

private lemma bssc_zTrue (x : Bool) : zTrue binarySkewSymmetricBC x = if x then 1 else 1 / 2 := by
  cases x <;> norm_num [zTrue, binarySkewSymmetricBC]

/-- The entropy derivative vanishes at the unperturbed BSSC prior and weight. -/
theorem binaryOutputEntropySlope_bssc_center :
    binaryOutputEntropySlope binarySkewSymmetricBC (1 / 2) (1 / 2) = 0 := by
  have hLog : log2 ((1 : ℝ) / 3) = -log2 3 := by
    rw [one_div]
    unfold log2
    rw [Real.log_inv]
    ring
  norm_num [binaryOutputEntropySlope, entropySlope, probOutputTrue, bssc_yTrue, bssc_zTrue, hLog]

/-- At the center, the output-entropy term is the printed symmetric average. -/
theorem binaryOutputEntropyValue_bssc_center (p : ℝ) :
    binaryOutputEntropyValue binarySkewSymmetricBC (1 / 2) p =
      (1 / 2 : ℝ) * binaryEntropy (p / 2) + (1 / 2 : ℝ) * binaryEntropy ((1 - p) / 2) := by
  unfold binaryOutputEntropyValue
  rw [show probOutputTrue (yTrue binarySkewSymmetricBC) p = p / 2 by
    simp [probOutputTrue, bssc_yTrue]
    ring]
  rw [show probOutputTrue (zTrue binarySkewSymmetricBC) p = 1 - (1 - p) / 2 by
    simp [probOutputTrue, bssc_zTrue]
    ring]
  rw [← Known.binaryEntropy_symm ((1 - p) / 2)]
  norm_num

/-- Strict Jensen inequality gives the unique maximizing BSSC output prior. -/
theorem binaryOutputEntropyValue_bssc_unique
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (hne : p ≠ 1 / 2) :
    binaryOutputEntropyValue binarySkewSymmetricBC (1 / 2) p <
      binaryOutputEntropyValue binarySkewSymmetricBC (1 / 2) (1 / 2) := by
  have h₁ : p / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have h₂ : (1 - p) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have hneq : p / 2 ≠ (1 - p) / 2 := fun h => hne (by linarith only [h])
  have h := (BroadcastChannelCornerDuality.strictConcaveOn_binaryEntropy).2 h₁ h₂ hneq
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at h
  rw [show (1 / 2 : ℝ) * (p / 2) + 1 / 2 * ((1 - p) / 2) = 1 / 4 by ring] at h
  rw [binaryOutputEntropyValue_bssc_center, binaryOutputEntropyValue_bssc_center]
  norm_num
  linarith only [h]

/-- The output-entropy objective is jointly continuous in channels, weights, and priors. -/
theorem continuous_binaryOutputEntropyValue {Θ : Type*} [TopologicalSpace Θ]
    (T : Θ → BroadcastChannel Bool Bool Bool) (α p : Θ → ℝ)
    (hT : ∀ x y, Continuous (fun t => (T t).trans x y)) (hα : Continuous α) (hp : Continuous p) :
    Continuous (fun t => binaryOutputEntropyValue (T t) (α t) (p t)) := by
  have hY := continuous_probOutputTrue (fun t => yTrue (T t)) p
    (fun x => (hT x (true, true)).add (hT x (true, false))) hp
  have hZ := continuous_probOutputTrue (fun t => zTrue (T t)) p
    (fun x => (hT x (true, true)).add (hT x (false, true))) hp
  have h := BroadcastChannelCornerDuality.continuous_binaryEntropy
  exact (hα.mul (h.comp hY)).add ((continuous_const.sub hα).mul (h.comp hZ))

/-- Near the BSSC center and half prior, the entropy derivative produces a tilt
in any prescribed neighborhood of zero. -/
theorem eventually_binaryOutputEntropy_has_small_tilt {Θ : Type*} [TopologicalSpace Θ]
    (T : Θ → BroadcastChannel Bool Bool Bool) (α : Θ → ℝ) (center : Θ)
    (hT : ∀ x y, Continuous (fun t => (T t).trans x y)) (hα : Continuous α)
    (hCenter : T center = binarySkewSymmetricBC) (hWeight : α center = 1 / 2)
    {V : Set (Bool → ℝ)} (hV : V ∈ 𝓝 0) :
    ∀ᶠ z : Θ × ℝ in 𝓝 (center, 1 / 2),
      HasDerivAt (binaryOutputEntropyValue (T z.1) (α z.1))
        (binaryOutputEntropySlope (T z.1) (α z.1) z.2) z.2 ∧
      (fun x => if x then binaryOutputEntropySlope (T z.1) (α z.1) z.2 else 0) ∈ V := by
  let Y (z : Θ × ℝ) := probOutputTrue (yTrue (T z.1)) z.2
  let Z (z : Θ × ℝ) := probOutputTrue (zTrue (T z.1)) z.2
  have hT' x y : Continuous (fun z : Θ × ℝ => (T z.1).trans x y) :=
    (hT x y).comp continuous_fst
  have hY : Continuous Y := continuous_probOutputTrue (fun z => yTrue (T z.1)) _ (fun x =>
    (hT' x (true, true)).add (hT' x (true, false))) continuous_snd
  have hZ : Continuous Z := continuous_probOutputTrue (fun z => zTrue (T z.1)) _ (fun x =>
    (hT' x (true, true)).add (hT' x (false, true))) continuous_snd
  have hY₀ : Y (center, 1 / 2) ∈ Set.Ioo (0 : ℝ) 1 := by
    norm_num [Y, hCenter, probOutputTrue, bssc_yTrue]
  have hZ₀ : Z (center, 1 / 2) ∈ Set.Ioo (0 : ℝ) 1 := by
    norm_num [Z, hCenter, probOutputTrue, bssc_zTrue]
  let slope (z : Θ × ℝ) := binaryOutputEntropySlope (T z.1) (α z.1) z.2
  have hSlope : ContinuousAt slope (center, 1 / 2) :=
    continuousAt_binaryOutputEntropySlope (T ∘ Prod.fst) (α ∘ Prod.fst) Prod.snd _
      hT' (hα.comp continuous_fst) continuous_snd hY₀ hZ₀
  let β (u : ℝ) := fun x : Bool => if x then u else 0
  have hβ : Continuous β := by
    apply continuous_pi
    intro b
    cases b
    · exact continuous_const
    · exact continuous_id
  have hC := hβ.continuousAt.comp hSlope
  have hSlope₀ : slope (center, 1 / 2) = 0 := by
    change binaryOutputEntropySlope (T center) (α center) (1 / 2) = 0
    rw [hCenter, hWeight, binaryOutputEntropySlope_bssc_center]
  have hCenter' : β (slope (center, 1 / 2)) = 0 := by
    rw [hSlope₀]
    funext x
    simp [β]
  have hV' : V ∈ 𝓝 (β (slope (center, 1 / 2))) := by rwa [hCenter']
  filter_upwards [hY.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hY₀),
    hZ.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hZ₀), hC.preimage_mem_nhds hV']
    with z hy hz hb
  exact ⟨hasDerivAt_binaryOutputEntropyValue (T z.1) (α z.1) z.2 hy hz, hb⟩

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open Lean in
run_cmd do
  for declaration in
      [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.broadcastOutputEntropy_binary_eq,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.concaveOn_binaryOutputEntropyValue,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.hasDerivAt_binaryOutputEntropyValue,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.continuousAt_binaryOutputEntropySlope,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.binaryOutputEntropySlope_bssc_center,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.binaryOutputEntropyValue_bssc_unique,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.continuous_binaryOutputEntropyValue,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.eventually_binaryOutputEntropy_has_small_tilt] do
    let axioms ← collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
