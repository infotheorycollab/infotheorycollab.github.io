import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.Laws
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Brascamp–Lieb data, deficits, extremizers, distances and stability exponents -/

noncomputable section
namespace InfoTheory.PaperProofs.BrascampLiebStabilityExponents
open MeasureTheory ProbabilityTheory InformationTheory Real Module
open scoped ENNReal RealInnerProductSpace

/-- A Brascamp–Lieb datum: surjective linear maps with positive weights. -/
structure Datum (ι : Type*) (V : Type*) (H : ι → Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℝ (H j)] where
  B : ∀ j, V →L[ℝ] H j
  c : ι → ℝ
  surj : ∀ j, Function.Surjective (B j)
  cpos : ∀ j, 0 < c j

variable {ι : Type*} [Fintype ι]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {H : ι → Type*} [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℝ (H j)]
  [∀ j, FiniteDimensional ℝ (H j)] [∀ j, MeasurableSpace (H j)] [∀ j, BorelSpace (H j)]

namespace Datum
variable (D : Datum ι V H)

/-- The integrand `∏ f_j(B_j x)^{c_j}`. -/
def integrand (f : ∀ j, H j → ℝ≥0∞) (x : V) : ℝ≥0∞ := ∏ j, f j (D.B j x) ^ D.c j

/-- The Brascamp–Lieb form `∫ ∏ f_j(B_j x)^{c_j} dx`. -/
def form (f : ∀ j, H j → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ x, D.integrand f x

/-- `K` is valid in the functional Brascamp–Lieb inequality for all nonnegative integrable
inputs. -/
def Valid (K : ℝ≥0∞) : Prop :=
  ∀ f : ∀ j, H j → ℝ≥0∞, (∀ j, Measurable (f j)) → (∀ j, ∫⁻ y, f j y ≠ ∞) →
    D.form f ≤ K * ∏ j, (∫⁻ y, f j y) ^ D.c j

/-- The Brascamp–Lieb constant, the smallest valid constant. -/
def BL : ℝ≥0∞ := sInf {K | D.Valid K}

/-- The entropic Brascamp–Lieb deficit. -/
def deficit (μ : Measure V) : ℝ :=
  ∑ j, D.c j * dEnt (μ.map (D.B j)) - dEnt μ + log D.BL.toReal

/-- The datum is feasible and some tuple with positive finite integrals attains equality. -/
def Extremizable : Prop :=
  D.BL ≠ ∞ ∧ ∃ f : ∀ j, H j → ℝ≥0∞, (∀ j, Measurable (f j)) ∧
    (∀ j, ∫⁻ y, f j y ≠ 0) ∧ (∀ j, ∫⁻ y, f j y ≠ ∞) ∧
    D.form f = D.BL * ∏ j, (∫⁻ y, f j y) ^ D.c j

/-- Admissible extremizing laws. -/
def extremizers : Set (Measure V) := {μ | IsAdm μ ∧ D.deficit μ = 0}

/-- Geometric form: each `B_j` is a coisometry (an orthogonal projection onto a copy of its
range), the weighted projections resolve the identity, and the constant is one. -/
structure IsGeom : Prop where
  coisom : ∀ j, D.B j ∘L (ContinuousLinearMap.adjoint (D.B j)) = ContinuousLinearMap.id ℝ (H j)
  resolve : ∑ j, D.c j • ((ContinuousLinearMap.adjoint (D.B j)) ∘L D.B j) =
    ContinuousLinearMap.id ℝ V
  bl : D.BL = 1

/-- `GL`-equivalence of data: `B'_j = A_j B_j A⁻¹`, written as `B'_j (A x) = A_j (B_j x)`. -/
structure GLEquiv (D D' : Datum ι V H) where
  A : V ≃L[ℝ] V
  Aj : ∀ j, H j ≃L[ℝ] H j
  weights : D'.c = D.c
  intertwine : ∀ j x, D'.B j (A x) = Aj j (D.B j x)

theorem measurable_integrand {f : ∀ j, H j → ℝ≥0∞} (hf : ∀ j, Measurable (f j)) :
    Measurable (D.integrand f) := by
  unfold integrand
  exact Finset.measurable_prod _ fun j _ =>
    ((hf j).comp (D.B j).measurable).pow_const _

/-- A finite Brascamp–Lieb constant is itself valid. -/
theorem valid_BL (h : D.BL ≠ ∞) : D.Valid D.BL := by
  intro f hf hfin
  have hP : ∏ j, (∫⁻ y, f j y) ^ D.c j ≠ ∞ :=
    ENNReal.prod_ne_top fun j _ => ENNReal.rpow_ne_top_of_nonneg (D.cpos j).le (hfin j)
  rw [← ENNReal.div_le_iff_le_mul (Or.inr h) (Or.inl hP)]
  exact le_sInf fun K hK => ENNReal.div_le_of_le_mul (hK f hf hfin)

theorem BL_ne_zero : D.BL ≠ 0 := by
  intro h0
  have hv := D.valid_BL (by rw [h0]; exact ENNReal.zero_ne_top)
  let f : ∀ j, H j → ℝ≥0∞ := fun j => (Metric.ball (0 : H j) 1).indicator 1
  have hf : ∀ j, Measurable (f j) := fun j => measurable_one.indicator measurableSet_ball
  have hfin : ∀ j, ∫⁻ y, f j y ≠ ∞ := fun j => by
    simp only [f]
    rw [lintegral_indicator_one measurableSet_ball]
    exact measure_ball_lt_top.ne
  have h := hv f hf hfin
  rw [h0, zero_mul] at h
  let O : Set V := ⋂ j, D.B j ⁻¹' Metric.ball 0 1
  have hO : IsOpen O := isOpen_iInter_of_finite fun j => Metric.isOpen_ball.preimage (D.B j).continuous
  have h0O : (0 : V) ∈ O := by simp [O]
  have hle : volume O ≤ D.form f := by
    rw [← lintegral_indicator_one hO.measurableSet]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ O
    · rw [Set.indicator_of_mem hx]
      have : D.integrand f x = 1 := Finset.prod_eq_one fun j _ => by
        have hj : D.B j x ∈ Metric.ball (0 : H j) 1 := Set.mem_iInter.mp hx j
        simp only [f]
        rw [Set.indicator_of_mem hj, Pi.one_apply, ENNReal.one_rpow]
      rw [this, Pi.one_apply]
    · rw [Set.indicator_of_notMem hx]; exact zero_le
  exact (hO.measure_pos volume ⟨0, h0O⟩).ne' (le_antisymm (hle.trans h) zero_le)

/-- Normalized functional extremizer tuples of a datum. For a geometric datum this is the set
of tuples of probability densities with `∫ ∏ g_j(P_j x)^{c_j} dx = 1`. -/
def extTuples : Set (∀ j, H j → ℝ≥0∞) :=
  {g | (∀ j, Measurable (g j)) ∧ (∀ j, ∫⁻ y, g j y = 1) ∧ D.form g = 1}

/-- The law with density `∏ g_j(B_j x)^{c_j}`. -/
def productLaw (g : ∀ j, H j → ℝ≥0∞) : Measure V := volume.withDensity (D.integrand g)

end Datum

/-! ### Distances -/

/-- Real-valued Lebesgue density of a law. -/
def dens (μ : Measure V) (x : V) : ℝ := (μ.rnDeriv volume x).toReal

theorem measurable_dens (μ : Measure V) : Measurable (dens μ) :=
  (Measure.measurable_rnDeriv μ volume).ennreal_toReal

theorem dens_nonneg (μ : Measure V) (x : V) : 0 ≤ dens μ x := ENNReal.toReal_nonneg

/-- `L¹` distance of the Lebesgue densities. -/
def l1Dist (μ ν : Measure V) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal |dens μ x - dens ν x|

/-- Hellinger distance `‖√p - √q‖₂` of the Lebesgue densities. -/
def hellDist (μ ν : Measure V) : ℝ≥0∞ :=
  eLpNorm (fun x => √(dens μ x) - √(dens ν x)) 2 volume

/-- Couplings of two laws. -/
def couplings (μ ν : Measure V) : Set (Measure (V × V)) := {κ | κ.fst = μ ∧ κ.snd = ν}

/-- Quadratic Wasserstein distance. -/
def w2Dist (μ ν : Measure V) : ℝ≥0∞ :=
  ⨅ κ ∈ couplings μ ν, eLpNorm (fun z : V × V => z.1 - z.2) 2 κ

namespace Datum
variable (D : Datum ι V H)

/-- Relative entropy to the extremizer set. -/
def klE (μ : Measure V) : ℝ≥0∞ := ⨅ ν ∈ D.extremizers, klDiv μ ν
/-- `L¹` distance to the extremizer set. -/
def l1E (μ : Measure V) : ℝ≥0∞ := ⨅ ν ∈ D.extremizers, l1Dist μ ν
/-- Hellinger distance to the extremizer set. -/
def hellE (μ : Measure V) : ℝ≥0∞ := ⨅ ν ∈ D.extremizers, hellDist μ ν
/-- Quadratic Wasserstein distance to the extremizer set. -/
def w2E (μ : Measure V) : ℝ≥0∞ := ⨅ ν ∈ D.extremizers, w2Dist μ ν

/-- `α` is a valid stability exponent for the distance `d`. -/
def StableWith (d : Measure V → ℝ≥0∞) (α : ℝ) : Prop :=
  0 < α ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ μ, IsAdm μ → D.deficit μ ≤ 1 →
    d μ ≤ ENNReal.ofReal (K * D.deficit μ ^ α)

/-- **Definition 1.** The stability exponent, with `sup ∅ = 0` and value `∞` when every
positive exponent is valid. -/
def stabExp (d : Measure V → ℝ≥0∞) : ℝ≥0∞ :=
  sSup {a | ∃ α : ℝ, D.StableWith d α ∧ a = ENNReal.ofReal α}

variable {D}

theorem le_stabExp {d : Measure V → ℝ≥0∞} {α : ℝ} (h : D.StableWith d α) :
    ENNReal.ofReal α ≤ D.stabExp d := le_sSup ⟨α, h, rfl⟩

theorem stabExp_eq_top {d : Measure V → ℝ≥0∞} (h : ∀ α, 0 < α → D.StableWith d α) :
    D.stabExp d = ∞ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  have := le_stabExp (h (r + 1) (by positivity))
  refine le_trans ?_ this
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- A family with vanishing deficit and distance at least `c δ^β` caps the exponent at `β`. -/
theorem stabExp_le {d : Measure V → ℝ≥0∞} {β c : ℝ} (hβ : 0 ≤ β) (hc : 0 < c)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (μ : ℝ → Measure V)
    (ha : ∀ t ∈ Set.Ioo 0 t₀, IsAdm (μ t))
    (hpos : ∀ t ∈ Set.Ioo 0 t₀, 0 < D.deficit (μ t))
    (hlim : Filter.Tendsto (fun t => D.deficit (μ t)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hlow : ∀ t ∈ Set.Ioo 0 t₀, ENNReal.ofReal (c * D.deficit (μ t) ^ β) ≤ d (μ t)) :
    D.stabExp d ≤ ENNReal.ofReal β := by
  refine sSup_le ?_
  rintro _ ⟨α, ⟨hα, K, hK, hS⟩, rfl⟩
  apply ENNReal.ofReal_le_ofReal
  by_contra hcon
  push Not at hcon
  have hη : 0 < α - β := by linarith
  have hlim2 : Filter.Tendsto (fun t => K * D.deficit (μ t) ^ (α - β))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have := (hlim.rpow_const (Or.inr hη.le) (p := α - β)).const_mul K
    rwa [zero_rpow hη.ne', mul_zero] at this
  have h1 := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have h2 := hlim2.eventually (gt_mem_nhds hc)
  have h3 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Ioo 0 t₀ :=
    Ioo_mem_nhdsGT ht₀
  obtain ⟨t, h1, h2, h3⟩ := (h1.and (h2.and h3)).exists
  have hp := hpos t h3
  have hle := (hlow t h3).trans (hS _ (ha t h3) h1.le)
  have hpw : 0 < D.deficit (μ t) ^ β := rpow_pos_of_pos hp _
  rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK (rpow_nonneg hp.le _))] at hle
  have : D.deficit (μ t) ^ α = D.deficit (μ t) ^ (α - β) * D.deficit (μ t) ^ β := by
    rw [← rpow_add hp]; ring_nf
  rw [this, ← mul_assoc] at hle
  have := le_of_mul_le_mul_right hle hpw
  linarith

/-- A family with vanishing deficit and distance bounded away from zero gives exponent zero. -/
theorem stabExp_eq_zero {d : Measure V → ℝ≥0∞} {c : ℝ} (hc : 0 < c) (μ : ℝ → Measure V)
    (ha : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), IsAdm (μ t))
    (hnn : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 ≤ D.deficit (μ t))
    (hlim : Filter.Tendsto (fun t => D.deficit (μ t)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hlow : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ENNReal.ofReal c ≤ d (μ t)) :
    D.stabExp d = 0 := by
  refine le_antisymm (sSup_le ?_) zero_le
  rintro _ ⟨α, ⟨hα, K, hK, hS⟩, rfl⟩
  exfalso
  have hlim2 : Filter.Tendsto (fun t => K * D.deficit (μ t) ^ α)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have := (hlim.rpow_const (Or.inr hα.le) (p := α)).const_mul K
    rwa [zero_rpow hα.ne', mul_zero] at this
  have h1 := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have h2 := hlim2.eventually (gt_mem_nhds hc)
  obtain ⟨t, h1, h2, h3, h4, h5⟩ := (h1.and (h2.and (ha.and (hnn.and hlow)))).exists
  have hle := h5.trans (hS _ h3 h1.le)
  rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK (rpow_nonneg h4 _))] at hle
  linarith

end Datum
end InfoTheory.PaperProofs.BrascampLiebStabilityExponents
