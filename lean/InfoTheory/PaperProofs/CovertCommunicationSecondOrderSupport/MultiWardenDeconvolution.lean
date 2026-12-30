import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiWardenTiltGaussian
import InfoTheory.Bridge.Coding
import Mathlib.MeasureTheory.Measure.DiracProba

/-! Theorem 1, Step 3, Case A. Cancel the Gaussian factor at each
frequency and apply Lévy directly to the shift laws. -/

open InfoTheory InfoTheory.Bridge Finset Real Filter MeasureTheory
open scoped InnerProductSpace Topology BoundedContinuousFunction

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

variable {Z I : Type*} [Fintype Z] [Fintype I]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem multiWardenCF_pinsker (R T : ProbDist Z) (hT : ∀ z, 0 < T.pmf z) (G : Z → E) (t : E) :
    dist (multiWardenCF R G t) (multiWardenCF T G t) ≤ √(2 * klNats R T) := by
  have h : 2 * (tvDistance R T)^2 ≤ klNats R T :=
    pinsker_inequality _ _ fun z hz => ((hT z).ne' hz).elim
  rw [dist_eq_norm]
  calc
    _ ≤ ∑ z, |R.pmf z - T.pmf z| := by
      unfold multiWardenCF
      rw [← sum_sub_distrib]
      refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun z _ => ?_)
      rw [← sub_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,
        ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    _ = 2 * tvDistance R T := by unfold tvDistance; ring
    _ ≤ _ := Real.le_sqrt_of_sq_le (by linarith only [h])

variable [DecidableEq I] [DecidableEq Z]

/-- All frequencies of the random shift converge to those of s g, along
any diverging sequence of blocklengths. -/
theorem multiWarden_shift_cf [Nonempty I] (P : Option I → ProbDist Z)
    (hQ : ∀ z, 0 < (P none).pmf z)
    (H : Submodule ℝ (EuclideanSpace ℝ Z)) (u : I → H)
    (hu : ∀ i, multiWardenU (P none) (P (some i)) = (u i : EuclideanSpace ℝ Z))
    (hI : ∀ t g : H, multiWardenCov (P none) (multiWardenEval (P none)) t g = ⟪t,g⟫_ℝ)
    (d : I → ℝ) (hgeom : ProjectionGeometry u d) {s : ℝ} (hs : 0 < s) (g : H)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {A : ℕ → Type*} [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)]
    (X : ∀ j, A j → Fin (n j) → Option I)
    (hkl : ∀ᶠ j in atTop, klNats (multiWardenMixture P (X j)) (iidDist (P none) (n j)) ≤ s^2/2)
    (hres : Tendsto (fun j => klNats (multiWardenMixture P (X j))
      (iidDist (multiWardenTilt (P none) (multiWardenTiltScore (P none) g s (n j))) (n j)))
      atTop (𝓝 0)) (t : H) :
    Tendsto (fun j => multiWardenCF ProbDist.uniform (fun a => multiWardenShift u (X j a)) t)
      atTop (𝓝 (Complex.exp ((⟪t,s • g⟫_ℝ : ℂ) * Complex.I))) := by
  let Q := P none
  let G := multiWardenEval Q
  let T := fun k => iidDist (multiWardenTilt Q (multiWardenTiltScore Q g s k)) k
  let R := fun j => multiWardenMixture P (X j)
  let γ := Complex.exp ((-(‖t‖^2/2) : ℝ) : ℂ)
  let ψ := Complex.exp ((⟪t,s • g⟫_ℝ : ℂ) * Complex.I)
  let F := fun j => multiWardenCF ProbDist.uniform (fun a => multiWardenShift u (X j a)) t
  let φ := fun (k : ℕ) (W : ProbDist (Fin k → Z)) =>
    multiWardenCF W (multiWardenScore G) (t : EuclideanSpace ℝ Z)
  have ht : Tendsto (fun k => φ k (T k)) atTop (𝓝 (γ * ψ)) := by
    have h := multiWardenTilt_gaussian (P none) g t s
    dsimp only at h
    rw [hI t t,hI t g,real_inner_self_eq_norm_sq] at h
    rw [← real_inner_smul_right t g s] at h
    exact h
  have hR : Tendsto (fun j => φ (n j) (R j)) atTop (𝓝 (γ * ψ)) := by
    apply (ht.comp hn).congr_dist
    have h := (hres.const_mul 2).sqrt
    rw [mul_zero,Real.sqrt_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ => dist_nonneg) ?_
    filter_upwards with j
    rw [dist_comm]
    have hp (z) : 0 < (T (n j)).pmf z :=
      prod_pos (s := univ) fun i _ => div_pos
        (mul_pos (hQ (z i)) (exp_pos _)) (multiWardenMGF_pos _ _)
    exact multiWardenCF_pinsker (R j) (T (n j)) hp (multiWardenScore G) t
  have hF : Tendsto (fun j => γ * F j) atTop (𝓝 (γ * ψ)) := by
    apply hR.congr_dist
    rw [Metric.tendsto_nhds]
    intro ε he
    have hi (v : H) : multiWardenCov (P none) (multiWardenEval (P none)) v v = ‖v‖^2 :=
      (hI v v).trans (real_inner_self_eq_norm_sq _)
    filter_upwards [hkl,hn.eventually (multiWarden_pool P hQ H u hu hi d hgeom hs t
      (half_pos he))] with j hj hp
    rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,dist_eq_norm]
    exact (hp (A j) (X j) hj).trans_lt (half_lt_self he)
  have hγ : γ ≠ 0 := Complex.exp_ne_zero _
  have h := hF.const_mul γ⁻¹
  simpa only [← mul_assoc,inv_mul_cancel₀ hγ,one_mul] using h

section Levy

variable [MeasurableSpace E] [BorelSpace E]

/-- Finite pushforward, without centering the statistic. -/
def multiWardenLaw (P : ProbDist Z) (G : Z → E) : ProbabilityMeasure E :=
  letI : MeasurableSpace Z := ⊤
  ProbabilityMeasure.map (show ProbabilityMeasure Z from ⟨InfoTheory.Bridge.toMeasure P,inferInstance⟩) G

theorem multiWardenLaw_char (P : ProbDist Z) (G : Z → E) (t : E) :
    charFun (multiWardenLaw P G : Measure E) t = multiWardenCF P G t := by
  let : MeasurableSpace Z := ⊤
  let : MeasurableSingletonClass Z := ⟨fun _ => trivial⟩
  change charFun ((InfoTheory.Bridge.toMeasure P).map G) t = _
  rw [charFun_apply,integral_map (measurable_of_finite G).aemeasurable (by fun_prop),
    integral_fintype Integrable.of_finite]
  refine sum_congr rfl fun z _ => ?_
  have hr : (InfoTheory.Bridge.toMeasure P).real {z} = P.pmf z := by
    simp [Measure.real,InfoTheory.Bridge.toMeasure_singleton,ENNReal.toReal_ofReal (P.nonneg z)]
  rw [hr,Complex.real_smul,real_inner_comm]

theorem multiWardenLaw_integral (P : ProbDist Z) (G : Z → E) (f : E →ᵇ ℝ) :
    ∫ y, f y ∂(multiWardenLaw P G : Measure E) = finiteMean P (fun z => f (G z)) := by
  let : MeasurableSpace Z := ⊤
  let : MeasurableSingletonClass Z := ⟨fun _ => trivial⟩
  change ∫ y, f y ∂((InfoTheory.Bridge.toMeasure P).map G) = _
  rw [integral_map (measurable_of_finite G).aemeasurable f.continuous.aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  refine sum_congr rfl fun z _ => ?_
  have hr : (InfoTheory.Bridge.toMeasure P).real {z} = P.pmf z := by
    simp [Measure.real,InfoTheory.Bridge.toMeasure_singleton,ENNReal.toReal_ofReal (P.nonneg z)]
  rw [hr,smul_eq_mul]

theorem multiWarden_cf_dirac [FiniteDimensional ℝ E]
    {A : ℕ → Type*} [∀ j, Fintype (A j)] (W : ∀ j, ProbDist (A j)) (Y : ∀ j, A j → E)
    (y : E) (h : ∀ t : E, Tendsto (fun j => multiWardenCF (W j) (Y j) t)
      atTop (𝓝 (Complex.exp ((⟪t,y⟫_ℝ : ℂ) * Complex.I)))) {η : ℝ} (he : 0 < η) :
    Tendsto (fun j => ∑ a, if η ≤ ‖Y j a - y‖ then (W j).pmf a else 0)
      atTop (𝓝 0) := by
  classical
  have ht : Tendsto (fun j => multiWardenLaw (W j) (Y j)) atTop (𝓝 (diracProba y)) := by
    apply ProbabilityMeasure.tendsto_of_tendsto_charFun
    intro t
    change Tendsto _ atTop (𝓝 (charFun (Measure.dirac y) t))
    rw [charFun_dirac,real_inner_comm]
    exact (h t).congr fun j => (multiWardenLaw_char (W j) (Y j) t).symm
  let F : C(E, ℝ) := ⟨fun x => min η ‖x-y‖,by fun_prop⟩
  have hF (x) : 0 ≤ F x ∧ F x ≤ η :=
    ⟨le_min he.le (norm_nonneg (x-y)),min_le_left η ‖x-y‖⟩
  let f : E →ᵇ ℝ := BoundedContinuousFunction.mkOfBound F η (fun x z => by
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [(hF x).1,(hF x).2,(hF z).1,(hF z).2])
  have hlim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht f
  have hz : (∫ x, f x ∂(diracProba y : Measure E)) = 0 := by
    change (∫ x, f x ∂(Measure.dirac y)) = 0
    rw [integral_dirac]
    change min η ‖y-y‖ = 0
    rw [sub_self,norm_zero,min_eq_right he.le]
  rw [hz] at hlim
  have hbound := hlim.div_const η
  rw [zero_div] at hbound
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
  · filter_upwards with j
    exact sum_nonneg fun a _ => by split <;> first | exact (W j).nonneg a | exact le_rfl
  filter_upwards with j
  rw [multiWardenLaw_integral,le_div_iff₀ he,sum_mul]
  refine sum_le_sum fun a _ => ?_
  change _ ≤ (W j).pmf a * min η ‖Y j a-y‖
  split
  · next ha => rw [min_eq_left ha]
  · rw [zero_mul]
    exact mul_nonneg ((W j).nonneg _) (le_min he.le (norm_nonneg _))

end Levy

end

open Lean in
run_cmd do
  for decl in [``multiWardenCF_pinsker, ``multiWarden_shift_cf, ``multiWardenLaw_char,
      ``multiWardenLaw_integral, ``multiWarden_cf_dirac] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
