import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianNoiseAppend
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCodeLaw

/-! Independence of the actual source, analog observations, and digital noise. -/

noncomputable section

open MeasureTheory ProbabilityTheory InfoTheory

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

def gaussianRefinementPrefix {k r : ℕ} (z : Fin (k + r) → ℝ) : Fin k → ℝ :=
  z ∘ Fin.castAdd r

def gaussianRefinementSuffix {k r : ℕ} (z : Fin (k + r) → ℝ) : Fin r → ℝ :=
  z ∘ Fin.natAdd k

theorem gaussianRefinementPrefix_measurable {k r : ℕ} :
    Measurable (gaussianRefinementPrefix (k := k) (r := r)) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

theorem gaussianRefinementSuffix_measurable {k r : ℕ} :
    Measurable (gaussianRefinementSuffix (k := k) (r := r)) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

/-- The analog and digital block noises are independent under the
actual combined AWGN law. -/
theorem awgnNoise_split_preserving (k r : ℕ) (N : ℝ) :
    MeasurePreserving (fun z => (gaussianRefinementPrefix z, gaussianRefinementSuffix z))
      (awgnNoise (k + r) N) ((awgnNoise k N).prod (awgnNoise r N)) := by
  let A (z : (Fin k → ℝ) × (Fin r → ℝ)) := Fin.append z.1 z.2
  let S (z : Fin (k + r) → ℝ) := (gaussianRefinementPrefix z, gaussianRefinementSuffix z)
  have hA : MeasurePreserving A ((awgnNoise k N).prod (awgnNoise r N)) (awgnNoise (k + r) N) :=
    awgnNoise_append_preserving k r N
  have hS : Measurable S := gaussianRefinementPrefix_measurable.prodMk gaussianRefinementSuffix_measurable
  refine ⟨hS, ?_⟩
  rw [← hA.map_eq, Measure.map_map hS hA.measurable,
    show S ∘ A = id from funext fun z => by
      ext i <;> simp [S, A, gaussianRefinementPrefix, gaussianRefinementSuffix],
    Measure.map_id]

/-- The source and both noise segments have their exact product law in
the original Gaussian broadcast code model. -/
theorem JsccCode.source_splitNoiseLaw {K k r : ℕ} {P : ℝ} {N : Fin K → ℝ}
    (code : JsccCode K P N k (k + r)) (j : Fin K) :
    MeasurePreserving
      (fun ω => ((code.S ω, gaussianRefinementPrefix (code.Z j ω)), gaussianRefinementSuffix (code.Z j ω)))
      code.prob (((awgnNoise k 1).prod (awgnNoise k (N j))).prod (awgnNoise r (N j))) := by
  let μ := awgnNoise k 1
  let ν := awgnNoise k (N j)
  let ξ := awgnNoise r (N j)
  let F (ω : code.Ω) := (code.S ω, code.Z j ω)
  have hF : Measurable F := code.S_meas.prodMk (code.Z_meas j)
  have hI : IndepFun code.S (code.Z j) code.prob :=
    (code.indep_Z j).comp measurable_fst measurable_id
  have hPair : MeasurePreserving F code.prob (μ.prod (awgnNoise (k + r) (N j))) := by
    refine ⟨hF, ?_⟩
    rw [hI.map_prod_eq_prod_map_map code.S_meas.aemeasurable (code.Z_meas j).aemeasurable,
      code.S_law, code.Z_law]
  exact ((measurePreserving_prodAssoc μ ν ξ).symm.comp
    ((MeasurePreserving.id μ).prod (awgnNoise_split_preserving k r (N j)))).comp hPair

/-- Squared energy adds when two block vectors are concatenated. -/
theorem vecNormSq_append {k r : ℕ} (x : Fin k → ℝ) (y : Fin r → ℝ) :
    vecNormSq (Fin.append x y) = vecNormSq x + vecNormSq y := by
  unfold vecNormSq
  rw [Fin.sum_univ_add]
  simp

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
