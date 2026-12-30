import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.CellResidual
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.MaskCoupling
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.FrameGuess
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
open InfoTheory Real
noncomputable section

open Translation
open Bridge
open Profile (Space intensity)
open MeasureTheory
variable {h b m n : ℕ} [NeZero h] [NeZero b] {ρ q w T δ s c : ℝ}

def roundingError (x : Word n) (q w T δ c : ℝ) (u : Word n) (z : Positions b) :=
  4*c * ∑ i : Fin n, changeAt x i *
    (maxError (roundedVector u T w (knotTime δ),z) +
      |residual q (knotTime δ (cellAt b i)/T) u i|/w)

def weightError (x : Word n) (P : Space b m) (c δ s : ℝ) (z : Positions b) :=
  ∑ i, 4 * max (c*changesIn x i - δ*intensity s (P i)) 0 * |z i|

theorem maxError_coord (x y : Positions b) (i : Fin b) :
    |x i - y i| ≤ maxError (x,y) := by
  exact norm_le_pi_norm (WithLp.ofLp (x-y)) i

theorem frameInput_crop (x : Word n) (z : FrameState h n) {j : ℕ}
    (he : frameLabel z = j) : frameInput j x z = crop z.1 z.2 x (h*j-h) := by
  subst j
  exact frameInput_at x z

theorem crop_bridge (x : Word n) (P : Space b m) (a d : FrameState h n)
    (z v : Positions b) (he : frameLabel a = frameLabel d) (hw : 0 < w)
    (hT : 0 < T) (ht : (b:ℝ)*δ = T) (hc : c = ρ^2*w) :
    4*ρ^2 * hammingDistVec (frameInput (frameLabel a) x a) (frameInput (frameLabel a) x d) ≤
      (∑ i, 4*δ*intensity s (P i)*|z i-v i|) +
      4*c*(h/w)*(∑ i, changeAt x i) +
      (roundingError x q w T δ c a.2 z + weightError x P c δ s z) +
      (roundingError x q w T δ c d.2 v + weightError x P c δ s v) := by
  rw [frameInput_crop x a rfl,frameInput_crop x d he.symm]
  have hf := crop_distance a.1 d.1 a.2 d.2 x
    (show h*frameLabel a-h = h*disp a.1 (count a.2)-h by rfl)
    (by rw [he]; rfl)
  have hu (i : Fin n) : |(cut a.1 a.2 i:ℝ)-cut d.1 d.2 i| ≤
      w * ((h/w) + |z (cellAt b i)-v (cellAt b i)| +
      (maxError (roundedVector a.2 T w (knotTime δ),z) +
        |residual q (knotTime δ (cellAt b i)/T) a.2 i|/w) +
      (maxError (roundedVector d.2 T w (knotTime δ),v) +
        |residual q (knotTime δ (cellAt b i)/T) d.2 i|/w)) := by
    let j := cellAt b i
    let t := knotTime δ j / T
    have hb := cut_bound a.1 d.1 a.2 d.2 he i q hw (knot_floor hT ht j n)
    have h₁ := maxError_coord (roundedVector a.2 T w (knotTime δ)) z j
    have h₂ := maxError_coord (roundedVector d.2 T w (knotTime δ)) v j
    have h₃ : |Bridge.rounded a.2 t w-Bridge.rounded d.2 t w| ≤
        |z j-v j| + maxError (roundedVector a.2 T w (knotTime δ),z) +
          maxError (roundedVector d.2 T w (knotTime δ),v) := by
      change |Bridge.rounded a.2 t w-z j| ≤ _ at h₁
      change |Bridge.rounded d.2 t w-v j| ≤ _ at h₂
      rw [show Bridge.rounded a.2 t w-Bridge.rounded d.2 t w =
        (z j-v j)+(Bridge.rounded a.2 t w-z j)-(Bridge.rounded d.2 t w-v j) by ring]
      exact (abs_sub _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl h₁)) h₂)
    apply hb.trans
    change _ ≤ w * ((h/w) + |z j-v j| + _ + _)
    rw [mul_add,mul_add,mul_add,mul_div_cancel₀ _ hw.ne']
    have h₄ := mul_le_mul_of_nonneg_left h₃ hw.le
    simp only [mul_add,mul_div_cancel₀ _ hw.ne'] at h₄ ⊢
    linarith
  have hm : ∑ i : Fin n, changeAt x i * |z (cellAt b i)-v (cellAt b i)| =
      ∑ j : Fin b, changesIn x j * |z j-v j| := by
    calc
      _ = ∑ j : Fin b, ∑ i ∈ fiber (cellAt b) j, changeAt x i * |z j-v j| := by
        rw [← Finset.sum_fiberwise Finset.univ (cellAt b)
          (fun i => changeAt x i * |z (cellAt b i)-v (cellAt b i)|)]
        apply Finset.sum_congr rfl
        intro j _
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [(Finset.mem_filter.mp hi).2]
      _ = _ := by simp only [changesIn,← Finset.sum_mul]
  have hweight : (∑ i, 4*c*changesIn x i*|z i-v i|) ≤
      (∑ i, 4*δ*intensity s (P i)*|z i-v i|) +
        weightError x P c δ s z + weightError x P c δ s v := by
    unfold weightError
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hh₁ := mul_le_mul_of_nonneg_right
      (sub_le_iff_le_add'.mp (le_max_left (c*changesIn x i - δ*intensity s (P i)) 0))
      (abs_nonneg (z i-v i))
    have hh₂ := mul_le_mul_of_nonneg_left (abs_sub (z i) (v i))
      (le_max_right (c*changesIn x i - δ*intensity s (P i)) 0)
    linarith only [hh₁,hh₂]
  unfold roundingError
  -- Distribute the constant scale across the finite sum before regrouping by cell.
  have hz : (∑ i : Fin n, changeAt x i * (w*((h/w) + |z (cellAt b i)-v (cellAt b i)| +
      (maxError (roundedVector a.2 T w (knotTime δ),z) +
        |residual q (knotTime δ (cellAt b i)/T) a.2 i|/w) +
      (maxError (roundedVector d.2 T w (knotTime δ),v) +
        |residual q (knotTime δ (cellAt b i)/T) d.2 i|/w)))) =
      w * ((h/w)*(∑ i : Fin n, changeAt x i) + (∑ i : Fin b, changesIn x i * |z i-v i|) +
        (∑ i : Fin n, changeAt x i * (maxError (roundedVector a.2 T w (knotTime δ),z) +
          |residual q (knotTime δ (cellAt b i)/T) a.2 i|/w)) +
        (∑ i : Fin n, changeAt x i * (maxError (roundedVector d.2 T w (knotTime δ),v) +
          |residual q (knotTime δ (cellAt b i)/T) d.2 i|/w))) := by
    rw [← hm]
    simp_rw [mul_add,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have he' := mul_le_mul_of_nonneg_left (hf.trans (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hu i) (change_range x i).1)) (by positivity : 0 ≤ 4*ρ^2)
  rw [hz] at he'
  simp only [mul_assoc (4*c),← Finset.mul_sum] at hweight
  rw [hc]
  rw [hc] at hweight
  linarith only [he',hweight]

end

run_cmd do
  for result in #[``maxError_coord, ``frameInput_crop, ``crop_bridge] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
