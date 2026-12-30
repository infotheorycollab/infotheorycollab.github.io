import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.PairConcentration
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
open InfoTheory Real MeasureTheory ProbabilityTheory Filter Topology
variable {Ω : ℕ → Type} [∀ n, Fintype (Ω n)] {J : Type} [Fintype J] [DecidableEq J]
variable {K : ∀ n, Ω n → ℕ} {T B D : ℝ}
noncomputable section

def rankPair {k : ℕ} (H h : ℝ) (z : Word k) (t : ℝ × ℝ) :=
  if 0 ≤ t.1 ∧ 0 ≤ t.2 ∧ ⌊t.1*H⌋₊ + ⌊t.2*h⌋₊ + 1 < k then tileSigns z H h t else 0

theorem rank_abs {k : ℕ} (H h : ℝ) (z : Word k) (t : ℝ × ℝ) :
    |rankPair H h z t| ≤ 1 := by
  unfold rankPair
  split
  · rw [tileSigns,signs_abs]
  norm_num

def centeredPair (g r : Test) (H h ρ : ℝ) {k : ℕ} (z : Word k) (t : ℝ × ℝ) :=
  ρ^4*H*h*samplePair g H h z t - g t*r t

theorem centered_eq {H h ρ : ℝ} (hH : 0 < H) (hh : 0 < h) (g r : Test)
    {k : ℕ} (z : Word k) (t : ℝ × ℝ) :
    centeredPair g r H h ρ z t =
      ρ^4*H*h*g (corner H t.1,corner h t.2)*rankPair H h z t - g t*r t := by
  rw [centeredPair,sampled_value hH hh,rankPair]
  split <;> simp only [mul_assoc,mul_zero]

theorem centered_moment (Q : ∀ n, ProbDist (Ω n)) (X Y : ∀ n, Ω n → ℝ)
    {a b : ℕ → ℝ} {x y c d : ℝ}
    (ha : Tendsto a atTop (𝓝 c)) (hb : Tendsto b atTop (𝓝 d))
    (hx : Tendsto (fun n => ∑ i, (Q n).pmf i * X n i) atTop (𝓝 x))
    (hy : Tendsto (fun n => ∑ i, (Q n).pmf i * Y n i) atTop (𝓝 y))
    (hxy : Tendsto (fun n => ∑ i, (Q n).pmf i * (X n i * Y n i)) atTop (𝓝 (x*y))) :
    Tendsto (fun n => ∑ i, (Q n).pmf i * ((a n*X n i-c*x)*(b n*Y n i-d*y))) atTop (𝓝 0) := by
  have h := ((((ha.mul hb).mul hxy).sub ((ha.mul_const (d*y)).mul hx)).sub
    ((hb.mul_const (c*x)).mul hy)).add_const (c*x*(d*y))
  rw [show c*d*(x*y)-c*(d*y)*x-d*(c*x)*y+c*x*(d*y) = 0 by ring] at h
  apply h.congr
  intro n
  have he (i) : (Q n).pmf i * ((a n*X n i-c*x)*(b n*Y n i-d*y)) =
      a n*b n*((Q n).pmf i*(X n i*Y n i)) -
      a n*(d*y)*((Q n).pmf i*X n i) -
      b n*(c*x)*((Q n).pmf i*Y n i) + (Q n).pmf i*(c*x*(d*y)) := by ring
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    ← Finset.sum_mul,ProbDist.sum_one,one_mul]

def RankMoments (p : Path) (T B : ℝ) (Q : ∀ n, ProbDist (Ω n))
    (Z : ∀ n i, Word (K n i)) (r : Test) :=
  ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ)), z.1 ∈ domain T B → z.2 ∈ domain T B →
    let X n i := rankPair (timeMesh p T n) (lagMesh p n) (Z n i) z.1
    let Y n i := rankPair (timeMesh p T n) (lagMesh p n) (Z n i) z.2
    Tendsto (fun n => ∑ i, (Q n).pmf i * X n i) atTop (𝓝 (r z.1)) ∧
    Tendsto (fun n => ∑ i, (Q n).pmf i * Y n i) atTop (𝓝 (r z.2)) ∧
    Tendsto (fun n => ∑ i, (Q n).pmf i * (X n i * Y n i)) atTop (𝓝 (r z.1*r z.2))

theorem centered_moments (p : Path) (hT : 0 < T) (Q : ∀ n, ProbDist (Ω n))
    (Z : ∀ n i, Word (K n i)) {g r : Test} (hg : Regular g T B) (h : RankMoments p T B Q Z r) :
    ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ)), Tendsto (fun n =>
      ∑ i, (Q n).pmf i *
        (centeredPair g r (timeMesh p T n) (lagMesh p n) (p.ρ n) (Z n i) z.1 *
         centeredPair g r (timeMesh p T n) (lagMesh p n) (p.ρ n) (Z n i) z.2)) atTop (𝓝 0) := by
  obtain ⟨hH,hh,_,_,_,hn⟩ := meshes p hT
  have hp := (hH.eventually (eventually_gt_atTop 0)).and (hh.eventually (eventually_gt_atTop 0))
  filter_upwards [h,Measure.quasiMeasurePreserving_fst.ae hg.continuous,
    Measure.quasiMeasurePreserving_snd.ae hg.continuous] with z hz h₁ h₂
  have hs (t) (ht : t ∈ domain T B) (hc : ContinuousAt g t) :
      Tendsto (fun n => p.ρ n ^4*timeMesh p T n*lagMesh p n *
        g (corner (timeMesh p T n) t.1,corner (lagMesh p n) t.2)) atTop (𝓝 (g t)) := by
    simpa using hn.mul (hc.tendsto.comp
      ((corner_limit ht.1.1 hH).prodMk_nhds (corner_limit ht.2.1 hh)))
  by_cases hu : z.1 ∈ domain T B
  · by_cases hv : z.2 ∈ domain T B
    · obtain ⟨hx,hy,hxy⟩ := hz hu hv
      apply (centered_moment Q _ _ (hs _ hu h₁) (hs _ hv h₂) hx hy hxy).congr'
      filter_upwards [hp] with n hm
      simp only [centered_eq hm.1 hm.2]
    apply tendsto_const_nhds.congr'
    filter_upwards [hp] with n hm
    simp [centeredPair,fun i => sampled_off hm.1 hm.2 hg (Z n i) _ hv,hg.support _ hv]
  apply tendsto_const_nhds.congr'
  filter_upwards [hp] with n hm
  simp [centeredPair,fun i => sampled_off hm.1 hm.2 hg (Z n i) _ hu,hg.support _ hu]

end

run_cmd do
  for result in #[``rank_abs, ``centered_eq, ``centered_moment, ``centered_moments] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
