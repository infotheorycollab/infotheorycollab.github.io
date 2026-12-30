import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DiameterUniqueness
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.CanonicalBalanceJacobian
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.CanonicalHalfPlaneGrowth
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.CoincidentRates
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.ComplexFibers
import Mathlib.Analysis.Calculus.Deriv.Slope
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.GeometricLaplaceEnvelope
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Sequences

/-! Common phase subsequences and passage to the limit in the reindexed
Laplace sums from the complex boundary calculation. -/

noncomputable section

open Complex Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- Countably many unit phases admit a single subsequence of
simultaneous limits. -/
theorem exists_unit_phase_subsequence {ι : Type*} [Countable ι] (phase : ℕ → ι → Circle) :
    ∃ (limit : ι → Circle) (σ : ℕ → ℕ), StrictMono σ ∧
      ∀ i, Tendsto (fun n => phase (σ n) i) atTop (𝓝 (limit i)) := by
  obtain ⟨limit, σ, hσ, h⟩ := SeqCompactSpace.tendsto_subseq phase
  exact ⟨limit, σ, hσ, fun i => tendsto_pi_nhds.mp h i⟩

/-- Local limits of a finite geometric rate family can be taken term by
term when the reindexed coefficients are uniformly bounded and the
real arguments stay a positive distance inside the half-plane. -/
theorem tendsto_geometricLaplace_weighted {ι α : Type*} [Finite ι] {l : Filter α}
    {Q η C : ℝ} (hQ : 1 < Q) (hη : 0 < η) (hC : 0 ≤ C)
    (b : ι → ℝ) (hb : ∀ i, 0 < b i) {m : ℕ} (hm : 0 < m)
    (u : α → ι → ℂ) (u₀ : ι → ℂ)
    (c : α → (ι × ℤ) → ℂ) (c₀ : (ι × ℤ) → ℂ)
    (hu : ∀ i, Tendsto (fun t => u t i) l (𝓝 (u₀ i)))
    (hc : ∀ ij, Tendsto (fun t => c t ij) l (𝓝 (c₀ ij)))
    (hInterior : ∀ᶠ t in l, ∀ i, η ≤ (u t i).re)
    (hCoeff : ∀ᶠ t in l, ∀ ij, ‖c t ij‖ ≤ C) :
    let rate := fun ij : ι × ℤ => b ij.1 * Q ^ ij.2
    Tendsto (fun t => ∑' ij, c t ij * (rate ij : ℂ) ^ m *
      Complex.exp (-(rate ij : ℂ) * u t ij.1)) l
      (𝓝 (∑' ij, c₀ ij * (rate ij : ℂ) ^ m * Complex.exp (-(rate ij : ℂ) * u₀ ij.1))) := by
  intro rate
  let major := fun ij : ι × ℤ => C * ((rate ij) ^ m * Real.exp (-(η * rate ij)))
  have hQ' : 0 < Q := zero_lt_one.trans hQ
  have hRate (ij : ι × ℤ) : 0 < rate ij := mul_pos (hb ij.1) (zpow_pos hQ' _)
  have hNonneg (ij : ι × ℤ) : 0 ≤ major ij :=
    mul_nonneg hC (mul_nonneg (pow_nonneg (hRate ij).le _) (Real.exp_nonneg _))
  have hSum : Summable major := by
    refine (summable_prod_of_nonneg hNonneg).mpr ⟨fun i => ?_, Summable.of_finite⟩
    · exact (summable_geometricRate_pow_mul_exp hQ hη (hb i) hm).mul_left C
  refine tendsto_tsum_of_dominated_convergence hSum (fun ij => ?_) ?_
  · have hArgument : Tendsto (fun t => -(rate ij : ℂ) * u t ij.1) l
        (𝓝 (-(rate ij : ℂ) * u₀ ij.1)) := tendsto_const_nhds.mul (hu ij.1)
    exact ((hc ij).mul tendsto_const_nhds).mul (Complex.continuous_exp.continuousAt.tendsto.comp hArgument)
  · filter_upwards [hInterior, hCoeff] with t hInt hC'
    intro ij
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hRate ij).le, Complex.norm_exp]
    have hExp : Real.exp ((-(rate ij : ℂ) * u t ij.1).re) ≤ Real.exp (-(η * rate ij)) := by
      apply Real.exp_le_exp.mpr
      simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, neg_mul]
      rw [mul_comm η (rate ij)]
      exact neg_le_neg (mul_le_mul_of_nonneg_left (hInt ij.1) (hRate ij).le)
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (hC' ij) (pow_nonneg (hRate ij).le _)) hExp
      (Real.exp_nonneg _) (mul_nonneg hC (pow_nonneg (hRate ij).le _))).trans_eq (by rw [mul_assoc])

/-- Inward scale at geometric level N. -/
def delta (Q : ℝ) (N : ℕ) : ℝ := (Q ^ N)⁻¹

theorem tendsto_delta {Q : ℝ} (hQ : 1 < Q) :
    Tendsto (delta Q) atTop (𝓝 0) :=
  (tendsto_pow_atTop_atTop_of_one_lt hQ).inv_tendsto_atTop

/-- The rescaled displacement of the holomorphic coordinate converges
to the normal derivative times the positive test distance. -/
theorem tendsto_rescaled_displacement {Q : ℝ} (hQ : 1 < Q)
    {f : ℂ → ℂ} {z : ℂ} {r : ℝ} (hf : HasDerivAt f (r : ℂ) z)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N => (f (z + ((delta Q N * t : ℝ) : ℂ)) - f z) / (delta Q N : ℂ))
      atTop (𝓝 ((r * t : ℝ) : ℂ)) := by
  let step := fun N => ((delta Q N * t : ℝ) : ℂ)
  have hstep : Tendsto step atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [step, Function.comp_def, zero_mul, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto _).comp ((tendsto_delta hQ).mul_const t)
    · exact Eventually.of_forall fun n => Complex.ofReal_ne_zero.mpr (by
        have : 0 < Q := zero_lt_one.trans hQ
        unfold delta
        positivity)
  have h := (hf.tendsto_slope_zero.comp hstep).mul_const (t : ℂ)
  rw [Complex.ofReal_mul]
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply, smul_eq_mul, step, Complex.ofReal_mul]
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hn : (delta Q n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by
    have : 0 < Q := zero_lt_one.trans hQ
    unfold delta
    positivity)
  field_simp

/-- Phase separated from the scaled argument under the index shift
`n ↦ n + N`. -/
def boundaryPhase (Q b : ℝ) (w : ℂ) (N : ℕ) (n : ℤ) : ℂ :=
  Complex.exp (-((b * Q ^ n : ℝ) : ℂ) * (w / (delta Q N : ℂ)))

theorem boundaryPhase_unit (Q b : ℝ) {w : ℂ} (hw : w.re = 0)
    (N : ℕ) (n : ℤ) : ‖boundaryPhase Q b w N n‖ = 1 := by
  rw [boundaryPhase, Complex.norm_exp, Complex.mul_re, Complex.neg_im, Complex.ofReal_im,
    neg_zero, zero_mul, sub_zero, Complex.div_re, hw, Complex.ofReal_im]
  simp

/-- Geometric first moment written without the private term wrapper. -/
def firstMomentSum (Q b : ℝ) (w : ℂ) : ℂ :=
  ∑' n : ℤ, ((b * Q ^ n : ℝ) : ℂ) * Complex.exp (-((b * Q ^ n : ℝ) : ℂ) * w)

theorem delta_mul_firstMomentSum {Q : ℝ} (hQ : 1 < Q) (b : ℝ)
    (x w : ℂ) (N : ℕ) :
    (delta Q N : ℂ) * firstMomentSum Q b x =
    ∑' n : ℤ, boundaryPhase Q b w N n * ((b * Q ^ n : ℝ) : ℂ) *
      Complex.exp (-((b * Q ^ n : ℝ) : ℂ) * ((x - w) / (delta Q N : ℂ))) := by
  have hQ' : 0 < Q := zero_lt_one.trans hQ
  have hδ : (delta Q N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by unfold delta; positivity)
  unfold firstMomentSum
  rw [← Equiv.tsum_eq (Equiv.addRight (N : ℤ)), ← tsum_mul_left]
  apply tsum_congr
  intro n
  have hshift : ((b * Q ^ (n + (N : ℤ)) : ℝ) : ℂ) =
      ((b * Q ^ n : ℝ) : ℂ) / (delta Q N : ℂ) := by
    rw [zpow_add₀ hQ'.ne', zpow_natCast, delta, ← Complex.ofReal_div, div_inv_eq_mul, mul_assoc]
  change (delta Q N : ℂ) * (((b * Q ^ (n + (N : ℤ)) : ℝ) : ℂ) *
    Complex.exp (-((b * Q ^ (n + (N : ℤ)) : ℝ) : ℂ) * x)) = _
  simp only [hshift, boundaryPhase]
  rw [mul_assoc (Complex.exp _), mul_left_comm (Complex.exp _), ← Complex.exp_add,
    ← mul_assoc (delta Q N : ℂ), ← mul_div_assoc, mul_div_cancel_left₀ _ hδ]
  congr 2
  ring

/-- Scaled second derivatives admit a Laplace limit along any
subsequence of phase convergence. The subsequence need not depend
on the test distance t. -/
theorem tendsto_delta_mul_firstMomentSum {Q b r : ℝ} (hQ : 1 < Q)
    (hb : 0 < b) (hr : 0 < r) {z : ℂ} {f : ℂ → ℂ}
    (hf : HasDerivAt f (r : ℂ) z) (hzero : (f z).re = 0)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) {θ : ℤ → ℂ}
    (hθ : ∀ n, Tendsto (fun k => boundaryPhase Q b (f z) (σ k) n) atTop (𝓝 (θ n)))
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k => (delta Q (σ k) : ℂ) * firstMomentSum Q b
      (f (z + ((delta Q (σ k) * t : ℝ) : ℂ)))) atTop
      (𝓝 (∑' n : ℤ, θ n * ((b * Q ^ n : ℝ) : ℂ) *
        Complex.exp (-((b * Q ^ n : ℝ) : ℂ) * ((r * t : ℝ) : ℂ)))) := by
  let u := fun k => (f (z + ((delta Q (σ k) * t : ℝ) : ℂ)) - f z) / (delta Q (σ k) : ℂ)
  let η := r * t / 2
  have hη : 0 < η := by dsimp [η]; positivity
  have hu : Tendsto u atTop (𝓝 ((r * t : ℝ) : ℂ)) :=
    (tendsto_rescaled_displacement hQ hf ht).comp hσ.tendsto_atTop
  have hInt : ∀ᶠ k in atTop, η ≤ (u k).re :=
    ((Complex.continuous_re.tendsto _).comp hu).eventually
      (le_mem_nhds (show η < ((r * t : ℝ) : ℂ).re from half_lt_self (mul_pos hr ht)))
  have hSum := summable_geometricRate_pow_mul_exp hQ hη hb (m := 1) one_pos
  simp only [pow_one] at hSum
  simp_rw [delta_mul_firstMomentSum hQ b _ (f z)]
  refine tendsto_tsum_of_dominated_convergence hSum (fun n => ?_) ?_
  · exact ((hθ n).mul_const _).mul
      ((Complex.continuous_exp.tendsto _).comp (hu.const_mul _))
  · filter_upwards [hInt] with k hk
    intro n
    have hQ' : 0 < Q := zero_lt_one.trans hQ
    have hn := mul_pos hb (zpow_pos hQ' n)
    rw [norm_mul, norm_mul, boundaryPhase_unit _ _ hzero, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hn.le, Complex.norm_exp]
    apply mul_le_mul_of_nonneg_left _ hn.le
    apply Real.exp_le_exp.mpr
    change (-((b * Q ^ n : ℝ) : ℂ) * u k).re ≤ _
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, neg_mul]
    rw [mul_comm η]
    exact neg_le_neg (mul_le_mul_of_nonneg_left hk hn.le)

theorem coherent_laplace_group {ι : Type*} [Fintype ι]
    {Q : ℝ} (hQ : 1 < Q) (b : ι → ℝ) (hb : ∀ i, 0 < b i)
    (c : ι → ℂ) (θ : ι × ℤ → ℂ) (hu : ∀ p, ‖θ p‖ = 1)
    (hv : ∀ t : ℝ, 1 ≤ t → ∑ i, c i * ∑' n : ℤ,
      θ (i,n) * (↑(b i * Q ^ n) : ℂ) *
        Complex.exp (-(b i * Q ^ n * t : ℝ)) = 0) :
    ∀ μ : ℝ, 0 < μ → ∑' p : ι × ℤ,
      (if b p.1 * Q ^ p.2 = μ then c p.1 * (↑(b p.1 * Q ^ p.2) : ℂ) * θ p else 0) = 0 := by
  classical
  have hQ' := zero_lt_one.trans hQ
  let r (p : ι × ℤ) := b p.1 * Q ^ p.2
  let w (p : ι × ℤ) := c p.1 * (r p : ℂ) * θ p
  have hr (p) : 0 < r p := mul_pos (hb _) (zpow_pos hQ' _)
  have hs : Summable fun p => ‖w p‖ * Real.exp (-(r p)) := by
    refine (summable_prod_of_nonneg (fun p => mul_nonneg (norm_nonneg (w p))
      (Real.exp_nonneg (-(r p))))).mpr ⟨fun i => ?_, Summable.of_finite⟩
    refine ((summable_geometricRate_pow_mul_exp hQ one_pos (hb i)
      (m := 1) one_pos).mul_left ‖c i‖).congr fun n => ?_
    simp only [w, hu, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr (i,n)).le,
      pow_one, one_mul, mul_one, mul_assoc]
    simp only [r, mul_assoc]
  have group (μ : ℝ) (hμ : 0 < μ) :
      ∑' p, (if r p = μ then w p else 0) = 0 := by
    let e := (Fintype.equivFin ι).symm
    let E := e.prodCongr (Equiv.refl ℤ)
    rw [← E.tsum_eq]
    refine laplace_geometric_uniqueness hQ (base := b ∘ e) (fun i => hb _) (c := w ∘ E)
      (E.summable_iff.mpr hs) ?_ μ hμ
    intro t ht
    let term (p) := w p * Complex.exp (-(r p * t : ℝ))
    have ht' : Summable term := by
      apply Summable.of_norm
      refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun p => ?_
      dsimp only [term]
      rw [norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact Real.exp_le_exp.mpr (neg_le_neg (le_mul_of_one_le_right (hr p).le ht))
    refine (E.tsum_eq term).trans ?_
    rw [ht'.tsum_prod, tsum_fintype]
    refine Eq.trans ?_ (hv t ht)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    dsimp [term, w, r]
    ring
  exact group

/-- Every absolutely summable test that is constant on each geometric
rate fiber preserves cancellation of the coefficients. -/
theorem coherent_laplace_test {ι : Type*} [Fintype ι]
    {Q : ℝ} (hQ : 1 < Q) (b : ι → ℝ) (hb : ∀ i, 0 < b i)
    (c : ι → ℂ) (θ : ι × ℤ → ℂ) (hu : ∀ p, ‖θ p‖ = 1)
    (hc : ∀ p q : ι × ℤ, b p.1 * Q ^ p.2 = b q.1 * Q ^ q.2 → θ p = θ q)
    (hv : ∀ t : ℝ, 1 ≤ t → ∑ i, c i * ∑' n : ℤ,
      θ (i,n) * (↑(b i * Q ^ n) : ℂ) *
        Complex.exp (-(b i * Q ^ n * t : ℝ)) = 0)
    (u : ι × ℤ → ℂ) (hu' : ∀ p q : ι × ℤ,
      b p.1 * Q ^ p.2 = b q.1 * Q ^ q.2 → u p = u q)
    (hs : Summable (fun p : ι × ℤ => c p.1 * u p)) :
    ∑' p : ι × ℤ, c p.1 * u p = 0 := by
  classical
  let r (p : ι × ℤ) := b p.1 * Q ^ p.2
  let w (p : ι × ℤ) := c p.1 * (r p : ℂ) * θ p
  rw [← (hs.hasSum.tsum_fiberwise r).tsum_eq]
  refine Eq.trans ?_ (show (∑' _ : ℝ, (0 : ℂ)) = 0 from tsum_zero)
  apply tsum_congr
  intro μ
  by_cases h : ∃ q, r q = μ
  · obtain ⟨q,rfl⟩ := h
    have hr : 0 < r q := mul_pos (hb _) (zpow_pos (zero_lt_one.trans hQ) _)
    have hne : (r q : ℂ) * θ q ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (norm_ne_zero_iff.mp (by rw [hu]; simp))
    have hg : ∑' p, (if r p = r q then w p else 0) = 0 :=
      coherent_laplace_group hQ b hb c θ hu hv _ hr
    have h' : (∑' p : r ⁻¹' {r q}, c p.val.1 * u p.val) * ((r q : ℂ) * θ q) =
        (∑' p, (if r p = r q then w p else 0)) * u q := by
      rw [tsum_subtype _ (fun p : ι × ℤ => c p.1 * u p), ← tsum_mul_right, ← tsum_mul_right]
      refine tsum_congr fun p => ?_
      simp only [Set.indicator,Set.mem_preimage,Set.mem_singleton_iff]
      split_ifs with he
      · rw [hu' p q he]
        unfold w
        rw [hc p q he,he]
        ring
      · simp
    rw [hg, zero_mul] at h'
    exact (mul_eq_zero.mp h').resolve_right hne
  · haveI : IsEmpty ↥(r ⁻¹' {μ}) := ⟨fun p => h ⟨p.val,p.property⟩⟩
    simp

/-- After grouping a vanishing tilted series, choose a representative in each
geometric orbit by subtracting its integral logarithm. Coherent unit phases
cancel separately in each representative fiber. -/
theorem sum_eq_zero_of_coherent_laplace {ι : Type*} [Fintype ι]
    {Q : ℝ} (hQ : 1 < Q) (b : ι → ℝ) (hb : ∀ i, 0 < b i)
    (c : ι → ℂ) (θ : ι × ℤ → ℂ) (hu : ∀ p, ‖θ p‖ = 1)
    (hc : ∀ p q : ι × ℤ, b p.1 * Q ^ p.2 = b q.1 * Q ^ q.2 → θ p = θ q)
    (hv : ∀ t : ℝ, 1 ≤ t → ∑ i, c i * ∑' n : ℤ,
      θ (i,n) * (↑(b i * Q ^ n) : ℂ) *
        Complex.exp (-(b i * Q ^ n * t : ℝ)) = 0) :
    ∑ i, c i = 0 := by
  classical
  have hQ' := zero_lt_one.trans hQ
  let r (p : ι × ℤ) := b p.1 * Q ^ p.2
  let w (p : ι × ℤ) := c p.1 * (r p : ℂ) * θ p
  have hr (p) : 0 < r p := mul_pos (hb _) (zpow_pos hQ' _)
  have group (μ : ℝ) (hμ : 0 < μ) :
      ∑' p, (if r p = μ then w p else 0) = 0 :=
    coherent_laplace_group hQ b hb c θ hu hv μ hμ
  let ord (x : ℝ) : ℤ := ⌊Real.log x / Real.log Q⌋
  have hOrd (i : ι) (k : ℤ) : ord (r (i,k)) = ord (b i) + k := by
    change ⌊Real.log (b i * Q ^ k) / Real.log Q⌋ = _
    rw [Real.log_mul (hb i).ne' (zpow_pos hQ' _).ne', ← Real.rpow_intCast,
      Real.log_rpow hQ', add_div, mul_div_cancel_right₀ _ (Real.log_pos hQ).ne',
      Int.floor_add_intCast]
  let pair (i : ι) := (i, -ord (b i))
  let μ (i) := r (pair i)
  let R := Finset.univ.image μ
  have hzero : ∑ x ∈ R, ∑ i, (if μ i = x then c i else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    have h := group (μ j) (hr (pair j))
    rw [tsum_eq_sum (s := Finset.univ.image pair)] at h
    · rw [Finset.sum_image (fun i _ k _ hik => congrArg Prod.fst hik)] at h
      have hn : (μ j : ℂ) * θ (pair j) ≠ 0 := mul_ne_zero
        (Complex.ofReal_ne_zero.mpr (hr (pair j)).ne') (norm_ne_zero_iff.mp (by rw [hu]; simp))
      apply (mul_eq_zero.mp (show (∑ i, if μ i = μ j then c i else 0) *
        ((μ j : ℂ) * θ (pair j)) = 0 from ?_)).resolve_right hn
      rw [Finset.sum_mul]
      refine Eq.trans ?_ h
      refine Finset.sum_congr rfl fun i _ => ?_
      change (if μ i = μ j then c i else 0) * _ =
        (if μ i = μ j then c i * (μ i : ℂ) * θ (pair i) else 0)
      split_ifs with hij
      · rw [hc (pair i) (pair j) hij, hij, mul_assoc]
      · exact zero_mul _
    · rintro ⟨i,k⟩ hnot
      apply ite_eq_right
      intro hik
      have ho := congrArg ord hik
      change ord (r (i,k)) = ord (r (j,-ord (b j))) at ho
      rw [hOrd, hOrd] at ho
      exact hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, Prod.ext rfl
        (show -ord (b i) = k by omega)⟩)
  rw [Finset.sum_comm] at hzero
  rw [← hzero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hm : μ i ∈ R := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  simp [hm]

/-- Select a common subsequence. Equality of scaled arguments forces equality
of the limiting phases, even across different coordinate families. -/
theorem exists_coherent_boundary_phases {ι : Type*} [Countable ι]
    (Q : ℝ) (b r : ι → ℝ) (w : ι → ℂ) (hw : ∀ i, (w i).re = 0)
    (hmatch : ∀ p q : ι × ℤ, r p.1 * b p.1 * Q ^ p.2 = r q.1 * b q.1 * Q ^ q.2 →
      (↑(b p.1 * Q ^ p.2) : ℂ) * w p.1 = (↑(b q.1 * Q ^ q.2) : ℂ) * w q.1) :
    ∃ (σ : ℕ → ℕ) (θ : ι × ℤ → ℂ), StrictMono σ ∧ (∀ p, ‖θ p‖ = 1) ∧
      (∀ p q, r p.1 * b p.1 * Q ^ p.2 = r q.1 * b q.1 * Q ^ q.2 → θ p = θ q) ∧
      ∀ p, Tendsto (fun k => boundaryPhase Q (b p.1) (w p.1) (σ k) p.2) atTop (𝓝 (θ p)) := by
  let ph (N : ℕ) (p : ι × ℤ) : Circle :=
    ⟨_, mem_sphere_zero_iff_norm.mpr (boundaryPhase_unit Q (b p.1) (hw p.1) N p.2)⟩
  obtain ⟨θ, σ, hs, hl⟩ := exists_unit_phase_subsequence ph
  have ht (p : ι × ℤ) : Tendsto (fun k => boundaryPhase Q (b p.1) (w p.1) (σ k) p.2)
      atTop (𝓝 (θ p : ℂ)) := (continuous_subtype_val.tendsto _).comp (hl p)
  refine ⟨σ, fun p => θ p, hs, fun p => Circle.norm_coe _, ?_, ht⟩
  intro p q hpq
  apply tendsto_nhds_unique (ht p)
  refine (ht q).congr' (Eventually.of_forall fun k => ?_)
  simp only [boundaryPhase, neg_mul, ← mul_div_assoc, hmatch p q hpq]

def tiltedMoment (Q a t : ℝ) (θ : ℤ → ℂ) : ℂ :=
  ∑' n : ℤ, θ n * (↑(a * Q ^ n) : ℂ) * Complex.exp (-(a * Q ^ n * t : ℝ))

/-- The two chain-rule factors contribute r², of which one factor is
absorbed into the geometric rate. -/
theorem tendsto_scaled_firstMoment {Q b r : ℝ} (hQ : 1 < Q)
    (hb : 0 < b) (hr : 0 < r) {z : ℂ} {f : ℂ → ℂ}
    (hf : HasDerivAt f (r : ℂ) z) (hzero : (f z).re = 0)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) {θ : ℤ → ℂ}
    (hθ : ∀ n, Tendsto (fun k => boundaryPhase Q b (f z) (σ k) n) atTop (𝓝 (θ n)))
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k => (delta Q (σ k) : ℂ) * firstMomentSum Q b
      (f (z + ((delta Q (σ k) * t : ℝ) : ℂ))) * (r : ℂ)^2) atTop
      (𝓝 ((r : ℂ) * tiltedMoment Q (r*b) t θ)) := by
  have h := (tendsto_delta_mul_firstMomentSum hQ hb hr hf hzero hσ hθ ht).mul_const ((r : ℂ)^2)
  convert h using 2
  rw [tiltedMoment, ← tsum_mul_left, ← tsum_mul_right]
  refine tsum_congr fun n => ?_
  rw [show r * b * Q ^ n * t = b * Q ^ n * (r * t) by ring, Complex.ofReal_mul (b * Q ^ n),
    ← neg_mul, mul_assoc r b, Complex.ofReal_mul r]
  ring

def approachPoint (Q : ℝ) (σ : ℕ → ℕ) (z : ℂ) (t : ℝ) (k : ℕ) : ℂ :=
  z + ((delta Q (σ k) * t : ℝ) : ℂ)

def approachScale (Q : ℝ) (σ : ℕ → ℕ) (k : ℕ) : ℂ :=
  (Real.sqrt (delta Q (σ k)) : ℂ)

theorem tendsto_approachPoint {Q : ℝ} (hQ : 1 < Q) {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (z : ℂ) (t : ℝ) : Tendsto (approachPoint Q σ z t) atTop (𝓝 z) := by
  unfold approachPoint
  simpa only [Function.comp_def, zero_mul, Complex.ofReal_zero, add_zero] using
    ((Complex.continuous_ofReal.tendsto _).comp
      (((tendsto_delta hQ).comp hσ.tendsto_atTop).mul_const t)).const_add z

theorem tendsto_approachScale {Q : ℝ} (hQ : 1 < Q) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    Tendsto (approachScale Q σ) atTop (𝓝 0) := by
  unfold approachScale
  simpa only [Function.comp_def, Real.sqrt_zero, Complex.ofReal_zero] using
    (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_sqrt.tendsto _).comp
      ((tendsto_delta hQ).comp hσ.tendsto_atTop))

theorem scaledJet_rateSum {s : ℕ} (M : PosMarkov s) {d : ℝ} (hd : 0 < d) (i : Fin s)
    (w : Fin s → ℂ) (G : ℂ → ℂ)
    (hG : ∀ x : ℂ, 0 < x.re → DifferentiableAt ℂ G x)
    (hbound : ∀ R : ℝ, ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ x : ℂ,
      0 < x.re → x.re ≤ 1 → |x.im| ≤ R → ‖deriv G x‖ ≤ C + B * (-Real.log x.re))
    (heq : ∀ x : ℂ, 0 < x.re → deriv (deriv G) x = canonicalHalfPlaneRateSum M d w i x)
    {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (hzero : (f z).re = 0)
    {r : ℝ} (hr : 0 < r) (hder : deriv f z = (r : ℂ))
    {σ : ℕ → ℕ} (hσ : StrictMono σ) (θ : Fin s → ℤ → ℂ)
    (hθ : ∀ j n, Tendsto (fun k => boundaryPhase (Real.exp d)
      (Real.exp (M.potential i - M.potential j)) (f z) (σ k) n) atTop (𝓝 (θ j n)))
    {t : ℝ} (ht : 0 < t) :
    ScaledJet (approachPoint (Real.exp d) σ z t) (approachScale (Real.exp d) σ)
      (fun x => G (f x)) ((d : ℂ) * ∑ j, w j * ((r : ℂ) *
        tiltedMoment (Real.exp d) (r * Real.exp (M.potential i - M.potential j)) t (θ j))) := by
  let Q := Real.exp d
  let b (j) := Real.exp (M.potential i - M.potential j)
  let x := approachPoint Q σ z t
  let ε := fun k => delta Q (σ k)
  have hQ : 1 < Q := Real.one_lt_exp_iff.mpr hd
  have hε (k) : 0 < ε k := inv_pos.mpr (pow_pos (Real.exp_pos _) _)
  have hεt : Tendsto ε atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨(tendsto_delta hQ).comp hσ.tendsto_atTop, Eventually.of_forall hε⟩
  have hx : Tendsto x atTop (𝓝 z) := tendsto_approachPoint hQ hσ z t
  have hfd : HasDerivAt f (r : ℂ) z := hder ▸ hf.differentiableAt.hasDerivAt
  have hratio : Tendsto (fun k => (f (x k)).re / ε k) atTop (𝓝 (r*t)) := by
    have h := (Complex.continuous_re.tendsto _).comp
      ((tendsto_rescaled_displacement hQ hfd ht).comp hσ.tendsto_atTop)
    simpa only [Function.comp_def, Complex.div_ofReal_re, Complex.sub_re, hzero,
      sub_zero, Complex.ofReal_re, x, approachPoint, ε] using h
  have hpos : ∀ᶠ k in atTop, 0 < (f (x k)).re := by
    filter_upwards [hratio.eventually (Ioi_mem_nhds (mul_pos hr ht))] with k hk
    simpa only [zero_mul] using (lt_div_iff₀ (hε k)).mp hk
  let v := (d : ℂ) * ∑ j, w j * ((r : ℂ) * tiltedMoment Q (r * b j) t (θ j))
  let u := v / (r : ℂ)^2
  have hu : u * deriv f z ^ 2 = v := by
    rw [hder, div_mul_cancel₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne'))]
  change ScaledJet x (approachScale Q σ) _ v
  rw [← hu]
  refine ScaledJet.comp hf hx (tendsto_approachScale hQ hσ) ?_ ?_ ?_
  · have hD : DifferentiableOn ℂ G RightHalfPlane :=
      fun y hy => (hG y hy).differentiableWithinAt
    exact hpos.mono fun k hk =>
      hD.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re) _ hk
  · obtain ⟨B,C,_,_,hBC⟩ := hbound (|(f z).im| + 1)
    refine tendsto_sqrt_mul_of_log_growth (B := B) (C := C) hεt (mul_pos hr ht) hratio ?_
    have hlim := hf.continuousAt.tendsto.comp hx
    have hre := (Complex.continuous_re.tendsto _).comp hlim
    have him := ((Complex.continuous_im.tendsto _).comp hlim).abs
    filter_upwards [hpos, hre.eventually (Iio_mem_nhds (show (f z).re < 1 by rw [hzero]; simp)),
      him.eventually (Iio_mem_nhds (lt_add_one _))] with k hp h1 h2
    exact hBC _ hp (le_of_lt h1) (le_of_lt h2)
  · have hlim := (tendsto_finsetSum Finset.univ fun j _ =>
      (tendsto_scaled_firstMoment hQ (Real.exp_pos _) hr hfd hzero hσ (hθ j) ht).const_mul
        (w j)).const_mul (d : ℂ)
    have hlim' := hlim.div_const ((r : ℂ)^2)
    refine hlim'.congr' ?_
    filter_upwards [hpos] with k hk
    rw [heq _ hk, canonicalHalfPlaneRateSum]
    have hsq : approachScale Q σ k * approachScale Q σ k = (ε k : ℂ) := by
      rw [approachScale, ← Complex.ofReal_mul, Real.mul_self_sqrt (hε k).le]
    rw [hsq, mul_div_assoc, Finset.sum_div, mul_left_comm (ε k : ℂ)]
    apply congrArg ((d : ℂ) * ·)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hfM : geometricLaplaceSeries Q (b j) 1 (f (x k)) = firstMomentSum Q (b j) (f (x k)) := by
      refine tsum_congr fun n => ?_
      change (↑(b j * Q ^ n) : ℂ) ^ 1 * _ = _
      rw [pow_one]
    change w j * ((ε k : ℂ) * firstMomentSum Q (b j) (f (x k)) * (r : ℂ)^2) / (r : ℂ)^2 =
      (ε k : ℂ) * (w j * geometricLaplaceSeries Q (b j) 1 (f (x k)))
    rw [hfM, ← mul_assoc (w j), mul_div_cancel_right₀ _
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne')), mul_left_comm]

abbrev BoundaryData (m s : ℕ) := ((Fin m → ℂ) × (Fin s → ℂ)) × ℂ

def boundaryData {m s : ℕ} (M : PosMarkov s) (d : ℝ) (e : Fin m → Fin s)
    (a : Fin m → ℂ) : BoundaryData m s :=
  ((a, fun l => ∑ i, canonicalHalfPlaneMark M d (e i) l (a i)),
    ∑ i, canonicalHalfPlaneDepth M d (e i) (a i))

def boundaryWeight {m s : ℕ} (M : PosMarkov s) (j : Fin s) : BoundaryData m s :=
  ((0,fun l => M.betaWeight j l), M.alphaWeight j)

def orbitBase {m s : ℕ} (M : PosMarkov s) (e : Fin m → Fin s) (p : Fin m × Fin s) : ℝ :=
  Real.exp (M.potential (e p.1) - M.potential p.2)

def tiltedFlux {m s : ℕ} (M : PosMarkov s) (d : ℝ) (e : Fin m → Fin s)
    (r : Fin m → ℝ) (θ : (Fin m × Fin s) × ℤ → ℂ) (t : ℝ) : BoundaryData m s :=
  ∑ i, ∑ j, ((d : ℂ) * (r i : ℂ) *
    tiltedMoment (Real.exp d) (r i * orbitBase M e (i,j)) t (fun n => θ ((i,j),n))) •
      boundaryWeight M j

theorem sum_boundaryWeight {m s : ℕ} (M : PosMarkov s) :
    ∑ j, boundaryWeight (m := m) M j = ((0,0),1) := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · simp [Prod.fst_sum, boundaryWeight]
  · funext l
    simp only [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, boundaryWeight, Pi.zero_apply]
    exact_mod_cast M.sum_betaWeight l
  · simp only [Prod.snd_sum, boundaryWeight]
    exact_mod_cast M.sum_alphaWeight

/-- A differential annihilating the tilted second derivatives for all test
distances annihilates the depth direction. -/
theorem kills_depth_of_tiltedFlux {m s : ℕ} [NeZero m] (M : PosMarkov s)
    {d : ℝ} (hd : 0 < d) (e : Fin m → Fin s)
    (r : Fin m → ℝ) (hr : ∀ i, 0 < r i)
    (θ : (Fin m × Fin s) × ℤ → ℂ) (hu : ∀ p, ‖θ p‖ = 1)
    (hc : ∀ p q : (Fin m × Fin s) × ℤ,
      r p.1.1 * orbitBase M e p.1 * (Real.exp d) ^ p.2 =
      r q.1.1 * orbitBase M e q.1 * (Real.exp d) ^ q.2 → θ p = θ q)
    (L : BoundaryData m s →L[ℂ] ℂ)
    (hL : ∀ t : ℝ, 1 ≤ t → L (tiltedFlux M d e r θ t) = 0) :
    L ((0,0),1) = 0 := by
  let c (p : Fin m × Fin s) := (d : ℂ) * (r p.1 : ℂ) * L (boundaryWeight M p.2)
  have h := sum_eq_zero_of_coherent_laplace (Real.one_lt_exp_iff.mpr hd)
    (fun p : Fin m × Fin s => r p.1 * orbitBase M e p)
    (fun p => mul_pos (hr _) (Real.exp_pos _)) c θ hu hc (by
      intro t ht
      refine Eq.trans ?_ (hL t ht)
      simp only [Fintype.sum_prod_type, tiltedFlux, map_sum, map_smul, smul_eq_mul, c, tiltedMoment]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        mul_right_comm _ _ _)
  simp only [Fintype.sum_prod_type, c, ← Finset.mul_sum, ← map_sum, sum_boundaryWeight,
    ← Finset.sum_mul] at h
  have hp : 0 < ∑ i, r i := Finset.sum_pos (fun i _ => hr i) Finset.univ_nonempty
  have hn : ∑ i, (r i : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  exact (mul_eq_zero.mp h).resolve_left
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr hd.ne') hn)

theorem scaledJet_boundaryData {m s : ℕ} (M : PosMarkov s)
    {d : ℝ} (hd : 0 < d) (e : Fin m → Fin s)
    (f : ℂ → Fin m → ℂ) {z : ℂ} (hf : ∀ i, AnalyticAt ℂ (fun x => f x i) z)
    (hzero : ∀ i, (f z i).re = 0)
    (r : Fin m → ℝ) (hr : ∀ i, 0 < r i)
    (hder : ∀ i, deriv (fun x => f x i) z = (r i : ℂ))
    {σ : ℕ → ℕ} (hσ : StrictMono σ) (θ : (Fin m × Fin s) × ℤ → ℂ)
    (hθ : ∀ p : (Fin m × Fin s) × ℤ, Tendsto (fun k => boundaryPhase (Real.exp d)
      (orbitBase M e p.1) (f z p.1.1) (σ k) p.2) atTop (𝓝 (θ p)))
    {t : ℝ} (ht : 0 < t) :
    ScaledJet (approachPoint (Real.exp d) σ z t) (approachScale (Real.exp d) σ)
      (fun x => boundaryData M d e (f x)) (tiltedFlux M d e r θ t) := by
  let v (i : Fin m) (w : Fin s → ℂ) := (d : ℂ) * ∑ j, w j * ((r i : ℂ) *
    tiltedMoment (Real.exp d) (r i * orbitBase M e (i,j)) t (fun n => θ ((i,j),n)))
  have he : tiltedFlux M d e r θ t =
      ((0,fun l => ∑ i, v i (fun j => M.betaWeight j l)),
        ∑ i, v i (fun j => M.alphaWeight j)) := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp [tiltedFlux, Prod.fst_sum, boundaryWeight]
    · funext l
      simp only [tiltedFlux, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, boundaryWeight,
        Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, v, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · simp only [tiltedFlux, Prod.snd_sum, boundaryWeight, Prod.smul_snd, smul_eq_mul, v,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [he]
  have hQ := Real.one_lt_exp_iff.mpr hd
  have ha := tendsto_approachPoint hQ hσ z t
  have hb := tendsto_approachScale hQ hσ
  refine ScaledJet.prod (ScaledJet.prod ?_ ?_) ?_
  · exact ScaledJet.pi (g := fun i x => f x i) fun i => ScaledJet.analytic (hf i) ha hb
  · refine ScaledJet.pi (g := fun l x => ∑ i, canonicalHalfPlaneMark M d (e i) l (f x i))
      fun l => ScaledJet.sum (g := fun i x => canonicalHalfPlaneMark M d (e i) l (f x i))
      fun i => ?_
    exact scaledJet_rateSum M hd (e i) (fun j => M.betaWeight j l) _
      (fun _ h => differentiableAt_mark_rhp M hd _ _ h)
      (canonicalHalfPlaneMark_deriv_log_bound M hd _ _)
      (fun _ h => deriv2_canonicalHalfPlaneMark M hd _ _ h)
      (hf i) (hzero i) (hr i) (hder i) hσ (fun j n => θ ((i,j),n))
      (fun j n => hθ ((i,j),n)) ht
  · refine ScaledJet.sum (g := fun i x => canonicalHalfPlaneDepth M d (e i) (f x i))
      fun i => ?_
    exact scaledJet_rateSum M hd (e i) (fun j => M.alphaWeight j) _
      (fun _ h => differentiableAt_depth_rhp M hd _ h)
      (canonicalHalfPlaneDepth_deriv_log_bound M hd _)
      (fun _ h => deriv2_canonicalHalfPlaneDepth M hd _ h)
      (hf i) (hzero i) (hr i) (hder i) hσ (fun j n => θ ((i,j),n))
      (fun j n => hθ ((i,j),n)) ht

theorem tendsto_boundaryData {m s : ℕ} (M : PosMarkov s) {d : ℝ} (hd : 0 < d)
    (e : Fin m → Fin s) {a : Fin m → ℂ} (ha : ∀ i, 0 ≤ (a i).re)
    {α : Type*} {l : Filter α} {f : α → Fin m → ℂ} (hf : Tendsto f l (𝓝 a))
    (hpos : ∀ᶠ w in l, ∀ i, 0 ≤ (f w i).re) :
    Tendsto (fun w => boundaryData M d e (f w)) l (𝓝 (boundaryData M d e a)) := by
  have ht (i) : Tendsto (fun w => f w i) l (𝓝[closedRightHalfPlane] (a i)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pi_nhds.mp hf i, hpos.mono fun _ h => h i⟩
  refine Tendsto.prodMk_nhds (hf.prodMk_nhds (tendsto_pi_nhds.mpr fun j => ?_)) ?_
  · exact tendsto_finsetSum Finset.univ fun i _ =>
      ((continuousOn_canonicalHalfPlaneMark M hd (e i) j) _ (ha i)).tendsto.comp (ht i)
  · exact tendsto_finsetSum Finset.univ fun i _ =>
      ((continuousOn_canonicalHalfPlaneDepth M hd (e i)) _ (ha i)).tendsto.comp (ht i)

/-- The defining local equations of an analytic set. Demailly II.4.1,
with the power series characterization in I.3.8-9. -/
def LocalAnalyticEquations (D : DemaillyAnalyticSetInput) : Prop :=
  ∀ {n : ℕ} {U Y : Set (Fin n → ℂ)} {y}, IsOpen U → D.IsAnalyticSet U Y → y ∈ Y →
    ∃ (k : ℕ) (P : Fin k → (Fin n → ℂ) → ℂ), (∀ j, AnalyticAt ℂ (P j) y) ∧
      ∀ᶠ u in 𝓝 y, u ∈ Y ↔ ∀ j, P j u = 0

/-- A locally isolated base fiber gives an analytic relation at every
nearby image point that does not vanish on its full vertical germ.
The point need not be the original center of the proper neighborhood. -/
theorem exists_local_graph_relation {D : DemaillyAnalyticSetInput} (hD : LocalAnalyticEquations D)
    {s : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (F : (Fin s → ℂ) → E × ℂ) {p : Fin s → ℂ}
    (hf : ∀ᶠ x in 𝓝 p, DifferentiableAt ℂ F x)
    (hi : ∀ᶠ x in 𝓝 p, (F x).1 = (F p).1 → x = p) :
    ∃ W ∈ 𝓝 p, IsCompact (F '' W) ∧
      ∀ y ∈ F '' W, ∃ P : E × ℂ → ℂ, AnalyticAt ℂ P y ∧
        (∀ᶠ x in 𝓝 y, x ∈ F '' W → P x = 0) ∧
        ¬ (∀ᶠ t : ℂ in 𝓝 0, P (y + t • ((0,1) : E × ℂ)) = 0) := by
  obtain ⟨U,W,V,hU,hV,hW,hC,hWU,hWV,hd,hK⟩ := local_graph_compactness F hf hi
  let e := (Module.finBasis ℂ (E × ℂ)).equivFun.toContinuousLinearEquiv
  let b := (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv
  let T := (fun x => (e.symm x).1) ⁻¹' V
  have hT : IsOpen T := hV.preimage e.symm.continuous.fst
  have hA : D.IsAnalyticSet U U := by
    have h := D.zeroSet_analytic (F := fun _ : Fin s → ℂ => (0 : Fin 1 → ℂ)) hU
      (differentiableOn_const _)
    simpa using h
  have he : HolomorphicOn (e ∘ F) U := e.differentiable.comp_differentiableOn hd
  have hproper (K) (hkt : K ⊆ T) (hk : IsCompact K) :
      IsCompact (U ∩ (e ∘ F) ⁻¹' K) := by
    refine hK (e ⁻¹' K) (hk.isClosed.preimage e.continuous) ?_
    intro y hy
    have h : (e.symm (e y)).1 ∈ V := hkt hy
    simpa using h
  let Y := (e ∘ F) '' U ∩ T
  have hY : D.IsAnalyticSet T Y := D.proper_image_analytic hU hT hA he hproper
  have hsub (y) (hy : y ∈ F '' W) : e y ∈ Y := by
    obtain ⟨x,hx,rfl⟩ := hy
    exact ⟨⟨x,hWU hx,rfl⟩,show (e.symm (e (F x))).1 ∈ V by simpa using hWV x hx⟩
  refine ⟨W,hW,hC,?_⟩
  intro y hy
  obtain ⟨k,P,ha,hP⟩ := hD hT hY (hsub y hy)
  by_contra hbad
  let line (t : ℂ) := y + t • ((0,1) : E × ℂ)
  have hline : Tendsto line (𝓝 0) (𝓝 y) := by
    have h : Continuous line := continuous_const.add (continuous_id.smul continuous_const)
    simpa only [line, zero_smul, add_zero] using h.tendsto 0
  have hmem : ∀ᶠ t : ℂ in 𝓝 0, e (line t) ∈ Y := by
    have hp (j) : ∀ᶠ t : ℂ in 𝓝 0, P j (e (line t)) = 0 := by
      by_contra hn
      refine hbad ⟨P j ∘ e, (ha j).comp (e.analyticAt y), ?_, hn⟩
      filter_upwards [(e.continuous.tendsto y).eventually hP] with x hx
      exact fun hx' => (hx.mp (hsub x hx')) j
    filter_upwards [((e.continuous.tendsto _).comp hline).eventually hP,
      Filter.eventually_all.mpr hp] with t ht hs
    exact ht.mpr hs
  let A := U ∩ F ⁻¹' {x | x.1 = y.1}
  have hAc : IsCompact A := by
    refine hK _ (isClosed_eq continuous_fst continuous_const) ?_
    intro x hx
    obtain ⟨u,hu,heq⟩ := hy
    rw [show x.1 = y.1 from hx, ← heq]
    exact hWV _ hu
  have hAa : D.IsAnalyticSet U A := by
    have hg : HolomorphicOn (fun z => b ((F z).1 - y.1)) U :=
      b.differentiable.comp_differentiableOn (hd.fst.sub_const _)
    have h := D.zeroSet_analytic hU hg
    simpa [A,Set.inter_def,sub_eq_zero] using h
  have hfin := (D.compact_analytic_finite hU hAa hAc).image F
  have havoid := (hfin.sdiff (t := {y})).isClosed.isOpen_compl.eventually_mem
    (show y ∈ (F '' A \ {y})ᶜ from fun h => h.2 rfl)
  obtain ⟨t,ht,h₁,h₂⟩ := ((show ∀ᶠ t : ℂ in 𝓝[≠] 0, t ≠ 0 from self_mem_nhdsWithin).and
    ((hmem.and (hline.eventually havoid)).filter_mono
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ))))).exists
  obtain ⟨u,hu,heq⟩ := h₁.1
  have hu' : F u = line t := e.injective heq
  apply h₂
  refine ⟨⟨u,⟨hu,?_⟩,hu'⟩,?_⟩
  · change (F u).1 = y.1
    simp [hu',line]
  · intro heq'
    have h := congrArg Prod.snd (show line t = y from heq')
    exact ht (show t = 0 by simpa [line] using h)

theorem boundaryData_halfDisc {m s : ℕ} (M : PosMarkov s) {d : ℝ} (hd : 0 < d)
    {q : Fin m → ℂ} (B : BoundaryHalfDisc m q) (e : Fin m → Fin s) :
    let X := fun z => boundaryData M d e (B.f z)
    let U := Metric.ball B.ζ0 B.r
    ContinuousOn X (U ∩ {w | 0 ≤ w.re}) ∧ DifferentiableOn ℂ X (U ∩ {w | 0 < w.re}) := by
  intro X U
  have hpos (z : ℂ) (hz : z ∈ U ∩ {w | 0 ≤ w.re}) (i) : 0 ≤ (B.f z i).re := by
    rcases (show 0 ≤ z.re from hz.2).eq_or_lt with he | he
    · exact (B.imag_on_diam z hz.1 he.symm i).ge
    · exact (B.in_rhp z hz.1 he i).le
  have hdiff (z : ℂ) (hz : z ∈ U) (i) : DifferentiableAt ℂ (fun x => B.f x i) z :=
    (B.holo i).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  constructor
  · intro z hz
    exact tendsto_boundaryData M hd e (hpos z hz) (tendsto_pi_nhds.mpr fun i =>
      (hdiff z hz.1 i).continuousAt.continuousWithinAt.tendsto)
      (Filter.Eventually.mono self_mem_nhdsWithin hpos)
  · intro z hz
    have hm (l) : DifferentiableAt ℂ
        (fun w => ∑ i, canonicalHalfPlaneMark M d (e i) l (B.f w i)) z :=
      DifferentiableAt.fun_sum fun i _ => by
        simpa only [Function.comp_def] using (differentiableAt_mark_rhp M hd (e i) l (B.in_rhp z hz.1 hz.2 i)).comp z (hdiff z hz.1 i)
    have hl : DifferentiableAt ℂ (fun w => ∑ i, canonicalHalfPlaneDepth M d (e i) (B.f w i)) z :=
      DifferentiableAt.fun_sum fun i _ => by
        simpa only [Function.comp_def] using (differentiableAt_depth_rhp M hd (e i) (B.in_rhp z hz.1 hz.2 i)).comp z (hdiff z hz.1 i)
    exact (((differentiableAt_pi.mpr (hdiff z hz.1)).prodMk
      (differentiableAt_pi.mpr hm)).prodMk hl).differentiableWithinAt

theorem closed_halfDisc_image {E : Type*} [TopologicalSpace E] {X : ℂ → E}
    {U : Set ℂ} (hU : IsOpen U) (hc : ContinuousOn X (U ∩ {w | 0 ≤ w.re}))
    {K : Set E} (hK : IsClosed K) (hi : ∀ w ∈ U, 0 < w.re → X w ∈ K) :
    ∀ w ∈ U, 0 ≤ w.re → X w ∈ K := by
  intro w hw hp
  have hx := tendsto_approachPoint (show (1:ℝ) < 2 by norm_num) strictMono_id w 1
  have hpos (k) : 0 < (approachPoint 2 id w 1 k).re := by
    simp only [approachPoint, Complex.add_re, Complex.ofReal_re, mul_one, delta]
    positivity
  have ht := hx.eventually (hU.mem_nhds hw)
  refine hK.mem_of_tendsto ((hc w ⟨hw,hp⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hx,ht.mono fun k hk => ⟨hk,(hpos k).le⟩⟩)) ?_
  exact ht.mono fun k hk => hi _ hk (hpos k)

/-- Keep the imaginary coordinates as parameters. Balance gives their
aggregate marks and the length identity gives their aggregate depth. -/
def complementaryGraph {s m : ℕ} (M : PosMarkov s) (d b : ℝ)
    (I : Finset (Fin s)) (e : Fin m → Fin s) (x : Fin s → ℂ) : BoundaryData m s :=
  (((fun k => x (e k)), fun l => x l - ∑ i ∈ Iᶜ, canonicalHalfPlaneMark M d i l (x i)),
    (∑ i, x i) * (Complex.log (∑ i, x i) + (b : ℂ)) -
      ∑ i ∈ Iᶜ, canonicalHalfPlaneDepth M d i (x i))

theorem complementaryGraph_eq {s m : ℕ} (M : PosMarkov s) (d b : ℝ)
    (I : Finset (Fin s)) (e : Fin m ≃ ↥I) (x : Fin s → ℂ)
    (hbal : ∀ j, ∑ i, canonicalHalfPlaneDefect M d i (x i) j = 0)
    (hlen : ∑ i, canonicalHalfPlaneDepth M d i (x i) =
      (∑ i, x i) * (Complex.log (∑ i, x i) + (b : ℂ))) :
    complementaryGraph M d b I (fun k => e k) x =
      boundaryData M d (fun k => e k) (fun k => x (e k)) := by
  have hsum (g : Fin s → ℂ) : (∑ i, g i) - ∑ i ∈ Iᶜ, g i = ∑ k, g (e k) := by
    rw [← Finset.sum_add_sum_compl I g, add_sub_cancel_right]
    exact (Finset.sum_attach I g).symm.trans (e.sum_comp (fun i => g i.val)).symm
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · funext l
    have h := hbal l
    rw [← canonicalBalanceResidual_eq_sum, canonicalBalanceResidual, sub_eq_zero] at h
    change x l - _ = _
    rw [h]
    exact hsum (fun i => canonicalHalfPlaneMark M d i l (x i))
  · dsimp only [complementaryGraph,boundaryData]
    rw [← hlen]
    exact hsum (fun i => canonicalHalfPlaneDepth M d i (x i))

theorem complementaryGraph_differentiable {s m : ℕ} (M : PosMarkov s)
    {d : ℝ} (hd : 0 < d) (b : ℝ) (I : Finset (Fin s)) (e : Fin m → Fin s)
    {p : Fin s → ℂ} (hp : ∀ i ∉ I, 0 < (p i).re) (ht : (∑ i, p i) ∈ slitPlane) :
    ∀ᶠ x in 𝓝 p, DifferentiableAt ℂ (complementaryGraph M d b I e) x := by
  have hpos : ∀ᶠ x in 𝓝 p, ∀ i ∈ Iᶜ, 0 < (x i).re :=
    (eventually_all_finset _).mpr fun i hi =>
      ((Complex.continuous_re.comp (continuous_apply i)).tendsto p).eventually (Ioi_mem_nhds (hp i (Finset.mem_compl.mp hi)))
  have hsum : Continuous (fun x : Fin s → ℂ => ∑ i, x i) :=
    continuous_finsetSum _ fun i _ => continuous_apply i
  filter_upwards [hpos, (hsum.tendsto p).eventually (isOpen_slitPlane.eventually_mem ht)]
    with x hx hsl
  have hcoord (i : Fin s) := (hasFDerivAt_apply (𝕜 := ℂ) i x).differentiableAt
  have htotal : DifferentiableAt ℂ (fun z : Fin s → ℂ => ∑ i, z i) x :=
    DifferentiableAt.fun_sum fun i _ => hcoord i
  have hmark (l) : DifferentiableAt ℂ
      (fun z : Fin s → ℂ => ∑ i ∈ Iᶜ, canonicalHalfPlaneMark M d i l (z i)) x :=
    DifferentiableAt.fun_sum fun i hi => by
      simpa only [Function.comp_def] using
        (differentiableAt_mark_rhp M hd i l (hx i hi)).comp x (hcoord i)
  have hdepth : DifferentiableAt ℂ
      (fun z : Fin s → ℂ => ∑ i ∈ Iᶜ, canonicalHalfPlaneDepth M d i (z i)) x :=
    DifferentiableAt.fun_sum fun i hi => by
      simpa only [Function.comp_def] using
        (differentiableAt_depth_rhp M hd i (hx i hi)).comp x (hcoord i)
  exact ((differentiableAt_pi.mpr (fun k => hcoord (e k))).prodMk
    (differentiableAt_pi.mpr (fun l => (hcoord l).sub (hmark l)))).prodMk
      ((htotal.mul ((htotal.clog hsl).add (differentiableAt_const _))).sub hdepth)

theorem complementaryGraph_isolated {s m : ℕ} (M : PosMarkov s)
    (d b : ℝ) (I : Finset (Fin s)) (e : Fin m ≃ ↥I) {p : Fin s → ℂ}
    (hi : ∀ᶠ z in 𝓝 p,
      (∑ i ∈ Iᶜ, canonicalHalfPlaneDefect M d i (z i)) =
      (∑ i ∈ Iᶜ, canonicalHalfPlaneDefect M d i (p i)) →
      ∀ i ∉ I, z i = p i) :
    ∀ᶠ x in 𝓝 p, (complementaryGraph M d b I (fun k => e k) x).1 =
      (complementaryGraph M d b I (fun k => e k) p).1 → x = p := by
  filter_upwards [hi] with x hx
  intro he
  have hI (i) (hi : i ∈ I) : x i = p i := by
    obtain ⟨k,hk⟩ := e.surjective ⟨i,hi⟩
    have hh : x (e k) = p (e k) := congrFun (congrArg Prod.fst he) k
    rwa [hk] at hh
  have hJ : (∑ i ∈ Iᶜ, canonicalHalfPlaneDefect M d i (x i)) =
      (∑ i ∈ Iᶜ, canonicalHalfPlaneDefect M d i (p i)) := by
    funext l
    have h : x l - (∑ i ∈ Iᶜ, canonicalHalfPlaneMark M d i l (x i)) =
        p l - ∑ i ∈ Iᶜ, canonicalHalfPlaneMark M d i l (p i) := congrFun (congrArg Prod.snd he) l
    simp only [Finset.sum_apply, canonicalHalfPlaneDefect, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_compl]
    by_cases hl : l ∈ I
    · rw [hI l hl] at h
      simp [hl,sub_right_inj.mp h]
    · simpa [hl] using h
  exact funext fun i => if h : i ∈ I then hI i h else hx hJ i h

/-- For an all-imaginary contact, move down the occupied diameter to
avoid a possible zero of the total mass. -/
theorem exists_slit_halfDisc_center {s : ℕ} [NeZero s] {q : Fin s → ℂ}
    (B : BoundaryHalfDisc s q) :
    ∃ z ∈ Metric.ball B.ζ0 B.r, z.re = 0 ∧ (∑ i, B.f z i) ∈ slitPlane := by
  let g (w) := ∑ i, B.f w i
  let R := B.r / 2
  have hr : 0 < R := half_pos B.hr
  have hb : Metric.closedBall B.ζ0 R ⊆ Metric.ball B.ζ0 B.r :=
    Metric.closedBall_subset_ball (half_lt_self B.hr)
  have hd : DifferentiableOn ℂ g (Metric.ball B.ζ0 B.r) :=
    DifferentiableOn.fun_sum fun i _ => B.holo i
  by_contra! hn
  have hv (w) (hw : w ∈ Metric.closedBall B.ζ0 R) (h0 : w.re = 0) : g w = 0 := by
    have him : (g w).im = 0 := by
      by_contra he
      exact hn w (hb hw) h0 (mem_slitPlane_iff.mpr (Or.inr he))
    have hre : (g w).re = 0 := by
      rw [show g w = ∑ i, B.f w i from rfl,Complex.re_sum]
      exact Finset.sum_eq_zero fun i _ => B.imag_on_diam w (hb hw) h0 i
    exact Complex.ext hre him
  have hh := vanishes_near_diameter B.hζ0_re hr
    (hd.continuousOn.mono (inter_subset_left.trans hb))
    (hd.mono (inter_subset_left.trans (Metric.ball_subset_closedBall.trans hb))) hv
  let x := B.ζ0 + (↑(R/6) : ℂ)
  have hx : x ∈ Metric.ball B.ζ0 (R/3) := by
    simp only [x,Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ R/6 by positivity)]
    linarith
  have hp : 0 < x.re := by simp [x,B.hζ0_re]; positivity
  have hu := hb (Metric.ball_subset_closedBall (Metric.ball_subset_ball
    (show R/3 ≤ R by linarith) hx))
  have hpos : 0 < (g x).re := by
    rw [show g x = ∑ i, B.f x i from rfl,Complex.re_sum]
    exact Finset.sum_pos (fun i _ => B.in_rhp _ hu hp i) Finset.univ_nonempty
  exact hpos.ne' (by rw [hh _ hx hp, Complex.zero_re])

theorem halfDisc_recenter {s : ℕ} {q : Fin s → ℂ} (B : BoundaryHalfDisc s q)
    {C : Set (Fin s → ℂ)} (hC : ∀ w ∈ Metric.ball B.ζ0 B.r, 0 < w.re → B.f w ∈ C)
    {z : ℂ} (hz : z ∈ Metric.ball B.ζ0 B.r) (hr : z.re = 0)
    {W : Set (Fin s → ℂ)} (hW : W ∈ 𝓝 (B.f z)) :
    ∃ (q' : Fin s → ℂ) (A : BoundaryHalfDisc s q'),
      ∀ w ∈ Metric.ball A.ζ0 A.r, 0 < w.re →
        ∃ y ∈ C ∩ W, ∀ j, y (id j) = A.f w j := by
  have hc : ContinuousAt B.f z := continuousAt_pi.mpr fun i =>
    ((B.holo i).differentiableAt (Metric.isOpen_ball.mem_nhds hz)).continuousAt
  obtain ⟨r,hr',h⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (Metric.isOpen_ball.mem_nhds hz) (hc.preimage_mem_nhds hW))
  have hs : Metric.ball z r ⊆ Metric.ball B.ζ0 B.r := fun _ hw => (h hw).1
  refine ⟨B.f z,⟨z,hr,r,hr',B.f,fun i => (B.holo i).mono hs,rfl,
      fun _ hw => B.imag_on_diam _ (hs hw),fun _ hw => B.deriv_pos_on_diam _ (hs hw),
      fun _ hw => B.in_rhp _ (hs hw)⟩,?_⟩
  exact fun w hw hp => ⟨B.f w,⟨hC w (hs hw) hp,(h hw).2⟩,fun _ => rfl⟩

/-- Equal scaled arguments allow a common complex tilt on each rate fiber.
This recovers a second derivative at arbitrary interior points on a
straight segment, with its two chain-rule factors. -/
theorem weighted_firstMoment_zero {ι : Type*} [Fintype ι]
    {Q : ℝ} (hQ : 1 < Q) (b r : ι → ℝ)
    (hb : ∀ i, 0 < b i) (hr : ∀ i, 0 < r i)
    (a : ι → ℂ) (θ : ι × ℤ → ℂ) (hu : ∀ p, ‖θ p‖ = 1)
    (hc : ∀ p q : ι × ℤ, r p.1 * b p.1 * Q ^ p.2 = r q.1 * b q.1 * Q ^ q.2 → θ p = θ q)
    (hv : ∀ t : ℝ, 1 ≤ t → ∑ i, (a i * (r i : ℂ)) *
      tiltedMoment Q (r i * b i) t (fun n => θ (i,n)) = 0)
    (x u v : ι → ℂ) (hx : ∀ i, 0 < (x i).re)
    (he : ∀ p q : ι × ℤ, r p.1 * b p.1 * Q ^ p.2 = r q.1 * b q.1 * Q ^ q.2 →
      x p.1 / (r p.1 : ℂ) = x q.1 / (r q.1 : ℂ) ∧
      u p.1 / (r p.1 : ℂ) = u q.1 / (r q.1 : ℂ) ∧
      v p.1 / (r p.1 : ℂ) = v q.1 / (r q.1 : ℂ)) :
    ∑ i, a i * u i * v i * firstMomentSum Q (b i) (x i) = 0 := by
  let rate (p : ι × ℤ) := r p.1 * b p.1 * Q ^ p.2
  let test (p : ι × ℤ) := (u p.1 / (r p.1 : ℂ)) * (v p.1 / (r p.1 : ℂ)) * (rate p : ℂ) *
    Complex.exp (-(rate p : ℂ) * (x p.1 / (r p.1 : ℂ)))
  have ht (p q) (h : rate p = rate q) : test p = test q := by
    unfold test
    rw [(he p q h).1,(he p q h).2.1,(he p q h).2.2,h]
  let c (i) := a i * (r i : ℂ)
  let f (p : ι × ℤ) := c p.1 * test p
  have hf (i) (n : ℤ) : f (i,n) = a i * u i * v i *
      ((↑(b i * Q^n) : ℂ) * Complex.exp (-((b i * Q^n : ℝ) : ℂ) * x i)) := by
    have hn := Complex.ofReal_ne_zero.mpr (hr i).ne'
    dsimp only [f,c,test,rate]
    rw [mul_assoc (r i),Complex.ofReal_mul (r i),
      show -(↑(r i) * (↑(b i * Q^n) : ℂ)) * (x i / (r i : ℂ)) =
        -(↑(b i * Q^n) : ℂ) * x i by field_simp]
    field_simp
  have hs : Summable f := by
    apply Summable.of_norm
    refine (summable_prod_of_nonneg (fun p => norm_nonneg (f p))).mpr
      ⟨fun i => ?_, Summable.of_finite⟩
    refine ((summable_geometricRate_pow_mul_exp hQ (hx i) (hb i) (m := 1) one_pos).mul_left
      ‖a i * u i * v i‖).congr fun n => ?_
    have hn := mul_pos (hb i) (zpow_pos (zero_lt_one.trans hQ) n)
    rw [hf,norm_mul (a i * u i * v i),norm_mul (↑(b i * Q ^ n) : ℂ),Complex.norm_real,Real.norm_of_nonneg hn.le,
      Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.neg_im,
      Complex.ofReal_im,neg_zero,zero_mul,sub_zero,neg_mul,pow_one,mul_comm (x i).re]
  have hv' : ∑' p, f p = 0 :=
    coherent_laplace_test hQ (fun i => r i * b i) (fun i => mul_pos (hr _) (hb _))
      c θ hu hc hv test ht hs
  rw [hs.tsum_prod,tsum_fintype] at hv'
  refine Eq.trans ?_ hv'
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [firstMomentSum, ← tsum_mul_left]
  exact tsum_congr fun n => (hf i n).symm

end InfoTheory.PaperProofs.MarkovLz78Oscillations
