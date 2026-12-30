import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.DoeblinOperatorGap
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.PerronKraus
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.PostselectedDoeblinAssembly

/-! The postselected deficiency converts the operator gap into a relative-entropy gap. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open scoped Matrix ComplexOrder

/-- The unperturbed relative-entropy margin in Theorem 5(3), given the exact
postselected replacement branch and the Doeblin normalization it induces. -/
theorem finite_block_relative_entropy_gap_of_postselection
    {A B E : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E]
    (receiver : Matrix A A ℂ → Matrix B B ℂ)
    (environment : Matrix A A ℂ → Matrix E E ℂ)
    {ρ σ : Matrix A A ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hsupport : suppIncluded ρ σ)
    (hreceiver : (receiver ρ).PosSemidef) (henvironment : (environment ρ).PosSemidef)
    (recovery : JungeUniversalRecoveryHyp receiver environment σ)
    (postselect : Matrix E E ℂ →ₗ[ℂ] Matrix A A ℂ)
    (hPostPos : ∀ {P}, P.PosSemidef → (postselect P).PosSemidef)
    (hPostTrace : ∀ {P}, P.PosSemidef → (postselect P).trace.re ≤ P.trace.re)
    {b v : ℝ} (hb : 0 < b) (hv : 0 < v)
    (hPostLeft : ∀ X, postselect (environment X) = (b : ℂ) • X)
    (L : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ)
    (hL : ∀ X, postselect (recovery.R (receiver X)) = (b : ℂ) • L X)
    (hFloor : ∀ {P}, P.PosSemidef → (L P - (v * P.trace.re) • σ).PosSemidef)
    (perron : PerronFixedPointHyp L σ v) :
    b ^ 2 * v ^ 8 / 16 * traceNorm (ρ - σ) ^ 2 ≤
      relEntNat (environment ρ) (environment σ) - relEntNat (receiver ρ) (receiver σ) := by
  let X := ρ - σ
  let Δ := environment ρ - recovery.R (receiver ρ)
  have hσfixed : L σ = σ := by
    have h := hL σ
    rw [recovery.R_fix, hPostLeft] at h
    have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    have h₀ := congrArg (fun P : Matrix A A ℂ => (b : ℂ)⁻¹ • P) h
    rw [smul_smul, smul_smul, inv_mul_cancel₀ hbC, one_smul, one_smul] at h₀
    exact h₀.symm
  have hX : X.IsHermitian := hρ.1.isHermitian.sub hσ.1.isHermitian
  have hXtrace : X.trace = 0 := by rw [show X = ρ - σ from rfl, Matrix.trace_sub, hρ.2, hσ.2, sub_self]
  have hΔ : Δ.IsHermitian :=
    henvironment.isHermitian.sub (recovery.R_pos _ hreceiver).isHermitian
  have hgap := doeblin_operator_gap L hv hσ.1 hσfixed hFloor perron hX hXtrace
  have hcontraction : traceNorm (postselect Δ) ≤ traceNorm Δ := by
    simpa only [one_mul] using traceNorm_positive_map_le postselect 1 hPostPos
      (fun hP => by simpa only [one_mul] using hPostTrace hP) hΔ
  have hPost : postselect Δ = -((b : ℂ) • (L X - X)) := by
    unfold Δ X
    rw [map_sub, hPostLeft, hL, map_sub, hσfixed]
    simp only [smul_sub]
    abel
  have hLpos {P : Matrix A A ℂ} (hP : P.PosSemidef) : (L P).PosSemidef := by
    rw [← sub_add_cancel (L P) ((v * P.trace.re) • σ)]
    exact (hFloor hP).add (hσ.1.smul (mul_nonneg hv.le (Complex.le_def.mp hP.trace_nonneg).1))
  have hDiff : (L X - X).IsHermitian :=
    (positive_map_hermitian L (fun h => hLpos h) hX).sub hX
  have hScaledDiff : ((b : ℂ) • (L X - X)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hDiff.eq]
  rw [hPost, traceNorm_hermitian_neg hScaledDiff, traceNorm_real_smul hb.le hDiff] at hcontraction
  have hDeficiency : b * (v ^ 4 / 2) * traceNorm X ≤ traceNorm Δ := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hgap hb.le).trans hcontraction
  have hDeficiency0 : 0 ≤ b * (v ^ 4 / 2) * traceNorm X := by
    exact mul_nonneg (by positivity) (traceNorm_nonneg X)
  have hSquare : (b * (v ^ 4 / 2) * traceNorm X) ^ 2 ≤ traceNorm Δ ^ 2 := by
    nlinarith only [hDeficiency, hDeficiency0, traceNorm_nonneg Δ,
      mul_nonneg (sub_nonneg.mpr hDeficiency) (show 0 ≤ traceNorm Δ + b * (v ^ 4 / 2) * traceNorm X
        from add_nonneg (traceNorm_nonneg Δ) hDeficiency0)]
  calc
    b ^ 2 * v ^ 8 / 16 * traceNorm (ρ - σ) ^ 2 =
        (1 / 4 : ℝ) * (b * (v ^ 4 / 2) * traceNorm X) ^ 2 := by unfold X; ring
    _ ≤ (1 / 4 : ℝ) * traceNorm Δ ^ 2 := mul_le_mul_of_nonneg_left hSquare (by norm_num)
    _ ≤ _ := recovery.traceDist_bound ρ hρ hsupport

/-- With a replacement postselector and the receiver's two replacement bounds, the
Perron normalization and the full unperturbed entropy margin follow from the
cited CPTP recovery map. The postselector may have any finite Kraus family. -/
theorem finite_block_relative_entropy_gap_of_kraus_postselection
    {A B E T : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype T]
    (Bop : E → Matrix B A ℂ) (Kop : T → Matrix A E ℂ)
    {ρ σ : Matrix A A ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hsupport : suppIncluded ρ σ)
    (recovery : JungeCptpRecoveryHyp (krausLinear Bop) (krausComplement Bop) σ)
    {b k : ℝ} (hb : 0 < b) (hbk : b ≤ k) (τ : Matrix B B ℂ)
    (hlo : ∀ {X}, X.PosSemidef →
      (krausLinear Bop X - (b * X.trace.re) • τ).PosSemidef)
    (hhi : ∀ {X}, X.PosSemidef →
      ((k * X.trace.re) • τ - krausLinear Bop X).PosSemidef)
    (hPostTrace : ∀ {P}, P.PosSemidef → (krausLinear Kop P).trace.re ≤ P.trace.re)
    (hPostLeft : ∀ X, krausLinear Kop (krausComplement Bop X) = (b : ℂ) • X) :
    b ^ 2 * (b / k) ^ 8 / 16 * traceNorm (ρ - σ) ^ 2 ≤
      relEntNat (krausComplement Bop ρ) (krausComplement Bop σ) -
        relEntNat (krausLinear Bop ρ) (krausLinear Bop σ) := by
  let L := postselectedDoeblinMap b (krausLinear Bop) recovery.R (krausLinear Kop)
  obtain ⟨hL, hfixed, hv, hv1, hfloor, hceil⟩ :=
    postselectedDoeblinMap_sandwich_of_positive_maps hb hbk
      (fun hX => recovery.R_pos _ hX) (fun hX => krausLinear_posSemidef Kop hX)
      hσ.1 hσ.2 τ hlo hhi (by rw [recovery.R_fix, hPostLeft])
  obtain ⟨Rop, hRop⟩ := recovery.R_kraus
  have hK : ∃ ops : T × ((B × E) × E) → Matrix A A ℂ, L = krausLinear ops := by
    unfold L
    rw [hRop]
    exact postselectedDoeblinMap_kraus_comp hb Bop Rop Kop
  obtain ⟨Lop, hLop⟩ := hK
  have hperron : Nonempty (PerronFixedPointHyp L σ (b / k)) := by
    rw [hLop]
    refine perron_of_kraus_doeblin Lop hσ.2 ?_ hv hv1 ?_ ?_
    · rw [← hLop]
      exact hfixed
    · intro X hX
      rw [← hLop]
      exact hfloor hX
    · intro X hX
      rw [← hLop]
      exact hceil hX
  have hEnv : (krausComplement Bop ρ).PosSemidef := by
    rw [krausComplement_eq_krausLinear]
    exact krausLinear_posSemidef _ hρ.1
  let ⟨perron⟩ := hperron
  exact finite_block_relative_entropy_gap_of_postselection (krausLinear Bop)
    (krausComplement Bop) hρ hσ hsupport (krausLinear_posSemidef Bop hρ.1) hEnv
    recovery.toJungeUniversalRecoveryHyp (krausLinear Kop) (fun hX => krausLinear_posSemidef Kop hX)
    hPostTrace hb hv hPostLeft L hL hfloor perron

run_cmd do
  for result in #[``finite_block_relative_entropy_gap_of_postselection,
      ``finite_block_relative_entropy_gap_of_kraus_postselection] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
