import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.UmegakiDpi
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.OutputTracialTensorization
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.RepetitionBound

/-!
# Concrete Unconditional Instantiations of Theorems 1, 2, and 3

This module closes the three interface instantiations in `QuantumSdpiProductBoundaries`:
1. **Theorem 1 (Concrete Umegaki Percolation & Erasure-Product Laws):**
   Instantiates `qc_quantum_percolation_pointwise`, `qc_quantum_percolation`, and
   `commutingEtaD_le_etaD` on the concrete `umegakiRelEntropy : QuantumRelEntropy` proved in
   `UmegakiDpi.lean` (zero custom axioms).
2. **Theorem 2 (Concrete Matrix-Log BKM Differential Link):**
   Proves the exact BKM curvature integral identity `umegakiD_eq_bkm_integral`, the
   Lesniewski–Ruskai second-order local limit
   `lim_{t → 0⁺} 2 D(σ + t X ‖ σ) / t² = ‖X‖²_{BKM, σ}` (`umegaki_bkm_local_limit`),
   and the unconditional local-to-global domination `η_{χ²_BKM}(N, σ) ≤ η_D(N)`
   (`etaChiSq_bkm_le_etaD_umegaki`) and its commuting-input counterpart
   (`commuting_bkm_ratio_le_commutingEtaD_umegaki`).
3. **Theorem 3 & Corollary 1 (Concrete Petz `χ²_κ`-Tensorization):**
   Instantiates `halfTracial_tensorization`, `outputTracial_tensorization`, and
   `nonflat_necessary_for_violation` on the unconditionally proved `sldMonotoneMean`,
   `bkmMonotoneMean`, and general Stieltjes-integral Petz monotone means
   `mkPetzMonotoneMeanOfIntegral`.
-/

open scoped Matrix BigOperators Topology ComplexOrder
open MeasureTheory Set Filter InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.QuantumSdpiProductBoundaries

noncomputable section

/-! ### 1. Concrete Theorem 1: Unconditional Umegaki Percolation -/

theorem umegaki_qc_quantum_percolation_pointwise {d₁ k d₂ d₂' : ℕ}
    (M : QuantumChannel d₁ k) (hM : IsQCChannel M) (N : QuantumChannel d₂ d₂')
    (hη₂_le : etaD umegakiRelEntropy N ≤ 1)
    (ρ σ : DensityMatrix (d₁ * d₂)) (hfin : umegakiRelEntropy.D ρ σ < ⊤) :
    (umegakiRelEntropy.D (applyDensity (channelTensor M N) ρ)
        (applyDensity (channelTensor M N) σ)).toReal ≤
      (1 - (1 - etaD umegakiRelEntropy M) * (1 - etaD umegakiRelEntropy N)) *
        (umegakiRelEntropy.D ρ σ).toReal :=
  qc_quantum_percolation_pointwise umegakiRelEntropy M hM N hη₂_le ρ σ hfin

theorem umegaki_qc_quantum_percolation {d₁ k d₂ d₂' : ℕ}
    (M : QuantumChannel d₁ k) (hM : IsQCChannel M) (N : QuantumChannel d₂ d₂')
    (hη₂_le : etaD umegakiRelEntropy N ≤ 1)
    (hne : { r : ℝ | ∃ ρ σ : DensityMatrix (d₁ * d₂),
      0 < umegakiRelEntropy.D ρ σ ∧ umegakiRelEntropy.D ρ σ < ⊤ ∧
      r = (umegakiRelEntropy.D (applyDensity (channelTensor M N) ρ)
            (applyDensity (channelTensor M N) σ)).toReal /
          (umegakiRelEntropy.D ρ σ).toReal }.Nonempty) :
    etaD umegakiRelEntropy (channelTensor M N) ≤
      1 - (1 - etaD umegakiRelEntropy M) * (1 - etaD umegakiRelEntropy N) :=
  qc_quantum_percolation umegakiRelEntropy M hM N hη₂_le hne

theorem umegaki_commutingEtaD_le_etaD {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂)
    (hne : { r : ℝ | ∃ ρ σ : DensityMatrix d₁,
      ρ.mat * σ.mat = σ.mat * ρ.mat ∧
      0 < umegakiRelEntropy.D ρ σ ∧ umegakiRelEntropy.D ρ σ < ⊤ ∧
      r = (umegakiRelEntropy.D (applyDensity N ρ) (applyDensity N σ)).toReal /
          (umegakiRelEntropy.D ρ σ).toReal }.Nonempty) :
    commutingEtaD umegakiRelEntropy N ≤ etaD umegakiRelEntropy N :=
  commutingEtaD_le_etaD umegakiRelEntropy N hne

/-! ### 2. Concrete Theorem 2: Matrix-Log BKM Differential Link -/

/-- Exact BKM curvature integral identity for `umegakiRelEntropy` on positive-definite states. -/
theorem umegakiD_eq_bkm_integral {d : ℕ} (ρ σ : DensityMatrix d)
    (hρ : ρ.mat.PosDef) (hσ : σ.mat.PosDef) :
    (umegakiRelEntropy.D ρ σ).toReal =
    ∫ u in (0 : ℝ)..1, (1 - u) *
      (if hu : u ∈ Icc (0 : ℝ) 1 then
        petzPrimalNormSq bkmMean (((1 - u : ℝ) : ℂ) • σ.mat + (u : ℂ) • ρ.mat)
          (line_posDef hρ hσ hu.1 hu.2) (ρ.mat - σ.mat)
      else 0) := by
  have hval := umegakiD_eq_ofReal_umegakiPosDef ρ σ hρ hσ
  have htr : ρ.mat.trace = σ.mat.trace := ρ.trace_one.trans σ.trace_one.symm
  have hint := umegakiPosDef_eq_bkm_integral hρ hσ htr
  have hnn : 0 ≤ umegakiPosDef ρ.mat σ.mat hρ hσ := by
    rw [hint]
    refine intervalIntegral.integral_nonneg (by norm_num) fun u hu => ?_
    have hu' : u ∈ Icc (0 : ℝ) 1 := hu
    simp only [hu', ↓reduceDIte]
    exact mul_nonneg (sub_nonneg.mpr hu.2) (petzPrimalNormSq_nonneg bkmMean _ _)
  change (umegakiD ρ σ).toReal = _
  rw [hval, ENNReal.toReal_ofReal hnn, hint]

/-- Scaling homogeneity of `petzPrimalNormSq`: `‖c • X‖²_{M, A} = c² ‖X‖²_{M, A}` for real `c`. -/
lemma petzPrimalNormSq_real_smul {d : ℕ} (M : PetzMean) {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosDef) (c : ℝ) (X : Matrix (Fin d) (Fin d) ℂ) :
    petzPrimalNormSq M A hA ((c : ℂ) • X) = c ^ 2 * petzPrimalNormSq M A hA X := by
  unfold petzPrimalNormSq weightedMatrixForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, map_mul,
    Complex.normSq_ofReal]
  ring

/-- Small Hermitian perturbations of a positive-definite matrix remain positive definite. -/
lemma posDef_add_small_smul {d : ℕ} {σ X : Matrix (Fin d) (Fin d) ℂ}
    (hσ : σ.PosDef) (hX : X.IsHermitian) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → t ≤ δ → (σ + (t : ℂ) • X).PosDef := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨1, one_pos, fun t _ _ => ?_⟩
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i; exact Fin.elim0 i, fun x hx => False.elim (hx (funext fun i => Fin.elim0 i))⟩
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  let U := hermEigUnitary hσ.isHermitian
  have hU_r : U * Uᴴ = 1 := hermEigUnitary_self_mul hσ.isHermitian
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩
  let lamMin : ℝ := Finset.univ.inf' hne hσ.isHermitian.eigenvalues
  have hlamMin_pos : 0 < lamMin := by
    rw [Finset.lt_inf'_iff]
    exact fun i _ => hσ.eigenvalues_pos i
  let M : ℝ := 1 + ∑ r : Fin d, ∑ c : Fin d, ‖X r c‖
  have hM_pos : 0 < M := by
    have hnn : 0 ≤ ∑ r : Fin d, ∑ c : Fin d, ‖X r c‖ :=
      Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun c _ => norm_nonneg _
    linarith
  refine ⟨lamMin / (2 * (d : ℝ) * M), by positivity, fun t ht0 htδ => ?_⟩
  have hσ_lb : (σ - ((lamMin / 2 : ℝ) : ℂ) • 1).PosDef := by
    have hsp : σ - ((lamMin / 2 : ℝ) : ℂ) • 1 =
        U * Matrix.diagonal (fun i => ((hσ.isHermitian.eigenvalues i - lamMin / 2 : ℝ) : ℂ)) * Uᴴ := by
      have h1U : ((lamMin / 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
          U * Matrix.diagonal (fun _ : Fin d => ((lamMin / 2 : ℝ) : ℂ)) * Uᴴ := by
        have hd1 : Matrix.diagonal (fun _ : Fin d => ((lamMin / 2 : ℝ) : ℂ)) =
            ((lamMin / 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
          ext r c; by_cases hrc : r = c <;> simp [hrc]
        rw [hd1, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU_r]
      conv_lhs => rw [hermEig_spectral hσ.isHermitian]
      rw [h1U, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
      congr 2; ext r c; by_cases hrc : r = c <;> simp [hrc, Complex.ofReal_sub]
    rw [hsp]
    have hdiag : (Matrix.diagonal (fun i => ((hσ.isHermitian.eigenvalues i - lamMin / 2 : ℝ) : ℂ))).PosDef :=
      Matrix.PosDef.diagonal fun i => Complex.zero_lt_real.mpr (by
        have hi : lamMin ≤ hσ.isHermitian.eigenvalues i := Finset.inf'_le _ (Finset.mem_univ i)
        linarith)
    have h1 := posDef_unitary_conj (U := Uᴴ)
      (by rw [Matrix.conjTranspose_conjTranspose]; exact hU_r) hdiag
    simpa [Matrix.conjTranspose_conjTranspose] using h1
  have hpert : (((lamMin / 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (t : ℂ) • X).PosSemidef := by
    have hH : (((lamMin / 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (t : ℂ) • X).IsHermitian := by
      refine Matrix.IsHermitian.add ?_ ?_
      · ext r c; by_cases hrc : r = c <;> simp [hrc, Matrix.conjTranspose_apply, eq_comm]
      · ext r c
        have hrc := congrFun (congrFun hX.eq r) c
        simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul']
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
        exact congrArg ((t : ℂ) * ·) hrc
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hH, fun v => ?_⟩
    set P := ((lamMin / 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (t : ℂ) • X
    have him0 : (star v ⬝ᵥ P.mulVec v).im = 0 := by
      have hc : star (star v ⬝ᵥ P.mulVec v) = star v ⬝ᵥ P.mulVec v := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, star_sum, star_mul, Pi.star_apply, star_star]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
        have hrc : star (P c r) = P r c := congrFun (congrFun hH.eq r) c
        rw [hrc]; ring
      have := congrArg Complex.im hc
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    have hre : 0 ≤ (star v ⬝ᵥ P.mulVec v).re := by
      have hquad : star v ⬝ᵥ P.mulVec v =
          ((lamMin / 2 : ℝ) : ℂ) * (∑ r : Fin d, ((‖v r‖ ^ 2 : ℝ) : ℂ)) +
          (t : ℂ) * (star v ⬝ᵥ X.mulVec v) := by
        dsimp only [P]
        rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
          Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        congr 2
        simp only [dotProduct]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
      rw [hquad, Complex.add_re]
      have h1 : (((lamMin / 2 : ℝ) : ℂ) * ∑ r : Fin d, ((‖v r‖ ^ 2 : ℝ) : ℂ)).re =
          (lamMin / 2) * ∑ r : Fin d, ‖v r‖ ^ 2 := by
        rw [← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
      have h2 : ((t : ℂ) * (star v ⬝ᵥ X.mulVec v)).re = t * (star v ⬝ᵥ X.mulVec v).re := by
        simp [Complex.mul_re]
      rw [h1, h2]
      have h3 : -(star v ⬝ᵥ X.mulVec v).re ≤ ‖star v ⬝ᵥ X.mulVec v‖ := by
        have := Complex.abs_re_le_norm (star v ⬝ᵥ X.mulVec v)
        linarith [neg_le_abs (star v ⬝ᵥ X.mulVec v).re]
      have hX_le : ∀ r c : Fin d, ‖X r c‖ ≤ M := fun r c => by
        have h1' : ‖X r c‖ ≤ ∑ c' : Fin d, ‖X r c'‖ :=
          Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ c)
        have h2' : ∑ c' : Fin d, ‖X r c'‖ ≤ ∑ r' : Fin d, ∑ c' : Fin d, ‖X r' c'‖ :=
          Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ r)
        linarith
      have h4 : ‖star v ⬝ᵥ X.mulVec v‖ ≤ M * (∑ r : Fin d, ‖v r‖) ^ 2 := by
        calc ‖star v ⬝ᵥ X.mulVec v‖
            = ‖∑ r : Fin d, ∑ c : Fin d, star (v r) * (X r c * v c)‖ := by
                simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; rfl
          _ ≤ ∑ r : Fin d, ‖∑ c : Fin d, star (v r) * (X r c * v c)‖ := norm_sum_le _ _
          _ ≤ ∑ r : Fin d, ∑ c : Fin d, ‖star (v r) * (X r c * v c)‖ :=
                Finset.sum_le_sum fun r _ => norm_sum_le _ _
          _ ≤ ∑ r : Fin d, ∑ c : Fin d, M * (‖v r‖ * ‖v c‖) := by
                refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun c _ => ?_
                rw [norm_mul, norm_mul, norm_star]
                have := mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (hX_le r c) (norm_nonneg (v c))) (norm_nonneg (v r))
                linarith
          _ = M * (∑ r : Fin d, ‖v r‖) ^ 2 := by simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
      have hcs : (∑ r : Fin d, ‖v r‖) ^ 2 ≤ (d : ℝ) * ∑ r : Fin d, ‖v r‖ ^ 2 := by
        have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) (fun _ => (1 : ℝ)) (fun r => ‖v r‖)
        simpa [Finset.card_univ, Fintype.card_fin] using this
      have h5 : t * (M * ((d : ℝ) * ∑ r : Fin d, ‖v r‖ ^ 2)) ≤ (lamMin / 2) * ∑ r : Fin d, ‖v r‖ ^ 2 := by
        have htm : t * (M * (d : ℝ)) ≤ lamMin / 2 := by
          have hd_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
          have := mul_le_mul_of_nonneg_right htδ (mul_nonneg hM_pos.le hd_r.le)
          have hcalc : lamMin / (2 * (d : ℝ) * M) * (M * (d : ℝ)) = lamMin / 2 := by
            field_simp [hd_r.ne', hM_pos.ne']
          linarith
        have hnn : 0 ≤ ∑ r : Fin d, ‖v r‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        nlinarith
      have h6 : t * (-(star v ⬝ᵥ X.mulVec v).re) ≤ t * (M * ((d : ℝ) * ∑ r : Fin d, ‖v r‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (h3.trans (h4.trans (mul_le_mul_of_nonneg_left hcs hM_pos.le))) ht0
      linarith
    rw [Complex.le_def]
    exact ⟨hre, him0.symm⟩
  have heq : σ + (t : ℂ) • X = (σ - ((lamMin / 2 : ℝ) : ℂ) • 1) +
      (((lamMin / 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (t : ℂ) • X) := by abel
  rw [heq]
  exact hσ_lb.add_posSemidef hpert

/-- Continuity of `w ↦ petzPrimalNormSq bkmMean (σ + w X) _ X` on `[0, δ]` at `w = 0⁺`,
with explicit uniform-continuity modulus. -/
lemma bkmNormSq_line_continuousOn {d : ℕ} {σ X : Matrix (Fin d) (Fin d) ℂ}
    (hX : X.IsHermitian) {δ : ℝ}
    (hpos : ∀ w : ℝ, 0 ≤ w → w ≤ δ → (σ + (w : ℂ) • X).PosDef) :
    ContinuousOn
      (fun w : ℝ => if hw : 0 ≤ w ∧ w ≤ δ then
        petzPrimalNormSq bkmMean (σ + (w : ℂ) • X) (hpos w hw.1 hw.2) X else 0)
      (Icc 0 δ) := by
  let M : ℝ × ℝ → Matrix (Fin d) (Fin d) ℂ := fun p =>
    ((1 - p.2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (p.2 : ℂ) • (σ + (p.1 : ℂ) • X)
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) δ ×ˢ Icc (0 : ℝ) 1
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hM_pos : ∀ p ∈ K, (M p).PosDef := fun p hp =>
    line_posDef (hpos p.1 hp.1.1 hp.1.2) Matrix.PosDef.one hp.2.1 hp.2.2
  have hM_det_ne : ∀ p ∈ K, (M p).det ≠ 0 := fun p hp => posDef_det_ne_zero (hM_pos p hp)
  have hMinv_cont : ∀ r c : Fin d, ContinuousOn (fun p : ℝ × ℝ => (M p)⁻¹ r c) K :=
    fun r c => continuousOn_matrix_inv_entry (fun a b => by dsimp [M]; fun_prop) hM_det_ne r c
  let g : ℝ × ℝ → ℝ := fun p => (X * (M p)⁻¹ * X * (M p)⁻¹).trace.re
  have hprod_cont : ∀ i j : Fin d, ContinuousOn (fun p : ℝ × ℝ => (X * (M p)⁻¹ * X * (M p)⁻¹) i j) K :=
    continuousOn_matrix_mul_entry (M := fun p => X * (M p)⁻¹ * X) (N := fun p => (M p)⁻¹)
      (continuousOn_matrix_mul_entry (M := fun p => X * (M p)⁻¹) (N := fun _ => X)
        (continuousOn_matrix_mul_entry (M := fun _ => X) (N := fun p => (M p)⁻¹)
          (fun _ _ => continuousOn_const) hMinv_cont)
        (fun _ _ => continuousOn_const))
      hMinv_cont
  have hg_cont : ContinuousOn g K := by
    have hsum : ∀ (S : Finset (Fin d)), ContinuousOn (fun p : ℝ × ℝ => ∑ i ∈ S, (X * (M p)⁻¹ * X * (M p)⁻¹) i i) K := by
      intro S; classical
      induction S using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert a s ha ih =>
        have : (fun p : ℝ × ℝ => ∑ i ∈ insert a s, (X * (M p)⁻¹ * X * (M p)⁻¹) i i) =
            fun p => (X * (M p)⁻¹ * X * (M p)⁻¹) a a + ∑ i ∈ s, (X * (M p)⁻¹ * X * (M p)⁻¹) i i :=
          funext fun p => Finset.sum_insert ha
        rw [this]; exact (hprod_cont a a).add ih
    have htr : ContinuousOn (fun p : ℝ × ℝ => (X * (M p)⁻¹ * X * (M p)⁻¹).trace) K := by
      simp only [Matrix.trace, Matrix.diag_apply]
      exact hsum Finset.univ
    exact Complex.continuous_re.comp_continuousOn htr
  have hg_unif : UniformContinuousOn g K := hK_compact.uniformContinuousOn_of_continuous hg_cont
  have hval : ∀ w ∈ Icc (0 : ℝ) δ,
      (if hw : 0 ≤ w ∧ w ≤ δ then
        petzPrimalNormSq bkmMean (σ + (w : ℂ) • X) (hpos w hw.1 hw.2) X else 0) =
      ∫ s in (0 : ℝ)..1, g (w, s) := fun w hw => by
    have hw' : 0 ≤ w ∧ w ≤ δ := hw
    simp only [hw']
    exact (bkm_resolvent_trace_integral (hpos w hw.1 hw.2) hX).symm
  refine ContinuousOn.congr (f := fun w => ∫ s in (0 : ℝ)..1, g (w, s)) ?_ hval
  rw [Metric.continuousOn_iff]
  intro w₀ hw₀ ε hε
  rw [Metric.uniformContinuousOn_iff] at hg_unif
  rcases hg_unif (ε / 2) (half_pos hε) with ⟨η, hη, hη_bound⟩
  refine ⟨η, hη, fun w hw hdist => ?_⟩
  have hint_w : IntervalIntegrable (fun s => g (w, s)) volume 0 1 :=
    (hg_cont.comp (continuousOn_const.prodMk continuousOn_id) fun s hs => by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs; exact ⟨hw, hs⟩).intervalIntegrable
  have hint_w0 : IntervalIntegrable (fun s => g (w₀, s)) volume 0 1 :=
    (hg_cont.comp (continuousOn_const.prodMk continuousOn_id) fun s hs => by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs; exact ⟨hw₀, hs⟩).intervalIntegrable
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hint_w hint_w0]
  have hle : ‖∫ s in (0 : ℝ)..1, (g (w, s) - g (w₀, s))‖ ≤ (ε / 2) * |(1 : ℝ) - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
    have hpd : dist (w, s) (w₀, s) < η := by
      simpa [Prod.dist_eq, dist_self] using hdist
    exact (hη_bound (w, s) ⟨hw, hs'⟩ (w₀, s) ⟨hw₀, hs'⟩ hpd).le
  simp only [sub_zero, abs_one, mul_one, Real.norm_eq_abs] at hle
  linarith

/-- **Lesniewski–Ruskai Local Second-Order Limit (`umegaki_bkm_local_limit`):**
for any positive-definite `σ : DensityMatrix d` and Hermitian traceless `X`,
`lim_{t → 0⁺} 2 D(σ + t X ‖ σ) / t² = ‖X‖²_{BKM, σ}`. -/
theorem umegaki_bkm_local_limit {d : ℕ} (σ : DensityMatrix d) (hσ : σ.mat.PosDef)
    (X : Matrix (Fin d) (Fin d) ℂ) (hX_H : X.IsHermitian) (hX_tr : X.trace = 0)
    {δ : ℝ} (hδ : 0 < δ)
    (hpos : ∀ t : ℝ, 0 ≤ t → t ≤ δ → (σ.mat + (t : ℂ) • X).PosDef) :
    Tendsto
      (fun t : ℝ =>
        if ht : 0 < t ∧ t ≤ δ then
          2 * (umegakiRelEntropy.D
            ⟨σ.mat + (t : ℂ) • X, (hpos t ht.1.le ht.2).posSemidef, by
              rw [Matrix.trace_add, Matrix.trace_smul, σ.trace_one, hX_tr, smul_zero, add_zero]⟩
            σ).toReal / t ^ 2
        else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (petzPrimalNormSq bkmMean σ.mat hσ X)) := by
  let ψ : ℝ → ℝ := fun w => if hw : 0 ≤ w ∧ w ≤ δ then
    petzPrimalNormSq bkmMean (σ.mat + (w : ℂ) • X) (hpos w hw.1 hw.2) X else 0
  have hψ_cont : ContinuousOn ψ (Icc 0 δ) := bkmNormSq_line_continuousOn hX_H hpos
  have hψ0 : ψ 0 = petzPrimalNormSq bkmMean σ.mat hσ X := by
    have h0 : (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ δ := ⟨le_rfl, hδ.le⟩
    dsimp only [ψ]
    simp only [h0, and_self, ↓reduceDIte]
    congr 1; simp
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont0 := (Metric.continuousOn_iff.mp hψ_cont) 0 ⟨le_rfl, hδ.le⟩ (ε / 2) (half_pos hε)
  rcases hcont0 with ⟨η, hη, hη_bound⟩
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t ≤ δ ∧ t < η := by
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < min δ η :=
      nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hδ hη))
    filter_upwards [h1, h2] with t ht0 htlt
    exact ⟨ht0, (lt_of_lt_of_le htlt (min_le_left _ _)).le, lt_of_lt_of_le htlt (min_le_right _ _)⟩
  filter_upwards [hev] with t ⟨ht0, htδ, htη⟩
  have ht_mem : 0 < t ∧ t ≤ δ := ⟨ht0, htδ⟩
  simp only [ht_mem, and_self, ↓reduceDIte]
  let ρ_t : DensityMatrix d := ⟨σ.mat + (t : ℂ) • X, (hpos t ht0.le htδ).posSemidef, by
    rw [Matrix.trace_add, Matrix.trace_smul, σ.trace_one, hX_tr, smul_zero, add_zero]⟩
  have hD_eq : (umegakiRelEntropy.D ρ_t σ).toReal =
      t ^ 2 * ∫ u in (0 : ℝ)..1, (1 - u) * ψ (u * t) := by
    rw [umegakiD_eq_bkm_integral ρ_t σ (hpos t ht0.le htδ) hσ]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have hu' : u ∈ Icc (0 : ℝ) 1 := hu
    have hut : 0 ≤ u * t ∧ u * t ≤ δ := ⟨mul_nonneg hu.1 ht0.le,
      (mul_le_of_le_one_left ht0.le hu.2).trans htδ⟩
    simp only [ψ, hu', hut, and_self, ↓reduceDIte]
    have hline : ((1 - u : ℝ) : ℂ) • σ.mat + (u : ℂ) • ρ_t.mat = σ.mat + ((u * t : ℝ) : ℂ) • X := by
      dsimp only [ρ_t]
      rw [smul_add, ← add_assoc, ← add_smul, ← Complex.ofReal_add, sub_add_cancel,
        Complex.ofReal_one, one_smul, smul_smul, Complex.ofReal_mul]
    have hdiff : ρ_t.mat - σ.mat = (t : ℂ) • X := by dsimp only [ρ_t]; abel
    rw [hdiff, petzPrimalNormSq_real_smul]
    have heq_norm : petzPrimalNormSq bkmMean (((1 - u : ℝ) : ℂ) • σ.mat + (u : ℂ) • ρ_t.mat)
        (line_posDef (hpos t ht0.le htδ) hσ hu.1 hu.2) X =
        petzPrimalNormSq bkmMean (σ.mat + ((u * t : ℝ) : ℂ) • X) (hpos (u * t) hut.1 hut.2) X := by
      congr 1
    rw [heq_norm]; ring
  have hquot : 2 * (umegakiRelEntropy.D ρ_t σ).toReal / t ^ 2 =
      ∫ u in (0 : ℝ)..1, 2 * (1 - u) * ψ (u * t) := by
    rw [hD_eq]
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0.ne'
    have : 2 * (t ^ 2 * ∫ u in (0 : ℝ)..1, (1 - u) * ψ (u * t)) / t ^ 2 =
        2 * ∫ u in (0 : ℝ)..1, (1 - u) * ψ (u * t) := by field_simp [ht2]
    rw [this, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => by ring
  have h2int : ∫ u in (0 : ℝ)..1, (2 * (1 - u)) = 1 := by
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => 2 * x - x ^ 2) (2 * (1 - u)) u :=
      fun u _ => by
        have h1 : HasDerivAt (fun x : ℝ => 2 * x) (2 * 1) u := (hasDerivAt_id u).const_mul (2 : ℝ)
        have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u ^ 1) u := by
          simpa using hasDerivAt_pow 2 u
        have h3 := h1.sub h2
        convert h3 using 1; ring
    have hint : IntervalIntegrable (fun u : ℝ => 2 * (1 - u)) volume 0 1 :=
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    norm_num
  have hconst_int : ∫ u in (0 : ℝ)..1, 2 * (1 - u) * ψ 0 = ψ 0 := by
    rw [intervalIntegral.integral_mul_const, h2int, one_mul]
  rw [hquot, ← hψ0, ← hconst_int, Real.dist_eq]
  have hint1 : IntervalIntegrable (fun u => 2 * (1 - u) * ψ (u * t)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    have hcomp : ContinuousOn (fun u => ψ (u * t)) (uIcc 0 1) :=
      hψ_cont.comp (continuousOn_id.mul continuousOn_const) fun u hu => by
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
        exact ⟨mul_nonneg hu.1 ht0.le, (mul_le_of_le_one_left ht0.le hu.2).trans htδ⟩
    exact ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).mul hcomp)
  have hint2 : IntervalIntegrable (fun u => 2 * (1 - u) * ψ 0) volume 0 1 :=
    ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).mul continuousOn_const).intervalIntegrable
  rw [← intervalIntegral.integral_sub hint1 hint2]
  have hle_strict : ‖∫ u in (0 : ℝ)..1, (2 * (1 - u) * ψ (u * t) - 2 * (1 - u) * ψ 0)‖ ≤ ε / 2 := by
    have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
      (f := fun u => 2 * (1 - u) * ψ (u * t) - 2 * (1 - u) * ψ 0)
    have hint_abs : IntervalIntegrable (fun u => ‖2 * (1 - u) * ψ (u * t) - 2 * (1 - u) * ψ 0‖) volume 0 1 :=
      (hint1.sub hint2).norm
    have hint_dom : IntervalIntegrable (fun u => 2 * (1 - u) * (ε / 2)) volume 0 1 :=
      ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).mul continuousOn_const).intervalIntegrable
    have hdom : ∫ u in (0 : ℝ)..1, ‖2 * (1 - u) * ψ (u * t) - 2 * (1 - u) * ψ 0‖ ≤
        ∫ u in (0 : ℝ)..1, 2 * (1 - u) * (ε / 2) := by
      refine intervalIntegral.integral_mono_on (by norm_num) hint_abs hint_dom fun u hu => ?_
      have hut_mem : u * t ∈ Icc (0 : ℝ) δ := ⟨mul_nonneg hu.1 ht0.le,
        (mul_le_of_le_one_left ht0.le hu.2).trans htδ⟩
      have hdist : dist (u * t) 0 < η := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hut_mem.1]
        exact (mul_le_of_le_one_left ht0.le hu.2).trans_lt htη
      have hψ_diff : |ψ (u * t) - ψ 0| < ε / 2 := by
        simpa [Real.dist_eq] using hη_bound (u * t) hut_mem hdist
      have hfac : 2 * (1 - u) * ψ (u * t) - 2 * (1 - u) * ψ 0 = 2 * (1 - u) * (ψ (u * t) - ψ 0) := by ring
      rw [hfac, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [hu.2])]
      exact mul_le_mul_of_nonneg_left hψ_diff.le (by linarith [hu.2])
    have heval : ∫ u in (0 : ℝ)..1, 2 * (1 - u) * (ε / 2) = ε / 2 := by
      rw [intervalIntegral.integral_mul_const, h2int, one_mul]
    linarith
  rw [Real.norm_eq_abs] at hle_strict
  linarith

/-- Ratios with the denominator's second argument held fixed. -/
def ratiosAt (Q : QuantumRelEntropy) {d e : ℕ} (N : QuantumChannel d e)
    (σ : DensityMatrix d) : Set ℝ :=
  {r | ∃ ρ : DensityMatrix d, 0 < Q.D ρ σ ∧ Q.D ρ σ < ⊤ ∧
    r = (Q.D (applyDensity N ρ) (applyDensity N σ)).toReal / (Q.D ρ σ).toReal}

def etaDAt (Q : QuantumRelEntropy) {d e : ℕ} (N : QuantumChannel d e)
    (σ : DensityMatrix d) : ℝ := sSup (ratiosAt Q N σ)

theorem ratiosAt_bddAbove (Q : QuantumRelEntropy) {d e : ℕ} (N : QuantumChannel d e)
    (σ : DensityMatrix d) : BddAbove (ratiosAt Q N σ) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨ρ, hp, hf, rfl⟩
  exact etaD_ratio_le_one Q N ρ σ hp hf

theorem etaDAt_le_etaD (Q : QuantumRelEntropy) {d e : ℕ} (N : QuantumChannel d e)
    (σ : DensityMatrix d) : etaDAt Q N σ ≤ etaD Q N := by
  refine Real.sSup_le ?_ ?_
  · rintro _ ⟨ρ,hp,hf,rfl⟩
    exact le_csSup (etaD_bddAbove Q N) ⟨ρ,σ,hp,hf,rfl⟩
  · apply Real.sSup_nonneg
    rintro _ ⟨ρ,τ,_,_,rfl⟩
    exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- Each directional BKM ratio is bounded by the fixed-reference coefficient. -/
theorem bkm_ratio_le_etaDAt_umegaki {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂)
    (σ : DensityMatrix d₁) (hσ : σ.mat.PosDef) (hNσ : (N.applyMat σ.mat).PosDef)
    (X : Matrix (Fin d₁) (Fin d₁) ℂ) (hX_H : X.IsHermitian) (hX_tr : X.trace = 0) (hX_ne : X ≠ 0) :
    petzPrimalNormSq bkmMean (N.applyMat σ.mat) hNσ (N.applyMat X) /
      petzPrimalNormSq bkmMean σ.mat hσ X ≤
    etaDAt umegakiRelEntropy N σ := by
  rcases posDef_add_small_smul hσ hX_H with ⟨δ₁, hδ₁, hpos₁⟩
  have hNX_H : (N.applyMat X).IsHermitian := applyMat_isHermitian N hX_H
  have hNX_tr : (N.applyMat X).trace = 0 := by rw [applyMat_trace N, hX_tr]
  rcases posDef_add_small_smul hNσ hNX_H with ⟨δ₂, hδ₂, hpos₂⟩
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hpos₁' : ∀ t, 0 ≤ t → t ≤ δ → (σ.mat + (t : ℂ) • X).PosDef :=
    fun t h0 h1 => hpos₁ t h0 (h1.trans (min_le_left _ _))
  have hpos₂' : ∀ t, 0 ≤ t → t ≤ δ → ((applyDensity N σ).mat + (t : ℂ) • N.applyMat X).PosDef :=
    fun t h0 h1 => hpos₂ t h0 (h1.trans (min_le_right _ _))
  have hlim_den := umegaki_bkm_local_limit σ hσ X hX_H hX_tr hδ hpos₁'
  have hlim_num := umegaki_bkm_local_limit (applyDensity N σ) hNσ (N.applyMat X) hNX_H hNX_tr hδ hpos₂'
  have hden_pos : 0 < petzPrimalNormSq bkmMean σ.mat hσ X :=
    petzPrimalNormSq_pos_of_ne_zero bkmMean hσ hX_ne
  have hlim_div := hlim_num.div hlim_den hden_pos.ne'
  refine le_of_tendsto hlim_div ?_
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t ≤ δ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with t h1 h2
    exact ⟨h1, h2.le⟩
  filter_upwards [hev] with t ⟨ht0, htδ⟩
  have ht_mem : 0 < t ∧ t ≤ δ := ⟨ht0, htδ⟩
  simp only [Pi.div_apply, ht_mem, and_self, ↓reduceDIte]
  let ρ_t : DensityMatrix d₁ := ⟨σ.mat + (t : ℂ) • X, (hpos₁' t ht0.le htδ).posSemidef, by
    rw [Matrix.trace_add, Matrix.trace_smul, σ.trace_one, hX_tr, smul_zero, add_zero]⟩
  have hNρ : applyDensity N ρ_t =
      ⟨(applyDensity N σ).mat + (t : ℂ) • N.applyMat X, (hpos₂' t ht0.le htδ).posSemidef, by
        rw [Matrix.trace_add, Matrix.trace_smul, (applyDensity N σ).trace_one, hNX_tr, smul_zero, add_zero]⟩ := by
    change DensityMatrix.mk _ _ _ = DensityMatrix.mk _ _ _
    simp only [DensityMatrix.mk.injEq]
    dsimp [applyDensity, ρ_t, QuantumChannel.applyMat]
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [← hNρ]
  have hρ_ne : ρ_t ≠ σ := by
    intro heq
    have hmat : σ.mat + (t : ℂ) • X = σ.mat := congrArg DensityMatrix.mat heq
    have htX : (t : ℂ) • X = 0 := by
      have := congrArg (fun M => M - σ.mat) hmat
      simpa using this
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    exact hX_ne ((smul_eq_zero.mp htX).resolve_left ht_ne)
  have hD_pos : 0 < umegakiRelEntropy.D ρ_t σ := by
    refine pos_iff_ne_zero.mpr fun h0 => hρ_ne ((umegakiRelEntropy.eq_zero_iff ρ_t σ).mp h0)
  have hD_fin : umegakiRelEntropy.D ρ_t σ < ⊤ := by
    change umegakiD ρ_t σ < ⊤
    rw [umegakiD_eq_ofReal_umegakiPosDef ρ_t σ (hpos₁' t ht0.le htδ) hσ]
    exact ENNReal.ofReal_lt_top
  have hcancel : (2 * (umegakiRelEntropy.D (applyDensity N ρ_t) (applyDensity N σ)).toReal / t ^ 2) /
      (2 * (umegakiRelEntropy.D ρ_t σ).toReal / t ^ 2) =
      (umegakiRelEntropy.D (applyDensity N ρ_t) (applyDensity N σ)).toReal /
      (umegakiRelEntropy.D ρ_t σ).toReal := by
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0.ne'
    have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
    field_simp [ht2, h2]
  rw [hcancel]
  exact le_csSup (ratiosAt_bddAbove umegakiRelEntropy N σ) ⟨ρ_t, hD_pos, hD_fin, rfl⟩

/-- **Local-to-Global BKM–Umegaki Domination (`bkm_ratio_le_etaD_umegaki`):**
for any channel `N`, positive-definite `σ : DensityMatrix d₁` with `(N.applyMat σ.mat).PosDef`,
and Hermitian traceless `X ≠ 0`, `‖N(X)‖²_{BKM, N(σ)} / ‖X‖²_{BKM, σ} ≤ η_D(N)`. -/
theorem bkm_ratio_le_etaD_umegaki {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂)
    (σ : DensityMatrix d₁) (hσ : σ.mat.PosDef) (hNσ : (N.applyMat σ.mat).PosDef)
    (X : Matrix (Fin d₁) (Fin d₁) ℂ) (hX_H : X.IsHermitian) (hX_tr : X.trace = 0) (hX_ne : X ≠ 0) :
    petzPrimalNormSq bkmMean (N.applyMat σ.mat) hNσ (N.applyMat X) /
      petzPrimalNormSq bkmMean σ.mat hσ X ≤
    etaD umegakiRelEntropy N := by
  exact (bkm_ratio_le_etaDAt_umegaki N σ hσ hNσ X hX_H hX_tr hX_ne).trans
    (etaDAt_le_etaD _ _ _)

/-- **Unconditional Local-to-Global BKM–Umegaki Inequality (`etaChiSq_bkm_le_etaD_umegaki`):**
`η_{χ²_BKM}(N, σ) ≤ η_D(N)` for every channel `N` and positive-definite `σ` with `N(σ) > 0`. -/
theorem etaChiSq_bkm_le_etaD_umegaki {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂)
    (σ : DensityMatrix d₁) (hσ : σ.mat.PosDef) (hNσ : (N.applyMat σ.mat).PosDef)
    (hne : { r : ℝ | ∃ X : Matrix (Fin d₁) (Fin d₁) ℂ,
      X.IsHermitian ∧ X.trace = 0 ∧ X ≠ 0 ∧
      r = petzPrimalNormSq bkmMean (N.applyMat σ.mat) hNσ (N.applyMat X) /
          petzPrimalNormSq bkmMean σ.mat hσ X }.Nonempty) :
    etaChiSq bkmMean N σ.mat hσ hNσ ≤ etaD umegakiRelEntropy N := by
  refine csSup_le hne ?_
  rintro r ⟨X, hXH, hXtr, hXne, rfl⟩
  exact bkm_ratio_le_etaD_umegaki N σ hσ hNσ X hXH hXtr hXne

/-- **Commuting Local-to-Global BKM–Umegaki Domination (`commuting_bkm_ratio_le_commutingEtaD_umegaki`):**
if Hermitian traceless `X ≠ 0` commutes with `σ.mat`, then
`‖N(X)‖²_{BKM, N(σ)} / ‖X‖²_{BKM, σ} ≤ c(N)`. -/
theorem commuting_bkm_ratio_le_commutingEtaD_umegaki {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂)
    (σ : DensityMatrix d₁) (hσ : σ.mat.PosDef) (hNσ : (N.applyMat σ.mat).PosDef)
    (X : Matrix (Fin d₁) (Fin d₁) ℂ) (hX_H : X.IsHermitian) (hX_tr : X.trace = 0) (hX_ne : X ≠ 0)
    (hcomm : X * σ.mat = σ.mat * X) :
    petzPrimalNormSq bkmMean (N.applyMat σ.mat) hNσ (N.applyMat X) /
      petzPrimalNormSq bkmMean σ.mat hσ X ≤
    commutingEtaD umegakiRelEntropy N := by
  rcases posDef_add_small_smul hσ hX_H with ⟨δ₁, hδ₁, hpos₁⟩
  have hNX_H : (N.applyMat X).IsHermitian := applyMat_isHermitian N hX_H
  have hNX_tr : (N.applyMat X).trace = 0 := by rw [applyMat_trace N, hX_tr]
  rcases posDef_add_small_smul hNσ hNX_H with ⟨δ₂, hδ₂, hpos₂⟩
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hpos₁' : ∀ t, 0 ≤ t → t ≤ δ → (σ.mat + (t : ℂ) • X).PosDef :=
    fun t h0 h1 => hpos₁ t h0 (h1.trans (min_le_left _ _))
  have hpos₂' : ∀ t, 0 ≤ t → t ≤ δ → ((applyDensity N σ).mat + (t : ℂ) • N.applyMat X).PosDef :=
    fun t h0 h1 => hpos₂ t h0 (h1.trans (min_le_right _ _))
  have hlim_den := umegaki_bkm_local_limit σ hσ X hX_H hX_tr hδ hpos₁'
  have hlim_num := umegaki_bkm_local_limit (applyDensity N σ) hNσ (N.applyMat X) hNX_H hNX_tr hδ hpos₂'
  have hden_pos : 0 < petzPrimalNormSq bkmMean σ.mat hσ X :=
    petzPrimalNormSq_pos_of_ne_zero bkmMean hσ hX_ne
  have hlim_div := hlim_num.div hlim_den hden_pos.ne'
  refine le_of_tendsto hlim_div ?_
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t ≤ δ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with t h1 h2
    exact ⟨h1, h2.le⟩
  filter_upwards [hev] with t ⟨ht0, htδ⟩
  have ht_mem : 0 < t ∧ t ≤ δ := ⟨ht0, htδ⟩
  simp only [Pi.div_apply, ht_mem, and_self, ↓reduceDIte]
  let ρ_t : DensityMatrix d₁ := ⟨σ.mat + (t : ℂ) • X, (hpos₁' t ht0.le htδ).posSemidef, by
    rw [Matrix.trace_add, Matrix.trace_smul, σ.trace_one, hX_tr, smul_zero, add_zero]⟩
  have hNρ : applyDensity N ρ_t =
      ⟨(applyDensity N σ).mat + (t : ℂ) • N.applyMat X, (hpos₂' t ht0.le htδ).posSemidef, by
        rw [Matrix.trace_add, Matrix.trace_smul, (applyDensity N σ).trace_one, hNX_tr, smul_zero, add_zero]⟩ := by
    change DensityMatrix.mk _ _ _ = DensityMatrix.mk _ _ _
    simp only [DensityMatrix.mk.injEq]
    dsimp [applyDensity, ρ_t, QuantumChannel.applyMat]
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [← hNρ]
  have hρ_ne : ρ_t ≠ σ := by
    intro heq
    have hmat : σ.mat + (t : ℂ) • X = σ.mat := congrArg DensityMatrix.mat heq
    have htX : (t : ℂ) • X = 0 := by
      have := congrArg (fun M => M - σ.mat) hmat
      simpa using this
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    exact hX_ne ((smul_eq_zero.mp htX).resolve_left ht_ne)
  have hD_pos : 0 < umegakiRelEntropy.D ρ_t σ :=
    pos_iff_ne_zero.mpr fun h0 => hρ_ne ((umegakiRelEntropy.eq_zero_iff ρ_t σ).mp h0)
  have hD_fin : umegakiRelEntropy.D ρ_t σ < ⊤ := by
    change umegakiD ρ_t σ < ⊤
    rw [umegakiD_eq_ofReal_umegakiPosDef ρ_t σ (hpos₁' t ht0.le htδ) hσ]
    exact ENNReal.ofReal_lt_top
  have hcomm_t : ρ_t.mat * σ.mat = σ.mat * ρ_t.mat := by
    dsimp only [ρ_t]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hcomm]
  have hcancel : (2 * (umegakiRelEntropy.D (applyDensity N ρ_t) (applyDensity N σ)).toReal / t ^ 2) /
      (2 * (umegakiRelEntropy.D ρ_t σ).toReal / t ^ 2) =
      (umegakiRelEntropy.D (applyDensity N ρ_t) (applyDensity N σ)).toReal /
      (umegakiRelEntropy.D ρ_t σ).toReal := by
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0.ne'
    have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
    field_simp [ht2, h2]
  rw [hcancel]
  have hbdd : BddAbove { r : ℝ | ∃ ρ σ : DensityMatrix d₁,
      ρ.mat * σ.mat = σ.mat * ρ.mat ∧
      0 < umegakiRelEntropy.D ρ σ ∧ umegakiRelEntropy.D ρ σ < ⊤ ∧
      r = (umegakiRelEntropy.D (applyDensity N ρ) (applyDensity N σ)).toReal /
          (umegakiRelEntropy.D ρ σ).toReal } := by
    refine ⟨1, ?_⟩
    rintro r ⟨ρ, σ', _, hpos, hfin, rfl⟩
    exact etaD_ratio_le_one umegakiRelEntropy N ρ σ' hpos hfin
  exact le_csSup hbdd ⟨ρ_t, σ, hcomm_t, hD_pos, hD_fin, rfl⟩

/-! ### 3. Concrete Theorem 3 & Corollary 1: Unconditional Petz `χ²_κ`-Tensorization -/

theorem halfTracial_tensorization_sld {d₁ d₁' d₂ d₂' : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (N₁ : QuantumChannel d₁ d₁') (N₂ : QuantumChannel d₂ d₂')
    (σ₂ : Matrix (Fin d₂) (Fin d₂) ℂ) (hσ₂ : σ₂.PosDef) (hσ₂_tr : σ₂.trace = 1)
    (hN₁ : (N₁.applyMat (maxMixedMat d₁)).PosDef) (hN₂ : (N₂.applyMat σ₂).PosDef) :
    etaChiSq sldMean (channelTensor N₁ N₂) (kronMat (maxMixedMat d₁) σ₂)
      (kronMat_posDef (maxMixedMat_posDef (by omega)) hσ₂)
      (by rw [channelTensor_applyMat_kron]; exact kronMat_posDef hN₁ hN₂) =
    max (etaChiSq sldMean N₁ (maxMixedMat d₁) (maxMixedMat_posDef (by omega)) hN₁)
        (etaChiSq sldMean N₂ σ₂ hσ₂ hN₂) :=
  halfTracial_tensorization sldMonotoneMean hd₁ hd₂ N₁ N₂ σ₂ hσ₂ hσ₂_tr hN₁ hN₂

theorem halfTracial_tensorization_bkm {d₁ d₁' d₂ d₂' : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (N₁ : QuantumChannel d₁ d₁') (N₂ : QuantumChannel d₂ d₂')
    (σ₂ : Matrix (Fin d₂) (Fin d₂) ℂ) (hσ₂ : σ₂.PosDef) (hσ₂_tr : σ₂.trace = 1)
    (hN₁ : (N₁.applyMat (maxMixedMat d₁)).PosDef) (hN₂ : (N₂.applyMat σ₂).PosDef) :
    etaChiSq bkmMean (channelTensor N₁ N₂) (kronMat (maxMixedMat d₁) σ₂)
      (kronMat_posDef (maxMixedMat_posDef (by omega)) hσ₂)
      (by rw [channelTensor_applyMat_kron]; exact kronMat_posDef hN₁ hN₂) =
    max (etaChiSq bkmMean N₁ (maxMixedMat d₁) (maxMixedMat_posDef (by omega)) hN₁)
        (etaChiSq bkmMean N₂ σ₂ hσ₂ hN₂) :=
  halfTracial_tensorization bkmMonotoneMean hd₁ hd₂ N₁ N₂ σ₂ hσ₂ hσ₂_tr hN₁ hN₂

theorem outputTracial_tensorization_sld {d₁ d₁' d₂ d₂' : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₁' : 0 < d₁') (hd₂ : 1 ≤ d₂)
    (N₁ : QuantumChannel d₁ d₁') (N₂ : QuantumChannel d₂ d₂')
    (σ₁ : Matrix (Fin d₁) (Fin d₁) ℂ) (σ₂ : Matrix (Fin d₂) (Fin d₂) ℂ)
    (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef) (hσ₁_tr : σ₁.trace = 1) (hσ₂_tr : σ₂.trace = 1)
    (hN₁_flat : N₁.applyMat σ₁ = maxMixedMat d₁') (hN₂ : (N₂.applyMat σ₂).PosDef) :
    etaChiSq sldMean (channelTensor N₁ N₂) (kronMat σ₁ σ₂)
      (kronMat_posDef hσ₁ hσ₂)
      (by rw [channelTensor_applyMat_kron, hN₁_flat]; exact kronMat_posDef (maxMixedMat_posDef hd₁') hN₂) =
    max (etaChiSq sldMean N₁ σ₁ hσ₁ (by rw [hN₁_flat]; exact maxMixedMat_posDef hd₁'))
        (etaChiSq sldMean N₂ σ₂ hσ₂ hN₂) :=
  outputTracial_tensorization sldMonotoneMean hd₁ hd₁' hd₂ N₁ N₂ σ₁ σ₂ hσ₁ hσ₂ hσ₁_tr hσ₂_tr hN₁_flat hN₂

theorem outputTracial_tensorization_bkm {d₁ d₁' d₂ d₂' : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₁' : 0 < d₁') (hd₂ : 1 ≤ d₂)
    (N₁ : QuantumChannel d₁ d₁') (N₂ : QuantumChannel d₂ d₂')
    (σ₁ : Matrix (Fin d₁) (Fin d₁) ℂ) (σ₂ : Matrix (Fin d₂) (Fin d₂) ℂ)
    (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef) (hσ₁_tr : σ₁.trace = 1) (hσ₂_tr : σ₂.trace = 1)
    (hN₁_flat : N₁.applyMat σ₁ = maxMixedMat d₁') (hN₂ : (N₂.applyMat σ₂).PosDef) :
    etaChiSq bkmMean (channelTensor N₁ N₂) (kronMat σ₁ σ₂)
      (kronMat_posDef hσ₁ hσ₂)
      (by rw [channelTensor_applyMat_kron, hN₁_flat]; exact kronMat_posDef (maxMixedMat_posDef hd₁') hN₂) =
    max (etaChiSq bkmMean N₁ σ₁ hσ₁ (by rw [hN₁_flat]; exact maxMixedMat_posDef hd₁'))
        (etaChiSq bkmMean N₂ σ₂ hσ₂ hN₂) :=
  outputTracial_tensorization bkmMonotoneMean hd₁ hd₁' hd₂ N₁ N₂ σ₁ σ₂ hσ₁ hσ₂ hσ₁_tr hσ₂_tr hN₁_flat hN₂

theorem nonflat_necessary_for_violation_sld {d₁ d₁' d₂ d₂' : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₁' : 0 < d₁') (hd₂ : 1 ≤ d₂) (hd₂' : 0 < d₂')
    (N₁ : QuantumChannel d₁ d₁') (N₂ : QuantumChannel d₂ d₂')
    (σ₁ : Matrix (Fin d₁) (Fin d₁) ℂ) (σ₂ : Matrix (Fin d₂) (Fin d₂) ℂ)
    (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef) (hσ₁_tr : σ₁.trace = 1) (hσ₂_tr : σ₂.trace = 1)
    (hN₁ : (N₁.applyMat σ₁).PosDef) (hN₂ : (N₂.applyMat σ₂).PosDef)
    (hviol : max (etaChiSq sldMean N₁ σ₁ hσ₁ hN₁) (etaChiSq sldMean N₂ σ₂ hσ₂ hN₂) <
      etaChiSq sldMean (channelTensor N₁ N₂) (kronMat σ₁ σ₂)
        (kronMat_posDef hσ₁ hσ₂)
        (by rw [channelTensor_applyMat_kron]; exact kronMat_posDef hN₁ hN₂)) :
    σ₁ ≠ maxMixedMat d₁ ∧ σ₂ ≠ maxMixedMat d₂ ∧
    N₁.applyMat σ₁ ≠ maxMixedMat d₁' ∧ N₂.applyMat σ₂ ≠ maxMixedMat d₂' :=
  nonflat_necessary_for_violation sldMonotoneMean hd₁ hd₁' hd₂ hd₂'
    N₁ N₂ σ₁ σ₂ hσ₁ hσ₂ hσ₁_tr hσ₂_tr hN₁ hN₂ hviol

theorem nonflat_necessary_for_violation_bkm {d₁ d₁' d₂ d₂' : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₁' : 0 < d₁') (hd₂ : 1 ≤ d₂) (hd₂' : 0 < d₂')
    (N₁ : QuantumChannel d₁ d₁') (N₂ : QuantumChannel d₂ d₂')
    (σ₁ : Matrix (Fin d₁) (Fin d₁) ℂ) (σ₂ : Matrix (Fin d₂) (Fin d₂) ℂ)
    (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef) (hσ₁_tr : σ₁.trace = 1) (hσ₂_tr : σ₂.trace = 1)
    (hN₁ : (N₁.applyMat σ₁).PosDef) (hN₂ : (N₂.applyMat σ₂).PosDef)
    (hviol : max (etaChiSq bkmMean N₁ σ₁ hσ₁ hN₁) (etaChiSq bkmMean N₂ σ₂ hσ₂ hN₂) <
      etaChiSq bkmMean (channelTensor N₁ N₂) (kronMat σ₁ σ₂)
        (kronMat_posDef hσ₁ hσ₂)
        (by rw [channelTensor_applyMat_kron]; exact kronMat_posDef hN₁ hN₂)) :
    σ₁ ≠ maxMixedMat d₁ ∧ σ₂ ≠ maxMixedMat d₂ ∧
    N₁.applyMat σ₁ ≠ maxMixedMat d₁' ∧ N₂.applyMat σ₂ ≠ maxMixedMat d₂' :=
  nonflat_necessary_for_violation bkmMonotoneMean hd₁ hd₁' hd₂ hd₂'
    N₁ N₂ σ₁ σ₂ hσ₁ hσ₂ hσ₁_tr hσ₂_tr hN₁ hN₂ hviol

end

end InfoTheory.PaperProofs.QuantumSdpiProductBoundaries
