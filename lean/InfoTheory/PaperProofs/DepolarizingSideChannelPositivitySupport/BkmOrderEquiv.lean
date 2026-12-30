import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.BkmOrder

/-!
# Module 1b: Exact Relative-Entropy BKM Integral Identity and Lemma 1 (`lem:bkm-equiv`)

Completes Module 1 of `depolarizing-side-channel-positivity`:
1. Exact integral identity (`relEntNat_eq_bkm_integral`, Eq. (8)):
   `D(ρ ‖ σ) = ∫_{0}^{1} (1 - t) J_BKM(ρ - σ ‖ (1 - t)σ + tρ) dt` for faithful states `ρ, σ`.
2. **Lemma 1 (`lem_bkm_equiv`)**: Equivalence of Holevo (`IsLessNoisy`), relative-entropy
   (`IsRelEntDominated`), and BKM (`IsBkmDominated`) channel orders on finite-dimensional spaces.
-/

open scoped BigOperators Matrix ComplexOrder
open Filter Topology MeasureTheory intervalIntegral

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open InfoTheory
open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds

noncomputable section

section MatrixLogResolvent

variable {I : Type*} [Fintype I] [DecidableEq I]

lemma unitary_row_normSq_sum {U : Matrix I I ℂ} (hUU' : U * Uᴴ = 1) (r : I) :
    ∑ k : I, ‖U r k‖ ^ 2 = 1 := by
  have h1 := congrFun (congrFun hUU' r) r
  have h2 : (∑ k : I, U r k * star (U r k)).re = 1 := by
    have := congrArg Complex.re h1
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
  rw [← h2, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma unitary_mulVec_normSq {U : Matrix I I ℂ} (hUU' : U * Uᴴ = 1) (v : I → ℂ) :
    star (Uᴴ.mulVec v) ⬝ᵥ Uᴴ.mulVec v = star v ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec]
  congr 1
  ext i
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply,
    Matrix.conjTranspose_apply, star_sum, star_mul', star_star, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc ∑ j : I, ∑ k : I, U j k * star (v j) * star (U i k)
      = ∑ j : I, star (v j) * (∑ k : I, U j k * star (U i k)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ j : I, star (v j) * (if j = i then 1 else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have h := congrFun (congrFun hUU' j) i
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
          congrArg (star (v j) * ·) h
    _ = star (v i) := by simp

lemma matLog_eq_smul_matLogNat (M : Matrix I I ℂ) :
    matLog M = (((Real.log 2)⁻¹ : ℝ) : ℂ) • matLogNat M := by
  unfold matLog matLogNat matFunc
  split_ifs with hM
  · rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 1; congr 1
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
      split_ifs with hpos
      · simp only [log2, div_eq_inv_mul, Complex.ofReal_mul]
      · simp
    · simp [hij]
  · simp

lemma relEntNat_eq_trace_log {ρ σ : Matrix I I ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hsupp : suppIncluded ρ σ) :
    relEntNat ρ σ = (ρ * (matLogNat ρ - matLogNat σ)).trace.re := by
  rw [relEntNat, qRelEnt_eq_trace_log hρ hσ hsupp, matLog_eq_smul_matLogNat ρ,
    matLog_eq_smul_matLogNat σ, ← smul_sub, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, Complex.re_ofReal_mul, ← mul_assoc,
    mul_inv_cancel₀ (Real.log_pos one_lt_two).ne', one_mul]

lemma posResolvent_sub_eq {A B : Matrix I I ℂ} (hA : IsStrictlyPos A) (hB : IsStrictlyPos B)
    {s : ℝ} (hs : 0 ≤ s) :
    posResolvent B s - posResolvent A s = posResolvent B s * (A - B) * posResolvent A s := by
  have hAB : (A + (s : ℂ) • 1) - (B + (s : ℂ) • 1) = A - B := by abel
  calc posResolvent B s - posResolvent A s
      = posResolvent B s * ((A + (s : ℂ) • 1) * posResolvent A s) -
          (posResolvent B s * (B + (s : ℂ) • 1)) * posResolvent A s := by
          rw [posResolvent_mul_right hA hs, posResolvent_mul_left hB hs, Matrix.mul_one, Matrix.one_mul]
    _ = posResolvent B s * (A + (s : ℂ) • 1) * posResolvent A s -
          posResolvent B s * (B + (s : ℂ) • 1) * posResolvent A s := by
          rw [← Matrix.mul_assoc (posResolvent B s)]
    _ = posResolvent B s * ((A + (s : ℂ) • 1) - (B + (s : ℂ) • 1)) * posResolvent A s := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
    _ = posResolvent B s * (A - B) * posResolvent A s := by rw [hAB]

lemma posResolvent_entry_norm_le {A : Matrix I I ℂ} (hA : IsStrictlyPos A)
    {c : ℝ} (hc : 0 < c) (heig : ∀ k : I, c ≤ hA.isHermitian.eigenvalues k)
    {s : ℝ} (hs : 0 ≤ s) (i j : I) :
    ‖posResolvent A s i j‖ ≤ (c + s)⁻¹ := by
  have hAH := hA.isHermitian
  have hres : posResolvent A s =
      (hAH.eigenvectorUnitary : Matrix I I ℂ) *
        Matrix.diagonal (fun k => (((hAH.eigenvalues k + s)⁻¹ : ℝ) : ℂ)) *
        (hAH.eigenvectorUnitary : Matrix I I ℂ)ᴴ :=
    matFunc_eq_of_isHermitian _ hAH
  have hUU' := eigenvectorUnitary_mul_right hAH
  generalize (hAH.eigenvectorUnitary : Matrix I I ℂ) = U at hres hUU'
  have hentry : posResolvent A s i j =
      ∑ k : I, U i k * (((hAH.eigenvalues k + s)⁻¹ : ℝ) : ℂ) * star (U j k) := by
    rw [hres]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hentry]
  calc ‖∑ k : I, U i k * (((hAH.eigenvalues k + s)⁻¹ : ℝ) : ℂ) * star (U j k)‖
      ≤ ∑ k : I, ‖U i k * (((hAH.eigenvalues k + s)⁻¹ : ℝ) : ℂ) * star (U j k)‖ := norm_sum_le _ _
    _ ≤ ∑ k : I, (c + s)⁻¹ * ((‖U i k‖ ^ 2 + ‖U j k‖ ^ 2) / 2) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_mul, norm_mul, norm_star, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [heig k]))]
        have hinv : (hAH.eigenvalues k + s)⁻¹ ≤ (c + s)⁻¹ :=
          inv_anti₀ (by linarith) (by linarith [heig k])
        have hamgm : ‖U i k‖ * ‖U j k‖ ≤ (‖U i k‖ ^ 2 + ‖U j k‖ ^ 2) / 2 := by
          nlinarith [sq_nonneg (‖U i k‖ - ‖U j k‖)]
        calc ‖U i k‖ * (hAH.eigenvalues k + s)⁻¹ * ‖U j k‖
            = (hAH.eigenvalues k + s)⁻¹ * (‖U i k‖ * ‖U j k‖) := by ring
          _ ≤ (c + s)⁻¹ * ((‖U i k‖ ^ 2 + ‖U j k‖ ^ 2) / 2) :=
              mul_le_mul hinv hamgm (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (inv_nonneg.mpr (by linarith))
    _ = (c + s)⁻¹ * ((∑ k : I, ‖U i k‖ ^ 2 + ∑ k : I, ‖U j k‖ ^ 2) / 2) := by
        rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
    _ = (c + s)⁻¹ := by rw [unitary_row_normSq_sum hUU' i, unitary_row_normSq_sum hUU' j]; ring

lemma integrableOn_Ioi_finset_sum_complex {α : Type*} (s : Finset α) (f : α → ℝ → ℂ)
    (hf : ∀ a ∈ s, IntegrableOn (f a) (Set.Ioi 0) volume) :
    IntegrableOn (fun t => ∑ a ∈ s, f a t) (Set.Ioi 0) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun t => ∑ b ∈ insert a s, f b t) = fun t => f a t + ∑ b ∈ s, f b t := by
      ext t; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

lemma integral_Ioi_finset_sum_complex {α : Type*} (s : Finset α) (f : α → ℝ → ℂ)
    (hf : ∀ a ∈ s, IntegrableOn (f a) (Set.Ioi 0) volume) :
    ∫ t in Set.Ioi (0 : ℝ), ∑ a ∈ s, f a t = ∑ a ∈ s, ∫ t in Set.Ioi (0 : ℝ), f a t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun t => ∑ b ∈ insert a s, f b t) = fun t => f a t + ∑ b ∈ s, f b t := by
      ext t; exact Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha,
      MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
        (integrableOn_Ioi_finset_sum_complex s f fun b hb => hf b (Finset.mem_insert_of_mem hb)),
      ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))]

private lemma trace_mul_unitary_diag_sub {UA UB M : Matrix I I ℂ}
    (hUA_r : UA * UAᴴ = 1) (hUB_r : UB * UBᴴ = 1) (f g : I → ℂ) :
    (M * (UA * Matrix.diagonal f * UAᴴ - UB * Matrix.diagonal g * UBᴴ)).trace =
      ∑ j : I, ∑ i : I, ((UBᴴ * M * UA) j i * (UAᴴ * UB) i j) * (f i - g j) := by
  have h1 : UA * Matrix.diagonal f * UAᴴ - UB * Matrix.diagonal g * UBᴴ =
      UA * (Matrix.diagonal f * (UAᴴ * UB) - (UAᴴ * UB) * Matrix.diagonal g) * UBᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · calc UA * Matrix.diagonal f * UAᴴ
          = UA * Matrix.diagonal f * UAᴴ * (UB * UBᴴ) := by rw [hUB_r, Matrix.mul_one]
        _ = UA * (Matrix.diagonal f * (UAᴴ * UB)) * UBᴴ := by simp only [Matrix.mul_assoc]
    · calc UB * Matrix.diagonal g * UBᴴ
          = (UA * UAᴴ) * UB * Matrix.diagonal g * UBᴴ := by rw [hUA_r, Matrix.one_mul]
        _ = UA * ((UAᴴ * UB) * Matrix.diagonal g) * UBᴴ := by simp only [Matrix.mul_assoc]
  rw [h1]
  have hcyc : (M * (UA * (Matrix.diagonal f * (UAᴴ * UB) - (UAᴴ * UB) * Matrix.diagonal g) * UBᴴ)).trace =
      ((UBᴴ * M * UA) * (Matrix.diagonal f * (UAᴴ * UB) - (UAᴴ * UB) * Matrix.diagonal g)).trace := by
    have ha : M * (UA * (Matrix.diagonal f * (UAᴴ * UB) - (UAᴴ * UB) * Matrix.diagonal g) * UBᴴ) =
        (M * UA * (Matrix.diagonal f * (UAᴴ * UB) - (UAᴴ * UB) * Matrix.diagonal g)) * UBᴴ := by
      simp only [Matrix.mul_assoc]
    rw [ha, Matrix.trace_mul_comm]
    congr 1; simp only [Matrix.mul_assoc]
  rw [hcyc]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.sub_apply, Matrix.diagonal_apply,
    mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

lemma matLogNat_sub_trace_eq_integral {A B : Matrix I I ℂ}
    (hA : IsStrictlyPos A) (hB : IsStrictlyPos B) (M : Matrix I I ℂ) :
    (M * (matLogNat A - matLogNat B)).trace =
      ∫ s in Set.Ioi (0 : ℝ), (M * (posResolvent B s - posResolvent A s)).trace := by
  have hAH := hA.isHermitian
  have hBH := hB.isHermitian
  have hUA_r := eigenvectorUnitary_mul_right hAH
  have hUB_r := eigenvectorUnitary_mul_right hBH
  have htr_res : ∀ s : ℝ,
      (M * (posResolvent B s - posResolvent A s)).trace =
        ∑ j : I, ∑ i : I,
          (((hBH.eigenvectorUnitary : Matrix I I ℂ)ᴴ * M * (hAH.eigenvectorUnitary : Matrix I I ℂ)) j i *
           ((hAH.eigenvectorUnitary : Matrix I I ℂ)ᴴ * (hBH.eigenvectorUnitary : Matrix I I ℂ)) i j) *
          ((((hBH.eigenvalues j + s)⁻¹ - (hAH.eigenvalues i + s)⁻¹ : ℝ) : ℂ)) := by
    intro s
    have hneg : M * (posResolvent B s - posResolvent A s) =
        -(M * (posResolvent A s - posResolvent B s)) := by
      rw [Matrix.mul_sub, Matrix.mul_sub, neg_sub]
    rw [hneg, Matrix.trace_neg, posResolvent, posResolvent,
      matFunc_eq_of_isHermitian _ hAH, matFunc_eq_of_isHermitian _ hBH,
      trace_mul_unitary_diag_sub hUA_r hUB_r]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_sub]; ring
  have htr_log :
      (M * (matLogNat A - matLogNat B)).trace =
        ∑ j : I, ∑ i : I,
          (((hBH.eigenvectorUnitary : Matrix I I ℂ)ᴴ * M * (hAH.eigenvectorUnitary : Matrix I I ℂ)) j i *
           ((hAH.eigenvectorUnitary : Matrix I I ℂ)ᴴ * (hBH.eigenvectorUnitary : Matrix I I ℂ)) i j) *
          (((Real.log (hAH.eigenvalues i) - Real.log (hBH.eigenvalues j) : ℝ) : ℂ)) := by
    have hDA : Matrix.diagonal (fun i => ((if 0 < hAH.eigenvalues i then Real.log (hAH.eigenvalues i) else 0 : ℝ) : ℂ)) =
        Matrix.diagonal (fun i => ((Real.log (hAH.eigenvalues i) : ℝ) : ℂ)) := by
      congr 1; ext i; simp [hA.eigenvalues_pos i]
    have hDB : Matrix.diagonal (fun j => ((if 0 < hBH.eigenvalues j then Real.log (hBH.eigenvalues j) else 0 : ℝ) : ℂ)) =
        Matrix.diagonal (fun j => ((Real.log (hBH.eigenvalues j) : ℝ) : ℂ)) := by
      congr 1; ext j; simp [hB.eigenvalues_pos j]
    rw [matLogNat, matLogNat, matFunc_eq_of_isHermitian _ hAH, matFunc_eq_of_isHermitian _ hBH,
      hDA, hDB, trace_mul_unitary_diag_sub hUA_r hUB_r]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
      rw [Complex.ofReal_sub]
  simp_rw [htr_res]
  rw [htr_log]
  have hint_ji : ∀ j i : I, IntegrableOn
      (fun s : ℝ =>
        (((hBH.eigenvectorUnitary : Matrix I I ℂ)ᴴ * M * (hAH.eigenvectorUnitary : Matrix I I ℂ)) j i *
         ((hAH.eigenvectorUnitary : Matrix I I ℂ)ᴴ * (hBH.eigenvectorUnitary : Matrix I I ℂ)) i j) *
        (((hBH.eigenvalues j + s)⁻¹ - (hAH.eigenvalues i + s)⁻¹ : ℝ) : ℂ))
      (Set.Ioi 0) volume := by
    intro j i
    have hreal : IntegrableOn (fun s : ℝ => (hBH.eigenvalues j + s)⁻¹ - (hAH.eigenvalues i + s)⁻¹)
        (Set.Ioi 0) volume := by
      have h1 := (integrableOn_Ioi_inv_mul (hA.eigenvalues_pos i) (hB.eigenvalues_pos j)).const_mul
        (hAH.eigenvalues i - hBH.eigenvalues j)
      refine IntegrableOn.congr_fun h1 (fun s hs => ?_) measurableSet_Ioi
      have ha : hAH.eigenvalues i + s ≠ 0 := by linarith [hA.eigenvalues_pos i, Set.mem_Ioi.mp hs]
      have hb : hBH.eigenvalues j + s ≠ 0 := by linarith [hB.eigenvalues_pos j, Set.mem_Ioi.mp hs]
      field_simp [ha, hb]; ring
    exact hreal.ofReal.const_mul _
  rw [integral_Ioi_finset_sum_complex Finset.univ _ (fun j _ =>
    integrableOn_Ioi_finset_sum_complex Finset.univ _ (fun i _ => hint_ji j i))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_Ioi_finset_sum_complex Finset.univ _ (fun i _ => hint_ji j i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MeasureTheory.integral_const_mul]
  congr 1
  rw [← integral_Ioi_sub_inv_eq_log_sub (hA.eigenvalues_pos i) (hB.eigenvalues_pos j)]
  exact (_root_.integral_ofReal (f := fun s : ℝ => (hBH.eigenvalues j + s)⁻¹ - (hAH.eigenvalues i + s)⁻¹)).symm

lemma isStrictlyPos_quad_lower_bound {A : Matrix I I ℂ} (hA : IsStrictlyPos A)
    {m : ℝ} (hm : ∀ k : I, m ≤ hA.isHermitian.eigenvalues k)
    (v : I → ℂ) (hv : (star v ⬝ᵥ v).re = 1) :
    m ≤ (star v ⬝ᵥ A.mulVec v).re := by
  have hAH := hA.isHermitian
  have hspec := spectral_decomp_mat hAH
  have hUU' := eigenvectorUnitary_mul_right hAH
  generalize (hAH.eigenvectorUnitary : Matrix I I ℂ) = U at hspec hUU'
  let w : I → ℂ := Uᴴ.mulVec v
  have hq : (star v ⬝ᵥ A.mulVec v).re = ∑ k : I, hAH.eigenvalues k * ‖w k‖ ^ 2 := by
    conv_lhs => rw [hspec]
    have h1 : star v ⬝ᵥ (U * Matrix.diagonal (fun k => (hAH.eigenvalues k : ℂ)) * Uᴴ).mulVec v =
        ∑ k : I, ((hAH.eigenvalues k * ‖w k‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      have hsw : star v ᵥ* U = star w := by
        ext k; simp only [w, Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply,
          Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsw]
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.ofReal_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.star_def, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj (w k)]; ring
    rw [h1]; simp only [Complex.re_sum, Complex.ofReal_re]
  have hw_norm : ∑ k : I, ‖w k‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re (unitary_mulVec_normSq hUU' v)
    rw [hv] at hre
    rw [← hre, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.star_apply, Complex.star_def]
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hq]
  calc m = ∑ k : I, m * ‖w k‖ ^ 2 := by rw [← Finset.mul_sum, hw_norm, mul_one]
    _ ≤ ∑ k : I, hAH.eigenvalues k * ‖w k‖ ^ 2 :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hm k) (sq_nonneg _)

/-- Adding a PSD matrix to a strictly positive matrix preserves strict positivity. -/
lemma isStrictlyPos_add_psd_left {A B : Matrix I I ℂ} (hA : A.PosSemidef) (hB : IsStrictlyPos B) :
    IsStrictlyPos (A + B) := by
  have hpsd : (A + B).PosSemidef := hA.add hB.posSemidef
  refine ⟨hpsd, fun j => ?_⟩
  have hH := hpsd.isHermitian
  let u : I → ℂ := fun i => (hH.eigenvectorUnitary : Matrix I I ℂ) i j
  have hu_norm : star u ⬝ᵥ u = 1 := eigenvec_norm_one hH j
  have hquad : (star u ⬝ᵥ (A + B).mulVec u).re = hH.eigenvalues j := by
    rw [eigenvec_mulVec hH j, dotProduct_smul, hu_norm, smul_eq_mul, mul_one, Complex.ofReal_re]
  have hB_pos : 0 < (star u ⬝ᵥ B.mulVec u).re := by
    have hS : (Finset.univ.image (fun k => hB.isHermitian.eigenvalues k)).Nonempty :=
      ⟨hB.isHermitian.eigenvalues j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
    let m := (Finset.univ.image (fun k => hB.isHermitian.eigenvalues k)).min' hS
    have hm_pos : 0 < m := by
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.min'_mem _ hS)
      dsimp only [m]; rw [← hk]; exact hB.eigenvalues_pos k
    exact lt_of_lt_of_le hm_pos (isStrictlyPos_quad_lower_bound hB
      (fun k => Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))) u
      (by rw [hu_norm, Complex.one_re]))
  change 0 < hH.eigenvalues j
  rw [← hquad, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
  have hAnn : 0 ≤ (star u ⬝ᵥ A.mulVec u).re := hA.re_dotProduct_nonneg u
  linarith

/-- Scaling a strictly positive matrix by a positive real preserves strict positivity. -/
lemma isStrictlyPos_smul {A : Matrix I I ℂ} (hA : IsStrictlyPos A) {c : ℝ} (hc : 0 < c) :
    IsStrictlyPos ((c : ℂ) • A) := by
  have hpsd : ((c : ℂ) • A).PosSemidef := hA.posSemidef.smul (Complex.zero_le_real.mpr hc.le)
  refine ⟨hpsd, fun j => ?_⟩
  have hH := hpsd.isHermitian
  let u : I → ℂ := fun i => (hH.eigenvectorUnitary : Matrix I I ℂ) i j
  have hu_norm : star u ⬝ᵥ u = 1 := eigenvec_norm_one hH j
  have hquad : (star u ⬝ᵥ ((c : ℂ) • A).mulVec u).re = hH.eigenvalues j := by
    rw [eigenvec_mulVec hH j, dotProduct_smul, hu_norm, smul_eq_mul, mul_one, Complex.ofReal_re]
  let S : Finset ℝ := Finset.univ.image (fun k => hA.isHermitian.eigenvalues k)
  have hS : S.Nonempty := ⟨hA.isHermitian.eigenvalues j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
  let m : ℝ := S.min' hS
  have hm_pos : 0 < m := by
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.min'_mem S hS)
    dsimp only [m]; rw [← hk]; exact hA.eigenvalues_pos k
  have hlb : m ≤ (star u ⬝ᵥ A.mulVec u).re := isStrictlyPos_quad_lower_bound hA
    (fun k => Finset.min'_le S _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))) u
    (by rw [hu_norm, Complex.one_re])
  change 0 < hH.eigenvalues j
  rw [← hquad, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  exact mul_pos hc (lt_of_lt_of_le hm_pos hlb)

lemma isStrictlyPos_segment_uniform [Nonempty I] {ρ σ : Matrix I I ℂ}
    (hρ : IsStrictlyPos ρ) (hσ : IsStrictlyPos σ) :
    ∃ (δ m : ℝ), 0 < δ ∧ 0 < m ∧
      ∀ t ∈ Set.Ioo (-δ) (1 + δ),
        ∃ hω : IsStrictlyPos (((1 - t : ℝ) : ℂ) • σ + (t : ℂ) • ρ),
          ∀ k : I, m ≤ hω.isHermitian.eigenvalues k := by
  let S : Finset ℝ := Finset.univ.image (fun k => min (hσ.isHermitian.eigenvalues k) (hρ.isHermitian.eigenvalues k))
  have hSne : S.Nonempty := Finset.univ_nonempty.image _
  let m₀ : ℝ := S.min' hSne
  have hm₀_pos : 0 < m₀ := by
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.min'_mem S hSne)
    dsimp only [m₀]; rw [← hk]
    exact lt_min (hσ.eigenvalues_pos k) (hρ.eigenvalues_pos k)
  have hm₀_le : ∀ k : I, m₀ ≤ hσ.isHermitian.eigenvalues k ∧ m₀ ≤ hρ.isHermitian.eigenvalues k := by
    intro k
    have hle : m₀ ≤ min (hσ.isHermitian.eigenvalues k) (hρ.isHermitian.eigenvalues k) :=
      Finset.min'_le S _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    exact ⟨le_trans hle (min_le_left _ _), le_trans hle (min_le_right _ _)⟩
  let Δ := ρ - σ
  let M : ℝ := (∑ i : I, ∑ j : I, ‖Δ i j‖) + 1
  have hM_pos : 0 < M := by
    have hnn : 0 ≤ ∑ i : I, ∑ j : I, ‖Δ i j‖ :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
    linarith
  refine ⟨m₀ / (2 * M), m₀ / 2, div_pos hm₀_pos (by linarith), half_pos hm₀_pos, ?_⟩
  intro t ht
  set ω := ((1 - t : ℝ) : ℂ) • σ + (t : ℂ) • ρ
  have hωH : ω.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, hσ.isHermitian.eq, hρ.isHermitian.eq]
    simp [ω]
  have hquad_lower : ∀ v : I → ℂ, (star v ⬝ᵥ v).re = 1 → m₀ / 2 ≤ (star v ⬝ᵥ ω.mulVec v).re := by
    intro v hv
    have hv_norm : ∀ i : I, ‖v i‖ ≤ 1 := by
      intro i
      have hsq : ‖v i‖ ^ 2 ≤ 1 := by
        rw [← hv]
        have hsum : (star v ⬝ᵥ v).re = ∑ k : I, ‖v k‖ ^ 2 := by
          simp only [dotProduct, Pi.star_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        rw [hsum]
        exact Finset.single_le_sum (fun k _ => sq_nonneg (‖v k‖)) (Finset.mem_univ i)
      nlinarith [norm_nonneg (v i)]
    have hΔ_bound : |(star v ⬝ᵥ Δ.mulVec v).re| ≤ M := by
      calc |(star v ⬝ᵥ Δ.mulVec v).re|
          ≤ ‖star v ⬝ᵥ Δ.mulVec v‖ := Complex.abs_re_le_norm _
        _ = ‖∑ i : I, ∑ j : I, star (v i) * Δ i j * v j‖ := by
            congr 1
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ ≤ ∑ i : I, ∑ j : I, ‖star (v i) * Δ i j * v j‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
        _ ≤ ∑ i : I, ∑ j : I, ‖Δ i j‖ := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [norm_mul, norm_mul, norm_star]
            have h1 : ‖v i‖ * ‖Δ i j‖ * ‖v j‖ ≤ 1 * ‖Δ i j‖ * 1 :=
              mul_le_mul (mul_le_mul (hv_norm i) le_rfl (norm_nonneg _) zero_le_one)
                (hv_norm j) (norm_nonneg _) (by positivity)
            linarith
        _ ≤ M := by linarith
    have hσ_lb : m₀ ≤ (star v ⬝ᵥ σ.mulVec v).re :=
      isStrictlyPos_quad_lower_bound hσ (fun k => (hm₀_le k).1) v hv
    have hρ_lb : m₀ ≤ (star v ⬝ᵥ ρ.mulVec v).re :=
      isStrictlyPos_quad_lower_bound hρ (fun k => (hm₀_le k).2) v hv
    let t₀ := max 0 (min 1 t)
    have ht₀0 : 0 ≤ t₀ := le_max_left _ _
    have ht₀1 : t₀ ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have htdiff : |t - t₀| < m₀ / (2 * M) := by
      rcases le_total t 0 with hle0 | hge0
      · have : t₀ = 0 := by dsimp [t₀]; rw [min_eq_right (by linarith), max_eq_left hle0]
        rw [this, sub_zero, abs_of_nonpos hle0]; linarith [ht.1]
      · rcases le_total t 1 with hle1 | hge1
        · have : t₀ = t := by dsimp [t₀]; rw [min_eq_right hle1, max_eq_right hge0]
          rw [this, sub_self, abs_zero]; exact div_pos hm₀_pos (by linarith)
        · have : t₀ = 1 := by dsimp [t₀]; rw [min_eq_left hge1, max_eq_right zero_le_one]
          rw [this, abs_of_nonneg (by linarith)]; linarith [ht.2]
    have hsplit : (star v ⬝ᵥ ω.mulVec v).re =
        (1 - t₀) * (star v ⬝ᵥ σ.mulVec v).re + t₀ * (star v ⬝ᵥ ρ.mulVec v).re +
          (t - t₀) * (star v ⬝ᵥ Δ.mulVec v).re := by
      have hωeq : ω = ((1 - t₀ : ℝ) : ℂ) • σ + (t₀ : ℂ) • ρ + ((t - t₀ : ℝ) : ℂ) • Δ := by
        dsimp only [ω, Δ]
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Complex.ofReal_sub, Complex.ofReal_one]
        ring
      rw [hωeq, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_add,
        dotProduct_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul]
    rw [hsplit]
    have hbase : m₀ ≤ (1 - t₀) * (star v ⬝ᵥ σ.mulVec v).re + t₀ * (star v ⬝ᵥ ρ.mulVec v).re := by
      nlinarith
    have herr : |(t - t₀) * (star v ⬝ᵥ Δ.mulVec v).re| ≤ m₀ / 2 := by
      rw [abs_mul]
      calc |t - t₀| * |(star v ⬝ᵥ Δ.mulVec v).re|
          ≤ (m₀ / (2 * M)) * M := mul_le_mul htdiff.le hΔ_bound (abs_nonneg _) (div_pos hm₀_pos (by linarith)).le
        _ = m₀ / 2 := by field_simp [hM_pos.ne']
    linarith [(abs_le.mp herr).1]
  have heig_ge : ∀ k : I, m₀ / 2 ≤ hωH.eigenvalues k := by
    intro k
    let v : I → ℂ := fun i => (hωH.eigenvectorUnitary : Matrix I I ℂ) i k
    have hv_norm : star v ⬝ᵥ v = 1 := eigenvec_norm_one hωH k
    have hre : (star v ⬝ᵥ ω.mulVec v).re = hωH.eigenvalues k := by
      rw [eigenvec_mulVec hωH k, dotProduct_smul, hv_norm, smul_eq_mul, mul_one, Complex.ofReal_re]
    rw [← hre]
    exact hquad_lower v (by rw [hv_norm, Complex.one_re])
  have hωpsd : ω.PosSemidef := hωH.posSemidef_iff_eigenvalues_nonneg.mpr
    (fun k => le_trans (half_pos hm₀_pos).le (heig_ge k))
  exact ⟨⟨hωpsd, fun k => lt_of_lt_of_le (half_pos hm₀_pos) (heig_ge k)⟩, heig_ge⟩

end MatrixLogResolvent

/-! ### Section 3: Exact Relative-Entropy BKM Integral Identity (Eq. (8)) -/

section RelEntBkmIntegral

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma trace_four_mul (A B C D : Matrix I I ℂ) :
    (A * B * C * D).trace =
      ∑ a : I, ∑ b : I, ∑ c : I, ∑ d : I, A a b * B b c * C c d * D d a := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc ∑ d : I, (∑ c : I, (∑ b : I, A a b * B b c) * C c d) * D d a
      = ∑ d : I, ∑ c : I, ∑ b : I, A a b * B b c * C c d * D d a := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
    _ = ∑ c : I, ∑ d : I, ∑ b : I, A a b * B b c * C c d * D d a := Finset.sum_comm
    _ = ∑ c : I, ∑ b : I, ∑ d : I, A a b * B b c * C c d * D d a := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ b : I, ∑ c : I, ∑ d : I, A a b * B b c * C c d * D d a := Finset.sum_comm

private lemma norm_trace_four_mul_posResolvent_le
    {A B M Δ : Matrix I I ℂ} (hA : IsStrictlyPos A) (hB : IsStrictlyPos B)
    {m : ℝ} (hm : 0 < m)
    (heigA : ∀ k : I, m ≤ hA.isHermitian.eigenvalues k)
    (heigB : ∀ k : I, m ≤ hB.isHermitian.eigenvalues k)
    {s : ℝ} (hs : 0 ≤ s) :
    ‖(M * posResolvent A s * Δ * posResolvent B s).trace‖ ≤
      ((∑ a : I, ∑ b : I, ‖M a b‖) * (∑ c : I, ∑ d : I, ‖Δ c d‖)) * ((m + s) * (m + s))⁻¹ := by
  rw [trace_four_mul]
  have hsum_le :
      ‖∑ a : I, ∑ b : I, ∑ c : I, ∑ d : I,
          M a b * posResolvent A s b c * Δ c d * posResolvent B s d a‖ ≤
        ∑ a : I, ∑ b : I, ∑ c : I, ∑ d : I,
          ‖M a b‖ * ‖Δ c d‖ * ((m + s) * (m + s))⁻¹ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
    rw [norm_mul, norm_mul, norm_mul]
    have h1 := posResolvent_entry_norm_le hA hm heigA hs b c
    have h2 := posResolvent_entry_norm_le hB hm heigB hs d a
    have hinv_nn : 0 ≤ (m + s)⁻¹ := inv_nonneg.mpr (by linarith)
    calc ‖M a b‖ * ‖posResolvent A s b c‖ * ‖Δ c d‖ * ‖posResolvent B s d a‖
        = (‖M a b‖ * ‖Δ c d‖) * (‖posResolvent A s b c‖ * ‖posResolvent B s d a‖) := by ring
      _ ≤ (‖M a b‖ * ‖Δ c d‖) * ((m + s)⁻¹ * (m + s)⁻¹) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h1 h2 (norm_nonneg _) hinv_nn) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = ‖M a b‖ * ‖Δ c d‖ * ((m + s) * (m + s))⁻¹ := by rw [mul_inv]
  refine hsum_le.trans_eq ?_
  simp only [← Finset.sum_mul, ← Finset.mul_sum]

private lemma continuousOn_sum_complex {α : Type*} (s : Finset α) (f : α → ℝ → ℂ) (S : Set ℝ)
    (hf : ∀ a ∈ s, ContinuousOn (f a) S) :
    ContinuousOn (fun t => ∑ a ∈ s, f a t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have heq : (fun t => ∑ b ∈ insert a s, f b t) = fun t => f a t + ∑ b ∈ s, f b t := by
      ext t; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma continuousAt_sum_complex {α : Type*} (s : Finset α) (f : α → ℝ → ℂ) (t₀ : ℝ)
    (hf : ∀ a ∈ s, ContinuousAt (f a) t₀) :
    ContinuousAt (fun t => ∑ a ∈ s, f a t) t₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    have heq : (fun t => ∑ b ∈ insert a s, f b t) = fun t => f a t + ∑ b ∈ s, f b t := by
      ext t; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma continuousOn_posResolvent_entry {A : Matrix I I ℂ} (hA : IsStrictlyPos A) (i j : I) :
    ContinuousOn (fun s : ℝ => posResolvent A s i j) (Set.Ioi 0) := by
  have hAH := hA.isHermitian
  have hres : ∀ s : ℝ, posResolvent A s =
      (hAH.eigenvectorUnitary : Matrix I I ℂ) *
        Matrix.diagonal (fun k => (((hAH.eigenvalues k + s)⁻¹ : ℝ) : ℂ)) *
        (hAH.eigenvectorUnitary : Matrix I I ℂ)ᴴ := fun s =>
    matFunc_eq_of_isHermitian _ hAH
  generalize (hAH.eigenvectorUnitary : Matrix I I ℂ) = U at hres
  have hentry : ∀ s : ℝ, posResolvent A s i j =
      ∑ k : I, U i k * (((hAH.eigenvalues k + s)⁻¹ : ℝ) : ℂ) * star (U j k) := by
    intro s
    rw [hres s]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [hentry]
  refine continuousOn_sum_complex Finset.univ _ _ fun k _ => ?_
  refine (continuousOn_const.mul ?_).mul continuousOn_const
  refine Complex.continuous_ofReal.comp_continuousOn ?_
  exact (continuousOn_const.add continuousOn_id).inv₀
    (fun s hs => (add_pos (hA.eigenvalues_pos k) (Set.mem_Ioi.mp hs)).ne')

private lemma continuousOn_trace_quad_posResolvent {A : Matrix I I ℂ} (hA : IsStrictlyPos A)
    (M Δ : Matrix I I ℂ) :
    ContinuousOn (fun s : ℝ => (M * posResolvent A s * Δ * posResolvent A s).trace) (Set.Ioi 0) := by
  simp_rw [trace_four_mul]
  refine continuousOn_sum_complex Finset.univ _ _ fun a _ =>
    continuousOn_sum_complex Finset.univ _ _ fun b _ =>
    continuousOn_sum_complex Finset.univ _ _ fun c _ =>
    continuousOn_sum_complex Finset.univ _ _ fun d _ => ?_
  exact ((continuousOn_const.mul (continuousOn_posResolvent_entry hA b c)).mul continuousOn_const).mul
    (continuousOn_posResolvent_entry hA d a)

private lemma integrableOn_trace_mul_posResolvent_sub {A B : Matrix I I ℂ}
    (hA : IsStrictlyPos A) (hB : IsStrictlyPos B) (M : Matrix I I ℂ) :
    IntegrableOn (fun s : ℝ => (M * (posResolvent B s - posResolvent A s)).trace)
      (Set.Ioi 0) volume := by
  have hAH := hA.isHermitian
  have hBH := hB.isHermitian
  have hUA_r := eigenvectorUnitary_mul_right hAH
  have hUB_r := eigenvectorUnitary_mul_right hBH
  have htr_res : ∀ s : ℝ,
      (M * (posResolvent B s - posResolvent A s)).trace =
        ∑ j : I, ∑ i : I,
          (((hBH.eigenvectorUnitary : Matrix I I ℂ)ᴴ * M * (hAH.eigenvectorUnitary : Matrix I I ℂ)) j i *
           ((hAH.eigenvectorUnitary : Matrix I I ℂ)ᴴ * (hBH.eigenvectorUnitary : Matrix I I ℂ)) i j) *
          ((((hBH.eigenvalues j + s)⁻¹ - (hAH.eigenvalues i + s)⁻¹ : ℝ) : ℂ)) := by
    intro s
    have hneg : M * (posResolvent B s - posResolvent A s) =
        -(M * (posResolvent A s - posResolvent B s)) := by
      rw [Matrix.mul_sub, Matrix.mul_sub, neg_sub]
    rw [hneg, Matrix.trace_neg, posResolvent, posResolvent,
      matFunc_eq_of_isHermitian _ hAH, matFunc_eq_of_isHermitian _ hBH,
      trace_mul_unitary_diag_sub hUA_r hUB_r]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_sub]; ring
  simp_rw [htr_res]
  refine integrableOn_Ioi_finset_sum_complex Finset.univ _ fun j _ =>
    integrableOn_Ioi_finset_sum_complex Finset.univ _ fun i _ => ?_
  have hreal : IntegrableOn (fun s : ℝ => (hBH.eigenvalues j + s)⁻¹ - (hAH.eigenvalues i + s)⁻¹)
      (Set.Ioi 0) volume := by
    have h1 := (integrableOn_Ioi_inv_mul (hA.eigenvalues_pos i) (hB.eigenvalues_pos j)).const_mul
      (hAH.eigenvalues i - hBH.eigenvalues j)
    refine IntegrableOn.congr_fun h1 (fun s hs => ?_) measurableSet_Ioi
    have ha : hAH.eigenvalues i + s ≠ 0 := by linarith [hA.eigenvalues_pos i, Set.mem_Ioi.mp hs]
    have hb : hBH.eigenvalues j + s ≠ 0 := by linarith [hB.eigenvalues_pos j, Set.mem_Ioi.mp hs]
    field_simp [ha, hb]; ring
  exact hreal.ofReal.const_mul _

private lemma continuousAt_posResolvent_entry_path [Nonempty I]
    {ρ σ : Matrix I I ℂ} {δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m)
    (hω : ∀ t ∈ Set.Ioo (-δ) (1 + δ),
      ∃ h : IsStrictlyPos (((1 - t : ℝ) : ℂ) • σ + (t : ℂ) • ρ),
        ∀ k : I, m ≤ h.isHermitian.eigenvalues k)
    {t : ℝ} (ht : t ∈ Set.Ioo (-δ) (1 + δ)) {s : ℝ} (hs : 0 ≤ s) (i j : I) :
    ContinuousAt (fun x : ℝ => posResolvent (((1 - x : ℝ) : ℂ) • σ + (x : ℂ) • ρ) s i j) t := by
  let ω : ℝ → Matrix I I ℂ := fun x => ((1 - x : ℝ) : ℂ) • σ + (x : ℂ) • ρ
  let Δ : Matrix I I ℂ := ρ - σ
  obtain ⟨hωt, heigt⟩ := hω t ht
  rw [Metric.continuousAt_iff]
  intro ε hε
  let L : ℝ := ((∑ c : I, ∑ d : I, ‖Δ c d‖) + 1) * ((m + s) * (m + s))⁻¹
  have hL_pos : 0 < L := by
    have h1 : 0 < (∑ c : I, ∑ d : I, ‖Δ c d‖) + 1 := by
      have : 0 ≤ ∑ c : I, ∑ d : I, ‖Δ c d‖ :=
        Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun d _ => norm_nonneg _
      linarith
    exact mul_pos h1 (inv_pos.mpr (mul_pos (by linarith) (by linarith)))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_Ioo t ht
  refine ⟨min r (ε / L), lt_min hr_pos (div_pos hε hL_pos), fun x hx => ?_⟩
  have hx_mem : x ∈ Set.Ioo (-δ) (1 + δ) := hr_sub (lt_of_lt_of_le hx (min_le_left _ _))
  obtain ⟨hωx, heigx⟩ := hω x hx_mem
  have hsub := posResolvent_sub_eq hωt hωx hs
  have hω_diff : ω t - ω x = ((t - x : ℝ) : ℂ) • Δ := by
    ext a b; simp only [ω, Δ, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]; ring
  rw [hω_diff, Matrix.mul_smul, Matrix.smul_mul] at hsub
  rw [dist_eq_norm]
  have hentry : posResolvent (ω x) s i j - posResolvent (ω t) s i j =
      ((t - x : ℝ) : ℂ) * ∑ a : I, ∑ b : I, posResolvent (ω x) s i a * Δ a b * posResolvent (ω t) s b j := by
    have h1 := congrFun (congrFun hsub i) j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Finset.sum_mul] at h1
    exact h1.trans (congrArg (((t - x : ℝ) : ℂ) * ·) Finset.sum_comm)
  rw [hentry, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  have hsum_bd : ‖∑ a : I, ∑ b : I, posResolvent (ω x) s i a * Δ a b * posResolvent (ω t) s b j‖ ≤ L := by
    calc ‖∑ a : I, ∑ b : I, posResolvent (ω x) s i a * Δ a b * posResolvent (ω t) s b j‖
        ≤ ∑ a : I, ∑ b : I, ‖posResolvent (ω x) s i a * Δ a b * posResolvent (ω t) s b j‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => norm_sum_le _ _)
      _ ≤ ∑ a : I, ∑ b : I, ‖Δ a b‖ * ((m + s) * (m + s))⁻¹ := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          rw [norm_mul, norm_mul]
          have h1 := posResolvent_entry_norm_le hωx hm heigx hs i a
          have h2 := posResolvent_entry_norm_le hωt hm heigt hs b j
          have hinv_nn : 0 ≤ (m + s)⁻¹ := inv_nonneg.mpr (by linarith)
          calc ‖posResolvent (ω x) s i a‖ * ‖Δ a b‖ * ‖posResolvent (ω t) s b j‖
              = ‖Δ a b‖ * (‖posResolvent (ω x) s i a‖ * ‖posResolvent (ω t) s b j‖) := by ring
            _ ≤ ‖Δ a b‖ * ((m + s)⁻¹ * (m + s)⁻¹) :=
                mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) hinv_nn) (norm_nonneg _)
            _ = ‖Δ a b‖ * ((m + s) * (m + s))⁻¹ := by rw [mul_inv]
      _ = (∑ a : I, ∑ b : I, ‖Δ a b‖) * ((m + s) * (m + s))⁻¹ := by simp only [← Finset.sum_mul]
      _ ≤ L := by
          dsimp only [L]
          have hinv_nn : 0 ≤ ((m + s) * (m + s))⁻¹ := inv_nonneg.mpr (mul_nonneg (by linarith) (by linarith))
          nlinarith
  have hdist_lt : |x - t| < ε / L := by
    simpa [Real.dist_eq] using lt_of_lt_of_le hx (min_le_right _ _)
  calc |x - t| * ‖∑ a : I, ∑ b : I, posResolvent (ω x) s i a * Δ a b * posResolvent (ω t) s b j‖
      ≤ |x - t| * L := mul_le_mul_of_nonneg_left hsum_bd (abs_nonneg _)
    _ < (ε / L) * L := mul_lt_mul_of_pos_right hdist_lt hL_pos
    _ = ε := div_mul_cancel₀ ε hL_pos.ne'

private lemma hasDerivAt_trace_mul_matLogNat_path [Nonempty I]
    {ρ σ : Matrix I I ℂ} (hρ : IsStrictlyPos ρ) (hσ : IsStrictlyPos σ)
    {δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m)
    (hω : ∀ t ∈ Set.Ioo (-δ) (1 + δ),
      ∃ h : IsStrictlyPos (((1 - t : ℝ) : ℂ) • σ + (t : ℂ) • ρ),
        ∀ k : I, m ≤ h.isHermitian.eigenvalues k)
    (M : Matrix I I ℂ) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (-δ) (1 + δ)) :
    HasDerivAt
      (fun t : ℝ => (M * (matLogNat (((1 - t : ℝ) : ℂ) • σ + (t : ℂ) • ρ) - matLogNat σ)).trace)
      (∫ s in Set.Ioi (0 : ℝ),
        (M * posResolvent (((1 - t₀ : ℝ) : ℂ) • σ + (t₀ : ℂ) • ρ) s * (ρ - σ) *
          posResolvent (((1 - t₀ : ℝ) : ℂ) • σ + (t₀ : ℂ) • ρ) s).trace)
      t₀ := by
  let ω : ℝ → Matrix I I ℂ := fun t => ((1 - t : ℝ) : ℂ) • σ + (t : ℂ) • ρ
  let Δ : Matrix I I ℂ := ρ - σ
  let F : ℝ → ℝ → ℂ := fun t s => (M * (posResolvent σ s - posResolvent (ω t) s)).trace
  let F' : ℝ → ℝ → ℂ := fun t s => (M * posResolvent (ω t) s * Δ * posResolvent (ω t) s).trace
  have hω_diff : ∀ t₁ t₂ : ℝ, ω t₁ - ω t₂ = ((t₁ - t₂ : ℝ) : ℂ) • Δ := fun t₁ t₂ => by
    ext i j
    simp only [ω, Δ, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have hF_eq : ∀ᶠ t in 𝓝 t₀,
      (M * (matLogNat (ω t) - matLogNat σ)).trace = ∫ s in Set.Ioi (0 : ℝ), F t s := by
    filter_upwards [isOpen_Ioo.mem_nhds ht₀] with t ht
    obtain ⟨hωt, _⟩ := hω t ht
    exact matLogNat_sub_trace_eq_integral hωt hσ M
  suffices hmain : HasDerivAt (fun t => ∫ s in Set.Ioi (0 : ℝ), F t s)
      (∫ s in Set.Ioi (0 : ℝ), F' t₀ s) t₀ by
    exact hmain.congr_of_eventuallyEq hF_eq
  let C : ℝ := (∑ a : I, ∑ b : I, ‖M a b‖) * (∑ c : I, ∑ d : I, ‖Δ c d‖)
  let bound : ℝ → ℝ := fun s => C * ((m + s) * (m + s))⁻¹
  have hbound_int : IntegrableOn bound (Set.Ioi 0) volume :=
    (integrableOn_Ioi_inv_mul hm hm).const_mul C
  have hF_deriv : ∀ t ∈ Set.Ioo (-δ) (1 + δ), ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun x => F x s) (F' t s) t := by
    intro t ht s hs
    obtain ⟨hωt, _⟩ := hω t ht
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have htend_mat : Tendsto (fun h : ℝ => (M * posResolvent (ω t) s * Δ * posResolvent (ω (t + h)) s).trace)
        (𝓝[≠] 0) (𝓝 (F' t s)) := by
      have hcont_at : ContinuousAt (fun x : ℝ => (M * posResolvent (ω t) s * Δ * posResolvent (ω x) s).trace) t := by
        simp_rw [trace_four_mul]
        refine continuousAt_sum_complex Finset.univ _ _ fun a _ =>
          continuousAt_sum_complex Finset.univ _ _ fun b _ =>
          continuousAt_sum_complex Finset.univ _ _ fun c _ =>
          continuousAt_sum_complex Finset.univ _ _ fun d _ => ?_
        exact continuousAt_const.mul
          (continuousAt_posResolvent_entry_path hδ hm hω ht (Set.mem_Ioi.mp hs).le d a)
      have hadd : Tendsto (fun h : ℝ => t + h) (𝓝[≠] 0) (𝓝 t) := by
        have h1 : Tendsto (fun h : ℝ => t + h) (𝓝 0) (𝓝 (t + 0)) := tendsto_const_nhds.add tendsto_id
        rw [add_zero] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      exact hcont_at.tendsto.comp hadd
    refine htend_mat.congr' ?_
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_Ioo t ht
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hr_pos)] with h hh_ne hh_ball
    have hth : t + h ∈ Set.Ioo (-δ) (1 + δ) := by
      apply hr_sub
      simpa [Real.dist_eq] using hh_ball
    obtain ⟨hωth, _⟩ := hω (t + h) hth
    have hFsub : F (t + h) s - F t s =
        (M * (posResolvent (ω t) s - posResolvent (ω (t + h)) s)).trace := by
      dsimp only [F]
      rw [← Matrix.trace_sub, ← Matrix.mul_sub]
      congr 2; abel
    have hres_sub := posResolvent_sub_eq hωth hωt (Set.mem_Ioi.mp hs).le
    rw [hω_diff (t + h) t, add_sub_cancel_left] at hres_sub
    have hmul_eq : M * (posResolvent (ω t) s - posResolvent (ω (t + h)) s) =
        (h : ℂ) • (M * posResolvent (ω t) s * Δ * posResolvent (ω (t + h)) s) := by
      rw [hres_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul]
      congr 1
      simp only [Matrix.mul_assoc]
      rfl
    rw [hFsub, hmul_eq, Matrix.trace_smul, smul_eq_mul]
    have hh_ne' : h ≠ 0 := hh_ne
    rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hh_ne',
      Complex.ofReal_one, one_mul]
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) (volume.restrict (Set.Ioi 0)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht₀] with t ht
    obtain ⟨hωt, _⟩ := hω t ht
    exact (integrableOn_trace_mul_posResolvent_sub hωt hσ M).aestronglyMeasurable
  have hF_int : Integrable (F t₀) (volume.restrict (Set.Ioi 0)) := by
    obtain ⟨hωt₀, _⟩ := hω t₀ ht₀
    exact integrableOn_trace_mul_posResolvent_sub hωt₀ hσ M
  have hF'_meas : AEStronglyMeasurable (F' t₀) (volume.restrict (Set.Ioi 0)) := by
    obtain ⟨hωt₀, _⟩ := hω t₀ ht₀
    exact (continuousOn_trace_quad_posResolvent hωt₀ M Δ).aestronglyMeasurable measurableSet_Ioi
  have hdom : ∀ᵐ s ∂(volume.restrict (Set.Ioi 0)),
      ∀ t ∈ Set.Ioo (-δ) (1 + δ), ‖F' t s‖ ≤ bound s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs t ht
    obtain ⟨hωt, heigt⟩ := hω t ht
    exact norm_trace_four_mul_posResolvent_le hωt hωt hm heigt heigt (Set.mem_Ioi.mp hs).le
  have hderiv_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioi 0)),
      ∀ t ∈ Set.Ioo (-δ) (1 + δ), HasDerivAt (fun x => F x s) (F' t s) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs t ht
    exact hF_deriv t ht s hs
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (isOpen_Ioo.mem_nhds ht₀)
    hF_meas hF_int hF'_meas hdom hbound_int hderiv_ae).2

private lemma integral_Ioi_trace_posResolvent_self {A : Matrix I I ℂ} (hA : IsStrictlyPos A)
    (Δ : Matrix I I ℂ) :
    ∫ s in Set.Ioi (0 : ℝ), (A * posResolvent A s * Δ * posResolvent A s).trace = Δ.trace := by
  have hAH := hA.isHermitian
  have hspec := spectral_decomp_mat hAH
  have hUU' := eigenvectorUnitary_mul_right hAH
  have hU'U := eigenvectorUnitary_mul_left hAH
  have hres : ∀ s : ℝ, posResolvent A s =
      (hAH.eigenvectorUnitary : Matrix I I ℂ) *
        Matrix.diagonal (fun k => (((hAH.eigenvalues k + s)⁻¹ : ℝ) : ℂ)) *
        (hAH.eigenvectorUnitary : Matrix I I ℂ)ᴴ := fun s => matFunc_eq_of_isHermitian _ hAH
  generalize (hAH.eigenvectorUnitary : Matrix I I ℂ) = U at hspec hUU' hU'U hres
  have htr : ∀ s : ℝ, (A * posResolvent A s * Δ * posResolvent A s).trace =
      ∑ k : I, (Uᴴ * Δ * U) k k * (((hAH.eigenvalues k * ((hAH.eigenvalues k + s) * (hAH.eigenvalues k + s))⁻¹ : ℝ) : ℂ)) := by
    intro s
    let D : Matrix I I ℂ := Matrix.diagonal (fun k => (((hAH.eigenvalues k + s)⁻¹ : ℝ) : ℂ))
    let D₀ : Matrix I I ℂ := Matrix.diagonal (fun k => (hAH.eigenvalues k : ℂ))
    have hprod : A * posResolvent A s * Δ * posResolvent A s =
        (U * (D₀ * D * (Uᴴ * Δ * U) * D)) * Uᴴ := by
      rw [hres s]
      conv_lhs => arg 1; arg 1; arg 1; rw [hspec]
      calc (U * D₀ * Uᴴ) * (U * D * Uᴴ) * Δ * (U * D * Uᴴ)
          = U * D₀ * (Uᴴ * U) * D * (Uᴴ * Δ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = (U * (D₀ * D * (Uᴴ * Δ * U) * D)) * Uᴴ := by
            rw [hU'U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU'U, Matrix.one_mul]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, D, D₀, Matrix.diagonal_apply,
      mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, Complex.ofReal_mul, Complex.ofReal_inv]
    refine Finset.sum_congr rfl fun k _ => by ring
  simp_rw [htr]
  have hint_k : ∀ k : I, IntegrableOn
      (fun s : ℝ => (Uᴴ * Δ * U) k k *
        (((hAH.eigenvalues k * ((hAH.eigenvalues k + s) * (hAH.eigenvalues k + s))⁻¹ : ℝ) : ℂ)))
      (Set.Ioi 0) volume := fun k =>
    ((integrableOn_Ioi_inv_mul (hA.eigenvalues_pos k) (hA.eigenvalues_pos k)).const_mul _).ofReal.const_mul _
  rw [integral_Ioi_finset_sum_complex Finset.univ _ (fun k _ => hint_k k)]
  have hsum_eq : ∑ k : I, ∫ s in Set.Ioi (0 : ℝ),
      (Uᴴ * Δ * U) k k * (((hAH.eigenvalues k * ((hAH.eigenvalues k + s) * (hAH.eigenvalues k + s))⁻¹ : ℝ) : ℂ)) =
      ∑ k : I, (Uᴴ * Δ * U) k k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MeasureTheory.integral_const_mul]
    have h1 : ∫ s in Set.Ioi (0 : ℝ),
        (((hAH.eigenvalues k * ((hAH.eigenvalues k + s) * (hAH.eigenvalues k + s))⁻¹ : ℝ) : ℂ)) = 1 := by
      have hof : ∫ s in Set.Ioi (0 : ℝ),
          (((hAH.eigenvalues k * ((hAH.eigenvalues k + s) * (hAH.eigenvalues k + s))⁻¹ : ℝ) : ℂ)) =
          ((∫ s in Set.Ioi (0 : ℝ),
            hAH.eigenvalues k * ((hAH.eigenvalues k + s) * (hAH.eigenvalues k + s))⁻¹ : ℝ) : ℂ) :=
        _root_.integral_ofReal
      rw [hof, MeasureTheory.integral_const_mul,
        integral_Ioi_inv_mul_eq_inv_logMean (hA.eigenvalues_pos k) (hA.eigenvalues_pos k),
        logMean_self, mul_inv_cancel₀ (hA.eigenvalues_pos k).ne', Complex.ofReal_one]
    rw [h1, mul_one]
  rw [hsum_eq]
  change (Uᴴ * Δ * U).trace = Δ.trace
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU', Matrix.one_mul]

/-- Continuity of `t ↦ J_BKM(X ‖ (1 - t)σ + tρ)` on `[0, 1]` for strictly positive `ρ, σ`. -/
lemma bkmMetric_continuousOn_segment [Nonempty I] {ρ σ X : Matrix I I ℂ}
    (hρ : IsStrictlyPos ρ) (hσ : IsStrictlyPos σ) (hX : X.IsHermitian) :
    ContinuousOn (fun t : ℝ => bkmMetric X (((1 - t : ℝ) : ℂ) • σ + (t : ℂ) • ρ)) (Set.Icc 0 1) := by
  obtain ⟨δ, m, hδ, hm, hω⟩ := isStrictlyPos_segment_uniform hρ hσ
  let ω : ℝ → Matrix I I ℂ := fun t => ((1 - t : ℝ) : ℂ) • σ + (t : ℂ) • ρ
  have heq : Set.EqOn (fun t => bkmMetric X (ω t))
      (fun t => ∫ s in Set.Ioi (0 : ℝ), (X * posResolvent (ω t) s * X * posResolvent (ω t) s).trace.re)
      (Set.Icc 0 1) := by
    intro t ht
    obtain ⟨hωt, _⟩ := hω t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact bkmMetric_eq_resolvent_integral hX hωt
  refine ContinuousOn.congr ?_ heq
  let C : ℝ := (∑ a : I, ∑ b : I, ‖X a b‖) * (∑ c : I, ∑ d : I, ‖X c d‖)
  refine continuousOn_of_dominated (bound := fun s => C * ((m + s) * (m + s))⁻¹) ?_ ?_
    ((integrableOn_Ioi_inv_mul hm hm).const_mul C) ?_
  · intro t ht
    obtain ⟨hωt, _⟩ := hω t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact (Complex.continuous_re.comp_continuousOn
      (continuousOn_trace_quad_posResolvent hωt X X)).aestronglyMeasurable measurableSet_Ioi
  · intro t ht
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    obtain ⟨hωt, heigt⟩ := hω t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    calc ‖(X * posResolvent (ω t) s * X * posResolvent (ω t) s).trace.re‖
        ≤ ‖(X * posResolvent (ω t) s * X * posResolvent (ω t) s).trace‖ := by
          rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm _
      _ ≤ C * ((m + s) * (m + s))⁻¹ :=
          norm_trace_four_mul_posResolvent_le hωt hωt hm heigt heigt (Set.mem_Ioi.mp hs).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    intro t ht
    have hcont_at : ContinuousAt (fun x : ℝ => (X * posResolvent (ω x) s * X * posResolvent (ω x) s).trace.re) t := by
      refine Complex.continuous_re.continuousAt.comp ?_
      simp_rw [trace_four_mul]
      refine continuousAt_sum_complex Finset.univ _ _ fun a _ =>
        continuousAt_sum_complex Finset.univ _ _ fun b _ =>
        continuousAt_sum_complex Finset.univ _ _ fun c _ =>
        continuousAt_sum_complex Finset.univ _ _ fun d _ => ?_
      have ht' : t ∈ Set.Ioo (-δ) (1 + δ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact ((continuousAt_const.mul
        (continuousAt_posResolvent_entry_path hδ hm hω ht' (Set.mem_Ioi.mp hs).le b c)).mul
        continuousAt_const).mul
        (continuousAt_posResolvent_entry_path hδ hm hω ht' (Set.mem_Ioi.mp hs).le d a)
    exact hcont_at.continuousWithinAt

/-- **Exact Relative-Entropy BKM Integral Identity** (Eq. (8) of `main.tex`):
For any faithful density matrices `ρ, σ`,
`D(ρ ‖ σ) = ∫_{0}^{1} (1 - t) J_BKM(ρ - σ ‖ (1 - t)σ + tρ) dt`. -/
theorem relEntNat_eq_bkm_integral [Nonempty I] {ρ σ : Matrix I I ℂ}
    (hρ : IsStrictlyPos ρ) (hσ : IsStrictlyPos σ)
    (hρtr : ρ.trace = 1) (hσtr : σ.trace = 1) :
    relEntNat ρ σ =
      ∫ t in (0 : ℝ)..1, (1 - t) * bkmMetric (ρ - σ) (((1 - t : ℝ) : ℂ) • σ + (t : ℂ) • ρ) := by
  obtain ⟨δ, m, hδ, hm, hω⟩ := isStrictlyPos_segment_uniform hρ hσ
  let ω : ℝ → Matrix I I ℂ := fun t => ((1 - t : ℝ) : ℂ) • σ + (t : ℂ) • ρ
  let Δ : Matrix I I ℂ := ρ - σ
  have hΔH : Δ.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, hρ.isHermitian.eq, hσ.isHermitian.eq]
  have hΔtr : Δ.trace = 0 := by rw [Matrix.trace_sub, hρtr, hσtr, sub_self]
  let L : ℝ → Matrix I I ℂ := fun t => matLogNat (ω t) - matLogNat σ
  let h : ℝ → ℝ := fun t => (ω t * L t).trace.re
  let h' : ℝ → ℝ := fun t => (Δ * L t).trace.re
  let g : ℝ → ℝ := fun t => h t + (1 - t) * h' t
  have hint_quad : ∀ t ∈ Set.Ioo (-δ) (1 + δ), ∀ M : Matrix I I ℂ,
      IntegrableOn (fun s => (M * posResolvent (ω t) s * Δ * posResolvent (ω t) s).trace)
        (Set.Ioi 0) volume := by
    intro t ht M
    obtain ⟨hωt, heigt⟩ := hω t ht
    have hdom : IntegrableOn (fun s => ((∑ a : I, ∑ b : I, ‖M a b‖) * (∑ c : I, ∑ d : I, ‖Δ c d‖)) *
        ((m + s) * (m + s))⁻¹) (Set.Ioi 0) volume := (integrableOn_Ioi_inv_mul hm hm).const_mul _
    refine hdom.mono' ((continuousOn_trace_quad_posResolvent hωt M Δ).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact norm_trace_four_mul_posResolvent_le hωt hωt hm heigt heigt (Set.mem_Ioi.mp hs).le
  have hderiv_h' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h' (bkmMetric Δ (ω t)) t := by
    intro t ht
    have ht' : t ∈ Set.Ioo (-δ) (1 + δ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨hωt, _⟩ := hω t ht'
    have hd := hasDerivAt_trace_mul_matLogNat_path hρ hσ hδ hm hω Δ ht'
    have hd_re : HasDerivAt h'
        ((∫ s in Set.Ioi (0 : ℝ), (Δ * posResolvent (ω t) s * Δ * posResolvent (ω t) s).trace).re) t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd
    have hre_int : (∫ s in Set.Ioi (0 : ℝ), (Δ * posResolvent (ω t) s * Δ * posResolvent (ω t) s).trace).re =
        bkmMetric Δ (ω t) := by
      rw [bkmMetric_eq_resolvent_integral hΔH hωt]
      exact (Complex.reCLM.integral_comp_comm (hint_quad t ht' Δ)).symm
    rwa [hre_int] at hd_re
  have hderiv_h : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h (h' t) t := by
    intro t ht
    have ht' : t ∈ Set.Ioo (-δ) (1 + δ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨hωt, _⟩ := hω t ht'
    have hsplit : h = fun x => (σ * L x).trace.re + x * (Δ * L x).trace.re := by
      ext x
      have hωx : ω x = σ + (x : ℂ) • Δ := by
        ext i j; simp only [ω, Δ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]; ring
      dsimp only [h]
      rw [hωx, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
        smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
    rw [hsplit]
    have hd1 : HasDerivAt (fun x => (σ * L x).trace.re)
        ((∫ s in Set.Ioi (0 : ℝ), (σ * posResolvent (ω t) s * Δ * posResolvent (ω t) s).trace).re) t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_trace_mul_matLogNat_path hρ hσ hδ hm hω σ ht')
    have hd2 : HasDerivAt (fun x => (Δ * L x).trace.re)
        ((∫ s in Set.Ioi (0 : ℝ), (Δ * posResolvent (ω t) s * Δ * posResolvent (ω t) s).trace).re) t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_trace_mul_matLogNat_path hρ hσ hδ hm hω Δ ht')
    have hd_sum := hd1.add ((hasDerivAt_id t).mul hd2)
    have hcancel : (∫ s in Set.Ioi (0 : ℝ), (σ * posResolvent (ω t) s * Δ * posResolvent (ω t) s).trace).re +
        (1 * (Δ * L t).trace.re + t * (∫ s in Set.Ioi (0 : ℝ), (Δ * posResolvent (ω t) s * Δ * posResolvent (ω t) s).trace).re) =
        h' t := by
      have hcomb : (∫ s in Set.Ioi (0 : ℝ), (σ * posResolvent (ω t) s * Δ * posResolvent (ω t) s).trace) +
          (t : ℂ) * (∫ s in Set.Ioi (0 : ℝ), (Δ * posResolvent (ω t) s * Δ * posResolvent (ω t) s).trace) =
          ∫ s in Set.Ioi (0 : ℝ), (ω t * posResolvent (ω t) s * Δ * posResolvent (ω t) s).trace := by
        rw [← MeasureTheory.integral_const_mul,
          ← MeasureTheory.integral_add (hint_quad t ht' σ) ((hint_quad t ht' Δ).const_mul _)]
        refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
        have hωt_eq : ω t = σ + (t : ℂ) • Δ := by
          ext i j; simp only [ω, Δ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
            smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]; ring
        rw [hωt_eq, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
          Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
      have hzero : (∫ s in Set.Ioi (0 : ℝ), (ω t * posResolvent (ω t) s * Δ * posResolvent (ω t) s).trace).re = 0 := by
        rw [integral_Ioi_trace_posResolvent_self hωt Δ, hΔtr, Complex.zero_re]
      have hre_comb := congrArg Complex.re hcomb
      rw [Complex.add_re, Complex.re_ofReal_mul, hzero] at hre_comb
      dsimp only [h']
      linarith
    rw [← hcancel]
    exact hd_sum
  have hderiv_g : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g ((1 - t) * bkmMetric Δ (ω t)) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have hg := (hderiv_h t ht).add (h1.mul (hderiv_h' t ht))
    convert hg using 1
    ring
  have hint_g : IntervalIntegrable (fun t : ℝ => (1 - t) * bkmMetric Δ (ω t)) volume 0 1 :=
    ((continuousOn_const.sub continuousOn_id).mul
      (bkmMetric_continuousOn_segment hρ hσ hΔH)).intervalIntegrable_of_Icc zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_g hint_g
  have hg0 : g 0 = 0 := by
    have hω0 : ω 0 = σ := by dsimp only [ω]; simp
    simp only [g, h, h', L, hω0, sub_self, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re,
      mul_zero, add_zero]
  have hg1 : g 1 = relEntNat ρ σ := by
    have hω1 : ω 1 = ρ := by dsimp only [ω]; simp
    simp only [g, sub_self, zero_mul, add_zero, h, L, hω1]
    exact (relEntNat_eq_trace_log hρ.posSemidef hσ.posSemidef (suppIncluded_of_isStrictlyPos ρ hσ)).symm
  rw [hftc, hg1, hg0, sub_zero]

end RelEntBkmIntegral

/-! ### Section 4: Lemma 1 (`lem:bkm-equiv`) — Holevo ⇔ Relative-Entropy ⇔ BKM Order -/

section BkmEquiv

/-- A finite-dimensional linear trace-preserving positive map that maps strictly positive states
to strictly positive states (representing `id_R ⊗ M_m` restricted to its occupied output support
`R ⊗ supp(M_m(I_A))` as in Lemma 1). -/
structure FaithfulChannelMap (I O : Type*) [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] where
  toFun : Matrix I I ℂ → Matrix O O ℂ
  map_add : ∀ X Y, toFun (X + Y) = toFun X + toFun Y
  map_smul : ∀ (c : ℂ) (X : Matrix I I ℂ), toFun (c • X) = c • toFun X
  map_posSemidef : ∀ {X}, X.PosSemidef → (toFun X).PosSemidef
  map_hermitian : ∀ {X}, X.IsHermitian → (toFun X).IsHermitian
  map_trace : ∀ X, (toFun X).trace = X.trace
  map_strictlyPos : ∀ {X}, IsStrictlyPos X → IsStrictlyPos (toFun X)

lemma FaithfulChannelMap.map_sub {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (M : FaithfulChannelMap I O) (X Y : Matrix I I ℂ) :
    M.toFun (X - Y) = M.toFun X - M.toFun Y := by
  have h1 : X - Y = X + (-1 : ℂ) • Y := by simp [sub_eq_add_neg]
  rw [h1, M.map_add, M.map_smul]; simp [sub_eq_add_neg]

lemma FaithfulChannelMap.map_sum {I O α : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (M : FaithfulChannelMap I O) (s : Finset α) (f : α → Matrix I I ℂ) :
    M.toFun (∑ a ∈ s, f a) = ∑ a ∈ s, M.toFun (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : M.toFun 0 = 0 := by
      have := M.map_smul 0 (0 : Matrix I I ℂ)
      simpa using this
    simpa using h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, M.map_add, ih, Finset.sum_insert ha]

/-- (1) Less-noisy order: `χ({p_x, M₁(ρ_x)}) ≤ χ({p_x, M₂(ρ_x)})` for all finite ensembles. -/
def IsLessNoisy {I O₁ O₂ : Type*} [Fintype I] [DecidableEq I]
    [Fintype O₁] [DecidableEq O₁] [Fintype O₂] [DecidableEq O₂]
    (M₁ : FaithfulChannelMap I O₁) (M₂ : FaithfulChannelMap I O₂) : Prop :=
  ∀ (m : ℕ) (p : Fin m → ℝ) (ρ : Fin m → Matrix I I ℂ),
    (∀ x, 0 ≤ p x) → (∑ x, p x = 1) → (∀ x, IsDensityMatrix (ρ x)) →
    holevoNat p (fun x => M₁.toFun (ρ x)) ≤ holevoNat p (fun x => M₂.toFun (ρ x))

/-- (2) Relative-entropy order: `D(M₁(ρ) ‖ M₁(σ)) ≤ D(M₂(ρ) ‖ M₂(σ))` for all states `ρ, σ`
with finite right-hand side (`supp M₁(ρ) ⊆ supp M₁(σ)` and `supp M₂(ρ) ⊆ supp M₂(σ)`). -/
def IsRelEntDominated {I O₁ O₂ : Type*} [Fintype I] [DecidableEq I]
    [Fintype O₁] [DecidableEq O₁] [Fintype O₂] [DecidableEq O₂]
    (M₁ : FaithfulChannelMap I O₁) (M₂ : FaithfulChannelMap I O₂) : Prop :=
  ∀ (ρ σ : Matrix I I ℂ), IsDensityMatrix ρ → IsDensityMatrix σ →
    suppIncluded (M₁.toFun ρ) (M₁.toFun σ) → suppIncluded (M₂.toFun ρ) (M₂.toFun σ) →
    relEntNat (M₁.toFun ρ) (M₁.toFun σ) ≤ relEntNat (M₂.toFun ρ) (M₂.toFun σ)

/-- (3) BKM Fisher-metric order: `J_BKM(M₁(X) ‖ M₁(σ)) ≤ J_BKM(M₂(X) ‖ M₂(σ))` for all faithful
states `σ ≻ 0` and all traceless Hermitian `X`. -/
def IsBkmDominated {I O₁ O₂ : Type*} [Fintype I] [DecidableEq I]
    [Fintype O₁] [DecidableEq O₁] [Fintype O₂] [DecidableEq O₂]
    (M₁ : FaithfulChannelMap I O₁) (M₂ : FaithfulChannelMap I O₂) : Prop :=
  ∀ (σ X : Matrix I I ℂ), IsStrictlyPos σ → σ.trace = 1 →
    X.IsHermitian → X.trace = 0 →
    bkmMetric (M₁.toFun X) (M₁.toFun σ) ≤ bkmMetric (M₂.toFun X) (M₂.toFun σ)

private lemma suppIncluded_of_ensemble_mem {I : Type*} [Fintype I] [DecidableEq I]
    {m : ℕ} {p : Fin m → ℝ} {ρ : Fin m → Matrix I I ℂ}
    (hp : ∀ x, 0 ≤ p x) (hρ : ∀ x, (ρ x).PosSemidef) {x₀ : Fin m} (hpx₀ : 0 < p x₀) :
    suppIncluded (ρ x₀) (∑ y : Fin m, (p y : ℂ) • ρ y) := by
  intro v hv
  have hzero : (star v ⬝ᵥ (∑ y : Fin m, (p y : ℂ) • ρ y).mulVec v).re = 0 := by
    rw [hv, dotProduct_zero, Complex.zero_re]
  have hsum : (star v ⬝ᵥ (∑ y : Fin m, (p y : ℂ) • ρ y).mulVec v).re =
      ∑ y : Fin m, p y * (star v ⬝ᵥ (ρ y).mulVec v).re := by
    have hmul : (∑ y : Fin m, (p y : ℂ) • ρ y).mulVec v =
        ∑ y : Fin m, (p y : ℂ) • (ρ y).mulVec v := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, Finset.sum_apply, Pi.smul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hmul, dotProduct_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun y _ => by
      rw [dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rw [hsum] at hzero
  have hterm_nn : ∀ y : Fin m, 0 ≤ p y * (star v ⬝ᵥ (ρ y).mulVec v).re := fun y =>
    mul_nonneg (hp y) ((hρ y).re_dotProduct_nonneg v)
  have hle : p x₀ * (star v ⬝ᵥ (ρ x₀).mulVec v).re ≤ 0 := by
    rw [← hzero]
    exact Finset.single_le_sum (fun y _ => hterm_nn y) (Finset.mem_univ x₀)
  have hq0 : (star v ⬝ᵥ (ρ x₀).mulVec v).re = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hle hpx₀) ((hρ x₀).re_dotProduct_nonneg v)
  have hH := (hρ x₀).isHermitian
  have hspec := spectral_decomp_mat hH
  generalize (hH.eigenvectorUnitary : Matrix I I ℂ) = U at hspec
  let w := Uᴴ.mulVec v
  have hqsum : (star v ⬝ᵥ (ρ x₀).mulVec v).re = ∑ k : I, hH.eigenvalues k * ‖w k‖ ^ 2 := by
    conv_lhs => rw [hspec]
    have h1 : star v ⬝ᵥ (U * Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ)) * Uᴴ).mulVec v =
        ∑ k : I, ((hH.eigenvalues k * ‖w k‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      have hsw : star v ᵥ* U = star w := by
        ext k; simp only [w, Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply,
          Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsw]
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.ofReal_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.star_def, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj (w k)]; ring
    rw [h1]; simp only [Complex.re_sum, Complex.ofReal_re]
  rw [hqsum] at hq0
  have hkw : ∀ k : I, (hH.eigenvalues k : ℂ) * w k = 0 := by
    intro k
    have hle_k : hH.eigenvalues k * ‖w k‖ ^ 2 ≤ 0 := by
      rw [← hq0]
      exact Finset.single_le_sum (fun j _ => mul_nonneg ((hρ x₀).eigenvalues_nonneg j) (sq_nonneg _))
        (Finset.mem_univ k)
    have heq_k : hH.eigenvalues k * ‖w k‖ ^ 2 = 0 :=
      le_antisymm hle_k (mul_nonneg ((hρ x₀).eigenvalues_nonneg k) (sq_nonneg _))
    rcases mul_eq_zero.mp heq_k with h1 | h2
    · simp [h1]
    · have : w k = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
      simp [this]
  rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hd0 : (Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ))).mulVec w = 0 := by
    ext k; simp [Matrix.mulVec_diagonal, hkw k]
  change U.mulVec ((Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ))).mulVec w) = 0
  rw [hd0, Matrix.mulVec_zero]

/-- **Lemma 1, 2) ⇒ 1)**: Relative-entropy dominance implies Holevo (less-noisy) dominance. -/
theorem lem_bkm_equiv_2_to_1 {I O₁ O₂ : Type*} [Fintype I] [DecidableEq I]
    [Fintype O₁] [DecidableEq O₁] [Fintype O₂] [DecidableEq O₂]
    {M₁ : FaithfulChannelMap I O₁} {M₂ : FaithfulChannelMap I O₂}
    (h2 : IsRelEntDominated M₁ M₂) : IsLessNoisy M₁ M₂ := by
  intro m p ρ hp hpsum hρ
  unfold holevoNat
  let ρbar : Matrix I I ℂ := ∑ y : Fin m, (p y : ℂ) • ρ y
  have hρbar_dm : IsDensityMatrix ρbar := by
    refine ⟨?_, ?_⟩
    · exact posSemidef_sum Finset.univ _ fun y _ =>
        (hρ y).1.smul (Complex.zero_le_real.mpr (hp y))
    · simp only [ρbar, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
        fun y => (hρ y).2, mul_one, ← Complex.ofReal_sum, hpsum, Complex.ofReal_one]
  have hM1bar : ∑ y : Fin m, (p y : ℂ) • M₁.toFun (ρ y) = M₁.toFun ρbar := by
    rw [M₁.map_sum]; refine Finset.sum_congr rfl fun y _ => (M₁.map_smul _ _).symm
  have hM2bar : ∑ y : Fin m, (p y : ℂ) • M₂.toFun (ρ y) = M₂.toFun ρbar := by
    rw [M₂.map_sum]; refine Finset.sum_congr rfl fun y _ => (M₂.map_smul _ _).symm
  rw [hM1bar, hM2bar]
  refine Finset.sum_le_sum fun x _ => ?_
  rcases eq_or_lt_of_le (hp x) with hx0 | hxpos
  · rw [← hx0]; simp
  · refine mul_le_mul_of_nonneg_left (h2 (ρ x) ρbar (hρ x) hρbar_dm ?_ ?_) hxpos.le
    · rw [← hM1bar]
      exact suppIncluded_of_ensemble_mem hp (fun y => M₁.map_posSemidef (hρ y).1) hxpos
    · rw [← hM2bar]
      exact suppIncluded_of_ensemble_mem hp (fun y => M₂.map_posSemidef (hρ y).1) hxpos

/-- Helper for Lemma 1 (1 ⇒ 3): expand equiprobable binary Holevo info via `relEntNat_eq_bkm_integral`. -/
private lemma holevoNat_binary_perturb_eq {I O : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype O] [DecidableEq O] [Nonempty O]
    (M : FaithfulChannelMap I O) {σ X : Matrix I I ℂ} {ε : ℝ}
    (hσ : IsStrictlyPos σ) (hσtr : σ.trace = 1) (hXH : X.IsHermitian) (hXtr : X.trace = 0)
    (hρp_sp : IsStrictlyPos (σ + (ε : ℂ) • X)) (hρm_sp : IsStrictlyPos (σ + ((-ε : ℝ) : ℂ) • X)) :
    holevoNat (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun x => M.toFun (![σ + (ε : ℂ) • X, σ + ((-ε : ℝ) : ℂ) • X] x)) =
      (ε ^ 2 / 2) * ∫ t in (0 : ℝ)..1, (1 - t) *
        (bkmMetric (M.toFun X) (M.toFun σ + ((t * ε : ℝ) : ℂ) • M.toFun X) +
         bkmMetric (M.toFun X) (M.toFun σ + ((-(t * ε) : ℝ) : ℂ) • M.toFun X)) := by
  let ρp := σ + (ε : ℂ) • X
  let ρm := σ + ((-ε : ℝ) : ℂ) • X
  have hρp_tr : ρp.trace = 1 := by simp [ρp, Matrix.trace_add, Matrix.trace_smul, hσtr, hXtr]
  have hρm_tr : ρm.trace = 1 := by simp [ρm, Matrix.trace_add, Matrix.trace_smul, hσtr, hXtr]
  have havg : ∑ y : Fin 2, ((1 / 2 : ℝ) : ℂ) • ![ρp, ρm] y = σ := by
    rw [Fin.sum_univ_two]
    ext i j
    simp only [ρp, ρm, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_neg,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  have hMavg : ∑ y : Fin 2, ((1 / 2 : ℝ) : ℂ) • M.toFun (![ρp, ρm] y) = M.toFun σ := by
    rw [← havg, M.map_sum]; refine Finset.sum_congr rfl fun y _ => (M.map_smul _ _).symm
  unfold holevoNat
  rw [hMavg, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hp_int := relEntNat_eq_bkm_integral (M.map_strictlyPos hρp_sp) (M.map_strictlyPos hσ)
    (by rw [M.map_trace, hρp_tr]) (by rw [M.map_trace, hσtr])
  have hm_int := relEntNat_eq_bkm_integral (M.map_strictlyPos hρm_sp) (M.map_strictlyPos hσ)
    (by rw [M.map_trace, hρm_tr]) (by rw [M.map_trace, hσtr])
  rw [hp_int, hm_int]
  have hdiff_p : M.toFun ρp - M.toFun σ = (ε : ℂ) • M.toFun X := by
    rw [← M.map_sub]; dsimp only [ρp]; rw [add_sub_cancel_left, M.map_smul]
  have hdiff_m : M.toFun ρm - M.toFun σ = ((-ε : ℝ) : ℂ) • M.toFun X := by
    rw [← M.map_sub]; dsimp only [ρm]; rw [add_sub_cancel_left, M.map_smul]
  have hpath_p : ∀ t : ℝ, ((1 - t : ℝ) : ℂ) • M.toFun σ + (t : ℂ) • M.toFun ρp =
      M.toFun σ + ((t * ε : ℝ) : ℂ) • M.toFun X := fun t => by
    dsimp only [ρp]; rw [M.map_add, M.map_smul]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul]; ring
  have hpath_m : ∀ t : ℝ, ((1 - t : ℝ) : ℂ) • M.toFun σ + (t : ℂ) • M.toFun ρm =
      M.toFun σ + ((-(t * ε) : ℝ) : ℂ) • M.toFun X := fun t => by
    dsimp only [ρm]; rw [M.map_add, M.map_smul]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_neg]; ring
  change (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, (1 - t) * bkmMetric (M.toFun ρp - M.toFun σ)
      (((1 - t : ℝ) : ℂ) • M.toFun σ + (t : ℂ) • M.toFun ρp)) +
    (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, (1 - t) * bkmMetric (M.toFun ρm - M.toFun σ)
      (((1 - t : ℝ) : ℂ) • M.toFun σ + (t : ℂ) • M.toFun ρm)) = _
  simp_rw [hdiff_p, hdiff_m, hpath_p, hpath_m, bkmMetric_smul_left, neg_sq]
  have hint_p : IntervalIntegrable (fun t : ℝ => (1 - t) * bkmMetric (M.toFun X)
      (M.toFun σ + ((t * ε : ℝ) : ℂ) • M.toFun X)) volume 0 1 := by
    have hc : ContinuousOn (fun t : ℝ => (1 - t) * bkmMetric (M.toFun X)
        (((1 - t : ℝ) : ℂ) • M.toFun σ + (t : ℂ) • M.toFun ρp)) (Set.Icc 0 1) :=
      (continuousOn_const.sub continuousOn_id).mul
        (bkmMetric_continuousOn_segment (M.map_strictlyPos hρp_sp) (M.map_strictlyPos hσ) (M.map_hermitian hXH))
    exact (hc.congr fun t _ => by rw [hpath_p t]).intervalIntegrable_of_Icc zero_le_one
  have hint_m : IntervalIntegrable (fun t : ℝ => (1 - t) * bkmMetric (M.toFun X)
      (M.toFun σ + ((-(t * ε) : ℝ) : ℂ) • M.toFun X)) volume 0 1 := by
    have hc : ContinuousOn (fun t : ℝ => (1 - t) * bkmMetric (M.toFun X)
        (((1 - t : ℝ) : ℂ) • M.toFun σ + (t : ℂ) • M.toFun ρm)) (Set.Icc 0 1) :=
      (continuousOn_const.sub continuousOn_id).mul
        (bkmMetric_continuousOn_segment (M.map_strictlyPos hρm_sp) (M.map_strictlyPos hσ) (M.map_hermitian hXH))
    exact (hc.congr fun t _ => by rw [hpath_m t]).intervalIntegrable_of_Icc zero_le_one
  have hpull_p : ∫ t in (0 : ℝ)..1, (1 - t) * (ε ^ 2 * bkmMetric (M.toFun X)
      (M.toFun σ + ((t * ε : ℝ) : ℂ) • M.toFun X)) =
      ε ^ 2 * ∫ t in (0 : ℝ)..1, (1 - t) * bkmMetric (M.toFun X)
        (M.toFun σ + ((t * ε : ℝ) : ℂ) • M.toFun X) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => by ring
  have hpull_m : ∫ t in (0 : ℝ)..1, (1 - t) * (ε ^ 2 * bkmMetric (M.toFun X)
      (M.toFun σ + ((-(t * ε) : ℝ) : ℂ) • M.toFun X)) =
      ε ^ 2 * ∫ t in (0 : ℝ)..1, (1 - t) * bkmMetric (M.toFun X)
        (M.toFun σ + ((-(t * ε) : ℝ) : ℂ) • M.toFun X) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => by ring
  rw [hpull_p, hpull_m]
  have hadd : (∫ t in (0 : ℝ)..1, (1 - t) * bkmMetric (M.toFun X) (M.toFun σ + ((t * ε : ℝ) : ℂ) • M.toFun X)) +
      (∫ t in (0 : ℝ)..1, (1 - t) * bkmMetric (M.toFun X) (M.toFun σ + ((-(t * ε) : ℝ) : ℂ) • M.toFun X)) =
      ∫ t in (0 : ℝ)..1, (1 - t) * (bkmMetric (M.toFun X) (M.toFun σ + ((t * ε : ℝ) : ℂ) • M.toFun X) +
        bkmMetric (M.toFun X) (M.toFun σ + ((-(t * ε) : ℝ) : ℂ) • M.toFun X)) := by
    rw [← intervalIntegral.integral_add hint_p hint_m]
    refine intervalIntegral.integral_congr fun t _ => by ring
  calc 1 / 2 * (ε ^ 2 * ∫ t in (0 : ℝ)..1, (1 - t) * bkmMetric (M.toFun X) (M.toFun σ + ((t * ε : ℝ) : ℂ) • M.toFun X)) +
        1 / 2 * (ε ^ 2 * ∫ t in (0 : ℝ)..1, (1 - t) * bkmMetric (M.toFun X) (M.toFun σ + ((-(t * ε) : ℝ) : ℂ) • M.toFun X))
      = (ε ^ 2 / 2) * ((∫ t in (0 : ℝ)..1, (1 - t) * bkmMetric (M.toFun X) (M.toFun σ + ((t * ε : ℝ) : ℂ) • M.toFun X)) +
        (∫ t in (0 : ℝ)..1, (1 - t) * bkmMetric (M.toFun X) (M.toFun σ + ((-(t * ε) : ℝ) : ℂ) • M.toFun X))) := by ring
    _ = _ := by rw [hadd]

/-- Helper for Lemma 1 (1 ⇒ 3): dominated convergence limit of the binary perturbation integral. -/
private lemma tendsto_bkm_binary_integral {I O : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype O] [DecidableEq O] [Nonempty O]
    (M : FaithfulChannelMap I O) {σ X : Matrix I I ℂ} {ε₀ : ℝ}
    (hσ : IsStrictlyPos σ) (hXH : X.IsHermitian)
    (hρp0 : IsStrictlyPos (σ + (ε₀ : ℂ) • X)) (hρm0 : IsStrictlyPos (σ + ((-ε₀ : ℝ) : ℂ) • X)) :
    Tendsto (fun n : ℕ =>
      let ε := ε₀ / (n + 1 : ℝ)
      ∫ t in (0 : ℝ)..1, (1 - t) *
        (bkmMetric (M.toFun X) (M.toFun σ + ((t * ε : ℝ) : ℂ) • M.toFun X) +
         bkmMetric (M.toFun X) (M.toFun σ + ((-(t * ε) : ℝ) : ℂ) • M.toFun X)))
      atTop (𝓝 (bkmMetric (M.toFun X) (M.toFun σ))) := by
  let ρp0 := σ + (ε₀ : ℂ) • X
  let ρm0 := σ + ((-ε₀ : ℝ) : ℂ) • X
  have hcont_p := bkmMetric_continuousOn_segment (M.map_strictlyPos hρp0) (M.map_strictlyPos hσ) (M.map_hermitian hXH)
  have hcont_m := bkmMetric_continuousOn_segment (M.map_strictlyPos hρm0) (M.map_strictlyPos hσ) (M.map_hermitian hXH)
  have hlim_val : ∫ t in (0 : ℝ)..1, (1 - t) * (bkmMetric (M.toFun X) (M.toFun σ) + bkmMetric (M.toFun X) (M.toFun σ)) =
      bkmMetric (M.toFun X) (M.toFun σ) := by
    have h1 : ∫ t in (0 : ℝ)..1, (1 - t) = 1 / 2 := by
      have hid : IntervalIntegrable (fun t : ℝ => t) volume 0 1 := continuous_id.intervalIntegrable 0 1
      have hsub : IntervalIntegrable (fun t : ℝ => 1 - t) volume 0 1 := intervalIntegrable_const.sub hid
      have hsym : ∫ t in (0 : ℝ)..1, (1 - t) = ∫ t in (0 : ℝ)..1, t := by
        simpa using intervalIntegral.integral_comp_sub_left (fun x : ℝ => x) (1 : ℝ) (a := 0) (b := 1)
      have hadd : (∫ t in (0 : ℝ)..1, (1 - t)) + (∫ t in (0 : ℝ)..1, t) = 1 := by
        rw [← intervalIntegral.integral_add hsub hid]
        have : (fun t : ℝ => (1 - t) + t) = fun _ => 1 := funext fun t => by ring
        rw [this, intervalIntegral.integral_const]; norm_num
      linarith
    rw [intervalIntegral.integral_mul_const, h1]; ring
  rw [← hlim_val]
  have hreparam_p : ∀ (n : ℕ) (t : ℝ),
      M.toFun σ + ((t * (ε₀ / (n + 1 : ℝ)) : ℝ) : ℂ) • M.toFun X =
        ((1 - t / (n + 1 : ℝ) : ℝ) : ℂ) • M.toFun σ + ((t / (n + 1 : ℝ) : ℝ) : ℂ) • M.toFun (σ + (ε₀ : ℂ) • X) := fun n t => by
    rw [M.map_add, M.map_smul]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_div]; ring
  have hreparam_m : ∀ (n : ℕ) (t : ℝ),
      M.toFun σ + ((-(t * (ε₀ / (n + 1 : ℝ))) : ℝ) : ℂ) • M.toFun X =
        ((1 - t / (n + 1 : ℝ) : ℝ) : ℂ) • M.toFun σ + ((t / (n + 1 : ℝ) : ℝ) : ℂ) • M.toFun (σ + ((-ε₀ : ℝ) : ℂ) • X) := fun n t => by
    rw [M.map_add, M.map_smul]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_neg]; ring
  obtain ⟨Bp, hBp⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_p
  obtain ⟨Bm, hBm⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_m
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => |Bp| + |Bm| + 1) ?_ ?_ intervalIntegrable_const ?_
  · refine Eventually.of_forall fun n => ?_
    have hdiv : ContinuousOn (fun t : ℝ => t / (n + 1 : ℝ)) (Set.Icc 0 1) :=
      continuousOn_id.div_const _
    have hmaps : Set.MapsTo (fun t : ℝ => t / (n + 1 : ℝ)) (Set.Icc 0 1) (Set.Icc 0 1) := fun t ht =>
      ⟨div_nonneg ht.1 (by positivity), (div_le_one (by positivity)).mpr (by linarith [ht.2])⟩
    have hc0 := (continuousOn_const (c := (1 : ℝ)) |>.sub continuousOn_id).mul
      ((hcont_p.comp hdiv hmaps).add (hcont_m.comp hdiv hmaps))
    have hmeas0 := (hc0.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
    rw [Set.uIoc_of_le zero_le_one]
    refine hmeas0.congr (Eventually.of_forall fun t => ?_)
    have hp := hreparam_p n t
    have hm := hreparam_m n t
    dsimp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Function.comp_def, id]
    rw [hp, hm]
  · refine Eventually.of_forall fun n => ?_
    refine Eventually.of_forall fun t ht => ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hu : t / (n + 1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht.1.le (by positivity), (div_le_one (by positivity)).mpr (by linarith [ht.2])⟩
    rw [hreparam_p n t, hreparam_m n t, norm_mul, Real.norm_of_nonneg (by linarith [ht.2])]
    have h1 : ‖bkmMetric (M.toFun X) (((1 - t / (n + 1 : ℝ) : ℝ) : ℂ) • M.toFun σ +
        ((t / (n + 1 : ℝ) : ℝ) : ℂ) • M.toFun ρp0)‖ ≤ Bp := hBp _ hu
    have h2 : ‖bkmMetric (M.toFun X) (((1 - t / (n + 1 : ℝ) : ℝ) : ℂ) • M.toFun σ +
        ((t / (n + 1 : ℝ) : ℝ) : ℂ) • M.toFun ρm0)‖ ≤ Bm := hBm _ hu
    have h1t : 1 - t ≤ 1 := by linarith [ht.1]
    have h0t : 0 ≤ 1 - t := by linarith [ht.2]
    have hnorm_sum : ‖bkmMetric (M.toFun X) (((1 - t / (n + 1 : ℝ) : ℝ) : ℂ) • M.toFun σ +
        ((t / (n + 1 : ℝ) : ℝ) : ℂ) • M.toFun ρp0) +
        bkmMetric (M.toFun X) (((1 - t / (n + 1 : ℝ) : ℝ) : ℂ) • M.toFun σ +
        ((t / (n + 1 : ℝ) : ℝ) : ℂ) • M.toFun ρm0)‖ ≤ |Bp| + |Bm| + 1 := by
      calc _ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
        _ ≤ Bp + Bm := add_le_add h1 h2
        _ ≤ |Bp| + |Bm| + 1 := by linarith [le_abs_self Bp, le_abs_self Bm]
    calc (1 - t) * ‖_‖ ≤ 1 * (|Bp| + |Bm| + 1) :=
          mul_le_mul h1t hnorm_sum (norm_nonneg _) zero_le_one
      _ = |Bp| + |Bm| + 1 := one_mul _
  · refine Eventually.of_forall fun t ht => ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have htend_u : Tendsto (fun n : ℕ => t / (n + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hmem : ∀ n : ℕ, t / (n + 1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun n =>
      ⟨div_nonneg ht.1.le (by positivity), (div_le_one (by positivity)).mpr (by linarith [ht.2])⟩
    have htend_in : Tendsto (fun n : ℕ => t / (n + 1 : ℝ)) atTop (𝓝[Set.Icc 0 1] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_u (Eventually.of_forall hmem)
    have hp0 := (hcont_p 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp htend_in
    have hm0 := (hcont_m 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp htend_in
    have hval0 : ((1 - (0 : ℝ) : ℝ) : ℂ) • M.toFun σ + ((0 : ℝ) : ℂ) • M.toFun ρp0 = M.toFun σ := by simp
    have hval0m : ((1 - (0 : ℝ) : ℝ) : ℂ) • M.toFun σ + ((0 : ℝ) : ℂ) • M.toFun ρm0 = M.toFun σ := by simp
    rw [hval0] at hp0
    rw [hval0m] at hm0
    have hcomb := (tendsto_const_nhds (x := 1 - t)).mul (hp0.add hm0)
    refine hcomb.congr fun n => ?_
    dsimp only [Function.comp_def]
    rw [← hreparam_p n t, ← hreparam_m n t]

/-- **Lemma 1, 1) ⇒ 3)**: Less-noisy dominance implies BKM Fisher-metric dominance. -/
theorem lem_bkm_equiv_1_to_3 {I O₁ O₂ : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype O₁] [DecidableEq O₁] [Nonempty O₁] [Fintype O₂] [DecidableEq O₂] [Nonempty O₂]
    {M₁ : FaithfulChannelMap I O₁} {M₂ : FaithfulChannelMap I O₂}
    (h1 : IsLessNoisy M₁ M₂) : IsBkmDominated M₁ M₂ := by
  intro σ X hσ hσtr hXH hXtr
  let S : Finset ℝ := Finset.univ.image (fun k => hσ.isHermitian.eigenvalues k)
  have hSne : S.Nonempty := Finset.univ_nonempty.image _
  let m₀ : ℝ := S.min' hSne
  have hm₀_pos : 0 < m₀ := by
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.min'_mem S hSne)
    dsimp only [m₀]; rw [← hk]; exact hσ.eigenvalues_pos k
  let MX : ℝ := (∑ i : I, ∑ j : I, ‖X i j‖) + 1
  have hMX_pos : 0 < MX := by
    have : 0 ≤ ∑ i : I, ∑ j : I, ‖X i j‖ :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
    linarith
  let ε₀ : ℝ := m₀ / (2 * MX)
  have hε₀_pos : 0 < ε₀ := div_pos hm₀_pos (by linarith)
  have hpm_spos : ∀ c : ℝ, |c| ≤ ε₀ → IsStrictlyPos (σ + (c : ℂ) • X) := by
    intro c hc
    have hH : (σ + (c : ℂ) • X).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        hσ.isHermitian.eq, hXH.eq]; simp
    have heig : ∀ k : I, m₀ / 2 ≤ hH.eigenvalues k := by
      intro k
      let v : I → ℂ := fun i => (hH.eigenvectorUnitary : Matrix I I ℂ) i k
      have hv_norm : star v ⬝ᵥ v = 1 := eigenvec_norm_one hH k
      have hv_re : (star v ⬝ᵥ v).re = 1 := by rw [hv_norm, Complex.one_re]
      have hσ_lb : m₀ ≤ (star v ⬝ᵥ σ.mulVec v).re :=
        isStrictlyPos_quad_lower_bound hσ
          (fun j => Finset.min'_le S _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))) v hv_re
      have hv_le : ∀ i : I, ‖v i‖ ≤ 1 := by
        intro i
        have hsq : ‖v i‖ ^ 2 ≤ 1 := by
          rw [← hv_re]
          have hsum : (star v ⬝ᵥ v).re = ∑ j : I, ‖v j‖ ^ 2 := by
            simp only [dotProduct, Pi.star_apply, Complex.re_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
          rw [hsum]
          exact Finset.single_le_sum (fun j _ => sq_nonneg (‖v j‖)) (Finset.mem_univ i)
        nlinarith [norm_nonneg (v i)]
      have hX_bd : |(star v ⬝ᵥ X.mulVec v).re| ≤ MX := by
        calc |(star v ⬝ᵥ X.mulVec v).re|
            ≤ ‖star v ⬝ᵥ X.mulVec v‖ := Complex.abs_re_le_norm _
          _ = ‖∑ i : I, ∑ j : I, star (v i) * X i j * v j‖ := by
              congr 1; simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          _ ≤ ∑ i : I, ∑ j : I, ‖X i j‖ := by
              refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)).trans
                (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
              rw [norm_mul, norm_mul, norm_star]
              have : ‖v i‖ * ‖X i j‖ * ‖v j‖ ≤ 1 * ‖X i j‖ * 1 :=
                mul_le_mul (mul_le_mul (hv_le i) le_rfl (norm_nonneg _) zero_le_one)
                  (hv_le j) (norm_nonneg _) (by positivity)
              linarith
          _ ≤ MX := by linarith
      have hquad_eq : (star v ⬝ᵥ (σ + (c : ℂ) • X).mulVec v).re = hH.eigenvalues k := by
        rw [eigenvec_mulVec hH k, dotProduct_smul, hv_norm, smul_eq_mul, mul_one, Complex.ofReal_re]
      rw [← hquad_eq, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
      have herr : |c * (star v ⬝ᵥ X.mulVec v).re| ≤ m₀ / 2 := by
        rw [abs_mul]
        calc |c| * |(star v ⬝ᵥ X.mulVec v).re| ≤ ε₀ * MX :=
              mul_le_mul hc hX_bd (abs_nonneg _) hε₀_pos.le
          _ = m₀ / 2 := by dsimp only [ε₀]; field_simp [hMX_pos.ne']
      linarith [(abs_le.mp herr).1]
    exact ⟨hH.posSemidef_iff_eigenvalues_nonneg.mpr (fun k => le_trans (half_pos hm₀_pos).le (heig k)),
      fun k => lt_of_lt_of_le (half_pos hm₀_pos) (heig k)⟩
  have hineq_eps : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      (∫ t in (0 : ℝ)..1, (1 - t) *
        (bkmMetric (M₁.toFun X) (M₁.toFun σ + ((t * ε : ℝ) : ℂ) • M₁.toFun X) +
         bkmMetric (M₁.toFun X) (M₁.toFun σ + ((-(t * ε) : ℝ) : ℂ) • M₁.toFun X))) ≤
      (∫ t in (0 : ℝ)..1, (1 - t) *
        (bkmMetric (M₂.toFun X) (M₂.toFun σ + ((t * ε : ℝ) : ℂ) • M₂.toFun X) +
         bkmMetric (M₂.toFun X) (M₂.toFun σ + ((-(t * ε) : ℝ) : ℂ) • M₂.toFun X))) := by
    intro ε hε hεle
    have hρp_sp : IsStrictlyPos (σ + (ε : ℂ) • X) := hpm_spos ε (by rw [abs_of_pos hε]; exact hεle)
    have hρm_sp : IsStrictlyPos (σ + ((-ε : ℝ) : ℂ) • X) := hpm_spos (-ε) (by rw [abs_neg, abs_of_pos hε]; exact hεle)
    have hρp_tr : (σ + (ε : ℂ) • X).trace = 1 := by simp [Matrix.trace_add, Matrix.trace_smul, hσtr, hXtr]
    have hρm_tr : (σ + ((-ε : ℝ) : ℂ) • X).trace = 1 := by simp [Matrix.trace_add, Matrix.trace_smul, hσtr, hXtr]
    have hρ_dm : ∀ x : Fin 2, IsDensityMatrix (![σ + (ε : ℂ) • X, σ + ((-ε : ℝ) : ℂ) • X] x) := fun x => by
      fin_cases x
      · exact ⟨hρp_sp.posSemidef, hρp_tr⟩
      · exact ⟨hρm_sp.posSemidef, hρm_tr⟩
    have hln := h1 2 (fun _ => 1 / 2) ![σ + (ε : ℂ) • X, σ + ((-ε : ℝ) : ℂ) • X]
      (fun _ => by norm_num) (by rw [Fin.sum_univ_two]; norm_num) hρ_dm
    rw [holevoNat_binary_perturb_eq M₁ hσ hσtr hXH hXtr hρp_sp hρm_sp,
      holevoNat_binary_perturb_eq M₂ hσ hσtr hXH hXtr hρp_sp hρm_sp] at hln
    exact le_of_mul_le_mul_left hln (div_pos (sq_pos_of_pos hε) zero_lt_two)
  have hρp0 : IsStrictlyPos (σ + (ε₀ : ℂ) • X) := hpm_spos ε₀ (by rw [abs_of_pos hε₀_pos])
  have hρm0 : IsStrictlyPos (σ + ((-ε₀ : ℝ) : ℂ) • X) := hpm_spos (-ε₀) (by rw [abs_neg, abs_of_pos hε₀_pos])
  exact le_of_tendsto_of_tendsto
    (tendsto_bkm_binary_integral M₁ hσ hXH hρp0 hρm0)
    (tendsto_bkm_binary_integral M₂ hσ hXH hρp0 hρm0)
    (Eventually.of_forall fun n => hineq_eps (ε₀ / (n + 1 : ℝ)) (div_pos hε₀_pos (by positivity))
      (div_le_self hε₀_pos.le (by linarith)))

/-- **Lemma 1, 3) ⇒ 2) (faithful states)**. -/
theorem lem_bkm_equiv_3_to_2_faithful {I O₁ O₂ : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype O₁] [DecidableEq O₁] [Nonempty O₁] [Fintype O₂] [DecidableEq O₂] [Nonempty O₂]
    {M₁ : FaithfulChannelMap I O₁} {M₂ : FaithfulChannelMap I O₂}
    (h3 : IsBkmDominated M₁ M₂)
    {ρ σ : Matrix I I ℂ} (hρ : IsStrictlyPos ρ) (hσ : IsStrictlyPos σ)
    (hρtr : ρ.trace = 1) (hσtr : σ.trace = 1) :
    relEntNat (M₁.toFun ρ) (M₁.toFun σ) ≤ relEntNat (M₂.toFun ρ) (M₂.toFun σ) := by
  rw [relEntNat_eq_bkm_integral (M₁.map_strictlyPos hρ) (M₁.map_strictlyPos hσ)
      (by rw [M₁.map_trace, hρtr]) (by rw [M₁.map_trace, hσtr]),
    relEntNat_eq_bkm_integral (M₂.map_strictlyPos hρ) (M₂.map_strictlyPos hσ)
      (by rw [M₂.map_trace, hρtr]) (by rw [M₂.map_trace, hσtr])]
  have hΔH : (ρ - σ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, hρ.isHermitian.eq, hσ.isHermitian.eq]
  have hΔtr : (ρ - σ).trace = 0 := by rw [Matrix.trace_sub, hρtr, hσtr, sub_self]
  refine intervalIntegral.integral_mono_on zero_le_one
    (((continuousOn_const.sub continuousOn_id).mul
      (bkmMetric_continuousOn_segment (M₁.map_strictlyPos hρ) (M₁.map_strictlyPos hσ)
        (by rw [← M₁.map_sub]; exact M₁.map_hermitian hΔH))).intervalIntegrable_of_Icc zero_le_one)
    (((continuousOn_const.sub continuousOn_id).mul
      (bkmMetric_continuousOn_segment (M₂.map_strictlyPos hρ) (M₂.map_strictlyPos hσ)
        (by rw [← M₂.map_sub]; exact M₂.map_hermitian hΔH))).intervalIntegrable_of_Icc zero_le_one)
    fun t ht => ?_
  have hω_sp : IsStrictlyPos (((1 - t : ℝ) : ℂ) • σ + (t : ℂ) • ρ) := by
    obtain ⟨δ, _, hδ, _, hω⟩ := isStrictlyPos_segment_uniform hρ hσ
    exact (hω t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1
  have hω_tr : (((1 - t : ℝ) : ℂ) • σ + (t : ℂ) • ρ).trace = 1 := by
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hσtr, hρtr]
    simp [Complex.ofReal_sub, Complex.ofReal_one]
  have hM1_sub : M₁.toFun ρ - M₁.toFun σ = M₁.toFun (ρ - σ) := (M₁.map_sub ρ σ).symm
  have hM2_sub : M₂.toFun ρ - M₂.toFun σ = M₂.toFun (ρ - σ) := (M₂.map_sub ρ σ).symm
  have hM1_ω : ((1 - t : ℝ) : ℂ) • M₁.toFun σ + (t : ℂ) • M₁.toFun ρ =
      M₁.toFun (((1 - t : ℝ) : ℂ) • σ + (t : ℂ) • ρ) := by
    rw [M₁.map_add, M₁.map_smul, M₁.map_smul]
  have hM2_ω : ((1 - t : ℝ) : ℂ) • M₂.toFun σ + (t : ℂ) • M₂.toFun ρ =
      M₂.toFun (((1 - t : ℝ) : ℂ) • σ + (t : ℂ) • ρ) := by
    rw [M₂.map_add, M₂.map_smul, M₂.map_smul]
  rw [hM1_sub, hM2_sub, hM1_ω, hM2_ω]
  exact mul_le_mul_of_nonneg_left (h3 _ _ hω_sp hω_tr hΔH hΔtr) (by linarith [ht.2])

/-- Relative-entropy dominance on faithful input pairs extends to all pairs with finite
output relative entropies. -/
theorem relEntDominated_of_faithful_pairs {I O₁ O₂ : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype O₁] [DecidableEq O₁] [Nonempty O₁] [Fintype O₂] [DecidableEq O₂] [Nonempty O₂]
    {M₁ : FaithfulChannelMap I O₁} {M₂ : FaithfulChannelMap I O₂}
    (hfaithful : ∀ {ρ σ : Matrix I I ℂ}, IsStrictlyPos ρ → IsStrictlyPos σ →
      ρ.trace = 1 → σ.trace = 1 →
      relEntNat (M₁.toFun ρ) (M₁.toFun σ) ≤ relEntNat (M₂.toFun ρ) (M₂.toFun σ)) :
    IsRelEntDominated M₁ M₂ := by
  intro ρ σ hρdm hσdm hsupp1 hsupp2
  let d : ℝ := (Fintype.card I : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  let τ : Matrix I I ℂ := ((d⁻¹ : ℝ) : ℂ) • (1 : Matrix I I ℂ)
  have hτ_sp : IsStrictlyPos τ := by
    have h1_sp : IsStrictlyPos (1 : Matrix I I ℂ) := by
      refine ⟨Matrix.PosSemidef.one, fun j => ?_⟩
      have hH := Matrix.PosSemidef.one (n := I) (R := ℂ) |>.isHermitian
      let v : I → ℂ := fun i => (hH.eigenvectorUnitary : Matrix I I ℂ) i j
      have hv_norm : star v ⬝ᵥ v = 1 := eigenvec_norm_one hH j
      have hq : (star v ⬝ᵥ (1 : Matrix I I ℂ).mulVec v).re = hH.eigenvalues j := by
        rw [eigenvec_mulVec hH j, dotProduct_smul, hv_norm, smul_eq_mul, mul_one, Complex.ofReal_re]
      rw [Matrix.one_mulVec, hv_norm, Complex.one_re] at hq
      change 0 < hH.eigenvalues j; linarith
    exact isStrictlyPos_smul h1_sp (inv_pos.mpr hd_pos)
  have hτ_tr : τ.trace = 1 := by
    dsimp only [τ]
    rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    have hcard : (Fintype.card I : ℂ) = (d : ℂ) := rfl
    rw [hcard, ← Complex.ofReal_mul, inv_mul_cancel₀ hd_pos.ne', Complex.ofReal_one]
  have hreg_eps : ∀ n : ℕ,
      relEntNat (M₁.toFun ρ) (M₁.toFun σ + (((1 / (n + 1 : ℝ)) : ℝ) : ℂ) • 1) ≤
        relEntNat (M₂.toFun ρ) (M₂.toFun σ) := by
    intro n
    let ε : ℝ := 1 / (n + 1 : ℝ)
    have hε_pos : 0 < ε := by positivity
    let A := M₁.toFun ρ
    let B := M₁.toFun σ
    let A0 := M₁.toFun τ
    let B0 := M₁.toFun τ
    have hA_psd : A.PosSemidef := M₁.map_posSemidef hρdm.1
    have hB_psd : B.PosSemidef := M₁.map_posSemidef hσdm.1
    have hA0_sp : IsStrictlyPos A0 := M₁.map_strictlyPos hτ_sp
    have hB_eps_sp : IsStrictlyPos (B + (ε : ℂ) • 1) :=
      posSemidef_add_smul_one_strictlyPos hB_psd hε_pos
    let δ : ℕ → ℝ := fun k => 1 / (k + 2 : ℝ)
    have hδ_pos : ∀ k, 0 < δ k := fun k => by dsimp [δ]; positivity
    have hδ_lt : ∀ k, δ k < 1 := fun k => by
      dsimp [δ]; rw [div_lt_one (by positivity)]; linarith
    let Aδ : ℕ → Matrix O₁ O₁ ℂ := fun k => ((1 - δ k : ℝ) : ℂ) • A + (δ k : ℂ) • A0
    let Bδ : ℕ → Matrix O₁ O₁ ℂ := fun k => ((1 - δ k : ℝ) : ℂ) • B + (δ k : ℂ) • B0
    have hupper : ∀ k : ℕ,
        relEntNat (Aδ k) (Bδ k + (ε : ℂ) • 1) ≤ (1 - δ k) * relEntNat (M₂.toFun ρ) (M₂.toFun σ) := by
      intro k
      let ρk := ((1 - δ k : ℝ) : ℂ) • ρ + (δ k : ℂ) • τ
      let σk := ((1 - δ k : ℝ) : ℂ) • σ + (δ k : ℂ) • τ
      have hρk_sp : IsStrictlyPos ρk :=
        isStrictlyPos_add_psd_left
          (hρdm.1.smul (Complex.zero_le_real.mpr (by linarith [hδ_lt k])))
          (isStrictlyPos_smul hτ_sp (hδ_pos k))
      have hσk_sp : IsStrictlyPos σk :=
        isStrictlyPos_add_psd_left
          (hσdm.1.smul (Complex.zero_le_real.mpr (by linarith [hδ_lt k])))
          (isStrictlyPos_smul hτ_sp (hδ_pos k))
      have hρk_tr : ρk.trace = 1 := by
        simp [ρk, Matrix.trace_add, Matrix.trace_smul, hρdm.2, hτ_tr, Complex.ofReal_sub, Complex.ofReal_one]
      have hσk_tr : σk.trace = 1 := by
        simp [σk, Matrix.trace_add, Matrix.trace_smul, hσdm.2, hτ_tr, Complex.ofReal_sub, Complex.ofReal_one]
      have hAδ_eq : Aδ k = M₁.toFun ρk := by
        change ((1 - δ k : ℝ) : ℂ) • M₁.toFun ρ + (δ k : ℂ) • M₁.toFun τ =
          M₁.toFun (((1 - δ k : ℝ) : ℂ) • ρ + (δ k : ℂ) • τ)
        rw [M₁.map_add, M₁.map_smul ((1 - δ k : ℝ) : ℂ) ρ, M₁.map_smul (δ k : ℂ) τ]
      have hBδ_eq : Bδ k = M₁.toFun σk := by
        change ((1 - δ k : ℝ) : ℂ) • M₁.toFun σ + (δ k : ℂ) • M₁.toFun τ =
          M₁.toFun (((1 - δ k : ℝ) : ℂ) • σ + (δ k : ℂ) • τ)
        rw [M₁.map_add, M₁.map_smul ((1 - δ k : ℝ) : ℂ) σ, M₁.map_smul (δ k : ℂ) τ]
      have hmono : relEntNat (Aδ k) (Bδ k + (ε : ℂ) • 1) ≤ relEntNat (Aδ k) (Bδ k) := by
        rw [relEntNat, relEntNat]
        refine mul_le_mul_of_nonneg_left ?_ (Real.log_pos one_lt_two).le
        have hBδ_sp : IsStrictlyPos (Bδ k) := by rw [hBδ_eq]; exact M₁.map_strictlyPos hσk_sp
        have hAδ_sp : IsStrictlyPos (Aδ k) := by rw [hAδ_eq]; exact M₁.map_strictlyPos hρk_sp
        refine qRelEnt_mono_right hAδ_sp.posSemidef hBδ_sp.posSemidef
          (posSemidef_add_smul_one_strictlyPos hBδ_sp.posSemidef hε_pos).posSemidef
          (suppIncluded_of_isStrictlyPos _ hBδ_sp) ?_
        have hdiff : Bδ k + (ε : ℂ) • (1 : Matrix O₁ O₁ ℂ) - Bδ k = (ε : ℂ) • 1 := by abel
        rw [hdiff]
        exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hε_pos.le)
      have hfaith := hfaithful hρk_sp hσk_sp hρk_tr hσk_tr
      rw [← hAδ_eq, ← hBδ_eq] at hfaith
      have hconv : relEntNat (M₂.toFun ρk) (M₂.toFun σk) ≤ (1 - δ k) * relEntNat (M₂.toFun ρ) (M₂.toFun σ) := by
        rw [relEntNat, relEntNat]
        have hq := qRelEnt_convex_sum (Finset.univ : Finset (Fin 2))
          ![1 - δ k, δ k] ![M₂.toFun ρ, M₂.toFun τ] ![M₂.toFun σ, M₂.toFun τ]
          (fun j _ => by fin_cases j <;> simp <;> linarith [hδ_lt k, hδ_pos k])
          (fun j _ => by fin_cases j <;> simp [M₂.map_posSemidef hρdm.1, M₂.map_posSemidef hτ_sp.posSemidef])
          (fun j _ => by fin_cases j <;> simp [M₂.map_posSemidef hσdm.1, M₂.map_posSemidef hτ_sp.posSemidef])
          (fun j _ => by fin_cases j <;> simp [hsupp2, suppIncluded_of_isStrictlyPos _ (M₂.map_strictlyPos hτ_sp)])
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hq
        have hself0 : qRelEnt (M₂.toFun τ) (M₂.toFun τ) = 0 := by
          rw [qRelEnt_eq_trace_log (M₂.map_posSemidef hτ_sp.posSemidef) (M₂.map_posSemidef hτ_sp.posSemidef)
            (suppIncluded_of_isStrictlyPos _ (M₂.map_strictlyPos hτ_sp)), sub_self, Matrix.mul_zero,
            Matrix.trace_zero, Complex.zero_re]
        rw [hself0, mul_zero, add_zero] at hq
        have hM2ρ : M₂.toFun ρk = ((1 - δ k : ℝ) : ℂ) • M₂.toFun ρ + (δ k : ℂ) • M₂.toFun τ := by
          dsimp only [ρk]; rw [M₂.map_add, M₂.map_smul, M₂.map_smul]
        have hM2σ : M₂.toFun σk = ((1 - δ k : ℝ) : ℂ) • M₂.toFun σ + (δ k : ℂ) • M₂.toFun τ := by
          dsimp only [σk]; rw [M₂.map_add, M₂.map_smul, M₂.map_smul]
        rw [hM2ρ, hM2σ]
        have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
        calc Real.log 2 * qRelEnt _ _ ≤ Real.log 2 * ((1 - δ k) * qRelEnt (M₂.toFun ρ) (M₂.toFun σ)) :=
              mul_le_mul_of_nonneg_left hq hlog2
          _ = (1 - δ k) * (Real.log 2 * qRelEnt (M₂.toFun ρ) (M₂.toFun σ)) := by ring
      exact (hmono.trans hfaith).trans hconv
    have hlower : ∀ k : ℕ,
        (1 - δ k) * (A * matLogNat A).trace.re + δ k * (A0 * matLogNat A0).trace.re +
          (1 - δ k) * Real.log (1 - δ k) + δ k * Real.log (δ k) -
          (Aδ k * matLogNat (Bδ k + (ε : ℂ) • 1)).trace.re ≤
        relEntNat (Aδ k) (Bδ k + (ε : ℂ) • 1) := by
      intro k
      have hAδ_psd : (Aδ k).PosSemidef :=
        (hA_psd.smul (Complex.zero_le_real.mpr (by linarith [hδ_lt k]))).add
          (hA0_sp.posSemidef.smul (Complex.zero_le_real.mpr (hδ_pos k).le))
      have hBδ_psd : (Bδ k).PosSemidef :=
        (hB_psd.smul (Complex.zero_le_real.mpr (by linarith [hδ_lt k]))).add
          (hA0_sp.posSemidef.smul (Complex.zero_le_real.mpr (hδ_pos k).le))
      have hBδ_eps_sp : IsStrictlyPos (Bδ k + (ε : ℂ) • 1) :=
        posSemidef_add_smul_one_strictlyPos hBδ_psd hε_pos
      rw [relEntNat_eq_trace_log hAδ_psd hBδ_eps_sp.posSemidef (suppIncluded_of_isStrictlyPos _ hBδ_eps_sp),
        Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
      have hAδ_sp : IsStrictlyPos (Aδ k) :=
        isStrictlyPos_add_psd_left
          (hA_psd.smul (Complex.zero_le_real.mpr (by linarith [hδ_lt k])))
          (isStrictlyPos_smul hA0_sp (hδ_pos k))
      have hD1 : relEntNat A (Aδ k) ≤ -Real.log (1 - δ k) := by
        have h1 : relEntNat A (Aδ k) ≤ relEntNat A (((1 - δ k : ℝ) : ℂ) • A) := by
          rw [relEntNat, relEntNat]
          refine mul_le_mul_of_nonneg_left ?_ (Real.log_pos one_lt_two).le
          refine qRelEnt_mono_right hA_psd
            (hA_psd.smul (Complex.zero_le_real.mpr (by linarith [hδ_lt k]))) hAδ_psd ?_ ?_
          · intro v hv
            have hne : ((1 - δ k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith [hδ_lt k] : 1 - δ k ≠ 0)
            rw [Matrix.smul_mulVec] at hv
            exact (smul_eq_zero.mp hv).resolve_left hne
          · have : Aδ k - ((1 - δ k : ℝ) : ℂ) • A = (δ k : ℂ) • A0 := by dsimp [Aδ]; abel
            rw [this]; exact hA0_sp.posSemidef.smul (Complex.zero_le_real.mpr (hδ_pos k).le)
        have h2 : relEntNat A (((1 - δ k : ℝ) : ℂ) • A) = -Real.log (1 - δ k) := by
          rw [relEntNat, qRelEnt_smul_right hA_psd hA_psd (fun _ h => h) (by linarith [hδ_lt k])]
          have hself : qRelEnt A A = 0 := by
            rw [qRelEnt_eq_trace_log hA_psd hA_psd (fun _ h => h), sub_self, Matrix.mul_zero,
              Matrix.trace_zero, Complex.zero_re]
          have hAtr : A.trace.re = 1 := by simp [A, M₁.map_trace, hρdm.2]
          rw [hself, hAtr, one_mul, zero_sub, mul_neg, log2,
            mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne']
        linarith
      have hD2 : relEntNat A0 (Aδ k) ≤ -Real.log (δ k) := by
        have h1 : relEntNat A0 (Aδ k) ≤ relEntNat A0 ((δ k : ℂ) • A0) := by
          rw [relEntNat, relEntNat]
          refine mul_le_mul_of_nonneg_left ?_ (Real.log_pos one_lt_two).le
          refine qRelEnt_mono_right hA0_sp.posSemidef
            (hA0_sp.posSemidef.smul (Complex.zero_le_real.mpr (hδ_pos k).le)) hAδ_psd ?_ ?_
          · intro v hv
            have hne : (δ k : ℂ) ≠ 0 := by exact_mod_cast (hδ_pos k).ne'
            rw [Matrix.smul_mulVec] at hv
            exact (smul_eq_zero.mp hv).resolve_left hne
          · have : Aδ k - (δ k : ℂ) • A0 = ((1 - δ k : ℝ) : ℂ) • A := by dsimp [Aδ]; abel
            rw [this]; exact hA_psd.smul (Complex.zero_le_real.mpr (by linarith [hδ_lt k]))
        have h2 : relEntNat A0 ((δ k : ℂ) • A0) = -Real.log (δ k) := by
          rw [relEntNat, qRelEnt_smul_right hA0_sp.posSemidef hA0_sp.posSemidef (fun _ h => h) (hδ_pos k)]
          have hself : qRelEnt A0 A0 = 0 := by
            rw [qRelEnt_eq_trace_log hA0_sp.posSemidef hA0_sp.posSemidef (fun _ h => h), sub_self,
              Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
          have hA0tr : A0.trace.re = 1 := by simp [A0, M₁.map_trace, hτ_tr]
          rw [hself, hA0tr, one_mul, zero_sub, mul_neg, log2,
            mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne']
        linarith
      rw [relEntNat_eq_trace_log hA_psd hAδ_sp.posSemidef (suppIncluded_of_isStrictlyPos _ hAδ_sp),
        Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hD1
      rw [relEntNat_eq_trace_log hA0_sp.posSemidef hAδ_sp.posSemidef (suppIncluded_of_isStrictlyPos _ hAδ_sp),
        Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hD2
      have hlin : (Aδ k * matLogNat (Aδ k)).trace.re =
          (1 - δ k) * (A * matLogNat (Aδ k)).trace.re + δ k * (A0 * matLogNat (Aδ k)).trace.re := by
        dsimp only [Aδ]
        rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add,
          Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.add_re,
          Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      have h1δ : 0 ≤ 1 - δ k := by linarith [hδ_lt k]
      nlinarith [hδ_pos k]
    have hlog_lim : Tendsto (fun k : ℕ => (Aδ k * matLogNat (Bδ k + (ε : ℂ) • 1)).trace.re)
        atTop (𝓝 ((A * matLogNat (B + (ε : ℂ) • 1)).trace.re)) := by
      have hdiff_lim : Tendsto (fun k : ℕ =>
          (Aδ k * (matLogNat (Bδ k + (ε : ℂ) • 1) - matLogNat (B + (ε : ℂ) • 1))).trace)
          atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro η hη
        let C_A : ℝ := (∑ a : O₁, ∑ b : O₁, ‖A a b‖) + (∑ a : O₁, ∑ b : O₁, ‖A0 a b‖) + 1
        let C_B : ℝ := (∑ c : O₁, ∑ d : O₁, ‖(B0 - B) c d‖) + 1
        have hCA : 0 < C_A := by
          have h1 : 0 ≤ ∑ a : O₁, ∑ b : O₁, ‖A a b‖ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
          have h2 : 0 ≤ ∑ a : O₁, ∑ b : O₁, ‖A0 a b‖ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
          linarith
        have hCB : 0 < C_B := by
          have h1 : 0 ≤ ∑ c : O₁, ∑ d : O₁, ‖(B0 - B) c d‖ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
          linarith
        obtain ⟨N, hN⟩ := exists_nat_gt (C_A * C_B / (ε * η))
        refine ⟨N, fun k hk => ?_⟩
        have hBδ_psd : (Bδ k).PosSemidef :=
          (hB_psd.smul (Complex.zero_le_real.mpr (by linarith [hδ_lt k]))).add
            (hA0_sp.posSemidef.smul (Complex.zero_le_real.mpr (hδ_pos k).le))
        have hBδ_eps_sp : IsStrictlyPos (Bδ k + (ε : ℂ) • 1) :=
          posSemidef_add_smul_one_strictlyPos hBδ_psd hε_pos
        rw [dist_zero_right, matLogNat_sub_trace_eq_integral hBδ_eps_sp hB_eps_sp (Aδ k)]
        have hsub_eq : ∀ s : ℝ, 0 ≤ s →
            (Aδ k * (posResolvent (B + (ε : ℂ) • 1) s - posResolvent (Bδ k + (ε : ℂ) • 1) s)).trace =
            (δ k : ℂ) * (Aδ k * posResolvent (B + (ε : ℂ) • 1) s * (B0 - B) * posResolvent (Bδ k + (ε : ℂ) • 1) s).trace := by
          intro s hs
          rw [posResolvent_sub_eq hBδ_eps_sp hB_eps_sp hs]
          have hdiff : (Bδ k + (ε : ℂ) • 1) - (B + (ε : ℂ) • 1) = (δ k : ℂ) • (B0 - B) := by
            ext i j; simp only [Bδ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
              smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]; ring
          rw [hdiff, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
          simp only [Matrix.mul_assoc]
        have heig_add_eps : ∀ {P : Matrix O₁ O₁ ℂ} (hP : P.PosSemidef)
            (hPε : IsStrictlyPos (P + (ε : ℂ) • 1)) (j : O₁),
            ε ≤ hPε.isHermitian.eigenvalues j := by
          intro P hP hPε j
          have hH := hPε.isHermitian
          let v : O₁ → ℂ := fun i => (hH.eigenvectorUnitary : Matrix O₁ O₁ ℂ) i j
          have hv_norm : star v ⬝ᵥ v = 1 := eigenvec_norm_one hH j
          have hq : (star v ⬝ᵥ (P + (ε : ℂ) • 1).mulVec v).re = hH.eigenvalues j := by
            rw [eigenvec_mulVec hH j, dotProduct_smul, hv_norm, smul_eq_mul, mul_one, Complex.ofReal_re]
          rw [← hq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
            dotProduct_smul, smul_eq_mul, hv_norm, mul_one, Complex.add_re, Complex.ofReal_re]
          have hPnn : 0 ≤ (star v ⬝ᵥ P.mulVec v).re := hP.re_dotProduct_nonneg v
          linarith
        have heig1 := heig_add_eps hB_psd hB_eps_sp
        have heig2 := heig_add_eps hBδ_psd hBδ_eps_sp
        have hAδ_sum : ∑ a : O₁, ∑ b : O₁, ‖Aδ k a b‖ ≤ C_A := by
          calc ∑ a : O₁, ∑ b : O₁, ‖Aδ k a b‖
              ≤ ∑ a : O₁, ∑ b : O₁, (‖A a b‖ + ‖A0 a b‖) := by
                refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
                dsimp only [Aδ]
                simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
                refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
                · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hδ_lt k])]
                  nlinarith [norm_nonneg (A a b), hδ_pos k]
                · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hδ_pos k).le]
                  nlinarith [norm_nonneg (A0 a b), hδ_lt k]
            _ ≤ C_A := by simp only [Finset.sum_add_distrib, C_A]; linarith
        have hnorm_le : ∀ s ∈ Set.Ioi (0 : ℝ),
            ‖(Aδ k * (posResolvent (B + (ε : ℂ) • 1) s - posResolvent (Bδ k + (ε : ℂ) • 1) s)).trace‖ ≤
              (δ k * C_A * C_B) * ((ε + s) * (ε + s))⁻¹ := by
          intro s hs
          rw [hsub_eq s (Set.mem_Ioi.mp hs).le, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (hδ_pos k).le]
          have h1 := norm_trace_four_mul_posResolvent_le hB_eps_sp hBδ_eps_sp hε_pos heig1 heig2
            (Set.mem_Ioi.mp hs).le (M := Aδ k) (Δ := B0 - B)
          have h2 : (∑ a : O₁, ∑ b : O₁, ‖Aδ k a b‖) * (∑ c : O₁, ∑ d : O₁, ‖(B0 - B) c d‖) ≤ C_A * C_B :=
            mul_le_mul hAδ_sum (by dsimp [C_B]; linarith)
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hCA.le
          have hinv_nn : 0 ≤ ((ε + s) * (ε + s))⁻¹ :=
            inv_nonneg.mpr (mul_nonneg (by linarith [Set.mem_Ioi.mp hs]) (by linarith [Set.mem_Ioi.mp hs]))
          have h3 : ‖(Aδ k * posResolvent (B + (ε : ℂ) • 1) s * (B0 - B) * posResolvent (Bδ k + (ε : ℂ) • 1) s).trace‖ ≤
              (C_A * C_B) * ((ε + s) * (ε + s))⁻¹ :=
            h1.trans (mul_le_mul_of_nonneg_right h2 hinv_nn)
          calc δ k * ‖_‖ ≤ δ k * ((C_A * C_B) * ((ε + s) * (ε + s))⁻¹) :=
                mul_le_mul_of_nonneg_left h3 (hδ_pos k).le
            _ = (δ k * C_A * C_B) * ((ε + s) * (ε + s))⁻¹ := by ring
        have hint_bd : IntegrableOn (fun s => (δ k * C_A * C_B) * ((ε + s) * (ε + s))⁻¹) (Set.Ioi 0) volume :=
          (integrableOn_Ioi_inv_mul hε_pos hε_pos).const_mul _
        calc ‖∫ s in Set.Ioi (0 : ℝ), (Aδ k * (posResolvent (B + (ε : ℂ) • 1) s - posResolvent (Bδ k + (ε : ℂ) • 1) s)).trace‖
            ≤ ∫ s in Set.Ioi (0 : ℝ), ‖(Aδ k * (posResolvent (B + (ε : ℂ) • 1) s - posResolvent (Bδ k + (ε : ℂ) • 1) s)).trace‖ :=
              MeasureTheory.norm_integral_le_integral_norm _
          _ ≤ ∫ s in Set.Ioi (0 : ℝ), (δ k * C_A * C_B) * ((ε + s) * (ε + s))⁻¹ := by
              refine setIntegral_mono_on (integrableOn_trace_mul_posResolvent_sub hBδ_eps_sp hB_eps_sp (Aδ k)).norm
                hint_bd measurableSet_Ioi hnorm_le
          _ = δ k * C_A * C_B * ε⁻¹ := by
              rw [MeasureTheory.integral_const_mul, integral_Ioi_inv_mul_eq_inv_logMean hε_pos hε_pos,
                logMean_self]
          _ < η := by
              have hkN : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
              have hden : C_A * C_B / (ε * η) < (k + 2 : ℝ) := by linarith
              have h1 : C_A * C_B < (k + 2 : ℝ) * (ε * η) := (div_lt_iff₀ (mul_pos hε_pos hη)).mp hden
              dsimp only [δ]
              rw [div_eq_mul_inv, one_mul]
              have hkp : (0 : ℝ) < (k + 2 : ℝ) := by positivity
              calc (k + 2 : ℝ)⁻¹ * C_A * C_B * ε⁻¹
                  = (C_A * C_B) / ((k + 2 : ℝ) * ε) := by field_simp [hkp.ne', hε_pos.ne']
                _ < η := by rw [div_lt_iff₀ (mul_pos hkp hε_pos)]; linarith
      have hterm2 : Tendsto (fun k : ℕ => (Aδ k * matLogNat (B + (ε : ℂ) • 1)).trace.re)
          atTop (𝓝 ((A * matLogNat (B + (ε : ℂ) • 1)).trace.re)) := by
        have hδ0 : Tendsto δ atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hlin : ∀ k : ℕ, (Aδ k * matLogNat (B + (ε : ℂ) • 1)).trace.re =
            (1 - δ k) * (A * matLogNat (B + (ε : ℂ) • 1)).trace.re +
            δ k * (A0 * matLogNat (B + (ε : ℂ) • 1)).trace.re := fun k => by
          dsimp only [Aδ]
          rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add,
            Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.add_re,
            Complex.re_ofReal_mul, Complex.re_ofReal_mul]
        simp_rw [hlin]
        have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hδ0).mul
          (tendsto_const_nhds (x := (A * matLogNat (B + (ε : ℂ) • 1)).trace.re))
          |>.add (hδ0.mul (tendsto_const_nhds (x := (A0 * matLogNat (B + (ε : ℂ) • 1)).trace.re)))
        simpa using h
      have hdiff_re : Tendsto (fun k : ℕ =>
          (Aδ k * (matLogNat (Bδ k + (ε : ℂ) • 1) - matLogNat (B + (ε : ℂ) • 1))).trace.re)
          atTop (𝓝 0) := by
        have h := Complex.continuous_re.continuousAt.tendsto.comp hdiff_lim
        simpa [Function.comp_def] using h
      have hsum := hdiff_re.add hterm2
      rw [zero_add] at hsum
      refine hsum.congr fun k => ?_
      rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]; ring
    have hδ0 : Tendsto δ atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlower_lim : Tendsto (fun k : ℕ =>
        (1 - δ k) * (A * matLogNat A).trace.re + δ k * (A0 * matLogNat A0).trace.re +
          (1 - δ k) * Real.log (1 - δ k) + δ k * Real.log (δ k) -
          (Aδ k * matLogNat (Bδ k + (ε : ℂ) • 1)).trace.re)
        atTop (𝓝 (relEntNat A (B + (ε : ℂ) • 1))) := by
      have h1 : Tendsto (fun k => (1 - δ k) * (A * matLogNat A).trace.re) atTop (𝓝 ((A * matLogNat A).trace.re)) := by
        have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hδ0).mul
          (tendsto_const_nhds (x := (A * matLogNat A).trace.re))
        simpa using h
      have h2 : Tendsto (fun k => δ k * (A0 * matLogNat A0).trace.re) atTop (𝓝 0) := by
        have h := hδ0.mul (tendsto_const_nhds (x := (A0 * matLogNat A0).trace.re))
        simpa using h
      have h3 : Tendsto (fun k => (1 - δ k) * Real.log (1 - δ k)) atTop (𝓝 0) := by
        have h1δ : Tendsto (fun k => 1 - δ k) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hδ0
        have hlog1 : Tendsto (fun k => Real.log (1 - δ k)) atTop (𝓝 0) := by
          have h := (Real.continuousAt_log one_ne_zero).tendsto.comp h1δ
          simpa [Function.comp_def, Real.log_one] using h
        simpa using h1δ.mul hlog1
      have h4 : Tendsto (fun k => δ k * Real.log (δ k)) atTop (𝓝 0) := by
        have h := (Real.continuous_mul_log.tendsto 0).comp hδ0
        simpa [Function.comp_def] using h
      have hcomb := (((h1.add h2).add h3).add h4).sub hlog_lim
      rw [add_zero, add_zero, add_zero] at hcomb
      have heq_target : (A * matLogNat A).trace.re - (A * matLogNat (B + (ε : ℂ) • 1)).trace.re =
          relEntNat A (B + (ε : ℂ) • 1) := by
        rw [relEntNat_eq_trace_log hA_psd hB_eps_sp.posSemidef (suppIncluded_of_isStrictlyPos _ hB_eps_sp),
          Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
      rwa [heq_target] at hcomb
    have hupper_lim : Tendsto (fun k : ℕ => (1 - δ k) * relEntNat (M₂.toFun ρ) (M₂.toFun σ))
        atTop (𝓝 (relEntNat (M₂.toFun ρ) (M₂.toFun σ))) := by
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hδ0).mul
        (tendsto_const_nhds (x := relEntNat (M₂.toFun ρ) (M₂.toFun σ)))
      simpa using h
    exact le_of_tendsto_of_tendsto hlower_lim hupper_lim
      (Eventually.of_forall fun k => (hlower k).trans (hupper k))
  have hlim_n : Tendsto (fun n : ℕ => relEntNat (M₁.toFun ρ) (M₁.toFun σ + (((1 / (n + 1 : ℝ)) : ℝ) : ℂ) • 1))
      atTop (𝓝 (relEntNat (M₁.toFun ρ) (M₁.toFun σ))) := by
    unfold relEntNat
    exact tendsto_const_nhds.mul
      (qRelEnt_add_smul_one_tendsto (M₁.map_posSemidef hρdm.1) (M₁.map_posSemidef hσdm.1) hsupp1)
  exact le_of_tendsto hlim_n (Eventually.of_forall hreg_eps)

/-- **Lemma 1, 3) ⇒ 2) (all states)**. -/
theorem lem_bkm_equiv_3_to_2 {I O₁ O₂ : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype O₁] [DecidableEq O₁] [Nonempty O₁] [Fintype O₂] [DecidableEq O₂] [Nonempty O₂]
    {M₁ : FaithfulChannelMap I O₁} {M₂ : FaithfulChannelMap I O₂}
    (h3 : IsBkmDominated M₁ M₂) : IsRelEntDominated M₁ M₂ :=
  relEntDominated_of_faithful_pairs (lem_bkm_equiv_3_to_2_faithful h3)

/-- **Lemma 1 (`lem:bkm-equiv`)**: Equivalence of Holevo (`IsLessNoisy`), relative-entropy
(`IsRelEntDominated`), and BKM (`IsBkmDominated`) channel orders on finite-dimensional spaces. -/
theorem lem_bkm_equiv {I O₁ O₂ : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype O₁] [DecidableEq O₁] [Nonempty O₁] [Fintype O₂] [DecidableEq O₂] [Nonempty O₂]
    (M₁ : FaithfulChannelMap I O₁) (M₂ : FaithfulChannelMap I O₂) :
    (IsLessNoisy M₁ M₂ ↔ IsRelEntDominated M₁ M₂) ∧
    (IsRelEntDominated M₁ M₂ ↔ IsBkmDominated M₁ M₂) :=
  ⟨⟨fun h1 => lem_bkm_equiv_3_to_2 (lem_bkm_equiv_1_to_3 h1), lem_bkm_equiv_2_to_1⟩,
   ⟨fun h2 => lem_bkm_equiv_1_to_3 (lem_bkm_equiv_2_to_1 h2), lem_bkm_equiv_3_to_2⟩⟩

end BkmEquiv

end

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
