import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.UmegakiBasic

open scoped Matrix BigOperators Topology ComplexOrder
open MeasureTheory Set Filter InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.QuantumSdpiProductBoundaries

noncomputable section

attribute [local instance] Classical.propDecidable

lemma posDef_inv_anti {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hle : (B - A).PosSemidef) :
    (A⁻¹ - B⁻¹).PosSemidef := by
  -- Use `X := A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹`? Even simpler:
  -- Let `A^{1/2}` be `hA.isHermitian` square root `S = U diag(√λ) Uᴴ`, so `S * S = A`, `Sᴴ = S`, `S.PosDef`.
  -- Then `S⁻¹ B S⁻¹ ≥ I`, so its eigenvalues are `≥ 1`, hence `(S⁻¹ B S⁻¹)⁻¹ ≤ I`,
  -- i.e. `S B⁻¹ S ≤ I`, and conjugating by `S⁻¹` gives `B⁻¹ ≤ S⁻¹ * S⁻¹ = A⁻¹`!
  let hAH := hA.isHermitian
  let U := hermEigUnitary hAH
  let S := U * Matrix.diagonal (fun i => (Real.sqrt (hAH.eigenvalues i) : ℂ)) * Uᴴ
  let Si := U * Matrix.diagonal (fun i => ((Real.sqrt (hAH.eigenvalues i))⁻¹ : ℂ)) * Uᴴ
  have hS_H : Sᴴ = S := by
    simp only [S, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    rfl
  have hSi_H : Siᴴ = Si := by
    simp only [Si, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  have hS_sq : S * S = A := by
    simp only [S, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hermEigUnitary_mul_self, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    conv_rhs => rw [hermEig_spectral hAH]
    simp only [Matrix.mul_assoc]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, ← Complex.ofReal_mul, Real.mul_self_sqrt (hA.eigenvalues_pos i).le]
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hS_Si : S * Si = 1 := by
    simp only [S, Si, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hermEigUnitary_mul_self, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    have hdiag : Matrix.diagonal (fun i => (Real.sqrt (hAH.eigenvalues i) : ℂ) *
        ((Real.sqrt (hAH.eigenvalues i))⁻¹ : ℂ)) = 1 := by
      rw [← Matrix.diagonal_one]; congr 1; ext i
      rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hA.eigenvalues_pos i)).ne')]
    rw [hdiag, Matrix.one_mul, hermEigUnitary_self_mul]
  have hSi_S : Si * S = 1 := mul_eq_one_comm.mp hS_Si
  have hSi_sq : Si * Si = A⁻¹ := by
    have hinv : A * (Si * Si) = 1 := by
      rw [← hS_sq, Matrix.mul_assoc, ← Matrix.mul_assoc S Si, hS_Si, Matrix.one_mul, hS_Si]
    exact Matrix.inv_eq_right_inv hinv |>.symm
  let C := Si * B * Si
  have hC_ge1 : (C - 1).PosSemidef := by
    have h1 : C - 1 = Si * (B - A) * Siᴴ := by
      rw [hSi_H, Matrix.mul_sub, Matrix.sub_mul, ← hS_sq]
      have : Si * (S * S) * Si = 1 := by
        calc Si * (S * S) * Si = (Si * S) * (S * Si) := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hSi_S, hS_Si, Matrix.mul_one]
      rw [this]
    rw [h1]
    exact hle.mul_mul_conjTranspose_same Si
  have hC_pos : C.PosDef := by
    have : C = 1 + (C - 1) := by abel
    rw [this]
    exact Matrix.PosDef.one.add_posSemidef hC_ge1
  have hC_inv_le1 : (1 - C⁻¹).PosSemidef := by
    have hCH := hC_pos.isHermitian
    let V := hermEigUnitary hCH
    have hspec := hermEig_spectral hCH
    have heig_ge1 : ∀ i, 1 ≤ hCH.eigenvalues i := fun i => by
      have h1 : (Vᴴ * (C - 1) * V).PosSemidef := by
        simpa [Matrix.conjTranspose_conjTranspose] using hC_ge1.mul_mul_conjTranspose_same Vᴴ
      have hd := h1.diag_nonneg (i := i)
      have hmat : Vᴴ * (C - 1) * V = Matrix.diagonal (fun j => ((hCH.eigenvalues j - 1 : ℝ) : ℂ)) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hermEigUnitary_mul_self]
        have hV : Vᴴ * C * V = Matrix.diagonal (fun i => (hCH.eigenvalues i : ℂ)) := by
          calc Vᴴ * C * V = Vᴴ * (V * Matrix.diagonal (fun i => (hCH.eigenvalues i : ℂ)) * Vᴴ) * V := by rw [← hspec]
            _ = (Vᴴ * V) * Matrix.diagonal (fun i => (hCH.eigenvalues i : ℂ)) * (Vᴴ * V) := by
                simp only [Matrix.mul_assoc]
            _ = Matrix.diagonal (fun i => (hCH.eigenvalues i : ℂ)) := by
                rw [hermEigUnitary_mul_self, Matrix.one_mul, Matrix.mul_one]
        rw [hV, ← Matrix.diagonal_one, Matrix.diagonal_sub]
        congr 1; ext j; simp
      rw [hmat, Matrix.diagonal_apply_eq] at hd
      have hre := (Complex.le_def.mp hd).1
      rw [Complex.zero_re, Complex.ofReal_re] at hre
      linarith
    have hCinv : C⁻¹ = V * Matrix.diagonal (fun i => ((hCH.eigenvalues i)⁻¹ : ℂ)) * Vᴴ := by
      refine Matrix.inv_eq_right_inv ?_
      have h1 : Matrix.diagonal (fun i => (hCH.eigenvalues i : ℂ) * ((hCH.eigenvalues i)⁻¹ : ℂ)) = 1 := by
        rw [← Matrix.diagonal_one]; congr 1; ext i
        rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hC_pos.eigenvalues_pos i).ne')]
      calc C * (V * Matrix.diagonal (fun i => ((hCH.eigenvalues i)⁻¹ : ℂ)) * Vᴴ)
          = (V * Matrix.diagonal (fun i => (hCH.eigenvalues i : ℂ)) * Vᴴ) *
            (V * Matrix.diagonal (fun i => ((hCH.eigenvalues i)⁻¹ : ℂ)) * Vᴴ) := by rw [← hspec]
        _ = V * (Matrix.diagonal (fun i => (hCH.eigenvalues i : ℂ)) * ((Vᴴ * V) *
            Matrix.diagonal (fun i => ((hCH.eigenvalues i)⁻¹ : ℂ)))) * Vᴴ := by simp only [Matrix.mul_assoc]
        _ = V * (Matrix.diagonal (fun i => (hCH.eigenvalues i : ℂ)) *
            Matrix.diagonal (fun i => ((hCH.eigenvalues i)⁻¹ : ℂ))) * Vᴴ := by
            rw [hermEigUnitary_mul_self, Matrix.one_mul]
        _ = V * 1 * Vᴴ := by rw [Matrix.diagonal_mul_diagonal, h1]
        _ = 1 := by rw [Matrix.mul_one, hermEigUnitary_self_mul]
    have h1sub : 1 - C⁻¹ = V * Matrix.diagonal (fun i => ((1 - (hCH.eigenvalues i)⁻¹ : ℝ) : ℂ)) * Vᴴ := by
      rw [hCinv, ← hermEigUnitary_self_mul hCH]
      have h1V : V * Vᴴ = V * Matrix.diagonal (fun _ : Fin d => (1 : ℂ)) * Vᴴ := by
        rw [Matrix.diagonal_one, Matrix.mul_one]
      rw [h1V, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    rw [h1sub]
    refine (Matrix.PosSemidef.diagonal fun i => Complex.zero_le_real.mpr ?_).mul_mul_conjTranspose_same V
    have hge := heig_ge1 i
    have hinv : (hCH.eigenvalues i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge
    linarith
  have hCinv_eq : C⁻¹ = S * B⁻¹ * S := by
    refine Matrix.inv_eq_right_inv ?_
    have hBinv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr (posDef_det_ne_zero hB))
    calc C * (S * B⁻¹ * S) = Si * B * (Si * S) * B⁻¹ * S := by simp only [C, Matrix.mul_assoc]
      _ = Si * (B * B⁻¹) * S := by rw [hSi_S, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hBinv, Matrix.mul_one, hSi_S]
  have hfin : A⁻¹ - B⁻¹ = Si * (1 - C⁻¹) * Siᴴ := by
    rw [hSi_H, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hSi_sq, hCinv_eq]
    have : Si * (S * B⁻¹ * S) * Si = B⁻¹ := by
      calc Si * (S * B⁻¹ * S) * Si = (Si * S) * B⁻¹ * (S * Si) := by simp only [Matrix.mul_assoc]
        _ = B⁻¹ := by rw [hSi_S, hS_Si, Matrix.one_mul, Matrix.mul_one]
    rw [this]
  rw [hfin]
  exact hC_inv_le1.mul_mul_conjTranspose_same Si

set_option maxHeartbeats 400000 in
/-- **Operator monotonicity of `matLog`:** if `0 < A ≤ B`, then `matLog B - matLog A` is PSD. -/
theorem matLog_loewner_mono {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hle : (B - A).PosSemidef) :
    (matLog B hB - matLog A hA).PosSemidef := by
  have hH : (matLog B hB - matLog A hA).IsHermitian :=
    (matLog_isHermitian hB).sub (matLog_isHermitian hA)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH, fun x => ?_⟩
  -- Compute `⟨x, (matLog B - matLog A) x⟩ = ∫_0^1 ⟨x, ((B-1)B_s⁻¹ - (A-1)A_s⁻¹) x⟩ ds`.
  let As : ℝ → Matrix (Fin d) (Fin d) ℂ := fun s => ((1 - s : ℝ) : ℂ) • 1 + (s : ℂ) • A
  let Bs : ℝ → Matrix (Fin d) (Fin d) ℂ := fun s => ((1 - s : ℝ) : ℂ) • 1 + (s : ℂ) • B
  have hAs_cont : ∀ i j, ContinuousOn (fun s => (As s)⁻¹ i j) (Icc (0 : ℝ) 1) := fun i j =>
    continuousOn_matrix_inv_entry (S := Icc (0 : ℝ) 1) (fun r c => by dsimp [As]; fun_prop)
      (fun s hs => posDef_det_ne_zero (one_sub_smul_one_add_smul_posDef hA hs.1 hs.2)) i j
  have hBs_cont : ∀ i j, ContinuousOn (fun s => (Bs s)⁻¹ i j) (Icc (0 : ℝ) 1) := fun i j =>
    continuousOn_matrix_inv_entry (S := Icc (0 : ℝ) 1) (fun r c => by dsimp [Bs]; fun_prop)
      (fun s hs => posDef_det_ne_zero (one_sub_smul_one_add_smul_posDef hB hs.1 hs.2)) i j
  have hmat : ∀ i j, ContinuousOn (fun s => ((B - 1) * (Bs s)⁻¹ - (A - 1) * (As s)⁻¹) i j) (Icc (0 : ℝ) 1) :=
    fun i j =>
      ((continuousOn_matrix_mul_entry (M := fun _ => B - 1) (N := fun s => (Bs s)⁻¹)
        (fun _ _ => continuousOn_const) hBs_cont i j).sub
      (continuousOn_matrix_mul_entry (M := fun _ => A - 1) (N := fun s => (As s)⁻¹)
        (fun _ _ => continuousOn_const) hAs_cont i j)).congr fun s _ => Matrix.sub_apply _ _ i j
  have hsum_cont : ∀ (s : Finset (Fin d)) (g : Fin d → ℝ → ℂ),
      (∀ i ∈ s, ContinuousOn (g i) (Icc (0 : ℝ) 1)) →
      ContinuousOn (fun t => ∑ i ∈ s, g i t) (Icc (0 : ℝ) 1) := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | @insert a s ha ih =>
      have : (fun t => ∑ i ∈ insert a s, g i t) = fun t => g a t + ∑ i ∈ s, g i t :=
        funext fun t => Finset.sum_insert ha
      rw [this]
      exact (hg a (Finset.mem_insert_self a s)).add (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))
  let f : ℝ → ℂ := fun s => star x ⬝ᵥ (((B - 1) * (Bs s)⁻¹ - (A - 1) * (As s)⁻¹).mulVec x)
  have hf_int : IntervalIntegrable f volume 0 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
    have hinner : ∀ i : Fin d, ContinuousOn
        (fun s => star (x i) * ∑ j : Fin d, ((B - 1) * (Bs s)⁻¹ - (A - 1) * (As s)⁻¹) i j * x j)
        (Icc (0 : ℝ) 1) := fun i => by
      have hj : ∀ j : Fin d, ContinuousOn
          (fun s => ((B - 1) * (Bs s)⁻¹ - (A - 1) * (As s)⁻¹) i j * x j) (Icc (0 : ℝ) 1) :=
        fun j => (hmat i j).mul continuousOn_const
      exact continuousOn_const.mul (hsum_cont Finset.univ _ fun j _ => hj j)
    have hcont_sum : ContinuousOn
        (fun s => ∑ i : Fin d, star (x i) * ∑ j : Fin d, ((B - 1) * (Bs s)⁻¹ - (A - 1) * (As s)⁻¹) i j * x j)
        (Icc (0 : ℝ) 1) :=
      hsum_cont Finset.univ _ fun i _ => hinner i
    exact hcont_sum.congr fun s _ => by simp only [f, dotProduct, Matrix.mulVec, Pi.star_apply]
  have hquad_eq : star x ⬝ᵥ ((matLog B hB - matLog A hA).mulVec x) = ∫ s in (0 : ℝ)..1, f s := by
    have hent : ∀ i j : Fin d, (matLog B hB - matLog A hA) i j =
        ∫ s in (0 : ℝ)..1, ((B - 1) * (Bs s)⁻¹ - (A - 1) * (As s)⁻¹) i j := fun i j => by
      rw [Matrix.sub_apply, matLog_entry_eq_integral hB i j, matLog_entry_eq_integral hA i j]
      have h1 : IntervalIntegrable (fun s : ℝ => ((B - 1) * (((1 - s : ℝ) : ℂ) • 1 + (s : ℂ) • B)⁻¹) i j) volume 0 1 :=
        (continuousOn_matrix_mul_entry (M := fun _ => B - 1) (N := fun s => (Bs s)⁻¹)
          (fun _ _ => continuousOn_const) hBs_cont i j).intervalIntegrable_of_Icc zero_le_one
      have h2 : IntervalIntegrable (fun s : ℝ => ((A - 1) * (((1 - s : ℝ) : ℂ) • 1 + (s : ℂ) • A)⁻¹) i j) volume 0 1 :=
        (continuousOn_matrix_mul_entry (M := fun _ => A - 1) (N := fun s => (As s)⁻¹)
          (fun _ _ => continuousOn_const) hAs_cont i j).intervalIntegrable_of_Icc zero_le_one
      exact (intervalIntegral.integral_sub h1 h2).symm.trans
        (intervalIntegral.integral_congr fun s _ => (Matrix.sub_apply _ _ i j).symm)
    simp only [dotProduct, Matrix.mulVec, hent, f]
    have hint_sum : ∀ (s : Finset (Fin d)) (g : Fin d → ℝ → ℂ),
        (∀ i ∈ s, IntervalIntegrable (g i) volume 0 1) →
        ∑ i ∈ s, ∫ t in (0 : ℝ)..1, g i t = ∫ t in (0 : ℝ)..1, ∑ i ∈ s, g i t := by
      intro s g hg
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha, ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]
        have hsum_int : IntervalIntegrable (fun u => ∑ i ∈ t, g i u) volume 0 1 := by
          clear ih ha
          induction t using Finset.induction_on with
          | empty => simpa using intervalIntegrable_const
          | @insert b t' hb ih' =>
            have : (fun u => ∑ i ∈ insert b t', g i u) = fun u => g b u + ∑ i ∈ t', g i u :=
              funext fun u => Finset.sum_insert hb
            rw [this]
            exact (hg b (Finset.mem_insert_of_mem (Finset.mem_insert_self b t'))).add
              (ih' fun i hi => hg i (by
                rcases Finset.mem_insert.mp hi with rfl | hi'
                · exact Finset.mem_insert_self _ _
                · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hi')))
        rw [← intervalIntegral.integral_add (hg a (Finset.mem_insert_self a t)) hsum_int]
        exact intervalIntegral.integral_congr fun u _ => (Finset.sum_insert ha).symm
    have hinner_eq : ∀ i : Fin d,
        star (x i) * ∑ j : Fin d, (∫ s in (0 : ℝ)..1, ((B - 1) * (Bs s)⁻¹ - (A - 1) * (As s)⁻¹) i j) * x j =
        ∫ s in (0 : ℝ)..1, star (x i) * ∑ j : Fin d, ((B - 1) * (Bs s)⁻¹ - (A - 1) * (As s)⁻¹) i j * x j := fun i => by
      rw [Finset.mul_sum]
      trans ∑ j : Fin d, ∫ s in (0 : ℝ)..1, star (x i) * (((B - 1) * (Bs s)⁻¹ - (A - 1) * (As s)⁻¹) i j * x j)
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
      · have hj_int : ∀ j ∈ (Finset.univ : Finset (Fin d)),
            IntervalIntegrable (fun s => star (x i) * (((B - 1) * (Bs s)⁻¹ - (A - 1) * (As s)⁻¹) i j * x j)) volume 0 1 :=
          fun j _ => ((continuousOn_const (c := star (x i))).mul
            ((hmat i j).mul (continuousOn_const (c := x j)))).intervalIntegrable_of_Icc zero_le_one
        rw [hint_sum Finset.univ (fun j s => star (x i) * (((B - 1) * (Bs s)⁻¹ - (A - 1) * (As s)⁻¹) i j * x j)) hj_int]
        exact intervalIntegral.integral_congr fun s _ => (Finset.mul_sum _ _ _).symm
    trans ∑ i : Fin d, ∫ s in (0 : ℝ)..1, star (x i) * ∑ j : Fin d, ((B - 1) * (Bs s)⁻¹ - (A - 1) * (As s)⁻¹) i j * x j
    · exact Finset.sum_congr rfl fun i _ => hinner_eq i
    · have hi_int : ∀ i ∈ (Finset.univ : Finset (Fin d)),
          IntervalIntegrable (fun s => star (x i) * ∑ j : Fin d, ((B - 1) * (Bs s)⁻¹ - (A - 1) * (As s)⁻¹) i j * x j) volume 0 1 :=
        fun i _ => ((continuousOn_const (c := star (x i))).mul
          (hsum_cont Finset.univ _ fun j _ => (hmat i j).mul (continuousOn_const (c := x j)))).intervalIntegrable_of_Icc zero_le_one
      rw [hint_sum Finset.univ (fun i s => star (x i) * ∑ j : Fin d, ((B - 1) * (Bs s)⁻¹ - (A - 1) * (As s)⁻¹) i j * x j) hi_int]
      exact intervalIntegral.integral_congr fun s _ => by simp only [Pi.star_apply]
  -- Show `0 ≤ (f s).re` for all `s ∈ Ioo 0 1`, and `im = 0` from Hermiticity.
  have hre_eq : (star x ⬝ᵥ ((matLog B hB - matLog A hA).mulVec x)).re =
      ∫ s in (0 : ℝ)..1, (f s).re := by
    rw [hquad_eq, ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hf_int]
    rfl
  have hf_re_nonneg : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ (f s).re := by
    intro s hs
    have hAs_pos := one_sub_smul_one_add_smul_posDef hA hs.1.le hs.2.le
    have hBs_pos := one_sub_smul_one_add_smul_posDef hB hs.1.le hs.2.le
    have hdiff_psd : (Bs s - As s).PosSemidef := by
      have : Bs s - As s = (s : ℂ) • (B - A) := by
        dsimp [As, Bs]; ext i j; simp; ring
      rw [this]
      exact hle.smul (Complex.zero_le_real.mpr hs.1.le)
    have hinv_psd := posDef_inv_anti hAs_pos hBs_pos hdiff_psd
    have hAs_inv : As s * (As s)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (posDef_det_ne_zero hAs_pos))
    have hBs_inv : Bs s * (Bs s)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (posDef_det_ne_zero hBs_pos))
    have hscale : ((B - 1) * (Bs s)⁻¹ - (A - 1) * (As s)⁻¹) =
        ((s⁻¹ : ℝ) : ℂ) • ((As s)⁻¹ - (Bs s)⁻¹) := by
      have h1 : (s : ℂ) • ((B - 1) * (Bs s)⁻¹) = 1 - (Bs s)⁻¹ := by
        have hBs_sub : (s : ℂ) • (B - 1) = Bs s - 1 := by
          dsimp [Bs]; ext i j; simp; ring
        rw [← Matrix.smul_mul, hBs_sub, Matrix.sub_mul, hBs_inv, Matrix.one_mul]
      have h2 : (s : ℂ) • ((A - 1) * (As s)⁻¹) = 1 - (As s)⁻¹ := by
        have hAs_sub : (s : ℂ) • (A - 1) = As s - 1 := by
          dsimp [As]; ext i j; simp; ring
        rw [← Matrix.smul_mul, hAs_sub, Matrix.sub_mul, hAs_inv, Matrix.one_mul]
      have h3 : (s : ℂ) • ((B - 1) * (Bs s)⁻¹ - (A - 1) * (As s)⁻¹) = (As s)⁻¹ - (Bs s)⁻¹ := by
        rw [smul_sub, h1, h2]; abel
      rw [← h3, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hs.1.ne', Complex.ofReal_one, one_smul]
    have hpsd : ((B - 1) * (Bs s)⁻¹ - (A - 1) * (As s)⁻¹).PosSemidef := by
      rw [hscale]
      exact hinv_psd.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hs.1.le))
    have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 x
    simpa [f] using (Complex.le_def.mp h0).1
  have hre_nonneg : 0 ≤ (star x ⬝ᵥ ((matLog B hB - matLog A hA).mulVec x)).re := by
    rw [hre_eq]
    refine intervalIntegral.integral_nonneg_of_ae_restrict zero_le_one ?_
    have hmem : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) 1)), s ∈ Ioo (0 : ℝ) 1 := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have hdiff : Icc (0 : ℝ) 1 \ Ioo (0 : ℝ) 1 ⊆ ({0, 1} : Set ℝ) := by
        intro s ⟨hs1, hs2⟩
        simp only [mem_Icc] at hs1
        simp only [mem_Ioo, not_and_or, not_lt] at hs2
        simp only [mem_insert_iff, mem_singleton_iff]
        rcases hs2 with h | h
        · left; linarith
        · right; linarith
      have hmeas0 : volume (Icc (0 : ℝ) 1 \ Ioo (0 : ℝ) 1) = 0 :=
        measure_mono_null hdiff (Set.Finite.measure_zero (Set.toFinite _) _)
      filter_upwards [compl_mem_ae_iff.mpr hmeas0] with s hs hs_icc
      by_contra hnot
      exact hs ⟨hs_icc, hnot⟩
    filter_upwards [hmem] with s hs
    exact hf_re_nonneg s hs
  have him_zero : (star x ⬝ᵥ ((matLog B hB - matLog A hA).mulVec x)).im = 0 := by
    have hconj : star (star x ⬝ᵥ ((matLog B hB - matLog A hA).mulVec x)) =
        star x ⬝ᵥ ((matLog B hB - matLog A hA).mulVec x) := by
      calc star (star x ⬝ᵥ ((matLog B hB - matLog A hA).mulVec x))
          = star ((matLog B hB - matLog A hA).mulVec x) ⬝ᵥ x :=
              (Matrix.star_dotProduct ((matLog B hB - matLog A hA).mulVec x) x).symm
        _ = (star x ᵥ* (matLog B hB - matLog A hA)ᴴ) ⬝ᵥ x := by
              rw [Matrix.star_mulVec]
        _ = star x ⬝ᵥ ((matLog B hB - matLog A hA).mulVec x) := by
              rw [hH.eq, Matrix.dotProduct_mulVec]
    have := congrArg Complex.im hconj
    simp at this
    linarith
  rw [Complex.le_def]
  exact ⟨hre_nonneg, him_zero.symm⟩

/-! ### 5. Helper Channels (Depolarized Perturbation, Pinching, Binary Measurement, Partial Trace) -/

/-- Depolarized perturbation of a channel: `Φ_ε(A) = (1 - ε) Φ(A) + ε Tr(A) (I / d₂)`. -/
def depolarizeChannel {d₁ d₂ : ℕ} (hd₂ : 0 < d₂) (Φ : QuantumChannel d₁ d₂)
    (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : QuantumChannel d₁ d₂ where
  numKraus := Φ.numKraus + d₁ * d₂
  kraus := fun k =>
    if hk : k.1 < Φ.numKraus then
      ((Real.sqrt (1 - ε) : ℝ) : ℂ) • Φ.kraus ⟨k.1, hk⟩
    else
      let idx := (finProdFinEquiv (m := d₁) (n := d₂)).symm ⟨k.1 - Φ.numKraus, by omega⟩
      ((Real.sqrt (ε / d₂) : ℝ) : ℂ) • Matrix.of (fun r c => if r = idx.2 ∧ c = idx.1 then 1 else 0)
  tracePreserving := by
    have hd2_pos : (0 : ℝ) < (d₂ : ℝ) := Nat.cast_pos.mpr hd₂
    -- Split sum into `< Φ.numKraus` and `≥ Φ.numKraus`
    have hsplit : ∀ f : Fin (Φ.numKraus + d₁ * d₂) → Matrix (Fin d₁) (Fin d₁) ℂ,
        ∑ k, f k = (∑ k : Fin Φ.numKraus, f ⟨k.1, by omega⟩) +
          ∑ m : Fin (d₁ * d₂), f ⟨Φ.numKraus + m.1, by omega⟩ := fun f => by
      rw [Fin.sum_univ_add]
      rfl
    rw [hsplit]
    have hpart1 : ∑ k : Fin Φ.numKraus,
        (((Real.sqrt (1 - ε) : ℝ) : ℂ) • Φ.kraus k)ᴴ * (((Real.sqrt (1 - ε) : ℝ) : ℂ) • Φ.kraus k) =
        ((1 - ε : ℝ) : ℂ) • (1 : Matrix (Fin d₁) (Fin d₁) ℂ) := by
      have hterm : ∀ k : Fin Φ.numKraus,
          (((Real.sqrt (1 - ε) : ℝ) : ℂ) • Φ.kraus k)ᴴ * (((Real.sqrt (1 - ε) : ℝ) : ℂ) • Φ.kraus k) =
          ((1 - ε : ℝ) : ℂ) • ((Φ.kraus k)ᴴ * Φ.kraus k) := fun k => by
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (sub_nonneg.mpr h1)]
      simp_rw [hterm, ← Finset.smul_sum, Φ.tracePreserving]
    have hpart2 : ∑ m : Fin (d₁ * d₂),
        (let idx := (finProdFinEquiv (m := d₁) (n := d₂)).symm m
         ((Real.sqrt (ε / d₂) : ℝ) : ℂ) • Matrix.of (fun r c => if r = idx.2 ∧ c = idx.1 then (1 : ℂ) else 0))ᴴ *
        (let idx := (finProdFinEquiv (m := d₁) (n := d₂)).symm m
         ((Real.sqrt (ε / d₂) : ℝ) : ℂ) • Matrix.of (fun r c => if r = idx.2 ∧ c = idx.1 then (1 : ℂ) else 0)) =
        (ε : ℂ) • (1 : Matrix (Fin d₁) (Fin d₁) ℂ) := by
      ext i j
      rw [Matrix.sum_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.one_apply]
      have hinner : ∀ (a : Fin d₁) (b : Fin d₂),
          ∑ r : Fin d₂,
            star (((Real.sqrt (ε / d₂) : ℝ) : ℂ) * if r = b ∧ i = a then 1 else 0) *
            (((Real.sqrt (ε / d₂) : ℝ) : ℂ) * if r = b ∧ j = a then 1 else 0) =
          if i = a ∧ j = a then ((ε / d₂ : ℝ) : ℂ) else 0 := fun a b => by
        rw [Finset.sum_eq_single b]
        · by_cases hi : i = a <;> by_cases hj : j = a
          · simp only [hi, hj, and_self, ↓reduceIte, mul_one, Complex.star_def, Complex.conj_ofReal,
              ← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg h0 hd2_pos.le)]
          · simp [hi, hj]
          · simp [hi, hj]
          · simp [hi, hj]
        · intro r _ hrb; simp [hrb]
        · intro h; exact absurd (Finset.mem_univ b) h
      simp_rw [hinner]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, mul_one, Finset.sum_eq_single i]
        · simp only [and_self, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Complex.ofReal_div, Complex.ofReal_natCast]
          field_simp [Nat.cast_ne_zero.mpr hd₂.ne']
        · intro a _ hai; refine Finset.sum_eq_zero fun _ _ => ?_; simp [hai.symm]
        · intro h; exact absurd (Finset.mem_univ i) h
      · rw [if_neg hij, mul_zero]
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun _ _ => ?_
        split_ifs with h
        · exact absurd (h.1.trans h.2.symm) hij
        · rfl
    have h1 : (∑ k : Fin Φ.numKraus,
        (if hk : k.1 < Φ.numKraus then ((Real.sqrt (1 - ε) : ℝ) : ℂ) • Φ.kraus ⟨k.1, hk⟩ else
          let idx := (finProdFinEquiv (m := d₁) (n := d₂)).symm ⟨k.1 - Φ.numKraus, by omega⟩
          ((Real.sqrt (ε / d₂) : ℝ) : ℂ) • Matrix.of (fun r c => if r = idx.2 ∧ c = idx.1 then 1 else 0))ᴴ *
        (if hk : k.1 < Φ.numKraus then ((Real.sqrt (1 - ε) : ℝ) : ℂ) • Φ.kraus ⟨k.1, hk⟩ else
          let idx := (finProdFinEquiv (m := d₁) (n := d₂)).symm ⟨k.1 - Φ.numKraus, by omega⟩
          ((Real.sqrt (ε / d₂) : ℝ) : ℂ) • Matrix.of (fun r c => if r = idx.2 ∧ c = idx.1 then 1 else 0))) =
        ((1 - ε : ℝ) : ℂ) • (1 : Matrix (Fin d₁) (Fin d₁) ℂ) := by
      convert hpart1 using 2 with k
      simp [k.2]
    have h2 : (∑ m : Fin (d₁ * d₂),
        (if hk : Φ.numKraus + m.1 < Φ.numKraus then
          ((Real.sqrt (1 - ε) : ℝ) : ℂ) • Φ.kraus ⟨Φ.numKraus + m.1, hk⟩ else
          let idx := (finProdFinEquiv (m := d₁) (n := d₂)).symm ⟨Φ.numKraus + m.1 - Φ.numKraus, by omega⟩
          ((Real.sqrt (ε / d₂) : ℝ) : ℂ) • Matrix.of (fun r c => if r = idx.2 ∧ c = idx.1 then 1 else 0))ᴴ *
        (if hk : Φ.numKraus + m.1 < Φ.numKraus then
          ((Real.sqrt (1 - ε) : ℝ) : ℂ) • Φ.kraus ⟨Φ.numKraus + m.1, hk⟩ else
          let idx := (finProdFinEquiv (m := d₁) (n := d₂)).symm ⟨Φ.numKraus + m.1 - Φ.numKraus, by omega⟩
          ((Real.sqrt (ε / d₂) : ℝ) : ℂ) • Matrix.of (fun r c => if r = idx.2 ∧ c = idx.1 then 1 else 0))) =
        (ε : ℂ) • (1 : Matrix (Fin d₁) (Fin d₁) ℂ) := by
      convert hpart2 using 2 with m
      have hnot : ¬ (Φ.numKraus + m.1 < Φ.numKraus) := by omega
      simp [hnot]
    rw [h1, h2, ← add_smul, ← Complex.ofReal_add, sub_add_cancel, Complex.ofReal_one, one_smul]

/-- Explicit action of `depolarizeChannel`: `Φ_ε(A) = (1 - ε) Φ(A) + (ε / d₂) Tr(A) I`. -/
lemma depolarizeChannel_applyMat {d₁ d₂ : ℕ} (hd₂ : 0 < d₂) (Φ : QuantumChannel d₁ d₂)
    (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (A : Matrix (Fin d₁) (Fin d₁) ℂ) :
    (depolarizeChannel hd₂ Φ ε h0 h1).applyMat A =
      ((1 - ε : ℝ) : ℂ) • Φ.applyMat A + (((ε / d₂ : ℝ) : ℂ) * A.trace) • (1 : Matrix (Fin d₂) (Fin d₂) ℂ) := by
  have hd2_pos : (0 : ℝ) < (d₂ : ℝ) := Nat.cast_pos.mpr hd₂
  unfold QuantumChannel.applyMat depolarizeChannel
  dsimp only
  rw [Fin.sum_univ_add]
  congr 1
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : (Fin.castAdd (d₁ * d₂) k).1 < Φ.numKraus := k.2
    rw [dif_pos hk]
    have hk_eq : (⟨(Fin.castAdd (d₁ * d₂) k).1, hk⟩ : Fin Φ.numKraus) = k := by ext; simp
    rw [hk_eq]
    simp only [Matrix.smul_mul, Matrix.mul_smul,
      Matrix.conjTranspose_smul, smul_smul, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr h1)]
  · ext r s
    rw [Matrix.sum_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    have hstep : ∀ (a : Fin d₁) (b : Fin d₂),
        ((if hk : (Fin.natAdd Φ.numKraus (finProdFinEquiv (a, b))).1 < Φ.numKraus then
            ((Real.sqrt (1 - ε) : ℝ) : ℂ) • Φ.kraus ⟨(Fin.natAdd Φ.numKraus (finProdFinEquiv (a, b))).1, hk⟩
          else
            let idx := (finProdFinEquiv (m := d₁) (n := d₂)).symm
              ⟨(Fin.natAdd Φ.numKraus (finProdFinEquiv (a, b))).1 - Φ.numKraus, by omega⟩
            ((Real.sqrt (ε / d₂) : ℝ) : ℂ) • Matrix.of (fun r' c' => if r' = idx.2 ∧ c' = idx.1 then (1 : ℂ) else 0)) * A *
         (if hk : (Fin.natAdd Φ.numKraus (finProdFinEquiv (a, b))).1 < Φ.numKraus then
            ((Real.sqrt (1 - ε) : ℝ) : ℂ) • Φ.kraus ⟨(Fin.natAdd Φ.numKraus (finProdFinEquiv (a, b))).1, hk⟩
          else
            let idx := (finProdFinEquiv (m := d₁) (n := d₂)).symm
              ⟨(Fin.natAdd Φ.numKraus (finProdFinEquiv (a, b))).1 - Φ.numKraus, by omega⟩
            ((Real.sqrt (ε / d₂) : ℝ) : ℂ) • Matrix.of (fun r' c' => if r' = idx.2 ∧ c' = idx.1 then (1 : ℂ) else 0))ᴴ) r s =
        ((((Real.sqrt (ε / d₂) : ℝ) : ℂ) • Matrix.of (fun r' c' => if r' = b ∧ c' = a then (1 : ℂ) else 0)) * A *
         (((Real.sqrt (ε / d₂) : ℝ) : ℂ) • Matrix.of (fun r' c' => if r' = b ∧ c' = a then (1 : ℂ) else 0))ᴴ) r s := by
      intro a b
      have hnot : ¬ (Fin.natAdd Φ.numKraus (finProdFinEquiv (a, b))).1 < Φ.numKraus := by
        simp [Fin.natAdd_mk]
      rw [dif_neg hnot]
      have hidx : (finProdFinEquiv (m := d₁) (n := d₂)).symm
          ⟨(Fin.natAdd Φ.numKraus (finProdFinEquiv (a, b))).1 - Φ.numKraus, by omega⟩ = (a, b) := by
        have hfin : (⟨(Fin.natAdd Φ.numKraus (finProdFinEquiv (a, b))).1 - Φ.numKraus, by omega⟩ : Fin (d₁ * d₂)) =
            finProdFinEquiv (a, b) := by ext; simp [Fin.natAdd_mk]
        rw [hfin, Equiv.symm_apply_apply]
      dsimp only
      rw [hidx]
    simp_rw [hstep]
    have hterm : ∀ (a : Fin d₁) (b : Fin d₂),
        ((((Real.sqrt (ε / d₂) : ℝ) : ℂ) • Matrix.of (fun r' c' => if r' = b ∧ c' = a then (1 : ℂ) else 0)) * A *
         (((Real.sqrt (ε / d₂) : ℝ) : ℂ) • Matrix.of (fun r' c' => if r' = b ∧ c' = a then (1 : ℂ) else 0))ᴴ) r s =
        if r = b ∧ s = b then ((ε / d₂ : ℝ) : ℂ) * A a a else 0 := fun a b => by
      rw [Matrix.smul_mul, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (div_nonneg h0 hd2_pos.le), Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      by_cases hrb : r = b <;> by_cases hsb : s = b
      · subst hrb; subst hsb
        rw [if_pos ⟨rfl, rfl⟩]
        congr 1
        rw [Finset.sum_eq_single a]
        · simp only [and_self, ↓reduceIte, star_one, mul_one]
          rw [Finset.sum_eq_single a]
          · simp
          · intro c _ hca; simp [hca]
          · intro h; exact absurd (Finset.mem_univ a) h
        · intro c _ hca; simp [hca]
        · intro h; exact absurd (Finset.mem_univ a) h
      · rw [if_neg (by tauto)]
        have : ∑ x : Fin d₁, (∑ y : Fin d₁, (if r = b ∧ y = a then (1 : ℂ) else 0) * A y x) *
            star (if s = b ∧ x = a then (1 : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun x _ => by simp [hsb]
        rw [this, mul_zero]
      · rw [if_neg (by tauto)]
        have : ∑ x : Fin d₁, (∑ y : Fin d₁, (if r = b ∧ y = a then (1 : ℂ) else 0) * A y x) *
            star (if s = b ∧ x = a then (1 : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun x _ => by simp [hrb]
        rw [this, mul_zero]
      · rw [if_neg (by tauto)]
        have : ∑ x : Fin d₁, (∑ y : Fin d₁, (if r = b ∧ y = a then (1 : ℂ) else 0) * A y x) *
            star (if s = b ∧ x = a then (1 : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun x _ => by simp [hrb]
        rw [this, mul_zero]
    simp_rw [hterm]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hrs : r = s
    · subst hrs
      rw [if_pos rfl, mul_one, Matrix.trace]
      simp only [Matrix.diag_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single r]
      · simp
      · intro b _ hbr; simp [hbr.symm]
      · intro h; exact absurd (Finset.mem_univ r) h
    · rw [if_neg hrs, mul_zero]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      split_ifs with h
      · exact absurd (h.1.trans h.2.symm) hrs
      · rfl

/-- Pinching channel in an orthonormal basis given by unitary `U`:
`P_U(A) = U * diag((Uᴴ A U)_{kk}) * Uᴴ`. -/
def pinchingChannel {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ)
    (hU_l : Uᴴ * U = 1) (hU_r : U * Uᴴ = 1) : QuantumChannel d d where
  numKraus := d
  kraus := fun k => U * Matrix.diagonal (fun i => if i = k then (1 : ℂ) else 0) * Uᴴ
  tracePreserving := by
    have hterm : ∀ k : Fin d,
        (U * Matrix.diagonal (fun i => if i = k then (1 : ℂ) else 0) * Uᴴ)ᴴ *
        (U * Matrix.diagonal (fun i => if i = k then (1 : ℂ) else 0) * Uᴴ) =
        U * Matrix.diagonal (fun i => if i = k then (1 : ℂ) else 0) * Uᴴ := fun k => by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.diagonal_conjTranspose]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU_l, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _),
        Matrix.diagonal_mul_diagonal]
      congr 2; ext i j; by_cases hij : i = j
      · subst hij; by_cases hik : i = k <;> simp [hik]
      · simp [Matrix.diagonal_apply_ne _ hij]
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
    have hsum : ∑ k : Fin d, Matrix.diagonal (fun i => if i = k then (1 : ℂ) else 0) = 1 := by
      ext i j
      rw [Matrix.sum_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · rw [if_neg hij]
        exact Finset.sum_eq_zero fun k _ => by simp [Matrix.diagonal_apply_ne _ hij]
    rw [hsum, Matrix.mul_one, hU_r]

lemma pinchingChannel_applyMat {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ)
    (hU_l : Uᴴ * U = 1) (hU_r : U * Uᴴ = 1) (A : Matrix (Fin d) (Fin d) ℂ) :
    (pinchingChannel U hU_l hU_r).applyMat A =
      U * Matrix.diagonal (fun k => (Uᴴ * A * U) k k) * Uᴴ := by
  unfold QuantumChannel.applyMat pinchingChannel
  dsimp only
  have hterm : ∀ k : Fin d,
      (U * Matrix.diagonal (fun i => if i = k then (1 : ℂ) else 0) * Uᴴ) * A *
      (U * Matrix.diagonal (fun i => if i = k then (1 : ℂ) else 0) * Uᴴ)ᴴ =
      U * Matrix.diagonal (fun i => if i = k then (Uᴴ * A * U) k k else 0) * Uᴴ := fun k => by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose]
    have hdiag_star : Matrix.diagonal (star fun i : Fin d => if i = k then (1 : ℂ) else 0) =
        Matrix.diagonal (fun i : Fin d => if i = k then (1 : ℂ) else 0) := by
      congr 1; ext i; by_cases hik : i = k <;> simp [hik]
    rw [hdiag_star]
    simp only [Matrix.mul_assoc]
    congr 1
    have hmid : (Matrix.diagonal fun i => if i = k then (1 : ℂ) else 0) *
        (Uᴴ * (A * (U * Matrix.diagonal fun i => if i = k then (1 : ℂ) else 0))) =
        Matrix.diagonal (fun i => if i = k then (Uᴴ * A * U) k k else 0) := by
      ext i j
      rw [Matrix.diagonal_mul, ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc (Uᴴ * A),
        Matrix.mul_diagonal, Matrix.diagonal_apply]
      by_cases hik : i = k <;> by_cases hjk : j = k
      · subst hik; subst hjk; simp
      · simp [hik, hjk, Ne.symm hjk]
      · simp [hik, hjk]
      · simp [hik, hjk]
    calc (Matrix.diagonal fun i => if i = k then (1 : ℂ) else 0) *
            (Uᴴ * (A * (U * ((Matrix.diagonal fun i => if i = k then (1 : ℂ) else 0) * Uᴴ))))
        = ((Matrix.diagonal fun i => if i = k then (1 : ℂ) else 0) *
            (Uᴴ * (A * (U * Matrix.diagonal fun i => if i = k then (1 : ℂ) else 0)))) * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal fun i => if i = k then (Uᴴ * (A * U)) k k else 0) * Uᴴ := by
            rw [hmid]; simp only [Matrix.mul_assoc]
  simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
  congr 2
  ext i j
  rw [Matrix.sum_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [if_neg hij]
    exact Finset.sum_eq_zero fun k _ => by simp [Matrix.diagonal_apply_ne _ hij]

/-- Binary projective measurement channel `M_{U, j}(A) = diag((Uᴴ A U)_{jj}, Tr(A) - (Uᴴ A U)_{jj})`. -/
def binaryMeasChannel {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) (j0 : Fin d)
    (hU_r : U * Uᴴ = 1) : QuantumChannel d 2 where
  numKraus := d
  kraus := fun k => Matrix.of fun r c =>
    if (r = 0 ∧ k = j0) ∨ (r = 1 ∧ k ≠ j0) then Uᴴ k c else 0
  tracePreserving := by
    ext i j
    rw [Matrix.sum_apply, Matrix.one_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_two]
    trans ∑ k : Fin d, U i k * Uᴴ k j
    · refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k = j0
      · simp [hk, Matrix.conjTranspose_apply]
      · simp [hk, Matrix.conjTranspose_apply]
    · have h1 := congrFun (congrFun hU_r i) j
      rw [Matrix.mul_apply, Matrix.one_apply] at h1
      exact h1

lemma binaryMeasChannel_applyMat {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) (j0 : Fin d)
    (hU_r : U * Uᴴ = 1) (A : Matrix (Fin d) (Fin d) ℂ) :
    (binaryMeasChannel U j0 hU_r).applyMat A =
      Matrix.diagonal ![ (Uᴴ * A * U) j0 j0, A.trace - (Uᴴ * A * U) j0 j0 ] := by
  ext r s
  unfold QuantumChannel.applyMat binaryMeasChannel
  dsimp only
  rw [Matrix.sum_apply]
  have htr : ∑ k : Fin d, (Uᴴ * A * U) k k = A.trace := by
    have h1 : (Uᴴ * A * U).trace = A.trace := by
      rw [Matrix.trace_mul_cycle, hU_r, Matrix.one_mul]
    simpa [Matrix.trace, Matrix.diag_apply] using h1
  fin_cases r <;> fin_cases s
  · simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
    rw [Finset.sum_eq_single j0]
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        true_and, true_or, ↓reduceIte, Matrix.conjTranspose_conjTranspose]
      simp [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    · intro k _ hkj; simp [Matrix.mul_apply, Matrix.of_apply, hkj]
    · intro h; exact absurd (Finset.mem_univ j0) h
  · simp only [Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1)]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = j0
    · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, hk]
    · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, hk]
  · simp only [Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0)]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = j0
    · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, hk]
    · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, hk]
  · simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.head_cons]
    have hterm : ∀ k : Fin d,
        ((Matrix.of fun (r : Fin 2) (c : Fin d) =>
          if r = 0 ∧ k = j0 ∨ r = 1 ∧ k ≠ j0 then Uᴴ k c else 0) * A *
         (Matrix.of fun (r : Fin 2) (c : Fin d) =>
          if r = 0 ∧ k = j0 ∨ r = 1 ∧ k ≠ j0 then Uᴴ k c else 0)ᴴ) 1 1 =
        if k = j0 then 0 else (Uᴴ * A * U) k k := fun k => by
      by_cases hk : k = j0
      · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, hk]
      · simp only [if_neg hk, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          Fin.isValue, one_ne_zero, false_and, true_and, false_or, ne_eq]
        simp [hk, Finset.sum_mul, mul_assoc]
    trans ∑ k : Fin d, if k = j0 then (0 : ℂ) else (Uᴴ * A * U) k k
    · exact Finset.sum_congr rfl fun k _ => hterm k
    · rw [← htr]
      have := Finset.add_sum_erase Finset.univ (fun k => (Uᴴ * A * U) k k) (Finset.mem_univ j0)
      have hite : ∑ k : Fin d, (if k = j0 then (0 : ℂ) else (Uᴴ * A * U) k k) =
          ∑ k ∈ Finset.univ.erase j0, (Uᴴ * A * U) k k := by
        rw [← Finset.add_sum_erase Finset.univ (fun k => if k = j0 then (0 : ℂ) else (Uᴴ * A * U) k k)
          (Finset.mem_univ j0), if_pos rfl, zero_add]
        exact Finset.sum_congr rfl fun k hk => if_neg (Finset.ne_of_mem_erase hk)
      rw [hite]
      exact eq_sub_of_add_eq' this

/-- Partial trace over system B (`Fin d₂`) as a `QuantumChannel (d₁ * d₂) d₁`. -/
def partialTraceBChannel (d₁ d₂ : ℕ) : QuantumChannel (d₁ * d₂) d₁ where
  numKraus := d₂
  kraus := fun j => Matrix.of fun a r =>
    let r' := (finProdFinEquiv (m := d₁) (n := d₂)).symm r
    if r'.1 = a ∧ r'.2 = j then 1 else 0
  tracePreserving := by
    ext r s
    rw [Matrix.sum_apply, Matrix.one_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    set r' := (finProdFinEquiv (m := d₁) (n := d₂)).symm r
    set s' := (finProdFinEquiv (m := d₁) (n := d₂)).symm s
    by_cases hrs : r = s
    · subst hrs
      rw [if_pos rfl, Finset.sum_eq_single r'.2]
      · rw [Finset.sum_eq_single r'.1]
        · simp [r', s']
        · intro a _ har; simp [har.symm]
        · intro h; exact absurd (Finset.mem_univ r'.1) h
      · intro j _ hjr; refine Finset.sum_eq_zero fun a _ => ?_; simp [hjr.symm]
      · intro h; exact absurd (Finset.mem_univ r'.2) h
    · rw [if_neg hrs]
      have hne : r' ≠ s' := fun h => hrs (finProdFinEquiv.symm.injective h)
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun a _ => ?_
      split_ifs with h1 h2
      · exact absurd (Prod.ext (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm)) hne
      · simp
      · simp
      · simp

lemma partialTraceBChannel_applyMat (d₁ d₂ : ℕ) (ρ : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ) :
    (partialTraceBChannel d₁ d₂).applyMat ρ = partialTraceB (dA := d₁) (dB := d₂) ρ := by
  ext a b
  unfold QuantumChannel.applyMat partialTraceBChannel partialTraceB
  dsimp only
  rw [Matrix.sum_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (finProdFinEquiv (b, j))]
  · simp only [Equiv.symm_apply_apply, and_self, ↓reduceIte, star_one, mul_one]
    rw [Finset.sum_eq_single (finProdFinEquiv (a, j))]
    · simp only [Equiv.symm_apply_apply, and_self, ↓reduceIte, one_mul]
      congr 1 <;> ext <;> simp [finProdFinEquiv] <;> ring
    · intro r _ hr
      have hne : (finProdFinEquiv (m := d₁) (n := d₂)).symm r ≠ (a, j) := fun h =>
        hr (by rw [← h, Equiv.apply_symm_apply])
      split_ifs with h
      · exact absurd (Prod.ext h.1 h.2) hne
      · simp
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro s _ hs
    have hne : (finProdFinEquiv (m := d₁) (n := d₂)).symm s ≠ (b, j) := fun h =>
      hs (by rw [← h, Equiv.apply_symm_apply])
    split_ifs with h
    · exact absurd (Prod.ext h.1 h.2) hne
    · simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Partial trace over system A (`Fin 2`) as a `QuantumChannel (2 * d) d` (for Lieb joint convexity). -/
def partialTraceA2Channel (d : ℕ) : QuantumChannel (2 * d) d where
  numKraus := 2
  kraus := fun b => Matrix.of fun i r =>
    let r' := (finProdFinEquiv (m := 2) (n := d)).symm r
    if r'.1 = b ∧ r'.2 = i then 1 else 0
  tracePreserving := by
    ext r s
    rw [Matrix.sum_apply, Matrix.one_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    set r' := (finProdFinEquiv (m := 2) (n := d)).symm r
    set s' := (finProdFinEquiv (m := 2) (n := d)).symm s
    by_cases hrs : r = s
    · subst hrs
      rw [if_pos rfl, Finset.sum_eq_single r'.1]
      · rw [Finset.sum_eq_single r'.2]
        · simp [r', s']
        · intro i _ hir; simp [hir.symm]
        · intro h; exact absurd (Finset.mem_univ r'.2) h
      · intro b _ hbr; refine Finset.sum_eq_zero fun i _ => ?_; simp [hbr.symm]
      · intro h; exact absurd (Finset.mem_univ r'.1) h
    · rw [if_neg hrs]
      have hne : r' ≠ s' := fun h => hrs (finProdFinEquiv.symm.injective h)
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun i _ => ?_
      split_ifs with h1 h2
      · exact absurd (Prod.ext (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm)) hne
      · simp
      · simp
      · simp

lemma partialTraceA2Channel_cqBlockMat {d : ℕ} (p : Fin 2 → ℝ) (ρs : Fin 2 → Matrix (Fin d) (Fin d) ℂ) :
    (partialTraceA2Channel d).applyMat (cqBlockMat p ρs) =
      (p 0 : ℂ) • ρs 0 + (p 1 : ℂ) • ρs 1 := by
  ext i j
  unfold QuantumChannel.applyMat partialTraceA2Channel
  dsimp only
  rw [Matrix.sum_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul]
  have hterm : ∀ b : Fin 2,
      ((Matrix.of fun (i' : Fin d) (r : Fin (2 * d)) =>
        let r' := (finProdFinEquiv (m := 2) (n := d)).symm r
        if r'.1 = b ∧ r'.2 = i' then (1 : ℂ) else 0) * cqBlockMat p ρs *
       (Matrix.of fun (i' : Fin d) (r : Fin (2 * d)) =>
        let r' := (finProdFinEquiv (m := 2) (n := d)).symm r
        if r'.1 = b ∧ r'.2 = i' then (1 : ℂ) else 0)ᴴ) i j =
      (p b : ℂ) * ρs b i j := fun b => by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (finProdFinEquiv (b, j))]
    · simp only [Equiv.symm_apply_apply, and_self, ↓reduceIte, star_one, mul_one]
      rw [Finset.sum_eq_single (finProdFinEquiv (b, i))]
      · simp only [cqBlockMat, Matrix.of_apply, Equiv.symm_apply_apply, and_self, ↓reduceIte, one_mul]
      · intro r _ hr
        have hne : (finProdFinEquiv (m := 2) (n := d)).symm r ≠ (b, i) := fun h =>
          hr (by rw [← h, Equiv.apply_symm_apply])
        split_ifs with h
        · exact absurd (Prod.ext h.1 h.2) hne
        · simp
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro s _ hs
      have hne : (finProdFinEquiv (m := 2) (n := d)).symm s ≠ (b, j) := fun h =>
        hs (by rw [← h, Equiv.apply_symm_apply])
      split_ifs with h
      · exact absurd (Prod.ext h.1 h.2) hne
      · simp
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hterm 0, hterm 1]

/-! ### 6. General Umegaki DPI (`umegakiD_dpi`) and `umegakiRelEntropy : QuantumRelEntropy` -/

/-- Helper: if `0 < d`, `(1 - ε) ρ + (ε / d) I` is positive-definite for `ε ∈ (0, 1]` and `ρ.PosSemidef`. -/
lemma mix_id_posDef {d : ℕ} (hd : 0 < d) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.PosSemidef) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (((1 - ε : ℝ) : ℂ) • ρ + ((ε / d : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h1 : (((1 - ε : ℝ) : ℂ) • ρ).PosSemidef := hρ.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr hε1))
  have h2 : (((ε / d : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef :=
    Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr (div_pos hε0 hd_pos))
  rw [add_comm]
  exact h2.add_posSemidef h1

end

end InfoTheory.PaperProofs.QuantumSdpiProductBoundaries
