import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.UmegakiLogDeriv

/-!
# Fréchet Derivative of `matLog`, BKM Integral Identity, and Positive-Definite Umegaki DPI

Using the compact `[0, 1]` resolvent representation from `UmegakiLogDeriv.lean`, proves:
1. `matLog_line_eq_integral`: along `A(u) = (1 - u) • σ + u • ρ` (`ρ, σ > 0`),
   `matLog (A t) - matLog σ = ∫ r in 0..t, ∫ s in 0..1, B_s(r)⁻¹ * (ρ - σ) * B_s(r)⁻¹`,
2. `umegakiPosDef_eq_bkm_integral`:
   `umegakiPosDef ρ σ = ∫ u in (0:ℝ)..1, (1 - u) * petzPrimalNormSq bkmMean (A u) (hA u) (ρ - σ)`,
3. `umegakiPosDef_dpi`: for every CPTP map `Φ` and `ρ, σ > 0` with `Tr ρ = Tr σ` and
   `Φ(ρ), Φ(σ) > 0`, `umegakiPosDef (Φ ρ) (Φ σ) ≤ umegakiPosDef ρ σ`.

Zero custom axioms, zero `sorry`.
-/

open scoped Matrix BigOperators Topology ComplexOrder
open MeasureTheory Set Filter InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.QuantumSdpiProductBoundaries

noncomputable section

/-- Convex combination `(1 - u) • σ + u • ρ` is `PosDef` for `u ∈ [0, 1]` and `ρ, σ > 0`. -/
theorem line_posDef {d : ℕ} {ρ σ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (((1 - u : ℝ) : ℂ) • σ + (u : ℂ) • ρ).PosDef := by
  by_cases hu : u = 0
  · subst hu; simpa using hσ
  · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu)
    have h2 : ((u : ℂ) • ρ).PosDef := hρ.smul (Complex.zero_lt_real.mpr hu_pos)
    by_cases hu1' : u = 1
    · subst hu1'; simpa using h2
    · have h1_pos : 0 < 1 - u := sub_pos.mpr (lt_of_le_of_ne hu1 hu1')
      exact (hσ.smul (Complex.zero_lt_real.mpr h1_pos)).add h2

/-- Determinant of a positive-definite complex matrix is nonzero. -/
lemma posDef_det_ne_zero {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosDef) : M.det ≠ 0 := by
  let U := hermEigUnitary hM.isHermitian
  have hU_r : U * Uᴴ = 1 := hermEigUnitary_self_mul hM.isHermitian
  have hspec : M = U * Matrix.diagonal (fun i => (hM.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, hermEigUnitary, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hM.isHermitian.spectral_theorem
  rw [hspec, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hU_r, Matrix.det_one,
    one_mul, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => Complex.ofReal_ne_zero.mpr (hM.eigenvalues_pos i).ne'

/-- Helper: finite sum of continuous-on functions is continuous-on. -/
private lemma continuousOn_sum_fin {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {S : Set α} (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Helper: entrywise continuity of matrix product `M x * N x`. -/
private lemma continuousOn_matrix_mul_entry {α : Type*} [TopologicalSpace α] {d : ℕ} {S : Set α}
    {M N : α → Matrix (Fin d) (Fin d) ℂ}
    (hM : ∀ i j : Fin d, ContinuousOn (fun x => M x i j) S)
    (hN : ∀ i j : Fin d, ContinuousOn (fun x => N x i j) S) (i j : Fin d) :
    ContinuousOn (fun x => (M x * N x) i j) S := by
  have hexp : ∀ x, (M x * N x) i j = ∑ k : Fin d, M x i k * N x k j := fun x => by
    rw [Matrix.mul_apply]
  simp_rw [hexp]
  exact continuousOn_sum_fin Finset.univ _ fun k _ => (hM i k).mul (hN k j)

/-- Helper: continuity of `(M x).trace`. -/
private lemma continuousOn_matrix_trace {α : Type*} [TopologicalSpace α] {d : ℕ} {S : Set α}
    {M : α → Matrix (Fin d) (Fin d) ℂ}
    (hM : ∀ i j : Fin d, ContinuousOn (fun x => M x i j) S) :
    ContinuousOn (fun x => (M x).trace) S := by
  have hexp : ∀ x, (M x).trace = ∑ i : Fin d, M x i i := fun _ => rfl
  simp_rw [hexp]
  exact continuousOn_sum_fin Finset.univ _ fun i _ => hM i i

/-- Entrywise continuity of matrix inversion on a set where `M` is continuous and `det ≠ 0`. -/
lemma continuousOn_matrix_inv_entry {α : Type*} [TopologicalSpace α] {d : ℕ} {S : Set α}
    {M : α → Matrix (Fin d) (Fin d) ℂ}
    (hM : ∀ i j : Fin d, ContinuousOn (fun x => M x i j) S)
    (hdet : ∀ x ∈ S, (M x).det ≠ 0) (i j : Fin d) :
    ContinuousOn (fun x => (M x)⁻¹ i j) S := by
  have hM_cont : ContinuousOn M S := continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b => hM a b
  have hdet_cont : ContinuousOn (fun x => (M x).det) S := continuous_id.matrix_det.comp_continuousOn hM_cont
  have hadj_cont : ContinuousOn (fun x => (M x).adjugate i j) S := by
    have hupd : ContinuousOn (fun x => (M x).updateRow j (Pi.single i (1 : ℂ))) S := by
      refine continuousOn_pi.mpr fun r => continuousOn_pi.mpr fun c => ?_
      by_cases h : r = j
      · subst h
        exact (continuousOn_const (c := (Pi.single i (1 : ℂ) : Fin d → ℂ) c)).congr fun x _ => by
          simp [Matrix.updateRow_self]
      · exact (hM r c).congr fun x _ => by simp [Matrix.updateRow_ne h]
    exact (continuous_id.matrix_det.comp_continuousOn hupd).congr fun x _ => Matrix.adjugate_apply (M x) i j
  have heq : ∀ x ∈ S, (M x)⁻¹ i j = ((M x).det)⁻¹ * (M x).adjugate i j := fun x _ => by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact ((hdet_cont.inv₀ hdet).mul hadj_cont).congr heq

/-- Matrix resolvent difference identity: if `M, N` have nonzero det, `N⁻¹ - M⁻¹ = -(M⁻¹ * (N - M) * N⁻¹)`. -/
lemma matrix_inv_sub_inv {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.det ≠ 0) (hN : N.det ≠ 0) :
    N⁻¹ - M⁻¹ = - (M⁻¹ * (N - M) * N⁻¹) := by
  have hMinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM)
  have hNinv : N * N⁻¹ = 1 := Matrix.mul_nonsing_inv N (isUnit_iff_ne_zero.mpr hN)
  symm
  calc -(M⁻¹ * (N - M) * N⁻¹)
      = -(M⁻¹ * N * N⁻¹ - M⁻¹ * M * N⁻¹) := by rw [Matrix.mul_sub, Matrix.sub_mul]
    _ = -(M⁻¹ * (N * N⁻¹) - (M⁻¹ * M) * N⁻¹) := by simp only [Matrix.mul_assoc]
    _ = -(M⁻¹ - N⁻¹) := by rw [hNinv, hMinv, Matrix.mul_one, Matrix.one_mul]
    _ = N⁻¹ - M⁻¹ := neg_sub _ _

/-- Continuity of `u ↦ ∫ s in 0..1, G u s` on `Icc 0 1` when `G` is jointly continuous on `[0, 1]²`. -/
private lemma continuousOn_intervalIntegral_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {G : ℝ → ℝ → E}
    (hG : ContinuousOn (Function.uncurry G) ((Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1))) :
    ContinuousOn (fun r : ℝ => ∫ s in (0 : ℝ)..1, G r s) (Icc (0 : ℝ) 1) := by
  have huc : UniformContinuousOn (Function.uncurry G) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hG
  rw [Metric.continuousOn_iff]
  intro r hr ε hε
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun r' hr' hrr' => ?_⟩
  have hi_r : IntervalIntegrable (fun s => G r s) volume 0 1 :=
    (hG.comp (continuousOn_const.prodMk continuousOn_id) fun s hs => by
      rw [Set.uIcc_of_le zero_le_one] at hs; exact ⟨hr, hs⟩).intervalIntegrable
  have hi_r' : IntervalIntegrable (fun s => G r' s) volume 0 1 :=
    (hG.comp (continuousOn_const.prodMk continuousOn_id) fun s hs => by
      rw [Set.uIcc_of_le zero_le_one] at hs; exact ⟨hr', hs⟩).intervalIntegrable
  rw [dist_eq_norm, ← intervalIntegral.integral_sub hi_r' hi_r]
  have hle : ‖∫ s in (0 : ℝ)..1, (G r' s - G r s)‖ ≤ (ε / 2) * |1 - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hds : dist (r', s) (r, s) < δ := by rw [Prod.dist_eq, dist_self]; exact max_lt hrr' hδ
    have hd := hdist (r', s) ⟨hr', ⟨hs.1.le, hs.2⟩⟩ (r, s) ⟨hr, ⟨hs.1.le, hs.2⟩⟩ hds
    simpa [Function.uncurry, dist_eq_norm] using hd.le
  have h10 : |(1 : ℝ) - 0| = 1 := by norm_num
  rw [h10, mul_one] at hle
  linarith

/-- Pointwise derivative along `u ↦ ((A u - 1) * (B u s)⁻¹) i j` for fixed `s ∈ [0, 1]`. -/
lemma hasDerivWithinAt_resolvent_integrand {d : ℕ} {ρ σ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (i j : Fin d) :
    let A : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t => ((1 - t : ℝ) : ℂ) • σ + (t : ℂ) • ρ
    let B : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t =>
      ((1 - s : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (s : ℂ) • A t
    HasDerivWithinAt (fun t : ℝ => ((A t - 1) * (B t)⁻¹) i j)
      (((B u)⁻¹ * (ρ - σ) * (B u)⁻¹) i j) (Icc (0 : ℝ) 1) u := by
  intro A B
  let X := ρ - σ
  have hB_pos : ∀ t ∈ Icc (0 : ℝ) 1, (B t).PosDef := fun t ht =>
    one_sub_smul_one_add_smul_posDef (line_posDef hρ hσ ht.1 ht.2) hs0 hs1
  have hB_det : ∀ t ∈ Icc (0 : ℝ) 1, (B t).det ≠ 0 := fun t ht => posDef_det_ne_zero (hB_pos t ht)
  have hB_cont : ∀ a b : Fin d, ContinuousOn (fun t : ℝ => (B t)⁻¹ a b) (Icc (0 : ℝ) 1) :=
    fun a b => continuousOn_matrix_inv_entry
      (fun r c => by dsimp [B, A]; fun_prop) hB_det a b
  have hslope_eq : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ u →
      (t - u)⁻¹ • (((A t - 1) * (B t)⁻¹) i j - ((A u - 1) * (B u)⁻¹) i j) =
      (((B u)⁻¹ * X * (B t)⁻¹) i j) := fun t ht hne => by
    have hA_diff : A t - A u = ((t - u : ℝ) : ℂ) • X := by
      ext a b; dsimp [A, X]; simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]; ring
    have hB_diff : B t - B u = ((s * (t - u) : ℝ) : ℂ) • X := by
      ext a b; dsimp [B, A, X]; simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]; ring
    have hinv_diff : (B t)⁻¹ - (B u)⁻¹ = -(((s * (t - u) : ℝ) : ℂ) • ((B u)⁻¹ * X * (B t)⁻¹)) := by
      rw [matrix_inv_sub_inv (hB_det u hu) (hB_det t ht), hB_diff, Matrix.mul_smul, Matrix.smul_mul]
    have hBu_id : (1 : Matrix (Fin d) (Fin d) ℂ) - (s : ℂ) • ((A u - 1) * (B u)⁻¹) = (B u)⁻¹ := by
      have hsub : B u - (s : ℂ) • (A u - 1) = 1 := by
        ext a b; dsimp [B]; simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]; ring
      have hinv : B u * (B u)⁻¹ = 1 := Matrix.mul_nonsing_inv (B u) (isUnit_iff_ne_zero.mpr (hB_det u hu))
      calc (1 : Matrix (Fin d) (Fin d) ℂ) - (s : ℂ) • ((A u - 1) * (B u)⁻¹)
          = B u * (B u)⁻¹ - ((s : ℂ) • (A u - 1)) * (B u)⁻¹ := by rw [hinv, Matrix.smul_mul]
        _ = (B u - (s : ℂ) • (A u - 1)) * (B u)⁻¹ := (Matrix.sub_mul _ _ _).symm
        _ = (B u)⁻¹ := by rw [hsub, Matrix.one_mul]
    have hsplit : (A t - 1) * (B t)⁻¹ - (A u - 1) * (B u)⁻¹ =
        (A t - A u) * (B t)⁻¹ + (A u - 1) * ((B t)⁻¹ - (B u)⁻¹) := by
      have h1 : (A t - A u) * (B t)⁻¹ = (A t - 1) * (B t)⁻¹ - (A u - 1) * (B t)⁻¹ := by
        rw [← Matrix.sub_mul, sub_sub_sub_cancel_right]
      rw [h1, Matrix.mul_sub, sub_add_sub_cancel]
    have hmat_diff : (A t - 1) * (B t)⁻¹ - (A u - 1) * (B u)⁻¹ =
        ((t - u : ℝ) : ℂ) • ((B u)⁻¹ * X * (B t)⁻¹) := by
      rw [hsplit, hA_diff, hinv_diff, Matrix.smul_mul, Matrix.mul_neg, Matrix.mul_smul, ← sub_eq_add_neg]
      have hscale : ((s * (t - u) : ℝ) : ℂ) • ((A u - 1) * ((B u)⁻¹ * X * (B t)⁻¹)) =
          ((t - u : ℝ) : ℂ) • (((s : ℂ) • ((A u - 1) * (B u)⁻¹)) * (X * (B t)⁻¹)) := by
        rw [Matrix.smul_mul, smul_smul, Complex.ofReal_mul, mul_comm ((t - u : ℝ) : ℂ) (s : ℂ)]
        simp only [Matrix.mul_assoc]
      rw [hscale, ← smul_sub]
      congr 1
      calc X * (B t)⁻¹ - ((s : ℂ) • ((A u - 1) * (B u)⁻¹)) * (X * (B t)⁻¹)
          = (1 : Matrix (Fin d) (Fin d) ℂ) * (X * (B t)⁻¹) -
              ((s : ℂ) • ((A u - 1) * (B u)⁻¹)) * (X * (B t)⁻¹) := by rw [Matrix.one_mul]
        _ = ((1 : Matrix (Fin d) (Fin d) ℂ) - (s : ℂ) • ((A u - 1) * (B u)⁻¹)) * (X * (B t)⁻¹) :=
              (Matrix.sub_mul _ _ _).symm
        _ = (B u)⁻¹ * (X * (B t)⁻¹) := by rw [hBu_id]
        _ = (B u)⁻¹ * X * (B t)⁻¹ := (Matrix.mul_assoc _ _ _).symm
    have hentry := congrFun (congrFun hmat_diff i) j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hentry
    rw [hentry, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (sub_ne_zero.mpr hne), Complex.ofReal_one, one_mul]
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have htend : Tendsto (fun t : ℝ => (((B u)⁻¹ * X * (B t)⁻¹) i j))
      (𝓝[Icc (0 : ℝ) 1 \ {u}] u) (𝓝 (((B u)⁻¹ * X * (B u)⁻¹) i j)) := by
    have hcont : ContinuousOn (fun t : ℝ => (((B u)⁻¹ * X * (B t)⁻¹) i j)) (Icc (0 : ℝ) 1) :=
      continuousOn_matrix_mul_entry (M := fun _ => (B u)⁻¹ * X) (N := fun t => (B t)⁻¹)
        (fun _ _ => continuousOn_const) hB_cont i j
    exact (hcont u hu).mono Set.diff_subset
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hslope_eq t ht.1 ht.2).symm

set_option maxHeartbeats 400000 in
/-- **Fundamental integral representation of `matLog (A t) - matLog σ`** along `A(t) = (1 - t) • σ + t • ρ`,
proved via compact `[0, t] × [0, 1]` Fubini + FTC. -/
theorem matLog_line_eq_integral {d : ℕ} {ρ σ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (i j : Fin d) :
    let A : ℝ → Matrix (Fin d) (Fin d) ℂ := fun r => ((1 - r : ℝ) : ℂ) • σ + (r : ℂ) • ρ
    let B : ℝ → ℝ → Matrix (Fin d) (Fin d) ℂ := fun r s =>
      ((1 - s : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (s : ℂ) • A r
    matLog (A t) (line_posDef hρ hσ ht.1 ht.2) i j =
    matLog σ hσ i j + ∫ r in (0 : ℝ)..t, ∫ s in (0 : ℝ)..1, ((B r s)⁻¹ * (ρ - σ) * (B r s)⁻¹) i j := by
  intro A B
  let G : ℝ → ℝ → ℂ := fun r s => ((B r s)⁻¹ * (ρ - σ) * (B r s)⁻¹) i j
  have hB_pos : ∀ p ∈ (Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1), (B p.1 p.2).PosDef := fun p hp =>
    one_sub_smul_one_add_smul_posDef (line_posDef hρ hσ hp.1.1 hp.1.2) hp.2.1 hp.2.2
  have hB_inv_cont : ∀ a b : Fin d,
      ContinuousOn (fun p : ℝ × ℝ => (B p.1 p.2)⁻¹ a b) ((Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1)) :=
    fun a b => continuousOn_matrix_inv_entry
      (fun r c => by dsimp [B, A]; fun_prop)
      (fun p hp => posDef_det_ne_zero (hB_pos p hp)) a b
  have hG_cont : ContinuousOn (Function.uncurry G) ((Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1)) :=
    continuousOn_matrix_mul_entry
      (M := fun p : ℝ × ℝ => (B p.1 p.2)⁻¹ * (ρ - σ)) (N := fun p : ℝ × ℝ => (B p.1 p.2)⁻¹)
      (fun a b => continuousOn_matrix_mul_entry
        (M := fun p : ℝ × ℝ => (B p.1 p.2)⁻¹) (N := fun _ => ρ - σ) hB_inv_cont
        (fun _ _ => continuousOn_const) a b)
      hB_inv_cont i j
  have hswap : ∫ r in (0 : ℝ)..t, ∫ s in (0 : ℝ)..1, G r s =
      ∫ s in (0 : ℝ)..1, ∫ r in (0 : ℝ)..t, G r s := by
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le zero_le_one]
    simp_rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le ht.1]
    have hIcc_sub : Icc (0 : ℝ) t ×ˢ Icc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      Set.prod_mono (Set.Icc_subset_Icc_right ht.2) Subset.rfl
    have hG_int : Integrable (Function.uncurry G)
        ((volume.restrict (Ioc (0 : ℝ) t)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
      rw [Measure.prod_restrict]
      exact ((hG_cont.mono hIcc_sub).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    exact MeasureTheory.integral_integral_swap hG_int
  rw [hswap]
  have hinner : ∀ s ∈ uIcc (0 : ℝ) 1,
      ∫ r in (0 : ℝ)..t, G r s = ((A t - 1) * (B t s)⁻¹) i j - ((A 0 - 1) * (B 0 s)⁻¹) i j := fun s hs => by
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hcont_r : ContinuousOn (fun r => ((A r - 1) * (B r s)⁻¹) i j) (Icc (0 : ℝ) t) :=
      continuousOn_matrix_mul_entry (M := fun r => A r - 1) (N := fun r => (B r s)⁻¹)
        (fun a b => by dsimp [A]; fun_prop)
        (fun a b => continuousOn_matrix_inv_entry (S := Icc (0 : ℝ) t)
          (fun r c => by dsimp [B, A]; fun_prop)
          (fun r hr => posDef_det_ne_zero (hB_pos (r, s) ⟨⟨hr.1, hr.2.trans ht.2⟩, hs⟩)) a b) i j
    have hder : ∀ r ∈ Ioo (0 : ℝ) t,
        HasDerivAt (fun x => ((A x - 1) * (B x s)⁻¹) i j) (G r s) r := fun r hr =>
      (hasDerivWithinAt_resolvent_integrand hρ hσ hs.1 hs.2 ⟨hr.1.le, hr.2.le.trans ht.2⟩ i j).hasDerivAt
        (Icc_mem_nhds hr.1 (lt_of_lt_of_le hr.2 ht.2))
    have hint_r : IntervalIntegrable (fun r => G r s) volume 0 t := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le ht.1]
      exact hG_cont.comp (f := fun r : ℝ => (r, s)) (continuousOn_id.prodMk continuousOn_const) fun r hr =>
        ⟨⟨hr.1, hr.2.trans ht.2⟩, hs⟩
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcont_r hder hint_r
  rw [intervalIntegral.integral_congr hinner]
  have hi_t : IntervalIntegrable (fun s => ((A t - 1) * (B t s)⁻¹) i j) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
    exact continuousOn_matrix_mul_entry (M := fun _ => A t - 1) (N := fun s => (B t s)⁻¹)
      (fun _ _ => continuousOn_const)
      (fun a b => continuousOn_matrix_inv_entry (fun r c => by dsimp [B, A]; fun_prop)
        (fun s hs => posDef_det_ne_zero (hB_pos (t, s) ⟨ht, hs⟩)) a b) i j
  have hi_0 : IntervalIntegrable (fun s => ((A 0 - 1) * (B 0 s)⁻¹) i j) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
    exact continuousOn_matrix_mul_entry (M := fun _ => A 0 - 1) (N := fun s => (B 0 s)⁻¹)
      (fun _ _ => continuousOn_const)
      (fun a b => continuousOn_matrix_inv_entry (fun r c => by dsimp [B, A]; fun_prop)
        (fun s hs => posDef_det_ne_zero (hB_pos (0, s) ⟨⟨le_rfl, zero_le_one⟩, hs⟩)) a b) i j
  rw [intervalIntegral.integral_sub hi_t hi_0,
    ← matLog_entry_eq_integral (line_posDef hρ hσ ht.1 ht.2) i j]
  have hA0 : A 0 = σ := by dsimp [A]; simp
  have h0eq : ∫ s in (0 : ℝ)..1, ((A 0 - 1) * (B 0 s)⁻¹) i j = matLog σ hσ i j := by
    rw [matLog_entry_eq_integral hσ i j]
    refine intervalIntegral.integral_congr fun s _ => ?_
    dsimp only [B]; rw [hA0]
  rw [h0eq]; ring

/-- Helper: finite sum of `HasDerivAt` functions. -/
private lemma hasDerivAt_sum_fin {ι : Type*} (s : Finset ι) (f f' : ι → ℝ → ℝ) (u : ℝ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i u) u) :
    HasDerivAt (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, f' i u) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const u (0 : ℝ)
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Helper: derivative of `t ↦ (M t * N t).trace.re` at an interior point `u`. -/
private lemma hasDerivAt_trace_re_mul {d : ℕ} {u : ℝ}
    {M M' N N' : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hM : ∀ i j : Fin d, HasDerivAt (fun t => M t i j) (M' u i j) u)
    (hN : ∀ i j : Fin d, HasDerivAt (fun t => N t i j) (N' u i j) u) :
    HasDerivAt (fun t => (M t * N t).trace.re)
      ((M' u * N u + M u * N' u).trace.re) u := by
  have hexp : ∀ t : ℝ, (M t * N t).trace.re =
      ∑ i : Fin d, ∑ j : Fin d, (M t i j * N t j i).re := fun t => by
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  have hder_eq : (M' u * N u + M u * N' u).trace.re =
      ∑ i : Fin d, ∑ j : Fin d, (M' u i j * N u j i + M u i j * N' u j i).re := by
    rw [Matrix.trace_add, Complex.add_re, Matrix.trace, Matrix.trace, Complex.re_sum, Complex.re_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.diag_apply, Matrix.mul_apply, Matrix.mul_apply,
      Complex.re_sum, Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => (Complex.add_re _ _).symm
  simp_rw [hexp]
  rw [hder_eq]
  refine hasDerivAt_sum_fin Finset.univ
    (fun i t => ∑ j : Fin d, (M t i j * N t j i).re)
    (fun i u => ∑ j : Fin d, (M' u i j * N u j i + M u i j * N' u j i).re) u fun i _ =>
    hasDerivAt_sum_fin Finset.univ
      (fun j t => (M t i j * N t j i).re)
      (fun j u => (M' u i j * N u j i + M u i j * N' u j i).re) u fun j _ => ?_
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt u ((hM i j).mul (hN j i))

/-- Helper: `L'(u)` trace identity `(M * L' u).trace = ∫_0^1 (M * B_s⁻¹ * X * B_s⁻¹).trace ds`. -/
private lemma trace_mul_resolvent_integral {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef)
    (M X : Matrix (Fin d) (Fin d) ℂ) :
    let B : ℝ → Matrix (Fin d) (Fin d) ℂ := fun s =>
      ((1 - s : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (s : ℂ) • A
    (M * Matrix.of fun i j => ∫ s in (0 : ℝ)..1, ((B s)⁻¹ * X * (B s)⁻¹) i j).trace =
    ∫ s in (0 : ℝ)..1, (M * (B s)⁻¹ * X * (B s)⁻¹).trace := by
  intro B
  have hB_pos : ∀ s ∈ Icc (0 : ℝ) 1, (B s).PosDef := fun s hs =>
    one_sub_smul_one_add_smul_posDef hA hs.1 hs.2
  have hB_cont : ∀ a b : Fin d, ContinuousOn (fun s => (B s)⁻¹ a b) (Icc (0 : ℝ) 1) :=
    fun a b => continuousOn_matrix_inv_entry (fun r c => by dsimp [B]; fun_prop)
      (fun s hs => posDef_det_ne_zero (hB_pos s hs)) a b
  have hint_ij : ∀ a b : Fin d, IntervalIntegrable (fun s => ((B s)⁻¹ * X * (B s)⁻¹) a b) volume 0 1 := fun a b =>
    (continuousOn_matrix_mul_entry (M := fun s => (B s)⁻¹ * X) (N := fun s => (B s)⁻¹)
      (fun r c => continuousOn_matrix_mul_entry (M := fun s => (B s)⁻¹) (N := fun _ => X)
        hB_cont (fun _ _ => continuousOn_const) r c)
      hB_cont a b).intervalIntegrable_of_Icc zero_le_one
  have hsum_c : ∀ (S : Finset (Fin d)) (f : Fin d → ℝ → ℂ),
      (∀ k ∈ S, IntervalIntegrable (f k) volume 0 1) →
      ∫ s in (0 : ℝ)..1, ∑ k ∈ S, f k s = ∑ k ∈ S, ∫ s in (0 : ℝ)..1, f k s := by
    classical
    intro S f hf; induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      simp_rw [Finset.sum_insert ha]
      have hS : IntervalIntegrable (fun s => ∑ b ∈ S, f b s) volume 0 1 := by
        have heq : (∑ b ∈ S, f b) = fun s => ∑ b ∈ S, f b s := funext fun s => Finset.sum_apply s S f
        exact heq ▸ IntervalIntegrable.sum S fun b hb => hf b (Finset.mem_insert_of_mem hb)
      rw [intervalIntegral.integral_add (hf a (Finset.mem_insert_self a S)) hS,
        ih fun b hb => hf b (Finset.mem_insert_of_mem hb)]
  have hrhs : ∀ s : ℝ, (M * (B s)⁻¹ * X * (B s)⁻¹).trace =
      ∑ i : Fin d, ∑ j : Fin d, M i j * ((B s)⁻¹ * X * (B s)⁻¹) j i := fun s => by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => by simp only [Matrix.mul_assoc]
  simp_rw [hrhs]
  rw [hsum_c Finset.univ _ fun i _ => by
    have heq : (∑ j : Fin d, fun s => M i j * ((B s)⁻¹ * X * (B s)⁻¹) j i) =
        fun s => ∑ j : Fin d, M i j * ((B s)⁻¹ * X * (B s)⁻¹) j i :=
      funext fun s => Finset.sum_apply s Finset.univ _
    exact heq ▸ IntervalIntegrable.sum Finset.univ fun j _ => (hint_ij j i).const_mul _]
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, hsum_c Finset.univ _ fun j _ => (hint_ij j i).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.of_apply, intervalIntegral.integral_const_mul]

set_option maxHeartbeats 400000 in
/-- **Exact BKM integral identity:** for `ρ, σ > 0` with `Tr ρ = Tr σ`,
`umegakiPosDef ρ σ = ∫ u in (0:ℝ)..1, (1 - u) * petzPrimalNormSq bkmMean ρ_u hρ_u (ρ - σ)`. -/
theorem umegakiPosDef_eq_bkm_integral {d : ℕ} {ρ σ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) (htr : ρ.trace = σ.trace) :
    umegakiPosDef ρ σ hρ hσ =
    ∫ u in (0 : ℝ)..1, (1 - u) *
      (if hu : u ∈ Icc (0 : ℝ) 1 then
        petzPrimalNormSq bkmMean (((1 - u : ℝ) : ℂ) • σ + (u : ℂ) • ρ)
          (line_posDef hρ hσ hu.1 hu.2) (ρ - σ)
       else 0) := by
  let A : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t => ((1 - t : ℝ) : ℂ) • σ + (t : ℂ) • ρ
  let B : ℝ → ℝ → Matrix (Fin d) (Fin d) ℂ := fun t s =>
    ((1 - s : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (s : ℂ) • A t
  let X := ρ - σ
  have hX_H : X.IsHermitian := hρ.isHermitian.sub hσ.isHermitian
  have hX_tr : X.trace = 0 := by dsimp [X]; rw [Matrix.trace_sub, htr, sub_self]
  let L' : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t =>
    Matrix.of fun i j => ∫ s in (0 : ℝ)..1, ((B t s)⁻¹ * X * (B t s)⁻¹) i j
  let L : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t =>
    Matrix.of fun i j => ∫ r in (0 : ℝ)..t, L' r i j
  have hB_pos : ∀ p ∈ (Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1), (B p.1 p.2).PosDef := fun p hp =>
    one_sub_smul_one_add_smul_posDef (line_posDef hρ hσ hp.1.1 hp.1.2) hp.2.1 hp.2.2
  have hB_inv_cont : ∀ a b : Fin d,
      ContinuousOn (fun p : ℝ × ℝ => (B p.1 p.2)⁻¹ a b) ((Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1)) :=
    fun a b => continuousOn_matrix_inv_entry
      (fun r c => by dsimp [B, A]; fun_prop)
      (fun p hp => posDef_det_ne_zero (hB_pos p hp)) a b
  have hL'_cont : ∀ i j : Fin d, ContinuousOn (fun t => L' t i j) (Icc (0 : ℝ) 1) := fun i j =>
    continuousOn_intervalIntegral_param (G := fun t s => ((B t s)⁻¹ * X * (B t s)⁻¹) i j)
      (continuousOn_matrix_mul_entry
        (M := fun p : ℝ × ℝ => (B p.1 p.2)⁻¹ * X) (N := fun p : ℝ × ℝ => (B p.1 p.2)⁻¹)
        (fun a b => continuousOn_matrix_mul_entry
          (M := fun p : ℝ × ℝ => (B p.1 p.2)⁻¹) (N := fun _ => X) hB_inv_cont
          (fun _ _ => continuousOn_const) a b)
        hB_inv_cont i j)
  have hL_eq : ∀ t (ht : t ∈ Icc (0 : ℝ) 1),
      L t = matLog (A t) (line_posDef hρ hσ ht.1 ht.2) - matLog σ hσ := fun t ht => by
    ext i j
    simp only [L, Matrix.of_apply, Matrix.sub_apply]
    have h := matLog_line_eq_integral hρ hσ ht i j
    have h' : matLog (A t) (line_posDef hρ hσ ht.1 ht.2) i j - matLog σ hσ i j =
        ∫ r in (0 : ℝ)..t, L' r i j := by
      dsimp only [L', Matrix.of_apply]; rw [h]; ring
    exact h'.symm
  have hL_cont : ∀ i j : Fin d, ContinuousOn (fun t => L t i j) (Icc (0 : ℝ) 1) := fun i j => by
    have hint : IntervalIntegrable (fun r => L' r i j) volume 0 1 :=
      (hL'_cont i j).intervalIntegrable_of_Icc zero_le_one
    exact intervalIntegral.continuousOn_primitive_interval' hint (by simp)
  have hL_der : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ i j : Fin d,
      HasDerivAt (fun t => L t i j) (L' u i j) u := fun u hu i j => by
    have hint : IntervalIntegrable (fun r => L' r i j) volume 0 u :=
      ((hL'_cont i j).mono (by rw [Set.uIcc_of_le hu.1.le]; exact Set.Icc_subset_Icc_right hu.2.le)).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter (fun r => L' r i j) (𝓝 u) volume :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo ((hL'_cont i j).mono Ioo_subset_Icc_self) u hu
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas
      ((hL'_cont i j).continuousAt (Icc_mem_nhds hu.1 hu.2))
  have hA_der : ∀ u : ℝ, ∀ i j : Fin d, HasDerivAt (fun t => A t i j) (X i j) u := fun u i j => by
    have hsub : HasDerivAt (fun t : ℝ => ((1 - t : ℝ) : ℂ)) (-1 : ℂ) u := by
      simpa using ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)).ofReal_comp
    have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) u := by
      simpa using (hasDerivAt_id' u).ofReal_comp
    have h := (hsub.mul_const (σ i j)).fun_add (hid.mul_const (ρ i j))
    convert h using 1
    · ext t; simp [A]
    · show (ρ - σ) i j = -1 * σ i j + 1 * ρ i j
      simp [Matrix.sub_apply]; ring
  let g : ℝ → ℝ := fun t => (A t * L t).trace.re
  let g1 : ℝ → ℝ := fun t => (X * L t).trace.re
  let g2 : ℝ → ℝ := fun t => (X * L' t).trace.re
  have hg_der : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g1 u) u := fun u hu => by
    have h := hasDerivAt_trace_re_mul (M := A) (M' := fun _ => X) (N := L) (N' := L')
      (hA_der u) (hL_der u hu)
    have hcancel : (A u * L' u).trace = 0 := by
      rw [trace_mul_resolvent_integral (line_posDef hρ hσ hu.1.le hu.2.le) (A u) X,
        bkm_resolvent_trace_cancel (line_posDef hρ hσ hu.1.le hu.2.le) X, hX_tr]
    have hsum_re : (X * L u + A u * L' u).trace.re = g1 u := by
      rw [Matrix.trace_add, hcancel, add_zero]
    rwa [hsum_re] at h
  have hg1_der : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt g1 (g2 u) u := fun u hu => by
    have h := hasDerivAt_trace_re_mul (M := fun _ => X) (M' := fun _ => 0) (N := L) (N' := L')
      (fun i j => hasDerivAt_const u (X i j)) (hL_der u hu)
    simpa [g1, g2] using h
  have hg2_eq : ∀ u (hu : u ∈ Icc (0 : ℝ) 1),
      g2 u = petzPrimalNormSq bkmMean (A u) (line_posDef hρ hσ hu.1 hu.2) X := fun u hu => by
    have htr_swap := trace_mul_resolvent_integral (line_posDef hρ hσ hu.1 hu.2) X X
    have hint_tr : IntervalIntegrable (fun s => (X * (B u s)⁻¹ * X * (B u s)⁻¹).trace) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
      have hBs_cont : ∀ a b : Fin d, ContinuousOn (fun s => (B u s)⁻¹ a b) (Icc (0 : ℝ) 1) := fun a b =>
        continuousOn_matrix_inv_entry (fun r c => by dsimp [B, A]; fun_prop)
          (fun s hs => posDef_det_ne_zero (hB_pos (u, s) ⟨hu, hs⟩)) a b
      exact continuousOn_matrix_trace
        (continuousOn_matrix_mul_entry (M := fun s => X * (B u s)⁻¹ * X) (N := fun s => (B u s)⁻¹)
          (continuousOn_matrix_mul_entry (M := fun s => X * (B u s)⁻¹) (N := fun _ => X)
            (continuousOn_matrix_mul_entry (M := fun _ => X) (N := fun s => (B u s)⁻¹)
              (fun _ _ => continuousOn_const) hBs_cont)
            (fun _ _ => continuousOn_const))
          hBs_cont)
    dsimp [g2]
    rw [htr_swap, ← Complex.reCLM_apply]
    change Complex.reCLM (∫ s in (0 : ℝ)..1, (X * (B u s)⁻¹ * X * (B u s)⁻¹).trace) = _
    rw [← Complex.reCLM.intervalIntegral_comp_comm hint_tr]
    exact bkm_resolvent_trace_integral (line_posDef hρ hσ hu.1 hu.2) hX_H
  have hg_cont : ContinuousOn (fun t => g t + (1 - t) * g1 t) (Icc (0 : ℝ) 1) := by
    have hgc : ContinuousOn g (Icc (0 : ℝ) 1) :=
      Complex.continuous_re.comp_continuousOn (continuousOn_matrix_trace
        (continuousOn_matrix_mul_entry (M := A) (N := L) (fun a b => by dsimp [A]; fun_prop) hL_cont))
    have hg1c : ContinuousOn g1 (Icc (0 : ℝ) 1) :=
      Complex.continuous_re.comp_continuousOn (continuousOn_matrix_trace
        (continuousOn_matrix_mul_entry (M := fun _ => X) (N := L) (fun _ _ => continuousOn_const) hL_cont))
    exact hgc.add ((continuousOn_const.sub continuousOn_id).mul hg1c)
  have hg2_cont : ContinuousOn (fun u => (1 - u) * g2 u) (Icc (0 : ℝ) 1) :=
    (continuousOn_const.sub continuousOn_id).mul
      (Complex.continuous_re.comp_continuousOn (continuousOn_matrix_trace
        (continuousOn_matrix_mul_entry (M := fun _ => X) (N := L') (fun _ _ => continuousOn_const) hL'_cont)))
  have hibp : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t => g t + (1 - t) * g1 t) ((1 - u) * g2 u) u := fun u hu => by
    have hlin : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)
    convert (hg_der u hu).add (hlin.mul (hg1_der u hu)) using 1; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hg_cont hibp
    (hg2_cont.intervalIntegrable_of_Icc zero_le_one)
  have hL0 : L 0 = 0 := by ext i j; simp [L]
  have hg0 : g 0 = 0 := by dsimp [g]; rw [hL0, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
  have hg1_0 : g1 0 = 0 := by dsimp [g1]; rw [hL0, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
  have hg1_eq : g 1 = umegakiPosDef ρ σ hρ hσ := by
    dsimp [g, umegakiPosDef]
    rw [hL_eq 1 ⟨zero_le_one, le_rfl⟩]
    have hA1 : A 1 = ρ := by dsimp [A]; simp
    have hlog1 : matLog (A 1) (line_posDef hρ hσ zero_le_one le_rfl) = matLog ρ hρ := by congr 1
    rw [hlog1, hA1]
  rw [hg0, hg1_0, hg1_eq, sub_self, zero_mul, mul_zero, add_zero, zero_add, sub_zero] at hftc
  rw [← hftc]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [Set.uIcc_of_le zero_le_one] at hu
  rw [dif_pos hu, hg2_eq u hu]

/-- **Positive-definite Umegaki Data-Processing Inequality (`umegakiPosDef_dpi`):**
for every CPTP map `Φ` and positive-definite `ρ, σ` with `Tr ρ = Tr σ` and `Φ(ρ), Φ(σ) > 0`,
`umegakiPosDef (Φ ρ) (Φ σ) ≤ umegakiPosDef ρ σ`. -/
theorem umegakiPosDef_dpi {d₁ d₂ : ℕ} (Φ : QuantumChannel d₁ d₂)
    {ρ σ : Matrix (Fin d₁) (Fin d₁) ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (htr : ρ.trace = σ.trace)
    (hΦρ : (Φ.applyMat ρ).PosDef) (hΦσ : (Φ.applyMat σ).PosDef) :
    umegakiPosDef (Φ.applyMat ρ) (Φ.applyMat σ) hΦρ hΦσ ≤ umegakiPosDef ρ σ hρ hσ := by
  have hΦtr : (Φ.applyMat ρ).trace = (Φ.applyMat σ).trace := by
    rw [applyMat_trace, applyMat_trace, htr]
  rw [umegakiPosDef_eq_bkm_integral hΦρ hΦσ hΦtr, umegakiPosDef_eq_bkm_integral hρ hσ htr]
  have hlin : ∀ u : ℝ,
      ((1 - u : ℝ) : ℂ) • Φ.applyMat σ + (u : ℂ) • Φ.applyMat ρ =
      Φ.applyMat (((1 - u : ℝ) : ℂ) • σ + (u : ℂ) • ρ) := fun u => by
    unfold QuantumChannel.applyMat
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Finset.sum_add_distrib, ← Finset.smul_sum]
  have hsub : Φ.applyMat ρ - Φ.applyMat σ = Φ.applyMat (ρ - σ) := by
    unfold QuantumChannel.applyMat
    simp only [Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]
  have hpt : ∀ u ∈ Icc (0 : ℝ) 1,
      (1 - u) * (if hu : u ∈ Icc (0 : ℝ) 1 then
        petzPrimalNormSq bkmMean (((1 - u : ℝ) : ℂ) • Φ.applyMat σ + (u : ℂ) • Φ.applyMat ρ)
          (line_posDef hΦρ hΦσ hu.1 hu.2) (Φ.applyMat ρ - Φ.applyMat σ) else 0) ≤
      (1 - u) * (if hu : u ∈ Icc (0 : ℝ) 1 then
        petzPrimalNormSq bkmMean (((1 - u : ℝ) : ℂ) • σ + (u : ℂ) • ρ)
          (line_posDef hρ hσ hu.1 hu.2) (ρ - σ) else 0) := fun u hu => by
    rw [dif_pos hu, dif_pos hu]
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hu.2)
    have hdpi := bkmMonotoneMean.dpi Φ
      (((1 - u : ℝ) : ℂ) • σ + (u : ℂ) • ρ) (line_posDef hρ hσ hu.1 hu.2)
      (by rw [← hlin u]; exact line_posDef hΦρ hΦσ hu.1 hu.2)
      (ρ - σ) (hρ.isHermitian.sub hσ.isHermitian)
    simpa only [bkmMonotoneMean, mkPetzMonotoneMeanOfIntegral, hlin u, hsub] using hdpi
  have hint : ∀ {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef) (hB : B.PosDef),
      IntervalIntegrable (fun u : ℝ => (1 - u) *
        (if hu : u ∈ Icc (0 : ℝ) 1 then
          petzPrimalNormSq bkmMean (((1 - u : ℝ) : ℂ) • B + (u : ℂ) • A)
            (line_posDef hA hB hu.1 hu.2) (A - B) else 0)) volume 0 1 := by
    intro d A B hA hB
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
    refine (continuousOn_const.sub continuousOn_id).mul ?_
    let fA : ℝ → Matrix (Fin d) (Fin d) ℂ := fun u => ((1 - u : ℝ) : ℂ) • B + (u : ℂ) • A
    let fB : ℝ → ℝ → Matrix (Fin d) (Fin d) ℂ := fun u s =>
      ((1 - s : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (s : ℂ) • fA u
    let G : ℝ → ℝ → ℝ := fun u s =>
      ((A - B) * (fB u s)⁻¹ * (A - B) * (fB u s)⁻¹).trace.re
    have hB_pos : ∀ p ∈ (Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1), (fB p.1 p.2).PosDef := fun p hp =>
      one_sub_smul_one_add_smul_posDef (line_posDef hA hB hp.1.1 hp.1.2) hp.2.1 hp.2.2
    have hB_inv_cont : ∀ a b : Fin d, ContinuousOn
        (fun p : ℝ × ℝ => (fB p.1 p.2)⁻¹ a b) ((Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1)) :=
      fun a b => continuousOn_matrix_inv_entry
        (fun r c => by dsimp [fB, fA]; fun_prop) (fun p hp => posDef_det_ne_zero (hB_pos p hp)) a b
    have hG_cont : ContinuousOn (Function.uncurry G) ((Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1)) :=
      Complex.continuous_re.comp_continuousOn (continuousOn_matrix_trace
        (continuousOn_matrix_mul_entry (M := fun p : ℝ × ℝ => (A - B) * (fB p.1 p.2)⁻¹ * (A - B))
          (N := fun p : ℝ × ℝ => (fB p.1 p.2)⁻¹)
          (continuousOn_matrix_mul_entry (M := fun p : ℝ × ℝ => (A - B) * (fB p.1 p.2)⁻¹)
            (N := fun _ => A - B)
            (continuousOn_matrix_mul_entry (M := fun _ => A - B) (N := fun p : ℝ × ℝ => (fB p.1 p.2)⁻¹)
              (fun _ _ => continuousOn_const) hB_inv_cont)
            (fun _ _ => continuousOn_const))
          hB_inv_cont))
    have hcongr_u : ∀ u ∈ Icc (0 : ℝ) 1,
        (if hu : u ∈ Icc (0 : ℝ) 1 then
          petzPrimalNormSq bkmMean (((1 - u : ℝ) : ℂ) • B + (u : ℂ) • A)
            (line_posDef hA hB hu.1 hu.2) (A - B) else 0) =
        ∫ s in (0 : ℝ)..1, G u s := fun u hu => by
      rw [dif_pos hu]
      exact (bkm_resolvent_trace_integral (line_posDef hA hB hu.1 hu.2) (hA.isHermitian.sub hB.isHermitian)).symm
    exact (continuousOn_intervalIntegral_param hG_cont).congr hcongr_u
  exact intervalIntegral.integral_mono_on zero_le_one (hint hΦρ hΦσ) (hint hρ hσ) hpt

end

end InfoTheory.PaperProofs.QuantumSdpiProductBoundaries
