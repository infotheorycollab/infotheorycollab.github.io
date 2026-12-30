import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.CondOpt
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.CitedInputs

/-!
# Optimality of isotropic score covariance, from the cited matrix-SNR derivatives
-/

open scoped BigOperators ENNReal NNReal Matrix
open Set Filter Topology MeasureTheory WithLp ProbabilityTheory

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {k : ℕ}

/-- Translation of a Gaussian; no assumption on the covariance is needed. -/
lemma gN_translate (m c : Fin k → ℝ) (B : Matrix (Fin k) (Fin k) ℝ) :
    gN (fun l => m l + c l) B = (gN m B).map fun x => (toLp 2 (fun l => x.ofLp l + c l) : EuclideanSpace ℝ (Fin k)) := by
  unfold gN multivariateGaussian
  rw [Measure.map_map]
  · congr 1; funext x; ext l; simp; ring
  · exact ((PiLp.continuous_toLp 2 _).comp (by fun_prop)).measurable
  · fun_prop

lemma integral_translate (m c : Fin k → ℝ) (B : Matrix (Fin k) (Fin k) ℝ) {F : (Fin k → ℝ) → ℝ} (hF : Continuous F) :
    ∫ t, F (fun l => t.ofLp l + c l) ∂(gN m B) = ∫ z, F z.ofLp ∂(gN (fun l => m l + c l) B) := by
  rw [gN_translate, integral_map]
  · exact ((PiLp.continuous_toLp 2 _).comp (by fun_prop)).measurable.aemeasurable
  · exact (hF.comp (PiLp.continuous_ofLp 2 _)).aestronglyMeasurable

/-- Uniform label prior and coordinate inputs. -/
noncomputable def uw (k : ℕ) : Fin k → ℝ := fun _ => (k : ℝ)⁻¹
def ex (k : ℕ) : Fin k → Fin k → ℝ := fun j i => if i = j then 1 else 0

lemma ex_dot (j : Fin k) (v : Fin k → ℝ) : ex k j ⬝ᵥ v = v j := by simp [ex, dotProduct]
lemma mul_ex (B : Matrix (Fin k) (Fin k) ℝ) (j : Fin k) : B *ᵥ ex k j = fun l => B l j := by
  funext l; simp [Matrix.mulVec, dotProduct, ex]

lemma postM_eq (hk : 1 ≤ k) (B : Matrix (Fin k) (Fin k) ℝ) (t : EuclideanSpace ℝ (Fin k)) :
    postM (uw k) (ex k) B t = sm fun l => t.ofLp l + -(B l l / 2) := by
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  funext j
  unfold postM sm Zs uw
  simp only [ex_dot, mul_ex]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ (inv_pos.mpr hkr).ne']
  simp only [sub_eq_add_neg]

lemma covF_eq (P : Fin k → ℝ) (r c : Fin k) : covF P (ex k) r c = (if r = c then P r else 0) - P r * P c := by
  simp only [covF, Matrix.of_apply, ex]
  congr 1
  · by_cases h : r = c
    · subst h; simp
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases h1 : r = j
      · subst h1; simp [Ne.symm h]
      · simp [h1]
  · simp

lemma covF_post (hk : 1 ≤ k) (B : Matrix (Fin k) (Fin k) ℝ) (t : EuclideanSpace ℝ (Fin k)) :
    covF (postM (uw k) (ex k) B t) (ex k) = PhiS fun l => t.ofLp l + -(B l l / 2) := by
  ext r c; rw [covF_eq, postM_eq hk]; rfl

/-- Law of the log-likelihood vector under label `j`. -/
noncomputable def lawJ (B : Matrix (Fin k) (Fin k) ℝ) (j : Fin k) : Measure (EuclideanSpace ℝ (Fin k)) :=
  gN (fun l => B l j - B l l / 2) B

instance (B : Matrix (Fin k) (Fin k) ℝ) (j : Fin k) : IsProbabilityMeasure (lawJ B j) := by unfold lawJ; infer_instance

lemma integral_law (B : Matrix (Fin k) (Fin k) ℝ) (j : Fin k) {F : (Fin k → ℝ) → ℝ} (hF : Continuous F) :
    ∫ t, F (fun l => t.ofLp l + -(B l l / 2)) ∂(gN (B *ᵥ ex k j) B) = ∫ z, F z.ofLp ∂(lawJ B j) := by
  rw [mul_ex, integral_translate _ _ _ hF]; rfl

lemma gMI_eq (hk : 1 ≤ k) (B : Matrix (Fin k) (Fin k) ℝ) : gMI (uw k) (ex k) B = shannonEntropyNat (uw k) - condEnt B := by
  unfold gMI condEnt
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : ∀ t : EuclideanSpace ℝ (Fin k), shannonEntropyNat (postM (uw k) (ex k) B t) = Hs fun l => t.ofLp l + -(B l l / 2) :=
    fun t => by rw [postM_eq hk]; rfl
  simp only [e]
  rw [integral_law B j (F := Hs) (continuous_Hs hk)]
  rfl

noncomputable def psiB (H B : Matrix (Fin k) (Fin k) ℝ) : ℝ := ∑ j, uw k j * ∫ z, (H * PhiS z.ofLp).trace ∂(lawJ B j)
noncomputable def chiB (H B : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  ∑ j, uw k j * ∫ z, (H * PhiS z.ofLp * (H * PhiS z.ofLp)).trace ∂(lawJ B j)

lemma continuous_PhiM (hk : 1 ≤ k) : Continuous fun z : Fin k → ℝ => PhiS z :=
  continuous_matrix fun r c => continuous_PhiS hk r c

lemma continuous_tr1 (hk : 1 ≤ k) (H : Matrix (Fin k) (Fin k) ℝ) : Continuous fun z : Fin k → ℝ => (H * PhiS z).trace :=
  (continuous_const.matrix_mul (continuous_PhiM hk)).matrix_trace
lemma continuous_tr2 (hk : 1 ≤ k) (H : Matrix (Fin k) (Fin k) ℝ) :
    Continuous fun z : Fin k → ℝ => (H * PhiS z * (H * PhiS z)).trace :=
  ((continuous_const.matrix_mul (continuous_PhiM hk)).matrix_mul (continuous_const.matrix_mul (continuous_PhiM hk))).matrix_trace

theorem derivs (hcite : GaussianMIDerivatives) (hk : 1 ≤ k) {B H : Matrix (Fin k) (Fin k) ℝ} (hB : B.PosDef) (hH : H.IsSymm) :
    HasDerivAt (fun s : ℝ => condEnt (B + s • H)) (-(psiB H B / 2)) 0 ∧
    HasDerivAt (fun s : ℝ => psiB H (B + s • H)) (-chiB H B) 0 := by
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  obtain ⟨h1, h2⟩ := hcite k k (uw k) (ex k) B H (fun _ => (inv_pos.mpr hkr).le) (by simp [uw, hkr.ne']) hB hH
  have e1 : ∀ C : Matrix (Fin k) (Fin k) ℝ, ∑ j, uw k j * ∫ t, (H * covF (postM (uw k) (ex k) C t) (ex k)).trace ∂(gN (C *ᵥ ex k j) C) =
      psiB H C := by
    intro C
    unfold psiB
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [covF_post hk]
    rw [integral_law C j (F := fun z => (H * PhiS z).trace) (continuous_tr1 hk H)]
  have e2 : ∑ j, uw k j * ∫ t, (H * covF (postM (uw k) (ex k) B t) (ex k) * (H * covF (postM (uw k) (ex k) B t) (ex k))).trace
      ∂(gN (B *ᵥ ex k j) B) = chiB H B := by
    unfold chiB
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [covF_post hk]
    rw [integral_law B j (F := fun z => (H * PhiS z * (H * PhiS z)).trace) (continuous_tr2 hk H)]
  rw [e1] at h1
  simp only [e1] at h2
  rw [e2] at h2
  refine ⟨?_, h2⟩
  simp only [gMI_eq hk] at h1
  have h3 := h1.const_sub (shannonEntropyNat (uw k))
  simpa using h3

lemma derivs_at (hcite : GaussianMIDerivatives) (hk : 1 ≤ k) {B H : Matrix (Fin k) (Fin k) ℝ} {s₀ : ℝ} (hB : (B + s₀ • H).PosDef)
    (hH : H.IsSymm) :
    HasDerivAt (fun s : ℝ => condEnt (B + s • H)) (-(psiB H (B + s₀ • H) / 2)) s₀ ∧
    HasDerivAt (fun s : ℝ => psiB H (B + s • H)) (-chiB H (B + s₀ • H)) s₀ := by
  obtain ⟨h1, h2⟩ := derivs hcite hk hB hH
  have e : ∀ s : ℝ, B + s₀ • H + (s - s₀) • H = B + s • H := fun s => by rw [add_assoc, ← add_smul]; congr 2; ring
  have z : s₀ - s₀ = 0 := sub_self _
  rw [← z] at h1 h2
  have g1 := h1.comp_sub_const s₀ s₀
  have g2 := h2.comp_sub_const s₀ s₀
  simp only [e] at g1 g2
  exact ⟨g1, g2⟩

lemma tr2_abs (hk : 1 ≤ k) (H : Matrix (Fin k) (Fin k) ℝ) (z : Fin k → ℝ) :
    |(H * PhiS z * (H * PhiS z)).trace| ≤ ∑ _i : Fin k, ∑ _j : Fin k, (∑ i, ∑ l, |H i l|) * (∑ i, ∑ l, |H i l|) := by
  have hM : ∀ i j, |(H * PhiS z) i j| ≤ ∑ i, ∑ l, |H i l| := by
    intro i j
    rw [Matrix.mul_apply]
    calc _ ≤ ∑ l, |H i l * PhiS z l j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l, |H i l| := Finset.sum_le_sum fun l _ => by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (PhiS_abs hk z l j)
      _ ≤ _ := Finset.single_le_sum (f := fun i => ∑ l, |H i l|) (fun i _ => Finset.sum_nonneg fun l _ => abs_nonneg _) (Finset.mem_univ i)
  rw [trace_mul_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  rw [abs_mul]
  exact mul_le_mul (hM i j) (hM j i) (abs_nonneg _) ((abs_nonneg _).trans (hM i j))

lemma chiB_pos (hk : 1 ≤ k) {H : Matrix (Fin k) (Fin k) ℝ} (hH : H.IsSymm) (hrow : ∀ i, ∑ j, H i j = 0) (hne : H ≠ 0)
    (B : Matrix (Fin k) (Fin k) ℝ) : 0 < chiB H B := by
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  refine Finset.sum_pos (fun j _ => mul_pos (inv_pos.mpr hkr) ?_) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hc : Continuous fun z : EuclideanSpace ℝ (Fin k) => (H * PhiS z.ofLp * (H * PhiS z.ofLp)).trace :=
    (continuous_tr2 hk H).comp (PiLp.continuous_ofLp 2 _)
  have hint : Integrable (fun z : EuclideanSpace ℝ (Fin k) => (H * PhiS z.ofLp * (H * PhiS z.ofLp)).trace) (lawJ B j) :=
    Integrable.of_bound hc.aestronglyMeasurable _ (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact tr2_abs hk H z.ofLp)
  rw [integral_pos_iff_support_of_nonneg (fun z => hess_nonneg hk _ hH) hint]
  have : Function.support (fun z : EuclideanSpace ℝ (Fin k) => (H * PhiS z.ofLp * (H * PhiS z.ofLp)).trace) = univ := by
    ext z; simpa using (hess_pos hk z.ofLp hH hrow hne).ne'
  rw [this, measure_univ]; exact one_pos

lemma integrable_Phi (hk : 1 ≤ k) (B : Matrix (Fin k) (Fin k) ℝ) (j r c : Fin k) :
    Integrable (fun z : EuclideanSpace ℝ (Fin k) => PhiS z.ofLp r c) (lawJ B j) :=
  Integrable.of_bound ((continuous_PhiS hk r c).comp (PiLp.continuous_ofLp 2 _)).aestronglyMeasurable 1
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact PhiS_abs hk _ r c)

/-- The gradient at `a I` is isotropic, hence nonpositive along trace-nonincreasing centred directions. -/
lemma psiB_iso (hk : 2 ≤ k) (a : ℝ) (ha : 0 ≤ a) {H : Matrix (Fin k) (Fin k) ℝ} (hrow : ∀ i, ∑ j, H i j = 0) (ht : H.trace ≤ 0) :
    psiB H (a • 1) ≤ 0 := by
  have hk1 : 1 ≤ k := by omega
  have hkr : (2:ℝ) ≤ k := by exact_mod_cast hk
  set M : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun r c => ∑ j, uw k j * ∫ z, PhiS z.ofLp r c ∂(lawJ (a • 1) j) with hM
  have hpsi : psiB H (a • 1) = ∑ r, ∑ c, H r c * M c r := by
    unfold psiB
    simp only [trace_mul_eq]
    have : ∀ j, ∫ z, ∑ r, ∑ c, H r c * PhiS z.ofLp c r ∂(lawJ (a • 1) j) =
        ∑ r, ∑ c, H r c * ∫ z, PhiS z.ofLp c r ∂(lawJ (a • 1) j) := by
      intro j
      have hi : ∀ r c, Integrable (fun z : EuclideanSpace ℝ (Fin k) => H r c * PhiS z.ofLp c r) (lawJ (a • 1) j) :=
        fun r c => (integrable_Phi hk1 _ j c r).const_mul _
      refine (integral_finsetSum _ fun r _ => integrable_finsetSum _ fun c _ => hi r c).trans ?_
      refine Finset.sum_congr rfl fun r _ => ?_
      refine (integral_finsetSum _ fun c _ => hi r c).trans ?_
      exact Finset.sum_congr rfl fun c _ => integral_const_mul _ _
    simp only [this, hM, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => by ring
  have hperm : ∀ (π : Equiv.Perm (Fin k)) r c, M (π r) (π c) = M r c := by
    intro π r c
    simp only [hM, Matrix.of_apply]
    have hstep : ∀ j, ∫ z, PhiS z.ofLp (π r) (π c) ∂(lawJ (a • 1) (π j)) = ∫ z, PhiS z.ofLp r c ∂(lawJ (a • 1) j) := by
      intro j
      have h := gN_perm (Matrix.PosSemidef.one.smul ha) (fun l => (a • (1 : Matrix (Fin k) (Fin k) ℝ)) l (π j) -
        (a • (1 : Matrix (Fin k) (Fin k) ℝ)) l l / 2) π
      rw [one_submatrix_perm] at h
      have e : (fun i => (a • (1 : Matrix (Fin k) (Fin k) ℝ)) (π i) (π j) - (a • (1 : Matrix (Fin k) (Fin k) ℝ)) (π i) (π i) / 2) =
          fun l => (a • (1 : Matrix (Fin k) (Fin k) ℝ)) l j - (a • (1 : Matrix (Fin k) (Fin k) ℝ)) l l / 2 := by
        funext i; simp [Matrix.one_apply]
      rw [e] at h
      unfold lawJ
      rw [← h, integral_map]
      · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        have hs : ∀ i, sm (fun i => z.ofLp (π i)) i = sm z.ofLp (π i) := fun i => by
          unfold sm Zs; rw [Equiv.sum_comp π fun i => Real.exp (z.ofLp i)]
        simp only [PhiS, Matrix.of_apply, hs, π.injective.eq_iff]
      · exact ((PiLp.continuous_toLp 2 _).comp (by fun_prop)).measurable.aemeasurable
      · exact ((continuous_PhiS hk1 r c).comp (PiLp.continuous_ofLp 2 _)).aestronglyMeasurable
    rw [← Equiv.sum_comp π]
    exact Finset.sum_congr rfl fun j _ => by rw [hstep]; rfl
  have hMrow : ∀ r, ∑ c, M r c = 0 := by
    intro r
    simp only [hM, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.mul_sum, ← integral_finsetSum _ fun c _ => integrable_Phi hk1 _ j r c]
    have : ∀ z : EuclideanSpace ℝ (Fin k), ∑ c, PhiS z.ofLp r c = 0 := fun z => by
      simp only [PhiS, Matrix.of_apply, Finset.sum_sub_distrib, ← Finset.mul_sum, sm_sum hk1]; simp
    simp [this]
  have hMd : ∀ r, 0 ≤ M r r := by
    intro r
    simp only [hM, Matrix.of_apply]
    refine Finset.sum_nonneg fun j _ => mul_nonneg (by unfold uw; positivity) (integral_nonneg fun z => ?_)
    have h1 := sm_pos hk1 z.ofLp r; have h2 := sm_le_one hk1 z.ofLp r
    simp only [PhiS, Matrix.of_apply, if_true, Pi.zero_apply]; nlinarith
  have htrM : 0 ≤ M.trace := Finset.sum_nonneg fun r _ => hMd r
  have hent := perm_invariant_entry hk hperm
  rw [Finset.sum_eq_zero fun r _ => hMrow r, zero_sub] at hent
  rw [hpsi]
  set D := M.trace / k
  set O := -M.trace / (k * ((k:ℝ) - 1))
  have e : ∑ r, ∑ c, H r c * M c r = (D - O) * H.trace := by
    have h1 : ∀ r, ∑ c, H r c * M c r = (D - O) * H r r + O * ∑ c, H r c := by
      intro r
      have h2 : ∀ c, H r c * M c r = O * H r c + if c = r then (D - O) * H r c else 0 := fun c => by
        rw [hent]; split_ifs <;> ring
      simp only [h2, Finset.sum_add_distrib, ← Finset.mul_sum]; simp; ring
    simp only [h1, hrow, mul_zero, add_zero, ← Finset.mul_sum]; rfl
  rw [e]
  refine mul_nonpos_of_nonneg_of_nonpos ?_ ht
  have h1 : 0 ≤ D := div_nonneg htrM (by linarith)
  have h2 : O ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  linarith

/-- **Strict optimality of the isotropic score covariance** among centred positive semidefinite matrices of bounded trace. -/
theorem condEnt_opt (hcite : GaussianMIDerivatives) (hk : 2 ≤ k) {a : ℝ} (ha : 0 ≤ a) {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosSemidef) (hrow : ∀ i, ∑ j, A i j = 0) (htr : A.trace ≤ ((k:ℝ) - 1) * a) :
    condEnt (a • (1 : Matrix (Fin k) (Fin k) ℝ)) ≤ condEnt A ∧
      (A ≠ a • cenP k → condEnt (a • (1 : Matrix (Fin k) (Fin k) ℝ)) < condEnt A) := by
  have hk1 : 1 ≤ k := by omega
  have hkr : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hsplit : a • cenP k + (a / k) • oneM k = a • 1 := by
    ext i j; simp [cenP, oneM, Matrix.one_apply]; split_ifs <;> ring
  have hadd := condEnt_add_one hk1 hA (div_nonneg ha (by linarith : (0:ℝ) ≤ k))
  by_cases heq : A = a • cenP k
  · refine ⟨le_of_eq ?_, fun h => absurd heq h⟩
    rw [← hadd, ← hsplit]; congr 2; exact heq.symm
  suffices h : condEnt (a • (1 : Matrix (Fin k) (Fin k) ℝ)) < condEnt A from ⟨h.le, fun _ => h⟩
  rcases ha.eq_or_lt with h0 | ha0
  · exfalso; apply heq
    subst h0
    rw [mul_zero] at htr
    rw [zero_smul]
    exact hA.trace_eq_zero_iff.mp (le_antisymm htr hA.trace_nonneg)
  set H := A - a • cenP k with hHd
  have hHsym : H.IsSymm := by
    have h1 : ∀ i j, A i j = A j i := fun i j => by have := hA.1.apply j i; simpa using this
    ext i j
    simp only [hHd, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, cenP, Matrix.of_apply, h1 i j, eq_comm]
  have hHrow : ∀ i, ∑ j, H i j = 0 := by
    intro i
    simp only [hHd, Matrix.sub_apply, Matrix.smul_apply, Finset.sum_sub_distrib, hrow, cenP, Matrix.of_apply, smul_eq_mul,
      ← Finset.mul_sum]
    simp; right; field_simp; ring
  have hHtr : H.trace ≤ 0 := by
    have h1 : (cenP k).trace = k - 1 := by simp [Matrix.trace, cenP]; field_simp
    rw [hHd, Matrix.trace_sub, Matrix.trace_smul, h1, smul_eq_mul]; linarith
  have hHne : H ≠ 0 := sub_ne_zero.mpr heq
  have hB1 : a • (1 : Matrix (Fin k) (Fin k) ℝ) + (1:ℝ) • H = A + (a / k) • oneM k := by
    rw [one_smul, hHd, ← hsplit]; abel
  have hpsd1 : (a • (1 : Matrix (Fin k) (Fin k) ℝ) + (1:ℝ) • H).PosSemidef := by
    rw [hB1]
    refine hA.add ?_
    have h1 : (oneM k) = Matrix.vecMulVec (fun _ => (1:ℝ)) (star fun _ => (1:ℝ)) := by ext i j; simp [oneM, Matrix.vecMulVec_apply]
    rw [h1]
    exact (Matrix.posSemidef_vecMulVec_self_star _).smul (div_nonneg ha (by linarith))
  have hpd : ∀ s : ℝ, 0 ≤ s → s < 1 → (a • (1 : Matrix (Fin k) (Fin k) ℝ) + s • H).PosDef := by
    intro s hs0 hs1
    have e : a • (1 : Matrix (Fin k) (Fin k) ℝ) + s • H = ((1 - s) * a) • 1 + s • (a • 1 + (1:ℝ) • H) := by
      rw [smul_add, smul_smul, one_smul, ← add_assoc, ← add_smul]; congr 2; ring
    rw [e]
    exact (Matrix.PosDef.one.smul (mul_pos (by linarith) ha0)).add_posSemidef (hpsd1.smul hs0)
  have hd := fun s (h0 : (0:ℝ) ≤ s) (h1 : s < 1) => derivs_at hcite hk1 (hpd s h0 h1) hHsym
  have hanti : StrictAntiOn (fun s : ℝ => psiB H (a • 1 + s • H)) (Ico 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico 0 1) (fun s hs => ((hd s hs.1 hs.2).2.continuousAt).continuousWithinAt) fun s hs => ?_
    rw [interior_Ico] at hs
    rw [(hd s hs.1.le hs.2).2.deriv, neg_lt_zero]
    exact chiB_pos hk1 hHsym hHrow hHne _
  have hneg : ∀ s ∈ Ioo (0:ℝ) 1, psiB H (a • 1 + s • H) < 0 := by
    intro s hs
    have h1 := hanti ⟨le_rfl, one_pos⟩ ⟨hs.1.le, hs.2⟩ hs.1
    simp only [zero_smul, add_zero] at h1
    exact h1.trans_le (psiB_iso hk a ha hHrow hHtr)
  have hmono : StrictMonoOn (fun s : ℝ => condEnt (a • 1 + s • H)) (Ico 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) (fun s hs => ((hd s hs.1 hs.2).1.continuousAt).continuousWithinAt) fun s hs => ?_
    rw [interior_Ico] at hs
    rw [(hd s hs.1.le hs.2).1.deriv]
    have := hneg s hs; linarith
  -- pass to the endpoint
  let σ : ℕ → ℝ := fun n => 1 - 1 / ((n:ℝ) + 2)
  have hσ : Tendsto σ atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa [σ] using tendsto_const_nhds.sub h1
  have hσm : ∀ n, 1 / 2 ≤ σ n ∧ σ n < 1 := by
    intro n
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : 1 / ((n:ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h2 : 0 < 1 / ((n:ℝ) + 2) := by positivity
    exact ⟨by simp only [σ]; linarith, by simp only [σ]; linarith⟩
  have hlim : Tendsto (fun n => condEnt (a • 1 + σ n • H)) atTop (𝓝 (condEnt (a • 1 + (1:ℝ) • H))) :=
    condEnt_tendsto hk1 (fun n => (hpd _ (by linarith [(hσm n).1]) (hσm n).2).posSemidef) hpsd1
      (tendsto_const_nhds.add (hσ.smul_const H))
  have h1 : condEnt (a • 1 + (1 / 2 : ℝ) • H) ≤ condEnt (a • 1 + (1:ℝ) • H) :=
    ge_of_tendsto' hlim fun n => hmono.monotoneOn ⟨by norm_num, by norm_num⟩ ⟨by linarith [(hσm n).1], (hσm n).2⟩ (hσm n).1
  have h2 := hmono ⟨le_rfl, one_pos⟩ (⟨by norm_num, by norm_num⟩ : (1/2:ℝ) ∈ Ico (0:ℝ) 1) (by norm_num)
  simp only [zero_smul, add_zero] at h2
  rw [hB1, hadd] at h1
  exact h2.trans_le h1

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
