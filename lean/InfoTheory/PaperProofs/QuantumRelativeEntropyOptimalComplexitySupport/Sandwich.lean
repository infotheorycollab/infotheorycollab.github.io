import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Shifted
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import InfoTheory.Solutions.ConditionalEntropySharpContinuity

/-! Integrating the shifted tangent bound. The integrals are taken
over positive shifts. The boundary value x log x = 0 and the exact
support consequence of dominance handle singular states. -/
noncomputable section
open scoped Matrix MatrixOrder ComplexOrder Topology
open InfoTheory Real InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoff Filter MeasureTheory
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity
variable {d : ℕ}
local notation "M" => Matrix (Fin d) (Fin d) ℂ
local notation "J" => Set.Ioi (0 : ℝ)

def evaluates (f : ℝ → ℝ) (v : ℝ) := IntegrableOn f J ∧ (∫ t in J, f t) = v

lemma evaluates.add {f g : ℝ → ℝ} {a b : ℝ} (hf : evaluates f a) (hg : evaluates g b) :
    evaluates (fun x => f x + g x) (a+b) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1,hf.2,hg.2]⟩

lemma evaluates.sub {f g : ℝ → ℝ} {a b : ℝ} (hf : evaluates f a) (hg : evaluates g b) :
    evaluates (fun x => f x - g x) (a-b) :=
  ⟨hf.1.sub hg.1, by rw [integral_sub hf.1 hg.1,hf.2,hg.2]⟩

lemma evaluates.mul {f : ℝ → ℝ} {a : ℝ} (k : ℝ) (hf : evaluates f a) :
    evaluates (fun x => k * f x) (k*a) :=
  ⟨hf.1.const_mul k, by rw [integral_const_mul,hf.2]⟩

lemma evaluates.sum {ι : Type} [Fintype ι] {f : ι → ℝ → ℝ} {a : ι → ℝ}
    (h : ∀ i, evaluates (f i) (a i)) :
    evaluates (fun x => ∑ i, f i x) (∑ i, a i) := by
  refine ⟨integrable_finsetSum _ (fun i _ => (h i).1),?_⟩
  rw [integral_finsetSum _ (fun i _ => (h i).1)]
  exact Finset.sum_congr rfl fun i _ => (h i).2

lemma evaluates.congr {f g : ℝ → ℝ} {a b : ℝ} (h : evaluates f a)
    (he : ∀ t, 0 < t → f t = g t) (hv : a = b) : evaluates g b := by
  have hfg : f =ᵐ[volume.restrict J] g := (ae_restrict_mem measurableSet_Ioi).mono he
  exact ⟨h.1.congr hfg, (integral_congr_ae hfg.symm).trans (h.2.trans hv)⟩

lemma evaluates.ftc {f F : ℝ → ℝ} {v : ℝ} (h : ContinuousAt F 0)
    (hd : ∀ s ∈ J, HasDerivAt F (f s) s)
    (ht : Tendsto F atTop (𝓝 v)) (hp : ∀ s ∈ J, 0 ≤ f s) :
    evaluates f (v-F 0) :=
  ⟨integrableOn_Ioi_deriv_of_nonneg h.continuousWithinAt hd hp ht,
    integral_Ioi_of_hasDerivAt_of_nonneg h.continuousWithinAt hd hp ht⟩

lemma loss_eval {x y k : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hk : 0 < k) :
    evaluates (fun s => k * shiftLoss x y (k*s)) (x * (log x - log y) + y - x) := by
  let a := fun s => x+k*s
  let b := fun s => y+k*s
  let F := fun s => a s * log (b s) - a s * log (a s)
  have ha (s : ℝ) (hs : 0 < s) : 0 < a s := add_pos_of_nonneg_of_pos hx (mul_pos hk hs)
  have hb (s : ℝ) (hs : 0 < s) : 0 < b s := add_pos hy (mul_pos hk hs)
  have hcont : ContinuousAt F 0 :=
    ((show ContinuousAt a 0 by unfold a; fun_prop).mul
      ((show ContinuousAt b 0 by unfold b; fun_prop).log (by simpa [b] using hy.ne'))).sub
      (Real.continuous_mul_log.continuousAt.comp (show ContinuousAt a 0 by unfold a; fun_prop))
  have hd (s : ℝ) (hs : s ∈ J) : HasDerivAt F (k * shiftLoss x y (k*s)) s := by
    have da : HasDerivAt a k s := by simpa [a] using ((hasDerivAt_id' s).const_mul k).const_add x
    have db : HasDerivAt b k s := by simpa [b] using ((hasDerivAt_id' s).const_mul k).const_add y
    have ha' := (ha s hs).ne'
    have hb' := (hb s hs).ne'
    convert (da.mul (db.log hb')).sub (da.mul (da.log ha')) using 1
    unfold shiftLoss
    unfold a b at *
    field_simp
    ring
  have hh (s : ℝ) (hs : 0 < s) : 0 ≤ shiftLoss x y (k*s) := by
    have h := log_le_sub_one_of_pos (div_pos (ha s hs) (hb s hs))
    rw [log_div (ha s hs).ne' (hb s hs).ne',div_eq_mul_inv] at h
    have he := mul_inv_cancel₀ (hb s hs).ne'
    unfold a b at h he
    unfold shiftLoss
    linarith only [h,he]
  have ht : Tendsto F atTop (𝓝 (y-x)) := by
    have hbt : Tendsto b atTop atTop :=
      tendsto_atTop_add_const_left _ y ((tendsto_const_mul_atTop_of_pos hk).mpr tendsto_id)
    have hl : Tendsto (fun s => (y-x) - (y-x)^2 * (b s)⁻¹) atTop (𝓝 (y-x)) := by
      simpa using (tendsto_const_nhds (x:=y-x)).sub
        ((tendsto_const_nhds (x:=(y-x)^2)).mul hbt.inv_tendsto_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with s hs
      have ht := log_le_sub_one_of_pos (div_pos (ha s hs) (hb s hs))
      rw [log_div (ha s hs).ne' (hb s hs).ne',div_eq_mul_inv] at ht
      have he := mul_le_mul_of_nonneg_left ht (ha s hs).le
      unfold F
      have hdiff : y-x = b s - a s := by unfold a b; ring
      rw [hdiff]
      have e := mul_inv_cancel₀ (hb s hs).ne'
      linarith only [he,congrArg (fun z => a s*z) e,congrArg (fun z => b s*z) e]
    · filter_upwards [eventually_gt_atTop 0] with s hs
      have ht := log_le_sub_one_of_pos (div_pos (hb s hs) (ha s hs))
      rw [log_div (hb s hs).ne' (ha s hs).ne',div_eq_mul_inv] at ht
      have he := mul_le_mul_of_nonneg_left ht (ha s hs).le
      unfold F
      rw [show y-x = b s - a s by unfold a b; ring]
      linarith only [he,congrArg (fun z => b s*z) (mul_inv_cancel₀ (ha s hs).ne')]
  refine (evaluates.ftc hcont hd ht (fun s hs => mul_nonneg hk.le (hh s hs))).congr
    (fun _ _ => rfl) ?_
  simp only [F,a,b,mul_zero,add_zero]
  ring

lemma ns_eval (A C : DensityMatrix d) (f : ℝ → ℝ → ℝ → ℝ) (a : ℝ → ℝ → ℝ)
    (h : ∀ i j, evaluates
      (fun s => Complex.normSq (changeBasis A C i j) * f (eig A j) (eig C i) s)
      (Complex.normSq (changeBasis A C i j) * a (eig A j) (eig C i))) :
    evaluates (fun s => nsSum A C (fun x y => f x y s)) (nsSum A C a) :=
  evaluates.sum (fun i => evaluates.sum (h i))

lemma breg_eval (A C : DensityMatrix d) (hc : C.mat.PosDef) {k : ℝ} (hk : 0 < k) :
    evaluates (fun s => k * breg A C (k*s)) (A.mat * (stateLog A - stateLog C)).trace.re := by
  have he := ns_eval A C (fun x y s => k * shiftLoss x y (k*s))
    (fun x y => x*(log x - log y) + y - x)
    (fun i j => (loss_eval (A.posSemidef.eigenvalues_nonneg j)
      (hc.eigenvalues_pos i) hk).mul _)
  refine he.congr ?_ ?_
  · intro s hs
    rw [ns_breg A C (mul_pos hk hs)]
    simp only [nsSum,Finset.mul_sum,mul_left_comm k]
  · have hx : nsSum A C (fun x _ => x) = 1 := (ns_left A C id).trans (eig_sum A)
    have hy : nsSum A C (fun _ y => y) = 1 := (ns_right A C id).trans (eig_sum C)
    rw [ns_entropy]
    simp only [nsSum,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      mul_assoc] at hx hy ⊢
    rw [hx,hy]
    ring

lemma log_eval {y : ℝ} (hy : 0 < y) (hu : y ≤ 1) :
    evaluates (fun s => (y+s)⁻¹ - (1+s)⁻¹) (-log y) := by
  let F := fun s => log (y+s) - log (1+s)
  have hc : ContinuousAt F 0 := by unfold F; fun_prop (disch := simp [hy.ne'])
  have hd (s : ℝ) (hs : s ∈ J) : HasDerivAt F ((y+s)⁻¹ - (1+s)⁻¹) s := by
    have hs' : 0 < s := hs
    convert (((hasDerivAt_id' s).const_add y).log (by positivity)).sub
      (((hasDerivAt_id' s).const_add 1).log (by positivity)) using 1
    simp [one_div]
  have ht : Tendsto F atTop (𝓝 0) := by
    simpa [F,add_comm] using (tendsto_log_comp_add_sub_log y).sub (tendsto_log_comp_add_sub_log 1)
  have hp (s : ℝ) (hs : s ∈ J) : 0 ≤ (y+s)⁻¹ - (1+s)⁻¹ :=
    sub_nonneg.mpr (by simpa [one_div] using one_div_le_one_div_of_le (add_pos hy hs) (add_le_add_left hu s))
  exact (evaluates.ftc hc hd ht hp).congr (fun _ _ => rfl) (by simp [F])

lemma slope_eval {y : ℝ} (hy : 0 < y) :
    evaluates (fun s => (y+s)⁻¹ * y * (y+s)⁻¹) 1 := by
  let F := fun s => -y/(y+s)
  have hc : ContinuousAt F 0 := by unfold F; fun_prop (disch := simp [hy.ne'])
  have hd (s : ℝ) (hs : s ∈ J) : HasDerivAt F ((y+s)⁻¹ * y * (y+s)⁻¹) s := by
    have h := add_pos hy (show 0 < s from hs)
    convert (hasDerivAt_const s (-y)).div ((hasDerivAt_id' s).const_add y) h.ne' using 1
    field_simp; ring
  have ht : Tendsto F atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ y tendsto_id)
  refine (evaluates.ftc hc hd ht (fun s hs => ?_)).congr (fun _ _ => rfl) (by simp [F,neg_div,hy.ne'])
  have hs' : 0 < s := hs
  positivity

def normalizedRes (A B : DensityMatrix d) (s : ℝ) :=
  (A.mat * res B s).trace.re - (1+s)⁻¹

lemma normalized_eval (A B : DensityMatrix d)
    (hsupp : ∀ i j, eig B i = 0 → Complex.normSq (changeBasis A B i j) * eig A j = 0) :
    evaluates (normalizedRes A B) (-(A.mat * stateLog B).trace.re) := by
  have he : evaluates
      (fun s => nsSum A B (fun x y => x * ((y+s)⁻¹ - (1+s)⁻¹)))
      (nsSum A B (fun x y => x * (-log y))) := by
    apply ns_eval A B (fun x y s => x * ((y+s)⁻¹ - (1+s)⁻¹))
    intro i j
    have hn : 0 ≤ eig B i := B.posSemidef.eigenvalues_nonneg i
    have hu : eig B i ≤ 1 := (Finset.single_le_sum (f:=eig B)
      (fun k _ => B.posSemidef.eigenvalues_nonneg k) (Finset.mem_univ i)).trans (eig_sum B).le
    rcases hn.eq_or_lt with hz|hp
    · simp only [← mul_assoc,hsupp i j hz.symm,zero_mul]
      simp [evaluates,IntegrableOn]
    · exact ((log_eval hp hu).mul _).mul _
  refine he.congr ?_ ?_
  · intro s hs
    rw [normalizedRes,ns_res A B hs]
    have hx := ns_left A B (fun x => x * (1+s)⁻¹)
    rw [← Finset.sum_mul,eig_sum,one_mul] at hx
    conv_rhs => rw [← hx]
    simp only [nsSum,mul_sub,Finset.sum_sub_distrib]
  · rw [basis_diag A,stateLog,rotated_trace]
    simp only [nsSum,mul_neg,Finset.sum_neg_distrib,mul_assoc]

def response (C D B : DensityMatrix d) (s : ℝ) :=
  (C.mat * (res D s * B.mat * res D s)).trace.re

lemma response_swap (B C D : DensityMatrix d) (s : ℝ) :
    response B D C s = response C D B s := by
  unfold response
  rw [show B.mat * (res D s * C.mat * res D s) = B.mat * res D s * (C.mat * res D s) by
    simp only [Matrix.mul_assoc],Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

lemma response_eval (C D : DensityMatrix d) (hd : D.mat.PosDef) :
    evaluates (response C D D) 1 := by
  have he := ns_eval C D (fun x y s => x * ((y+s)⁻¹ * y * (y+s)⁻¹))
    (fun x _ => x * 1) (fun i _ => ((slope_eval (hd.eigenvalues_pos i)).mul _).mul _)
  refine he.congr ?_ ?_
  · intro s hs
    rw [response,basis_diag C,res_spectral D hs,basis_diag D,unitary_conj_mul (basis_left D),
      unitary_conj_mul (basis_left D)]
    have he' (x y : Fin d → ℝ) : diagR x * diagR y = diagR (fun i => x i * y i) := by
      simp only [diagR,Matrix.diagonal_mul_diagonal,Complex.ofReal_mul]
    rw [he',he',rotated_trace]
    simp only [nsSum,mul_assoc]
  · simp only [mul_one]
    exact (ns_left C D id).trans (eig_sum C)

lemma response_int (B C D : DensityMatrix d) (hd : D.mat.PosDef)
    {κ : ℝ} (h : C.mat ≤ (κ : ℂ) • D.mat) :
    IntegrableOn (response C D B) J := by
  have hr : ContinuousOn (res D) J := inv_cts
    (f:=fun s : ℝ => D.mat + (s : ℂ) • (1:M)) (by fun_prop) (fun _ hs => shift_pos D hs)
  have hc : ContinuousOn (response C D B) J :=
    (Complex.continuous_re.comp (continuous_id.matrix_trace (n:=Fin d) (R:=ℂ))).comp_continuousOn
      (continuousOn_const.mul ((hr.mul continuousOn_const).mul hr))
  apply Integrable.mono' (((response_eval B D hd).mul κ).1)
    (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hR := res_psd D (show 0 < s from hs)
  have hp := B.posSemidef.conjTranspose_mul_mul_same (res D s)
  rw [hR.isHermitian.eq] at hp
  have hn := (posSemidef_mul_trace_nonneg C.posSemidef hp).1
  have hu := (posSemidef_mul_trace_nonneg (Matrix.le_iff.mp h) hp).1
  rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.trace_sub,Matrix.trace_smul,
    smul_eq_mul,Complex.sub_re,Complex.re_ofReal_mul] at hu
  rw [response_swap B D D,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ response C D B s from hn)]
  exact sub_nonneg.mp hu

def linearized (A B C D : DensityMatrix d) :=
  1 + (A.mat * (stateLog C - stateLog D)).trace.re -
    ∫ s in J, (C.mat * (res D s * B.mat * res D s)).trace.re

theorem upper_sandwich (A B C D : DensityMatrix d) {κ : ℝ} (hk : 0 < κ)
    (hc : C.mat.PosDef) (hd : D.mat.PosDef)
    (h : A.mat ≤ (κ : ℂ) • B.mat) (h' : C.mat ≤ (κ : ℂ) • D.mat) :
    (A.mat * (stateLog A - stateLog B)).trace.re - linearized A B C D ≤
    2 * (A.mat * (stateLog A - stateLog C)).trace.re +
    3 * κ * (B.mat * (stateLog B - stateLog D)).trace.re := by
  have ha := breg_eval A C hc hk
  have hb := (breg_eval B D hd zero_lt_one).mul (3*κ)
  simp only [one_mul] at hb
  have he := normalized_eval A B (spectral_support _ _ _ _ A.posSemidef.eigenvalues_nonneg
    (dominated_spectral A B h))
  have hf := normalized_eval A D (fun i _ hi => ((hd.eigenvalues_pos i).ne' hi).elim)
  have hi := ((((ha.add hb).add hf).sub he).add (response_eval C D hd))
  have hu := integral_mono_ae (response_int B C D hd h') hi.1 (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hp := shifted_upper A B C D hk (show 0 < s from hs) h h'
    simp only [kernel,potential,Matrix.sub_mul,Matrix.mul_sub,Matrix.trace_sub,
      Complex.sub_re] at hp
    simp only [response,breg,normalizedRes,Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re]
    linarith only [hp])
  rw [hi.2] at hu
  unfold linearized
  unfold response at hu
  simp only [Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re] at hu ⊢
  linarith only [hu]

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity
end

/-! The lower sandwich from joint convexity and a one-sided
resolvent inequality. Joint convexity for positive definite matrices
is extended by shifting both arguments by the same positive amount. -/
noncomputable section
open scoped Matrix MatrixOrder ComplexOrder Topology
open InfoTheory Real InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoff Filter MeasureTheory
open InfoTheory.Solutions.ConditionalEntropySharpContinuity
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity
variable {d : ℕ}
local notation "M" => Matrix (Fin d) (Fin d) ℂ
local notation "J" => Set.Ioi (0 : ℝ)

def entropyD (A B : DensityMatrix d) := (A.mat * (stateLog A - stateLog B)).trace.re

lemma functional_diag {X : M} (hX : X.IsHermitian) (f : ℝ → ℝ) :
    cfc f X = (hX.eigenvectorUnitary : M) * Matrix.diagonal (fun i => (f (hX.eigenvalues i) : ℂ)) *
      (hX.eigenvectorUnitary : M)ᴴ := by
  rw [hX.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply]
  rfl

set_option maxRecDepth 4000 in
lemma shift_diag (A : DensityMatrix d) (s : ℝ) :
    A.mat + s • (1:M) = basis A * diagR (fun i => eig A i+s) * (basis A)ᴴ := by
  have he := affine_eq_cfc A.posSemidef.isHermitian 1 s
  simp only [one_smul,one_mul] at he
  rw [he]
  unfold basis eig diagR
  exact functional_diag A.posSemidef.isHermitian (fun x => x+s)

set_option maxRecDepth 4000 in
lemma shift_mlog (A : DensityMatrix d) (s : ℝ) :
    mlog (A.mat + s • (1:M)) =
      basis A * diagR (fun i => log (eig A i+s)) * (basis A)ᴴ := by
  have he := affine_eq_cfc A.posSemidef.isHermitian 1 s
  simp only [one_smul,one_mul] at he
  rw [he,mlog,← cfc_comp Real.log (fun x => x+s) A.mat A.posSemidef.isHermitian.isSelfAdjoint
    (contOn_image _ _ _) (contOn _ _)]
  unfold basis eig diagR
  exact functional_diag A.posSemidef.isHermitian (Real.log ∘ (fun x => x+s))

lemma shift_rel (A B : DensityMatrix d) (s : ℝ) :
    relEnt (A.mat + s • (1:M)) (B.mat + s • (1:M)) =
      ∑ i, ∑ j, Complex.normSq (changeBasis A B i j) * (eig A j+s) *
        (log (eig A j+s) - log (eig B i+s)) := by
  have he : ((A.mat + s • (1:M)) * mlog (A.mat + s • (1:M))).trace.re =
      ∑ j, (eig A j+s)*log (eig A j+s) := by
    rw [shift_mlog,shift_diag,unitary_conj_mul (basis_left A),
      unitary_conj_trace (basis_left A),diagR,diagR,Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal,Complex.re_sum]
    simp only [← Complex.ofReal_mul,Complex.ofReal_re]
  rw [relEnt,Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re,he,
    shift_mlog B,shift_diag A,rotated_trace]
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul, ← Finset.sum_mul, basis_col_norm (changeBasis_left A B),one_mul]

lemma weighted_log_cts {w x y : ℝ} (h : y = 0 → w*x = 0) :
    ContinuousAt (fun s => w*(x+s)*log (y+s)) 0 := by
  by_cases hy : y = 0
  · simp only [mul_add,h hy,hy,zero_add,mul_assoc]
    exact continuousAt_const.mul Real.continuous_mul_log.continuousAt
  · fun_prop (disch := simp [hy])

lemma shift_limit (A B : DensityMatrix d) {κ : ℝ} (h : A.mat ≤ (κ : ℂ) • B.mat) :
    Tendsto (fun s : ℝ => relEnt (A.mat + s • (1:M)) (B.mat + s • (1:M)))
      (𝓝[>] 0) (𝓝 (entropyD A B)) := by
  let f := fun s : ℝ => relEnt (A.mat + s • (1:M)) (B.mat + s • (1:M))
  have hc : ContinuousAt f 0 := by
    unfold f
    simp_rw [shift_rel,mul_sub]
    unfold ContinuousAt
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    exact (weighted_log_cts (by intro hx; rw [hx,mul_zero])).sub
      (weighted_log_cts (spectral_support _ _ _ _ A.posSemidef.eigenvalues_nonneg
        (dominated_spectral A B h) i j))
  have he : f 0 = entropyD A B := by
    unfold f entropyD
    rw [shift_rel, ns_entropy]
    simp
  rw [← he]
  exact hc.continuousWithinAt

lemma real_matrix_smul (r : ℝ) (A : M) : r • A = (r : ℂ) • A := by
  ext i j
  simp [Complex.real_smul]

lemma shifted_path (A C : DensityMatrix d) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (s : ℝ) :
    (∑ b : Bool, (if b then t else 1-t) • ((if b then A else C).mat + s • (1:M))) =
      (path A C t).mat + s • (1:M) := by
  simp only [Fintype.sum_bool,Bool.false_eq_true,↓reduceIte,path_mat A C ht]
  rw [← real_matrix_smul,← real_matrix_smul]
  module

lemma convex_path (A B C D : DensityMatrix d) {κ t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : A.mat ≤ (κ : ℂ) • B.mat) (h' : C.mat ≤ (κ : ℂ) • D.mat) :
    entropyD (path A C t) (path B D t) ≤ (1-t)*entropyD C D + t*entropyD A B := by
  apply le_of_tendsto_of_tendsto (shift_limit _ _ (path_order ht h h'))
    (((shift_limit C D h').const_mul (1-t)).add ((shift_limit A B h).const_mul t))
  filter_upwards [self_mem_nhdsWithin] with s hs
  let p : Bool → ℝ := fun b => if b then t else 1-t
  have hp (b : Bool) : 0 ≤ p b := by cases b; exact sub_nonneg.mpr ht.2; exact ht.1
  have pd (A : DensityMatrix d) : (A.mat + s • (1:M)).PosDef := by
    rw [real_matrix_smul]
    exact shift_pos A hs
  have hx (A C : DensityMatrix d) :
      (∑ b : Bool, p b • ((if b then A else C).mat + s • (1:M))).PosDef := by
    unfold p
    rw [shifted_path A C ht]
    exact pd _
  have he := relEnt_jointly_convex p hp
    (fun b => (if b then A else C).mat + s • (1:M))
    (fun b => (if b then B else D).mat + s • (1:M))
    (fun _ => pd _) (fun _ => pd _) (hx A C) (hx B D)
  unfold p at he
  rw [shifted_path A C ht,shifted_path B D ht,Fintype.sum_bool] at he
  simpa only [Bool.false_eq_true,↓reduceIte,add_comm] using he

lemma state_bound (E D : DensityMatrix d) (hd : D.mat.PosDef) :
    ∃ k : ℝ, E.mat ≤ (k : ℂ) • D.mat := by
  let k := ∑ i, (eig D i)⁻¹
  have hn (i : Fin d) : 0 < eig D i := hd.eigenvalues_pos i
  have hk (i : Fin d) : 1 ≤ k * eig D i := by
    have he : (eig D i)⁻¹ ≤ k :=
      Finset.single_le_sum (f:=fun j => (eig D j)⁻¹)
        (fun j _ => (inv_pos.mpr (hn j)).le) (Finset.mem_univ i)
    exact (inv_mul_cancel₀ (hn i).ne').symm.le.trans (mul_le_mul_of_nonneg_right he (hn i).le)
  refine ⟨k, le_trans (b:=(1:M)) ?_ ?_⟩
  · have hg (i : Fin d) : 0 ≤ 1-eig E i := sub_nonneg.mpr
      ((Finset.single_le_sum (f:=eig E) (fun j _ => E.posSemidef.eigenvalues_nonneg j)
        (Finset.mem_univ i)).trans (eig_sum E).le)
    have h : (diagR (fun i => 1-eig E i)).PosSemidef := diagonal_real_posSemidef _ hg
    have he : diagR (fun i => 1-eig E i) = 1-diagR (eig E) := by
      ext i j; by_cases hij : i=j
      · subst j; simp [diagR]
      · simp [diagR,hij]
    have hp := h.mul_mul_conjTranspose_same (basis E)
    rw [he,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,basis_right,← basis_diag] at hp
    exact hp
  · have h : (diagR (fun i => k * eig D i-1)).PosSemidef :=
      diagonal_real_posSemidef _ (fun i => sub_nonneg.mpr (hk i))
    have he : diagR (fun i => k * eig D i-1) = (k:ℂ) • diagR (eig D) - 1 := by
      ext i j; by_cases hij : i=j
      · subst j; simp [diagR]
      · simp [diagR,hij]
    have hp := h.mul_mul_conjTranspose_same (basis D)
    rw [he,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,basis_right,
      Matrix.mul_smul,Matrix.smul_mul,← basis_diag] at hp
    exact hp

lemma inverse_tangent (B D : DensityMatrix d) {s : ℝ} (hs : 0 < s) :
    res D s - res B s ≤ res D s * (B.mat-D.mat) * res D s := by
  let r := res D s
  let R := res B s
  let Y := B.mat-D.mat
  have hy : Y.IsHermitian := B.posSemidef.isHermitian.sub D.posSemidef.isHermitian
  have hr : r.IsHermitian := (res_psd D hs).isHermitian
  obtain ⟨he,he'⟩ := resolvent_difference (res_inv B hs) (res_inv D hs)
  have hh : r * Y * r - (r-R) = (Y*r)ᴴ * R * (Y*r) := by
    rw [Matrix.conjTranspose_mul,hr.eq,hy.eq,Matrix.mul_assoc (r*Y) R,
      ← Matrix.mul_assoc R Y r,show R*Y*r = r-R from he,
      Matrix.mul_sub (r*Y) r R,show r*Y*R = r-R from he']
  apply Matrix.le_iff.mpr
  change (r * Y * r - (r-R)).PosSemidef
  rw [hh]
  exact (res_psd B hs).conjTranspose_mul_mul_same _

lemma path_pd (B D : DensityMatrix d) (hd : D.mat.PosDef) {t : ℝ}
    (ht : t ∈ Set.Ioo (0:ℝ) 1) : (path B D t).mat.PosDef := by
  rw [path_mat B D (Set.Ioo_subset_Icc_self ht)]
  exact (hd.smul (Complex.zero_lt_real.mpr (sub_pos.mpr ht.2))).add_posSemidef
    (B.posSemidef.smul (Complex.zero_le_real.mpr ht.1.le))

lemma path_tangent (E B D : DensityMatrix d) (hd : D.mat.PosDef) {t : ℝ}
    (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    (E.mat * (stateLog (path B D t) - stateLog D)).trace.re ≤
      t*((∫ s in J, response E D B s)-1) := by
  obtain ⟨k,hk⟩ := state_bound E D hd
  have he := normalized_eval E D (fun i _ hi => ((hd.eigenvalues_pos i).ne' hi).elim)
  have hf := normalized_eval E (path B D t)
    (fun i _ hi => (((path_pd B D hd ht).eigenvalues_pos i).ne' hi).elim)
  have hi : evaluates (response E D B) (∫ s in J, response E D B s) :=
    ⟨response_int B E D hd hk,rfl⟩
  have hg := (hi.sub (response_eval E D hd)).mul t
  have hu := integral_mono_ae (he.sub hf).1 hg.1 (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hh := inverse_tangent (path B D t) D (show 0 < s from hs)
    have hn := (posSemidef_mul_trace_nonneg E.posSemidef (Matrix.le_iff.mp hh)).1
    have hp : (path B D t).mat - D.mat = (t:ℂ) • (B.mat-D.mat) := by
      simpa [path_zero] using path_sub B D (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
        (Set.Ioo_subset_Icc_self ht)
    rw [hp,Matrix.mul_smul,Matrix.smul_mul] at hn
    simp only [Matrix.mul_sub,Matrix.mul_smul,Matrix.sub_mul,Matrix.trace_sub,
      Matrix.trace_smul,smul_eq_mul,Complex.sub_re,Complex.re_ofReal_mul] at hn
    unfold response normalizedRes
    linarith only [hn])
  rw [(he.sub hf).2,hg.2] at hu
  rw [Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re]
  linarith only [hu]

lemma entropyD_nn (A C : DensityMatrix d) (hc : C.mat.PosDef) : 0 ≤ entropyD A C := by
  have he := breg_eval A C hc zero_lt_one
  unfold entropyD
  rw [← he.2]
  apply setIntegral_nonneg measurableSet_Ioi
  intro s hs
  rw [one_mul,one_mul,breg]
  linarith only [logdet_tangent A C (show 0 < s from hs)]

lemma path_trace (A C : DensityMatrix d) (X : M) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    ((path A C t).mat * X).trace.re =
    (1-t)*(C.mat * X).trace.re + t*(A.mat * X).trace.re := by
  rw [path_mat A C (Set.Ioo_subset_Icc_self ht),Matrix.add_mul,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,
    smul_eq_mul,smul_eq_mul,Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul]

theorem lower_sandwich (A B C D : DensityMatrix d) {κ : ℝ}
    (hc : C.mat.PosDef) (hd : D.mat.PosDef)
    (h : A.mat ≤ (κ : ℂ) • B.mat) (h' : C.mat ≤ (κ : ℂ) • D.mat) :
    linearized A B C D ≤ (A.mat * (stateLog A - stateLog B)).trace.re := by
  let T := fun E : DensityMatrix d => (∫ s in J, response E D B s)-1
  let f := fun t : ℝ => (A.mat * (stateLog C - stateLog D)).trace.re -
    ((1-t)*T C + t*T A)
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 (linearized A B C D)) := by
    have hc' : ContinuousAt f 0 := by unfold f; fun_prop
    have he : linearized A B C D = f 0 := by
      unfold linearized f T response
      ring
    rw [he]
    exact hc'.continuousWithinAt
  apply le_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have he := convex_path A B C D (Set.Ioo_subset_Icc_self ht) h h'
  have hg := entropyD_nn (path A C t) C hc
  have hx : entropyD (path A C t) (path B D t) =
      entropyD (path A C t) C + ((path A C t).mat * (stateLog C - stateLog D)).trace.re -
      ((path A C t).mat * (stateLog (path B D t) - stateLog D)).trace.re := by
    simp only [entropyD,Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re]
    ring
  rw [hx,path_trace A C _ ht,path_trace A C _ ht] at he
  have hu := mul_le_mul_of_nonneg_left (path_tangent C B D hd ht) (sub_nonneg.mpr ht.2.le)
  have hv := mul_le_mul_of_nonneg_left (path_tangent A B D hd ht) ht.1.le
  unfold f T
  unfold entropyD at he hg
  apply le_of_mul_le_mul_left _ ht.1
  linarith only [he,hg,hu,hv]

theorem sandwich (A B C D : DensityMatrix d) {κ : ℝ} (hk : 0 < κ)
    (hc : C.mat.PosDef) (hd : D.mat.PosDef)
    (h : A.mat ≤ (κ : ℂ) • B.mat) (h' : C.mat ≤ (κ : ℂ) • D.mat) :
    0 ≤ entropyD A B - linearized A B C D ∧
    entropyD A B - linearized A B C D ≤ 2 * entropyD A C + 3 * κ * entropyD B D :=
  ⟨sub_nonneg.mpr (lower_sandwich A B C D hc hd h h'), upper_sandwich A B C D hk hc hd h h'⟩

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity
