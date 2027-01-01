import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.EntropyBound
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Instances.Matrix

/-! A finite-difference proof of the upper curvature comparison in
Theorem 1(b). At any fixed shift it is enough to compare the two endpoint
resolvents. In particular neither differentiating an inverse under an
integral nor bounding a second derivative of the logarithm is needed. -/
noncomputable section
open scoped Matrix MatrixOrder ComplexOrder
open InfoTheory Real InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoff
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity
variable {d : ℕ}
local notation "M" => Matrix (Fin d) (Fin d) ℂ

lemma resolvent_order {κ s : ℝ} (hk : 0 < κ) (hs : 0 ≤ s)
    {A B P R : M} (ha : A.PosSemidef)
    (h : A ≤ (κ : ℂ) • B) (hP : P.PosSemidef) (hR : R.PosSemidef)
    (iP : (A + ((κ*s : ℝ) : ℂ) • (1 : M))*P = 1)
    (iR : (B + (s : ℂ) • (1 : M))*R = 1) :
    R ≤ (κ : ℂ) • P ∧ R * A * R ≤ (κ : ℂ) • R := by
  let H := A + ((κ*s : ℝ) : ℂ) • (1 : M)
  let K := B + (s : ℂ) • (1 : M)
  have hH : H.PosSemidef := ha.add (Matrix.PosSemidef.one.smul
    (Complex.zero_le_real.mpr (mul_nonneg hk.le hs)))
  have hkH : H ≤ (κ : ℂ) • K := by
    unfold H K
    rw [smul_add, smul_smul, Complex.ofReal_mul]
    exact add_le_add_left h _
  have hm (X : M) (hX : X ≤ (κ : ℂ) • K) :
      R * X * R ≤ (κ : ℂ) • R := by
    have he := (Matrix.le_iff.mp hX).conjTranspose_mul_mul_same R
    rw [hR.isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc R K, show K * R = 1 from iR, Matrix.mul_one] at he
    exact he
  refine ⟨?_,hm _ ((le_add_of_nonneg_right (Matrix.PosSemidef.one.smul
    (Complex.zero_le_real.mpr (mul_nonneg hk.le hs))).nonneg).trans hkH)⟩
  let Z := (κ : ℂ) • P - R
  have hz : Z.IsHermitian := (hP.smul (Complex.zero_le_real.mpr hk.le)).isHermitian.sub
    hR.isHermitian
  have he := hH.conjTranspose_mul_mul_same Z
  rw [hz.eq] at he
  have hh : (Z * H * Z) + ((κ : ℂ) • R - R * H * R) = (κ : ℂ) • Z := by
    unfold Z
    rw [sub_mul, sub_mul, Matrix.smul_mul, show P * H = 1 from mul_eq_one_comm.mp iP,
      Matrix.smul_mul, one_mul, mul_sub (R*H), Matrix.mul_smul, Matrix.mul_assoc R H P,
      show H * P = 1 from iP, mul_one, smul_sub]
    abel
  have hh' := he.add (Matrix.le_iff.mp (hm H hkH))
  rw [hh] at hh'
  have hpos := hh'.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hk.le))
  rw [Complex.ofReal_inv, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hk.ne')] at hpos
  exact hpos

lemma resolvent_difference {A C P p : M} {s : ℝ}
    (iP : (A + (s : ℂ) • (1 : M))*P = 1)
    (ip : (C + (s : ℂ) • (1 : M))*p = 1) :
    P * (A-C) * p = p-P ∧ p * (A-C) * P = p-P := by
  have h : A-C = (A + (s : ℂ) • (1 : M)) - (C + (s : ℂ) • (1 : M)) := by abel
  rw [h, mul_sub, sub_mul, mul_sub p, sub_mul,
    mul_eq_one_comm.mp iP,mul_eq_one_comm.mp ip, Matrix.mul_assoc P,
    Matrix.mul_assoc p, ip,iP, one_mul,one_mul,mul_one,mul_one]
  exact ⟨rfl,rfl⟩

def sqForm (X P Q : M) := (X * (P * X * Q)).trace.re

lemma sqForm_nonneg {X P Q : M} (hx : X.IsHermitian)
    (hp : P.PosSemidef) (hq : Q.PosSemidef) : 0 ≤ sqForm X P Q := by
  have hh := hp.conjTranspose_mul_mul_same X
  rw [hx.eq] at hh
  unfold sqForm
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact (posSemidef_mul_trace_nonneg hh hq).1

lemma sqForm_symm (X P Q : M) : sqForm X P Q = sqForm X Q P := by
  unfold sqForm
  rw [show X * (P * X * Q) = (X * P) * (X * Q) by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

lemma sqForm_mono {X P Q R : M} (hx : X.IsHermitian)
    (h : P ≤ R) (hq : Q.PosSemidef) : sqForm X P Q ≤ sqForm X R Q := by
  have he := sqForm_nonneg hx (Matrix.le_iff.mp h) hq
  unfold sqForm at *
  rw [sub_mul, sub_mul, mul_sub, Matrix.trace_sub,Complex.sub_re] at he
  exact sub_nonneg.mp he

lemma sqForm_scale (X P Q : M) (k : ℝ) :
    sqForm X ((k : ℂ) • P) Q = k * sqForm X P Q := by
  unfold sqForm
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,smul_eq_mul,
    Complex.re_ofReal_mul]

lemma secant_cross {X Y P p R r : M} {κ : ℝ} (hk : 0 < κ)
    (hx : X.IsHermitian) (hy : Y.IsHermitian) (hP : P.PosSemidef)
    (hR : R.PosSemidef) (hr : r.PosSemidef)
    (h : R ≤ (κ : ℂ) • P) (h' : r ≤ (κ : ℂ) • p) (he : R*Y*r = r*Y*R) :
    0 ≤ κ * sqForm X P p + 2 * (X * (R*Y*r)).trace.re + κ * sqForm Y R r := by
  have h₁ := sqForm_mono hx h hr
  have h₂ := sqForm_mono hx h' hP
  rw [sqForm_scale, sqForm_symm X P r] at h₁
  rw [sqForm_scale, sqForm_symm X p P] at h₂
  have hz : (X + (κ : ℂ) • Y).IsHermitian := hx.add (by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hy.eq, Complex.star_def,
      Complex.conj_ofReal])
  have h₃ := sqForm_nonneg hz hR hr
  have htr : (Y * (R*X*r)).trace = (X * (R*Y*r)).trace := by
    rw [he]
    calc
      _ = ((Y * R) * (X * r)).trace := by simp only [Matrix.mul_assoc]
      _ = ((X * r) * (Y * R)).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  unfold sqForm at *
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_smul, Matrix.trace_add, Complex.add_re, smul_eq_mul,
    Complex.re_ofReal_mul,htr] at h₃
  apply nonneg_of_mul_nonneg_right _ hk
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ hk.le, h₃]

lemma secant_remainder {κ : ℝ} {A Y R r : M} (hy : Y.IsHermitian)
    (hr : r.PosSemidef) (h : R * A * R ≤ (κ : ℂ) • R) :
    (A * (R * Y * (r * Y * R))).trace.re ≤ κ * sqForm Y R r := by
  have hle := sqForm_mono hy h hr
  rw [sqForm_scale] at hle
  refine le_trans (le_of_eq ?_) hle
  unfold sqForm
  rw [show A * (R * Y * (r * Y * R)) = (A * R * Y * r) * (Y * R) by
    simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

def kernel (κ : ℝ) (X Y A P R : M) :=
  -κ * (X*P).trace.re - 3*κ * (Y*R).trace.re - (X*R).trace.re +
    (A * (R * Y * R)).trace.re

/-- A,C are the first states, B,D the reference states. P,p invert
A+κsI,C+κsI while R,r invert B+sI,D+sI respectively. -/
theorem kernel_secant {κ s : ℝ} (hk : 0 < κ) (hs : 0 ≤ s)
    {A B C D P R p r : M}
    (ha : A.PosSemidef) (hb : B.PosSemidef) (hc : C.PosSemidef) (hd : D.PosSemidef)
    (h₁ : A ≤ (κ : ℂ) • B) (h₂ : C ≤ (κ : ℂ) • D)
    (hP : P.PosSemidef) (hR : R.PosSemidef) (hp : p.PosSemidef) (hr : r.PosSemidef)
    (iP : (A + ((κ*s : ℝ) : ℂ) • (1 : M))*P = 1)
    (iR : (B + (s : ℂ) • (1 : M))*R = 1)
    (ip : (C + ((κ*s : ℝ) : ℂ) • (1 : M))*p = 1)
    (ir : (D + (s : ℂ) • (1 : M))*r = 1) :
    kernel κ (A-C) (B-D) C p r ≤ kernel κ (A-C) (B-D) A P R := by
  obtain ⟨hpa,hra⟩ := resolvent_order hk hs ha h₁ hP hR iP iR
  obtain ⟨hpc,hrc⟩ := resolvent_order hk hs hc h₂ hp hr ip ir
  have hx := ha.isHermitian.sub hc.isHermitian
  have hy := hb.isHermitian.sub hd.isHermitian
  obtain ⟨hX,_⟩ := resolvent_difference iP ip
  obtain ⟨hY,hY'⟩ := resolvent_difference iR ir
  have hcross := secant_cross hk hx hy hP hR hr hpa hpc (hY.trans hY'.symm)
  have hA := secant_remainder hy hr hra
  have hC := secant_remainder hy hR hrc
  rw [sqForm_symm (B-D) r R] at hC
  have he : A * (R * (B-D) * R) - C * (r * (B-D) * r) =
      (A-C) * (R * (B-D) * r) - A * (R * (B-D) * (r * (B-D) * R)) -
      C * (r * (B-D) * (R * (B-D) * r)) := by
    rw [hY', hY, mul_sub (R * (B-D)) r R, mul_sub (r * (B-D)) r R,hY,hY']
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
    abel
  have hh := congrArg (fun Z : M => Z.trace.re) he
  simp only [Matrix.trace_sub,Complex.sub_re] at hh
  unfold sqForm at hcross hA hC
  rw [hX] at hcross
  rw [hY] at hcross
  rw [hY] at hh
  rw [hY] at hC
  rw [Matrix.mul_sub (B-D) r R,Matrix.trace_sub,Complex.sub_re] at hC
  simp only [Matrix.mul_sub _ p P,Matrix.mul_sub _ r R,Matrix.trace_sub,Complex.sub_re] at hcross
  rw [Matrix.mul_sub (A-C) r R,Matrix.trace_sub,Complex.sub_re] at hh
  rw [hY] at hA
  rw [Matrix.mul_sub (B-D) r R,Matrix.trace_sub,Complex.sub_re] at hA
  unfold kernel
  linarith only [hcross,hA,hC,hh]
end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity
end

/-! Shifted log-determinant comparison for the upper linearization bound.
The shift is always positive, even when the final pair is singular.
The scalar log tangent and a resolvent identity give an exact two-point
lower slope. Its diagonal is the kernel of the secant comparison. -/
noncomputable section
open scoped Matrix MatrixOrder ComplexOrder Topology
open InfoTheory Real InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoff Filter
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity
variable {d : ℕ}
local notation "M" => Matrix (Fin d) (Fin d) ℂ
local notation "I" => Set.Icc (0 : ℝ) 1

def res (A : DensityMatrix d) (s : ℝ) := (A.mat + (s : ℂ) • (1 : M))⁻¹
def logdet (A : DensityMatrix d) (s : ℝ) := ∑ i, log (eig A i + s)
def path (A C : DensityMatrix d) (t : ℝ) : DensityMatrix d :=
  if h : t ∈ I then
    ⟨((1-t : ℝ) : ℂ) • C.mat + (t : ℂ) • A.mat,
      (C.posSemidef.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr h.2))).add
        (A.posSemidef.smul (Complex.zero_le_real.mpr h.1)),
      by rw [Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,C.trace_one,A.trace_one]
         simp⟩
  else C

def potential (κ s : ℝ) (A B : DensityMatrix d) :=
  -κ * logdet A (κ*s) - 3*κ * logdet B s - (A.mat * res B s).trace.re

lemma shift_pos (A : DensityMatrix d) {s : ℝ} (hs : 0 < s) :
    (A.mat + (s : ℂ) • (1 : M)).PosDef :=
  Matrix.PosDef.posSemidef_add A.posSemidef (Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr hs))

lemma res_psd (A : DensityMatrix d) {s : ℝ} (hs : 0 < s) : (res A s).PosSemidef :=
  (shift_pos A hs).posSemidef.inv

lemma res_inv (A : DensityMatrix d) {s : ℝ} (hs : 0 < s) :
    (A.mat + (s : ℂ) • (1 : M)) * res A s = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (shift_pos A hs).isUnit)

lemma eig_shift (A : DensityMatrix d) {s : ℝ} (hs : 0 < s) (i : Fin d) :
    0 < eig A i + s := add_pos_of_nonneg_of_pos (A.posSemidef.eigenvalues_nonneg i) hs

lemma res_spectral (A : DensityMatrix d) {s : ℝ} (hs : 0 < s) :
    res A s = basis A * diagR (fun i => (eig A i + s)⁻¹) * (basis A)ᴴ := by
  apply Matrix.inv_eq_right_inv
  have ht : A.mat + (s : ℂ) • (1 : M) =
      basis A * diagR (fun i => eig A i + s) * (basis A)ᴴ := by
    have he : diagR (fun i => eig A i + s) = diagR (eig A) + (s : ℂ) • (1 : M) := by
      ext i j
      by_cases h : i = j
      · subst j; simp [diagR]
      · simp [diagR, h]
    rw [he,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
      basis_right, ← basis_diag]
  rw [ht,unitary_conj_mul (basis_left A)]
  have he : diagR (fun i => eig A i + s) * diagR (fun i => (eig A i + s)⁻¹) = (1:M) := by
    rw [diagR,diagR,Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq,Matrix.one_apply_eq,← Complex.ofReal_mul,
        mul_inv_cancel₀ (eig_shift A hs i).ne',Complex.ofReal_one]
    · simp [h]
  rw [he, Matrix.mul_one, basis_right]

def nsSum (A C : DensityMatrix d) (f : ℝ → ℝ → ℝ) :=
  ∑ i, ∑ j, Complex.normSq (changeBasis A C i j) * f (eig A j) (eig C i)

lemma ns_left (A C : DensityMatrix d) (f : ℝ → ℝ) :
    nsSum A C (fun x _ => f x) = ∑ j, f (eig A j) := by
  rw [nsSum,Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by
    rw [← Finset.sum_mul, basis_col_norm (changeBasis_left A C),one_mul]

lemma ns_right (A C : DensityMatrix d) (f : ℝ → ℝ) :
    nsSum A C (fun _ y => f y) = ∑ i, f (eig C i) :=
  Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, basis_row_norm,one_mul]

lemma ns_res (A C : DensityMatrix d) {s : ℝ} (hs : 0 < s) :
    (A.mat * res C s).trace.re = nsSum A C (fun x y => x * (y+s)⁻¹) := by
  rw [basis_diag A,res_spectral C hs,rotated_trace]
  simp only [nsSum,mul_assoc]

def shiftLoss (x y s : ℝ) := (x-y)*(y+s)⁻¹ - log (x+s) + log (y+s)
def breg (A C : DensityMatrix d) (s : ℝ) :=
  ((A.mat-C.mat) * res C s).trace.re - logdet A s + logdet C s

lemma ns_breg (A C : DensityMatrix d) {s : ℝ} (hs : 0 < s) :
    breg A C s = nsSum A C (fun x y => shiftLoss x y s) := by
  have hself : (C.mat * res C s).trace.re = ∑ i, eig C i * (eig C i+s)⁻¹ := by
    rw [basis_diag C,res_spectral C hs,unitary_conj_mul (basis_left C),
      unitary_conj_trace (basis_left C), diagR,diagR,Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal,Complex.re_sum]
    simp only [← Complex.ofReal_mul,Complex.ofReal_re]
  rw [breg,Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re,ns_res A C hs,hself,
    ← ns_right A C (fun y => y*(y+s)⁻¹),logdet,logdet,
    ← ns_left A C (fun x => log (x+s)),← ns_right A C (fun y => log (y+s))]
  simp only [nsSum,shiftLoss,sub_mul,mul_add,mul_sub,Finset.sum_sub_distrib,Finset.sum_add_distrib]

lemma logdet_tangent (A C : DensityMatrix d) {s : ℝ} (hs : 0 < s) :
    logdet A s - logdet C s ≤ ((A.mat-C.mat) * res C s).trace.re := by
  have he : 0 ≤ breg A C s := by
    rw [ns_breg A C hs]
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (Complex.normSq_nonneg _) ?_
    have ha := eig_shift A hs j
    have hc := eig_shift C hs i
    have hlog := log_le_sub_one_of_pos (div_pos ha hc)
    rw [log_div ha.ne' hc.ne',div_eq_mul_inv] at hlog
    unfold shiftLoss
    linarith only [hlog,mul_inv_cancel₀ hc.ne']
  unfold breg at he
  linarith

lemma tangent_mvt (f : ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    (hc : ∀ u ∈ I, ContinuousOn (g u) I ∧ ContinuousOn (fun t => g t u) I)
    (hl : ∀ u ∈ I, ∀ v ∈ I, (v-u) * g u v ≤ f v - f u)
    (hm : ∀ u ∈ Set.Ioo (0:ℝ) 1, g 0 0 ≤ g u u) :
    g 0 0 ≤ f 1 - f 0 := by
  have hd (u : ℝ) (hu : u ∈ I) : HasDerivWithinAt f (g u u) I u := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have ht := (hc u hu).1 u hu
    have ht' := (hc u hu).2 u hu
    have h₀ : Tendsto (g u) (𝓝[I \ {u}] u) (𝓝 (g u u)) :=
      ht.mono (Set.sdiff_subset)
    have h₁ : Tendsto (fun t => g t u) (𝓝[I \ {u}] u) (𝓝 (g u u)) :=
      ht'.mono (Set.sdiff_subset)
    have hpair : ∀ᶠ v in 𝓝[I \ {u}] u,
        min (g u v) (g v u) ≤ slope f u v ∧ slope f u v ≤ max (g u v) (g v u) := by
      filter_upwards [self_mem_nhdsWithin] with v hv
      rw [slope_def_field]
      have hf := hl u hu v hv.1
      have hr := hl v hv.1 u hu
      rcases lt_or_gt_of_ne (show v ≠ u from hv.2) with h|h
      · exact ⟨(min_le_right _ _).trans ((le_div_iff_of_neg (sub_neg.mpr h)).mpr (by linarith)),
          ((div_le_iff_of_neg (sub_neg.mpr h)).mpr (by linarith)).trans (le_max_left _ _)⟩
      · exact ⟨(min_le_left _ _).trans ((le_div_iff₀ (sub_pos.mpr h)).mpr (by linarith)),
          ((div_le_iff₀ (sub_pos.mpr h)).mpr (by linarith)).trans (le_max_right _ _)⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [min_self] using h₀.min h₁) (by simpa only [max_self] using h₀.max h₁)
      (hpair.mono fun _ h => h.1) (hpair.mono fun _ h => h.2)
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope f (fun t => g t t) zero_lt_one
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  simpa only [he,sub_zero,div_one] using hm u hu

lemma path_mat (A C : DensityMatrix d) {t : ℝ} (ht : t ∈ I) :
    (path A C t).mat = ((1-t : ℝ) : ℂ) • C.mat + (t : ℂ) • A.mat := by
  simp [path,ht]

lemma path_sub (A C : DensityMatrix d) {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) :
    (path A C v).mat - (path A C u).mat = ((v-u : ℝ) : ℂ) • (A.mat-C.mat) := by
  rw [path_mat A C hu,path_mat A C hv]
  push_cast
  module

lemma path_zero (A C : DensityMatrix d) : path A C 0 = C := by
  simp [path,Set.mem_Icc]

lemma path_one (A C : DensityMatrix d) : path A C 1 = A := by
  simp [path,Set.mem_Icc]

lemma path_cts (A C : DensityMatrix d) : ContinuousOn (fun t => (path A C t).mat) I := by
  refine ContinuousOn.congr (f := fun t : ℝ => ((1-t : ℝ) : ℂ) • C.mat + (t : ℂ) • A.mat)
    ?_ (fun t ht => path_mat A C ht)
  fun_prop

lemma inv_cts {f : ℝ → M} {S : Set ℝ} (hf : ContinuousOn f S)
    (hp : ∀ x ∈ S, (f x).PosDef) : ContinuousOn (fun t => (f t)⁻¹) S := by
  intro t ht
  have h := (Matrix.isUnit_iff_isUnit_det _).mp (hp t ht).isUnit
  have hi := continuousAt_matrix_inv (f t) (show ContinuousAt Ring.inverse (f t).det by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ h.ne_zero)
  exact hi.comp_continuousWithinAt (hf t ht)

lemma res_cts (A C : DensityMatrix d) {s : ℝ} (hs : 0 < s) :
    ContinuousOn (fun t => res (path A C t) s) I :=
  inv_cts (f := fun t => (path A C t).mat + (s : ℂ) • (1 : M))
    ((path_cts A C).add continuousOn_const) (fun _ _ => shift_pos _ hs)

lemma re_cts {f : ℝ → M} (h : ContinuousOn f I) :
    ContinuousOn (fun x => (f x).trace.re) I :=
  (Complex.continuous_re.comp (continuous_id.matrix_trace (n:=Fin d) (R:=ℂ))).comp_continuousOn h

lemma path_order {A B C D : DensityMatrix d} {κ t : ℝ} (ht : t ∈ I)
    (h₁ : A.mat ≤ (κ : ℂ) • B.mat) (h₂ : C.mat ≤ (κ : ℂ) • D.mat) :
    (path A C t).mat ≤ (κ : ℂ) • (path B D t).mat := by
  have aux {a b : M} (h : a ≤ (κ : ℂ) • b) {x : ℝ} (hx : 0 ≤ x) :
      (x : ℂ) • a ≤ (κ : ℂ) • (x : ℂ) • b := by
    have h' := (Matrix.le_iff.mp h).smul (Complex.zero_le_real.mpr hx)
    rw [smul_sub, smul_comm] at h'
    exact h'
  rw [path_mat A C ht,path_mat B D ht,smul_add]
  exact add_le_add (aux h₂ (sub_nonneg.mpr ht.2)) (aux h₁ ht.1)

lemma kernel_scale (κ t : ℝ) (X Y A P R : M) :
    kernel κ ((t : ℂ) • X) ((t : ℂ) • Y) A P R = t * kernel κ X Y A P R := by
  simp only [kernel,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,
    Complex.re_ofReal_mul]
  ring

lemma cross_slope {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I)
    (A B C D : DensityMatrix d) {s : ℝ} (hs : 0 < s) :
    ((path A C u).mat * res (path B D u) s).trace.re -
      ((path A C v).mat * res (path B D v) s).trace.re =
    (v-u) * (-((A.mat-C.mat) * res (path B D u) s).trace.re +
      ((path A C v).mat * (res (path B D v) s * (B.mat-D.mat) * res (path B D u) s)).trace.re) := by
  have he := (resolvent_difference (res_inv (path B D v) hs) (res_inv (path B D u) hs)).1
  rw [path_sub B D hu hv,Matrix.mul_smul,Matrix.smul_mul] at he
  let a := (path A C v).mat
  let c := (path A C u).mat
  let R := res (path B D v) s
  let r := res (path B D u) s
  have hz : c*r-a*R = a*(r-R) - (a-c)*r := by rw [mul_sub,sub_mul]; abel
  unfold a c R r at hz
  rw [← he,path_sub A C hu hv] at hz
  rw [← Complex.sub_re,← Matrix.trace_sub,hz,Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_sub,
    Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul,Complex.sub_re,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  ring

theorem shifted_upper (A B C D : DensityMatrix d) {κ s : ℝ} (hk : 0 < κ) (hs : 0 < s)
    (h₁ : A.mat ≤ (κ : ℂ) • B.mat) (h₂ : C.mat ≤ (κ : ℂ) • D.mat) :
    kernel κ (A.mat-C.mat) (B.mat-D.mat) C.mat (res C (κ*s)) (res D s) ≤
      potential κ s A B - potential κ s C D := by
  have hks := mul_pos hk hs
  let X := A.mat-C.mat
  let Y := B.mat-D.mat
  let P := fun t => res (path A C t) (κ*s)
  let R := fun t => res (path B D t) s
  let f := fun t => potential κ s (path A C t) (path B D t)
  let g := fun u v => -κ * (X*P u).trace.re - 3*κ * (Y*R u).trace.re -
    (X*R u).trace.re + ((path A C v).mat * (R v * Y * R u)).trace.re
  have hc (u : ℝ) (_ : u ∈ I) : ContinuousOn (g u) I ∧ ContinuousOn (fun t => g t u) I := by
    have hp : ContinuousOn P I := res_cts A C hks
    have hr : ContinuousOn R I := res_cts B D hs
    exact ⟨continuousOn_const.add (re_cts ((path_cts A C).mul
      ((hr.mul continuousOn_const).mul continuousOn_const))),
      (((continuousOn_const.mul (re_cts (continuousOn_const.mul hp))).sub
        (continuousOn_const.mul (re_cts (continuousOn_const.mul hr)))).sub
        (re_cts (continuousOn_const.mul hr))).add
        (re_cts (continuousOn_const.mul (continuousOn_const.mul hr)))⟩
  have hl (u : ℝ) (hu : u ∈ I) (v : ℝ) (hv : v ∈ I) : (v-u) * g u v ≤ f v - f u := by
    have ha := logdet_tangent (path A C v) (path A C u) hks
    have hb := logdet_tangent (path B D v) (path B D u) hs
    rw [path_sub A C hu hv, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul] at ha
    rw [path_sub B D hu hv, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul] at hb
    unfold g f potential X Y P R
    linarith only [mul_le_mul_of_nonneg_left ha hk.le, mul_le_mul_of_nonneg_left hb hk.le,
      cross_slope hu hv A B C D hs]
  have hm (u : ℝ) (hu : u ∈ Set.Ioo (0:ℝ) 1) : g 0 0 ≤ g u u := by
    have hv := Set.Ioo_subset_Icc_self hu
    have he := kernel_secant hk hs.le (path A C u).posSemidef (path B D u).posSemidef
      C.posSemidef D.posSemidef (path_order hv h₁ h₂) h₂ (res_psd _ hks) (res_psd _ hs)
      (res_psd _ hks) (res_psd _ hs) (res_inv _ hks) (res_inv _ hs) (res_inv _ hks) (res_inv _ hs)
    have hp (A C : DensityMatrix d) : (path A C u).mat - C.mat =
        (u : ℂ) • (A.mat-C.mat) := by
      simpa [path_zero] using path_sub A C (show (0:ℝ) ∈ I from ⟨le_rfl,zero_le_one⟩) hv
    rw [hp,hp,kernel_scale,kernel_scale] at he
    unfold g P R
    rw [path_zero,path_zero]
    exact (mul_le_mul_iff_right₀ hu.1).mp he
  have h := tangent_mvt f g hc hl hm
  unfold g f P R at h
  rw [path_one,path_one,path_zero,path_zero] at h
  exact h

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity
