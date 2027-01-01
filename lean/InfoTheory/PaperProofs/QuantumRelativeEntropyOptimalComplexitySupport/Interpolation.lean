import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Sandwich
import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Lobatto

/-! Theorem 2(a). Work at a positive shift and use the determinant ratio
to expand in the eigenvalues of the scaled difference. Apply the finite
Lobatto rule first, so no measurable eigenvector selection is needed. -/
noncomputable section
open scoped Matrix MatrixOrder ComplexOrder Topology
open InfoTheory Real InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoff Filter MeasureTheory
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Lobatto
variable {d : ℕ}
local notation "M" => Matrix (Fin d) (Fin d) ℂ
local notation "J" => Set.Ioi (0 : ℝ)

def curv (A B : DensityMatrix d) (s : ℝ) :=
  ((A.mat-B.mat)*(A.mat-B.mat)*(res B s*res B s)).trace.re

def entropy (A : DensityMatrix d) := -(A.mat * stateLog A).trace.re

def rule (A B : DensityMatrix d) (L : ℝ) (n : ℕ) :=
  4*L*∑ j ∈ Finset.range (n+1), weight n j * entropy (path A B (timeNode L n j))

lemma shift_prod (A : DensityMatrix d) (s : ℝ) :
    (A.mat + (s:ℂ) • (1:M)).det = ((∏ i, (eig A i+s):ℝ):ℂ) := by
  rw [← real_matrix_smul,shift_diag, Matrix.det_mul_comm, ← Matrix.mul_assoc,
    basis_left,Matrix.one_mul,diagR,Matrix.det_diagonal,Complex.ofReal_prod]

lemma det_affine {Y : M} (hy : Y.IsHermitian) (t : ℝ) :
    ((1:M) + (t:ℂ) • Y).det = ((∏ i, (1+t*hy.eigenvalues i):ℝ):ℂ) := by
  let U : M := hy.eigenvectorUnitary
  have hh : (1:M) + (t:ℂ) • Y =
      U * diagR (fun i => 1+t*hy.eigenvalues i) * Uᴴ := by
    have he : diagR (fun i => 1+t*hy.eigenvalues i) =
        (1:M)+(t:ℂ) • diagR hy.eigenvalues := by
      ext i j
      by_cases h : i=j
      · subst j; simp [diagR]
      · simp [diagR,h]
    rw [he,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,
      show U*Uᴴ = 1 from hermitian_eigenvector_unitary_right hy,Matrix.mul_smul,
      Matrix.smul_mul,← show Y = U * diagR hy.eigenvalues * Uᴴ from hermitian_spectral_eq hy]
  rw [hh, Matrix.det_mul_comm,← Matrix.mul_assoc,
    show Uᴴ * U = 1 from hermitian_eigenvector_unitary_left hy,Matrix.one_mul,diagR,
    Matrix.det_diagonal,Complex.ofReal_prod]

lemma eig_bounds {Y : M} (hy : Y.IsHermitian) {L : ℝ}
    (hl : ((-L : ℝ):ℂ) • (1:M) ≤ Y) (hu : Y ≤ (L : ℂ) • (1:M)) (i : Fin d) :
    |hy.eigenvalues i| ≤ L := by
  let U : M := hy.eigenvectorUnitary
  have hv : Uᴴ*U = 1 := hermitian_eigenvector_unitary_left hy
  have he : Uᴴ * Y * U = diagR hy.eigenvalues := by
    conv_lhs => rw [hermitian_spectral_eq hy]
    change Uᴴ * (U * diagR hy.eigenvalues * Uᴴ) * U = _
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hv,Matrix.one_mul,Matrix.mul_assoc,hv,Matrix.mul_one]
  have h₁ := (Matrix.le_iff.mp hl).conjTranspose_mul_mul_same U
  have h₂ := (Matrix.le_iff.mp hu).conjTranspose_mul_mul_same U
  rw [Matrix.mul_sub,Matrix.sub_mul,he,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hv] at h₁ h₂
  exact abs_le.mpr ⟨by
      have h : 0 ≤ hy.eigenvalues i + L := by simpa [diagR] using (h₁.diag_nonneg (i:=i)).1
      linarith only [h],
    by simpa [diagR,← Complex.ofReal_sub] using h₂.diag_nonneg (i:=i)⟩

lemma congr_order {X Y : M} (h : X ≤ Y) {R : M} (hr : R.IsHermitian) :
    R * X * R ≤ R * Y * R := by
  have hh := (Matrix.le_iff.mp h).conjTranspose_mul_mul_same R
  rw [hr.eq,Matrix.mul_sub,Matrix.sub_mul] at hh
  exact hh

lemma scale_order {a b : ℝ} (h : a ≤ b) {X : M} (hx : X.PosSemidef) :
    (a:ℂ) • X ≤ (b:ℂ) • X := by
  have hm := hx.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr h))
  rw [Complex.ofReal_sub,sub_smul] at hm
  exact hm

lemma scaled_order (A B : DensityMatrix d) {κ L s : ℝ} (hs : 0 < s)
    (hL : 1 ≤ L) (hl : κ-1 ≤ L) (h : A.mat ≤ (κ:ℂ) • B.mat)
    {R : M} (hr : R.IsHermitian) (hi : R*(B.mat + (s:ℂ) • (1:M))*R = 1) :
    ((-L:ℝ):ℂ) • (1:M) ≤ R * (A.mat-B.mat) * R ∧
      R * (A.mat-B.mat) * R ≤ (L:ℂ) • (1:M) := by
  have hshift : R*B.mat*R ≤ 1 := by
    conv_rhs => rw [← hi]
    exact congr_order (le_add_of_nonneg_right (Matrix.PosSemidef.one.smul
      (Complex.zero_le_real.mpr hs.le)).nonneg) hr
  have hpos := A.posSemidef.conjTranspose_mul_mul_same R
  rw [hr.eq] at hpos
  have htop := congr_order (h.trans (scale_order
    (show κ ≤ 1+L by linarith only [hl]) B.posSemidef)) hr
  rw [Matrix.mul_smul,Matrix.smul_mul,Complex.ofReal_add,Complex.ofReal_one,add_smul,
    one_smul] at htop
  have ht := (Matrix.le_iff.mp hshift).smul (Complex.zero_le_real.mpr (zero_le_one.trans hL))
  rw [smul_sub] at ht
  rw [Matrix.mul_sub,Matrix.sub_mul]
  constructor
  · apply (scale_order (neg_le_neg hL) Matrix.PosSemidef.one).trans
    rw [Complex.ofReal_neg,Complex.ofReal_one,neg_smul,one_smul]
    exact (neg_le_neg hshift).trans (by rw [← zero_sub]; exact sub_le_sub hpos.nonneg le_rfl)
  · exact (sub_le_iff_le_add'.mpr htop).trans (Matrix.le_iff.mpr ht)

lemma eig_trace_sq {Y : M} (hy : Y.IsHermitian) :
    ∑ i, (hy.eigenvalues i)^2 = (Y*Y).trace.re := by
  let U : M := hy.eigenvectorUnitary
  have hv : Uᴴ*U = 1 := hermitian_eigenvector_unitary_left hy
  have he : Y = U * diagR hy.eigenvalues * Uᴴ := hermitian_spectral_eq hy
  conv_rhs => rw [he,unitary_conj_mul hv,unitary_conj_trace hv,
    diagR,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,Complex.re_sum]
  simp only [sq,← Complex.ofReal_mul,Complex.ofReal_re]

lemma hs_square_bound {X P : M} (hx : X.IsHermitian) (hp : P.IsHermitian) :
    (X * P * X * P).trace.re ≤ (X * X * (P*P)).trace.re := by
  have h := hs_nonneg (X * P - P * X)
  have h₁ : hs (X*P) (X*P) = (X * X * (P*P)).trace.re := by
    rw [hs,Matrix.conjTranspose_mul,hx.eq,hp.eq,Matrix.mul_assoc,Matrix.trace_mul_comm P]
    simp only [Matrix.mul_assoc]
  have h₂ : hs (P*X) (P*X) = (X * X * (P*P)).trace.re := by
    rw [hs,Matrix.conjTranspose_mul,hx.eq,hp.eq,← Matrix.mul_assoc,Matrix.trace_mul_comm _ X]
    simp only [Matrix.mul_assoc]
  have h₃ : hs (P*X) (X*P) = (X * P * X * P).trace.re := by
    rw [hs,Matrix.conjTranspose_mul,hx.eq,hp.eq]
    simp only [Matrix.mul_assoc]
  rw [hs_sub,hs_sub_left,hs_sub_left,hs_comm (X*P) (P*X),h₁,h₂,h₃] at h
  linarith

lemma path_diff (A B : DensityMatrix d) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (path A B t).mat - B.mat = (t:ℂ) • (A.mat-B.mat) := by
  simpa [path_zero] using path_sub A B (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩) ht

lemma scaled_loss (A B : DensityMatrix d) {s t : ℝ} (hs : 0 < s)
    (ht : t ∈ Set.Icc (0:ℝ) 1) {R : M} (hr : R*R = res B s)
    (hi : R*(B.mat + (s:ℂ) • (1:M))*R = 1)
    (hy : (R * (A.mat-B.mat) * R).IsHermitian) :
    breg (path A B t) B s = ∑ i, remainder (t * hy.eigenvalues i) := by
  let C := path A B t
  let P := B.mat + (s:ℂ) • (1:M)
  let Q := C.mat + (s:ℂ) • (1:M)
  have hq : R * Q * R = 1 + (t:ℂ) • (R*(A.mat-B.mat)*R) := by
    have h : Q = P + (t:ℂ) • (A.mat-B.mat) := by
      unfold Q P C; rw [← path_diff A B ht]; abel
    rw [h,Matrix.mul_add,Matrix.add_mul,show R*P*R = 1 from hi,Matrix.mul_smul,Matrix.smul_mul]
  have hd : (∏ i, (eig C i+s)) =
      (∏ i, (1+t*hy.eigenvalues i))*(∏ i, (eig B i+s)) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul,← shift_prod,← shift_prod,← det_affine hy,← hq]
    have hd := congrArg Matrix.det hi
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_one] at hd
    rw [Matrix.det_mul,Matrix.det_mul]
    unfold Q
    linear_combination - (C.mat+(s:ℂ) • (1:M)).det * hd
  have hn (A : DensityMatrix d) : (∏ i, (eig A i+s)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => (eig_shift A hs i).ne')
  have hm := left_ne_zero_of_mul (hd ▸ hn C)
  have hl := congrArg log hd
  rw [log_mul hm (hn B),log_prod (Finset.prod_ne_zero_iff.mp (hn C)),
    log_prod (Finset.prod_ne_zero_iff.mp hm),log_prod (Finset.prod_ne_zero_iff.mp (hn B))] at hl
  have ht' : ((A.mat-B.mat)*res B s).trace.re = ∑ i, hy.eigenvalues i := by
    rw [← hr,← Matrix.mul_assoc,Matrix.trace_mul_comm _ R,← Matrix.mul_assoc,
      hy.trace_eq_sum_eigenvalues,Complex.re_sum]
    rfl
  rw [breg,path_diff A B ht,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,
    Complex.re_ofReal_mul,ht']
  simp only [remainder,Finset.sum_sub_distrib,← Finset.mul_sum,logdet]
  unfold C at hl
  linarith only [hl]

lemma scaled_spectrum (A B : DensityMatrix d) {κ L s : ℝ} (hs : 0 < s) (_hk : 1 < κ)
    (hL : 1 ≤ L) (hl : κ-1 ≤ L) (h : A.mat ≤ (κ:ℂ) • B.mat) :
    ∃ z : Fin d → ℝ, (∀ i, |z i| ≤ L) ∧ (∑ i, (z i)^2) ≤ curv A B s ∧
      ∀ t ∈ Set.Icc (0:ℝ) (1/(2*L)), breg (path A B t) B s = ∑ i, remainder (t * z i) := by
  let X := A.mat-B.mat
  let R := CFC.sqrt (res B s)
  have hx : X.IsHermitian := A.posSemidef.isHermitian.sub B.posSemidef.isHermitian
  have hr : R.IsHermitian := (sqrt_psd _).isHermitian
  have hsq : R*R = res B s := CFC.sqrt_mul_sqrt_self _ (res_psd B hs).nonneg
  have hi : R*(B.mat + (s:ℂ) • (1:M))*R = 1 := by
    rw [Matrix.mul_assoc]
    apply mul_eq_one_comm.mp
    rw [Matrix.mul_assoc,hsq,res_inv B hs]
  have hy : (R*X*R).IsHermitian := by
    rw [Matrix.IsHermitian,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hr.eq,hx.eq,Matrix.mul_assoc]
  obtain ⟨h₁,h₂⟩ := scaled_order A B hs hL hl h hr hi
  refine ⟨hy.eigenvalues,eig_bounds hy h₁ h₂,?_,?_⟩
  · rw [eig_trace_sq hy]
    apply le_trans _ (hs_square_bound hx (res_psd B hs).isHermitian)
    apply le_of_eq
    rw [← hsq,Matrix.mul_assoc (R*X),Matrix.mul_assoc R X,Matrix.trace_mul_comm R]
    simp only [Matrix.mul_assoc]
  · intro t ht
    have ht' : t ≤ 1 := ht.2.trans ((div_le_one (by linarith)).mpr (by linarith))
    exact scaled_loss A B hs ⟨ht.1,ht'⟩ hsq hi hy



lemma curv_ns (A B : DensityMatrix d) {s : ℝ} (hs : 0 < s) :
    curv A B s = nsSum A B (fun x y => (x-y)^2 * (y+s)⁻¹^2) := by
  let z := fun i => (eig B i+s)⁻¹
  have muld (a b : Fin d → ℝ) : diagR a * diagR b = diagR (fun i => a i*b i) := by
    simp only [diagR,Matrix.diagonal_mul_diagonal,Complex.ofReal_mul]
  have h₁ : (A.mat*A.mat*(res B s*res B s)).trace.re =
      nsSum A B (fun x y => x*x * ((y+s)⁻¹*(y+s)⁻¹)) := by
    rw [basis_diag A,res_spectral B hs,unitary_conj_mul (basis_left A),
      unitary_conj_mul (basis_left B),muld,muld,rotated_trace]
    simp only [nsSum,mul_assoc]
  have h₂ : (A.mat*B.mat*(res B s*res B s)).trace.re =
      nsSum A B (fun x y => x * (y*((y+s)⁻¹*(y+s)⁻¹))) := by
    rw [Matrix.mul_assoc A.mat B.mat, basis_diag A,basis_diag B,res_spectral B hs,
      unitary_conj_mul (basis_left B) (diagR z) (diagR z),
      unitary_conj_mul (basis_left B),muld,muld,rotated_trace]
    simp only [nsSum,mul_assoc,z]
  have h₃ : (B.mat*A.mat*(res B s*res B s)).trace.re =
      (A.mat*B.mat*(res B s*res B s)).trace.re := by
    rw [Matrix.mul_assoc B.mat A.mat,Matrix.trace_mul_comm B.mat,
      Matrix.mul_assoc,Matrix.mul_assoc A.mat B.mat]
    have he : res B s*res B s*B.mat = B.mat*(res B s*res B s) := by
      rw [basis_diag B,res_spectral B hs,unitary_conj_mul (basis_left B) (diagR z) (diagR z),
        unitary_conj_mul (basis_left B),unitary_conj_mul (basis_left B),muld,muld,muld]
      congr 2
      apply congrArg diagR
      funext i;ring
    rw [he]
  have h₄ : (B.mat*B.mat*(res B s*res B s)).trace.re =
      nsSum A B (fun _ y => y*y*((y+s)⁻¹*(y+s)⁻¹)) := by
    rw [ns_right A B (fun y => y*y*((y+s)⁻¹*(y+s)⁻¹)),basis_diag B,res_spectral B hs,
      unitary_conj_mul (basis_left B) (diagR z) (diagR z),
      unitary_conj_mul (basis_left B),unitary_conj_mul (basis_left B),muld,muld,muld,
      unitary_conj_trace (basis_left B),diagR,Matrix.trace_diagonal,Complex.re_sum]
    simp only [Complex.ofReal_re,z]
  rw [curv, Matrix.sub_mul, Matrix.mul_sub A.mat,Matrix.mul_sub B.mat]
  simp only [Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re,h₁,h₃,h₂,h₄]
  simp only [nsSum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma curv_eval (A B : DensityMatrix d) {κ : ℝ} (hk : 1 < κ) (h : A.mat ≤ (κ:ℂ) • B.mat) :
    ∃ v, evaluates (curv A B) v ∧ v ≤ κ-1 := by
  have hx : ∀ j, 0 ≤ eig A j := A.posSemidef.eigenvalues_nonneg
  have hy : ∀ j, 0 ≤ eig B j := B.posSemidef.eigenvalues_nonneg
  have hd := dominated_spectral A B h
  let v := fun x y : ℝ => x * (x/y) - 2*x + y
  have he : evaluates (fun s => nsSum A B (fun x y => (x-y)^2 * (y+s)⁻¹^2)) (nsSum A B v) := by
    apply ns_eval A B (fun x y s => (x-y)^2 * (y+s)⁻¹^2)
    intro i j
    rcases (hy i).eq_or_lt with h₀|hp
    · have hsup := spectral_support _ _ _ _ hx hd i j h₀.symm
      rcases mul_eq_zero.mp hsup with hw|hw
      · simp [hw,evaluates,IntegrableOn]
      · simp [hw,← h₀,v,evaluates,IntegrableOn]
    · have hi := ((slope_eval hp).mul ((eig A j-eig B i)^2/eig B i)).mul
        (Complex.normSq (changeBasis A B i j))
      refine hi.congr ?_ ?_
      · intro s hs
        have hys := add_pos hp hs
        field_simp
      · unfold v
        field_simp; ring
  refine ⟨_,he.congr (fun s hs => (curv_ns A B hs).symm) rfl,?_⟩
  have h₁ : nsSum A B (fun x y => x*(x/y)) ≤ κ := by
    rw [nsSum,Finset.sum_comm]
    simp only [← mul_assoc]
    refine (Finset.sum_le_sum (fun j _ => spectral_column_bound _ _ _ _
      (zero_lt_one.trans hk).le hx hy hd j)).trans ?_
    rw [← Finset.mul_sum,eig_sum,mul_one]
  have h₂ := ns_left A B (fun x => 2*x)
  rw [← Finset.mul_sum,eig_sum,mul_one] at h₂
  have h₃ : nsSum A B (fun _ y => y) = 1 := (ns_right A B id).trans (eig_sum B)
  simp only [nsSum,v,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]

lemma supported_breg (A B : DensityMatrix d) {κ : ℝ} (h : A.mat ≤ (κ:ℂ) • B.mat) :
    evaluates (breg A B) (entropyD A B) := by
  have he : evaluates (fun s => nsSum A B (fun x y => shiftLoss x y s))
      (nsSum A B (fun x y => x*(log x-log y)+y-x)) := by
    apply ns_eval A B (fun x y s => shiftLoss x y s)
    intro i j
    rcases (B.posSemidef.eigenvalues_nonneg i).eq_or_lt with h₀|hp
    · have hz : eig B i = 0 := h₀.symm
      have hsup := spectral_support _ _ _ _ A.posSemidef.eigenvalues_nonneg (dominated_spectral A B h) i j hz
      rcases mul_eq_zero.mp hsup with hw|hw
      · simp [hw,evaluates,IntegrableOn]
      · change eig A j = 0 at hw
        simp [hw,hz,shiftLoss,evaluates,IntegrableOn]
    · have hf := (loss_eval (A.posSemidef.eigenvalues_nonneg j) hp zero_lt_one).mul
        (Complex.normSq (changeBasis A B i j))
      simp only [one_mul] at hf
      exact hf
  refine he.congr (fun s hs => (ns_breg A B hs).symm) ?_
  have hx : nsSum A B (fun x _ => x) = 1 := (ns_left A B id).trans (eig_sum A)
  have hy : nsSum A B (fun _ y => y) = 1 := (ns_right A B id).trans (eig_sum B)
  rw [entropyD,ns_entropy]
  simp only [nsSum,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    mul_assoc] at hx hy ⊢
  rw [hx,hy]
  ring

lemma time_in {L : ℝ} (hL : 1 ≤ L) (n j : ℕ) :
    timeNode L n j ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨hl,hu⟩ := time_bounds (zero_lt_one.trans_le hL) n j
  exact ⟨hl,hu.trans ((div_le_one (by linarith)).mpr (by linarith))⟩

def differentiated (A B : DensityMatrix d) (L : ℝ) (n : ℕ) (s : ℝ) :=
  ∑ j ∈ Finset.range (n+1), weight n j * breg (path A B (timeNode L n j)) B s

lemma diff_pointwise (A B : DensityMatrix d) {n : ℕ} (hn : 0 < n)
    {κ L s : ℝ} (hs : 0 < s) (hk : 1 < κ) (hL : 1 ≤ L) (hl : κ-1 ≤ L)
    (h : A.mat ≤ (κ:ℂ) • B.mat) :
    |differentiated A B L n s| ≤ tailCoeff L n * curv A B s := by
  have hp := zero_lt_one.trans_le hL
  obtain ⟨z,hz,hv,he⟩ := scaled_spectrum A B hs hk hL hl h
  have ht (j : ℕ) := he (timeNode L n j) (time_bounds hp n j)
  unfold differentiated
  simp_rw [ht, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun i _ => scalar_lobatto hn hp (hz i))).trans
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hv (by unfold tailCoeff; positivity)

lemma diff_eval (A B : DensityMatrix d) {n : ℕ} {κ L : ℝ}
    (hk : 1 < κ) (hL : 1 ≤ L) (h : A.mat ≤ (κ:ℂ) • B.mat) :
    evaluates (differentiated A B L n)
      (∑ j ∈ Finset.range (n+1), weight n j * entropyD (path A B (timeNode L n j)) B) := by
  have hb : B.mat ≤ (κ:ℂ) • B.mat := by
    simpa only [Complex.ofReal_one,one_smul] using scale_order hk.le B.posSemidef
  have he (j : ℕ) : (path A B (timeNode L n j)).mat ≤ (κ:ℂ) • B.mat := by
    have hh := path_order (time_in hL n j) h hb
    rw [path_mat B B (time_in hL n j), ← add_smul,Complex.ofReal_sub,Complex.ofReal_one,
      sub_add_cancel,one_smul] at hh
    exact hh
  have hg (j : ℕ) := (supported_breg _ _ (he j)).mul (weight n j)
  unfold differentiated
  refine ⟨integrable_finsetSum _ (fun j _ => (hg j).1),?_⟩
  rw [integral_finsetSum _ (fun j _ => (hg j).1)]
  exact Finset.sum_congr rfl fun j _ => (hg j).2

lemma path_entropy (A B : DensityMatrix d) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    entropyD (path A B t) B = entropy B - entropy (path A B t) +
      t*(entropy A + entropyD A B - entropy B) := by
  unfold entropyD entropy
  simp only [Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re]
  have he : ((path A B t).mat * stateLog B).trace.re =
      (1-t)*(B.mat * stateLog B).trace.re + t*(A.mat * stateLog B).trace.re := by
    rw [path_mat A B ht,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.trace_add,
      Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul,Complex.add_re,
      Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  rw [he];ring

lemma integrated_error (A B : DensityMatrix d) {n : ℕ} (hn : 0 < n)
    {κ L : ℝ} (hk : 1 < κ) (hL : 1 ≤ L) (hl : κ-1 ≤ L) (h : A.mat ≤ (κ:ℂ) • B.mat) :
    |entropy B + rule A B L n - entropy A - entropyD A B| ≤
      4*L * (tailCoeff L n * (κ-1)) := by
  have hp := zero_lt_one.trans_le hL
  obtain ⟨v,hv,hv'⟩ := curv_eval A B hk h
  have he := diff_eval (n:=n) A B hk hL h
  have hf := hv.mul (tailCoeff L n)
  have hbound : |∫ s in J, differentiated A B L n s| ≤ tailCoeff L n * (κ-1) := by
    rw [← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    apply (integral_mono_ae he.1.norm hf.1 ?_).trans
    · rw [hf.2]
      exact mul_le_mul_of_nonneg_left hv' (by unfold tailCoeff; positivity)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_eq_abs]
    exact diff_pointwise A B hn hs hk hL hl h
  rw [he.2] at hbound
  let c := entropy A + entropyD A B - entropy B
  have hsplit (j : ℕ) :
      weight n j * entropyD (path A B (timeNode L n j)) B =
        weight n j * entropy B - weight n j * entropy (path A B (timeNode L n j)) +
          weight n j * timeNode L n j * c := by
    rw [path_entropy A B (time_in hL n j)]
    unfold c;ring
  simp only [hsplit,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.sum_mul,moment_zero hn,zero_mul,moment_one hn] at hbound
  apply le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hbound (by positivity : (0:ℝ) ≤ 4*L))
  conv_rhs => rw [← abs_of_pos (by positivity : (0:ℝ) < 4*L),← abs_mul,← abs_neg]
  unfold rule c
  congr 1
  rw [abs_of_pos (by positivity : (0:ℝ) < 4*L)]
  field_simp
  ring

theorem truncation (A B : DensityMatrix d) {n : ℕ} (hn : 0 < n)
    {κ : ℝ} (hk : 1 < κ) (h : A.mat ≤ (κ:ℂ) • B.mat) :
    |entropy B + rule A B (max 1 (κ-1)) n - entropy A - entropyD A B| ≤
      4 * min (κ-1) 1 * n / (2:ℝ)^n := by
  have hp := integrated_error A B hn hk (le_max_left _ _) (le_max_right _ _) h
  apply hp.trans_eq
  unfold tailCoeff
  rcases le_total 1 (κ-1) with h₁|h₁
  · rw [max_eq_right h₁,min_eq_right h₁]
    have hκ := sub_pos.mpr hk
    field_simp
  · rw [max_eq_left h₁,min_eq_left h₁]
    ring

/-- The exact ceiling specified by the rule. -/
def order (M₀ ε : ℝ) := ⌈logb 2 (16*M₀/ε) + logb 2 (logb 2 (64*M₀/ε)) + 2⌉₊

lemma order_bounds {M₀ ε : ℝ} (he : 0 < ε) (hm : ε < M₀) :
    0 < order M₀ ε ∧
    logb 2 (2*M₀/ε) ≤ (order M₀ ε:ℝ) ∧
    (order M₀ ε:ℝ) ≤ 18 * logb 2 (2*M₀/ε) ∧
    4*M₀*(order M₀ ε:ℝ) / (2:ℝ)^(order M₀ ε) ≤ ε/4 := by
  let b := 2*M₀/ε
  let u := logb 2 (64*M₀/ε)
  have hm' := he.trans hm
  have hb : 2 < b := (lt_div_iff₀ he).mpr (by linarith)
  have hp : 0 < b := by linarith
  have h₂ : (1:ℝ) < 2 := by norm_num
  have hx : 1 ≤ logb 2 b := by
    simpa only [logb_self_eq_one h₂] using logb_le_logb_of_le h₂ (by norm_num : (0:ℝ)<2) hb.le
  have hu : u = logb 2 b + 5 := by
    unfold u
    rw [show 64*M₀/ε = b*(2:ℝ)^5 by unfold b;ring,
      logb_mul hp.ne' (by norm_num),logb_pow,logb_self_eq_one h₂]
    norm_num
  have ht : logb 2 (16*M₀/ε) = logb 2 b + 3 := by
    rw [show 16*M₀/ε = b*(2:ℝ)^3 by unfold b;ring,
      logb_mul hp.ne' (by norm_num),logb_pow,logb_self_eq_one h₂]
    norm_num
  have hn : order M₀ ε = ⌈u + logb 2 u⌉₊ := by
    unfold order
    change ⌈logb 2 (16*M₀/ε) + logb 2 u + 2⌉₊ = _
    congr 1
    linarith
  have hu₀ : 1 < u := by linarith
  have hu' := zero_lt_one.trans hu₀
  have hlog := logb_pos h₂ hu₀
  have hlog' : logb 2 u ≤ 2*(u-1) := by
    rw [Real.logb,div_le_iff₀ (log_pos h₂)]
    linarith only [log_le_sub_one_of_pos hu',
      mul_nonneg (sub_nonneg.mpr hu₀.le) (show 0 ≤ log 2 - 1/2 by linarith [log_two_gt_d9])]
  have hl : u+logb 2 u ≤ (order M₀ ε:ℝ) := hn.symm ▸ Nat.le_ceil _
  have hh : (order M₀ ε:ℝ) ≤ 3*u := by
    rw [hn]
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ u+logb 2 u by positivity),hlog']
  have hpow : (64*M₀/ε)*u ≤ (2:ℝ)^(order M₀ ε) := by
    rw [← Real.rpow_natCast, ← logb_le_iff_le_rpow h₂ (by positivity),
      logb_mul (by positivity) hu'.ne']
    exact hl
  refine ⟨?_,?_,?_,?_⟩
  · exact_mod_cast (show (0:ℝ) < (order M₀ ε:ℝ) by linarith)
  · change logb 2 b ≤ _
    linarith
  · change _ ≤ 18 * logb 2 b
    linarith
  · rw [div_le_iff₀ (by positivity)]
    rw [div_mul_eq_mul_div,div_le_iff₀ he] at hpow
    linarith only [hpow,mul_le_mul_of_nonneg_left hh hm'.le,mul_pos hm' hu']

theorem entropy_rule (A B : DensityMatrix d) {κ ε : ℝ} (hk : 1 < κ)
    (h : A.mat ≤ (κ:ℂ) • B.mat) (he : 0 < ε) (he₁ : ε < 1) (he₂ : ε < log κ/2) :
    let n := order (min (κ-1) 1) ε
    |entropy B + rule A B (max 1 (κ-1)) n - entropy A - entropyD A B| ≤ ε/4 := by
  have hm : ε < min (κ-1) 1 :=
    lt_min (by linarith only [he₂,he,log_le_sub_one_of_pos (zero_lt_one.trans hk)]) he₁
  obtain ⟨hn,_,_,hbound⟩ := order_bounds he hm
  exact (truncation A B hn hk h).trans hbound

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Lobatto
