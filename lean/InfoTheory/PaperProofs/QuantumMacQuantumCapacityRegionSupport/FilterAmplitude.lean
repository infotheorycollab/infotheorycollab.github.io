import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.FilterEntropy
import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.MatrixRegion

/-! # Output entropy near a flat singular spectrum

The spectral estimates reduce to two squared Frobenius norms.
A second-order amplitude expansion suffices for both. -/
noncomputable section
open Matrix Finset Filter Topology
open scoped Matrix ComplexOrder MatrixOrder
namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Spectral

variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]

def energy (A : Matrix I J ℂ) := (A * Aᴴ).trace.re

def residual (c : ℝ) (A : Matrix I J ℂ) :=
  (1 : Matrix I I ℂ) - (c : ℂ)⁻¹ • (A * Aᴴ)

omit [Fintype I] [DecidableEq J] in
lemma residual_hermitian (c : ℝ) (A : Matrix I J ℂ) :
    (residual c A)ᴴ = residual c A := by simp [residual]

lemma residual_push (c : ℝ) (A : Matrix I J ℂ) :
    residual c A * A = A * residual c Aᴴ := by
  simp only [residual,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc,Matrix.conjTranspose_conjTranspose]

omit [DecidableEq J] in
lemma energy_filtered (c : ℝ) (A : Matrix I J ℂ) (k : ℕ) :
    energy (residual c A ^ k * A) =
      ∑ i, let x := (posSemidef_self_mul_conjTranspose A).isHermitian.eigenvalues i
           x * (1 - x / c)^(k+k) := by
  let M := A * Aᴴ
  let h := (posSemidef_self_mul_conjTranspose A).isHermitian
  let x := h.eigenvalues
  let U := Unitary.conjStarAlgAut ℂ _ h.eigenvectorUnitary
  let D := Matrix.diagonal (fun i => (x i : ℂ))
  have he : M = U D := h.spectral_theorem
  have hr : residual c A = U (1 - (c:ℂ)⁻¹ • D) := by
    rw [map_sub,map_one,map_smul,← he]
    rfl
  have hh : energy (residual c A ^ k * A) = (residual c A ^ (k+k) * M).trace.re := by
    rw [energy,Matrix.conjTranspose_mul,Matrix.conjTranspose_pow,residual_hermitian,
      Matrix.trace_mul_comm,pow_add]
    unfold M
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm (Aᴴ)]
    simp only [Matrix.mul_assoc]
  rw [hh,hr,he,← map_pow,← map_mul]
  unfold U D
  rw [Unitary.conjStarAlgAut_apply,Matrix.trace_mul_comm,← Matrix.mul_assoc,
    Unitary.coe_star_mul_self,Matrix.one_mul,← Matrix.diagonal_smul,
    ← Matrix.diagonal_one,Matrix.diagonal_sub,Matrix.diagonal_pow,
    Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.pow_apply,Pi.smul_apply,smul_eq_mul]
  change ((1 - (c:ℂ)⁻¹ * (x i : ℂ))^(k+k) * (x i : ℂ)).re = x i * (1 - x i / c)^(k+k)
  simp only [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, ← Complex.ofReal_pow, Complex.ofReal_re]
  simp [div_eq_mul_inv,mul_comm]

def firstFilter (c : ℝ) (A : Matrix I J ℂ) := residual c A * A
def thirdFilter (c : ℝ) (A : Matrix I J ℂ) :=
  residual c A * firstFilter c A * residual c Aᴴ

omit [DecidableEq J] in
lemma first_energy (c : ℝ) (A : Matrix I J ℂ) :
    energy (firstFilter c A) = ∑ i, defect c
      ((posSemidef_self_mul_conjTranspose A).isHermitian.eigenvalues i) := by
  simpa [firstFilter,defect] using energy_filtered c A 1

lemma third_energy (c : ℝ) (A : Matrix I J ℂ) :
    energy (thirdFilter c A) = ∑ i, signal c
      ((posSemidef_self_mul_conjTranspose A).isHermitian.eigenvalues i) := by
  have hh : thirdFilter c A = residual c A ^ 3 * A := by
    simp only [thirdFilter,firstFilter,Matrix.mul_assoc,← residual_push,pow_succ,
      pow_zero,Matrix.one_mul]
  rw [hh]
  exact energy_filtered c A 3

def Expansion (A : ℝ → Matrix I J ℂ) (D X Y : Matrix I J ℂ) : Prop :=
  ∃ R : ℝ → Matrix I J ℂ, Continuous R ∧
    ∀ t : ℝ, A t = D + t • X + (t^2) • Y + (t^3) • R t

variable {A : ℝ → Matrix I J ℂ} {D X Y : Matrix I J ℂ}

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
lemma Expansion.const (D : Matrix I J ℂ) : Expansion (fun _ => D) D 0 0 :=
  ⟨fun _ => 0,continuous_const,fun _ => by simp⟩

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
lemma Expansion.sub {B : ℝ → Matrix I J ℂ} {E P Q : Matrix I J ℂ}
    (h : Expansion A D X Y) (k : Expansion B E P Q) :
    Expansion (fun t => A t - B t) (D-E) (X-P) (Y-Q) := by
  obtain ⟨R,hr,he⟩ := h
  obtain ⟨S,hs,hf⟩ := k
  refine ⟨fun t => R t - S t,hr.sub hs,fun t => ?_⟩
  dsimp only
  rw [he,hf]
  simp only [smul_sub]
  abel

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
lemma Expansion.scale (h : Expansion A D X Y) (r : ℂ) :
    Expansion (fun t => r • A t) (r • D) (r • X) (r • Y) := by
  obtain ⟨R,hr,he⟩ := h
  refine ⟨fun t => r • R t,by fun_prop,fun t => ?_⟩
  dsimp only
  rw [he]
  simp only [smul_add,smul_comm r]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
lemma Expansion.adj (h : Expansion A D X Y) :
    Expansion (fun t => (A t)ᴴ) Dᴴ Xᴴ Yᴴ := by
  obtain ⟨R,hr,he⟩ := h
  refine ⟨fun t => (R t)ᴴ,by fun_prop,fun t => ?_⟩
  simp [he]

omit [Fintype I] [DecidableEq I] [DecidableEq J] [Fintype K] [DecidableEq K] in
lemma Expansion.times {B : ℝ → Matrix J K ℂ} {E P Q : Matrix J K ℂ}
    (h : Expansion A D X Y) (k : Expansion B E P Q) :
    Expansion (fun t => A t * B t) (D*E) (X*E+D*P) (Y*E+X*P+D*Q) := by
  obtain ⟨R,hr,he⟩ := h
  obtain ⟨S,hs,hf⟩ := k
  let T := fun t : ℝ => R t * (E + t • P + (t^2) • Q + (t^3) • S t) +
    D*S t + X*Q + Y*P + t • (X*S t + Y*Q) + (t^2) • (Y*S t)
  refine ⟨T,by unfold T; fun_prop,fun t => ?_⟩
  dsimp only
  rw [he,hf]
  unfold T
  ext i j
  simp only [Matrix.mul_apply, Matrix.add_apply,Matrix.smul_apply,
    Finset.smul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Complex.real_smul,Complex.ofReal_pow]
  ring

omit [Fintype I] [DecidableEq J] in
lemma Expansion.res (h : Expansion A D X Y) (c : ℝ) :
    Expansion (fun t => residual c (A t)) (residual c D)
      (0 - (c:ℂ)⁻¹ • (X*Dᴴ+D*Xᴴ))
      (0 - (c:ℂ)⁻¹ • (Y*Dᴴ+X*Xᴴ+D*Yᴴ)) :=
  (Expansion.const 1).sub ((h.times h.adj).scale _)

omit [DecidableEq I] [DecidableEq J] in
lemma Expansion.energy_order (h : Expansion A 0 0 Y) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      |energy (A t) - t^4 * energy Y| ≤ C * t^5 := by
  obtain ⟨R,hr,he⟩ := h
  let f := fun t : ℝ => ((R t * Yᴴ + Y * (R t)ᴴ).trace).re + t * energy (R t)
  have hf : Continuous f := by unfold f energy; fun_prop
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨|M|+1,by positivity,fun t ht ht' => ?_⟩
  have hb : |f t| ≤ |M|+1 := by
    rw [← Real.norm_eq_abs]
    exact (hM t ⟨ht,ht'⟩).trans ((le_abs_self M).trans (by linarith))
  have hh : energy (A t) - t^4 * energy Y = f t * t^5 := by
    rw [he]
    simp only [f,energy,smul_zero,zero_add,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,
      star_trivial,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_smul, Complex.real_smul, Complex.add_re,Complex.re_ofReal_mul]
    ring
  rw [hh,abs_mul,abs_of_nonneg (by positivity : 0 ≤ t^5)]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

def leading (c : ℝ) (D X N : Matrix I J ℂ) :=
  residual c D * (N - (c:ℂ)⁻¹ • (X * Dᴴ * X)) * residual c Dᴴ

structure Tangent (c : ℝ) (D X : Matrix I J ℂ) : Prop where
  base : residual c D * D = 0
  linear : residual c D * X = (c:ℂ)⁻¹ • (X * Dᴴ * D)
  orth : D * Xᴴ * D = 0

lemma two_filters {N : Matrix I J ℂ} {c : ℝ} (h : Expansion A D X (N-D))
    (ht : Tangent c D X) :
    (∃ Y, Expansion (fun t => firstFilter c (A t)) 0 0 Y) ∧
    Expansion (fun t => thirdFilter c (A t)) 0 0 (leading c D X N) := by
  let L := residual c D
  let R := residual c Dᴴ
  let u := (c:ℂ)⁻¹
  let F := fun t => firstFilter c (A t)
  let Y := (0 - u • ((N-D)*Dᴴ+X*Xᴴ+D*(N-D)ᴴ))*D +
    (0 - u • (X*Dᴴ+D*Xᴴ))*X + L*(N-D)
  have hl : L * D = 0 := ht.base
  have hr : D * R = 0 := by rw [← residual_push]; exact ht.base
  have hl2 : L*L = L := by
    conv_lhs => rhs; unfold L residual
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,← Matrix.mul_assoc,hl,Matrix.zero_mul,smul_zero,
      sub_zero]
  have hf : Expansion F 0 0 Y := by
    have hh := (h.res c).times h
    have he : (0 - (c:ℂ)⁻¹ • (X*Dᴴ+D*Xᴴ))*D + residual c D*X = 0 := by
      rw [ht.linear,Matrix.sub_mul,Matrix.zero_mul,Matrix.smul_mul,Matrix.add_mul,ht.orth,
        add_zero,zero_sub,neg_add_cancel]
    rw [he,ht.base] at hh
    exact hh
  refine ⟨⟨Y,hf⟩,?_⟩
  have hh := ((h.res c).times hf).times (h.adj.res c)
  simp only [Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero] at hh
  have hy : L * Y * R = leading c D X N := by
    unfold Y
    rw [Matrix.mul_assoc L,Matrix.add_mul, Matrix.add_mul,Matrix.mul_assoc _ D R,hr,Matrix.mul_zero,
      zero_add]
    rw [Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc L _ X,
      ← Matrix.mul_assoc L _ R,← Matrix.mul_assoc L L,hl2]
    have hx : L * (0 - u • (X*Dᴴ + D*Xᴴ)) = -(u • (L*X*Dᴴ)) := by
      rw [zero_sub,Matrix.mul_neg,Matrix.mul_smul,Matrix.mul_add,← Matrix.mul_assoc,
        ← Matrix.mul_assoc L D,hl,Matrix.zero_mul,add_zero]
    rw [hx,Matrix.neg_mul,Matrix.neg_mul,Matrix.mul_sub,hl,sub_zero,neg_add_eq_sub]
    change _ = L * (N - u • (X*Dᴴ*X)) * R
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,
      Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
  rw [← hy]
  exact hh

lemma sqrt_lt_one {x : ℝ} (hx : x < 1) : Real.sqrt x < 1 := by
  simpa using (Real.sqrt_lt_sqrt_iff_of_pos (by norm_num : (0:ℝ) < 1)).mpr hx

lemma entropy_expansion (c : ℝ) (d : ℕ) (hc : 0 < c) (hcd : c*d = 1)
    {N : Matrix I J ℂ} (h : Expansion A D X (N-D)) (ht : Tangent c D X)
    (htr : ∀ t : ℝ, 0 < t → t < 1 → (A t * (A t)ᴴ).trace = 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      |entropy (A (Real.sqrt ε) * (A (Real.sqrt ε))ᴴ) -
        (-log2 c + 2 * energy (leading c D X N) * ε^2 * log2 (1/ε))| ≤ K * ε^2 := by
  obtain ⟨⟨Y,hy⟩,hz⟩ := two_filters h ht
  obtain ⟨B,hB,hf⟩ := hy.energy_order
  obtain ⟨C,hC,hg⟩ := hz.energy_order
  obtain ⟨M,hM,hm⟩ := summed (I := I) c (B + |energy Y|) hc (by positivity) d hcd
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨M + 4*C/Real.log 2,by positivity,?_⟩
  filter_upwards [hm,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1))]
      with ε hh hε0 hε1
  change 0 < ε at hε0
  change ε < 1 at hε1
  let t := Real.sqrt ε
  have ht0 : 0 < t := Real.sqrt_pos.mpr hε0
  have ht1 : t < 1 := sqrt_lt_one hε1
  have hsq : t^2 = ε := Real.sq_sqrt hε0.le
  have h4 : t^4 = ε^2 := by rw [← hsq]; ring
  have h5 : t^5 = ε^2 * t := by rw [← hsq]; ring
  let hp := posSemidef_self_mul_conjTranspose (A t)
  let x := hp.isHermitian.eigenvalues
  have hs : ∑ i, x i = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_one]
    exact hp.isHermitian.trace_eq_sum_eigenvalues.symm.trans (htr t ht0 ht1)
  have hu := hf t ht0.le ht1.le
  rw [first_energy,h4,h5] at hu
  have hd : ∑ i, defect c (x i) ≤ (B + |energy Y|)*ε^2 := by
    have he : ∑ i, defect c (x i) - ε^2 * energy Y ≤ B * (ε^2*t) := (abs_le.mp hu).2
    nlinarith [mul_le_mul_of_nonneg_left ht1.le (by positivity : 0 ≤ B * ε^2),
      mul_le_mul_of_nonneg_left (le_abs_self (energy Y)) (sq_nonneg ε)]
  have hb := hh x (fun i => hp.eigenvalues_nonneg i) hs hd
  have hv := hg t ht0.le ht1.le
  rw [third_energy,h4,h5] at hv
  have hl' : 0 ≤ log2 (1/ε) := div_nonneg
    (Real.log_nonneg ((one_le_div hε0).mpr hε1.le)) hl.le
  have hr : t * log2 (1/ε) ≤ 2/Real.log 2 := by
    have he : Real.log (1/ε) = 2 * Real.log (1/t) := by
      rw [← hsq, ← one_pow 2 (M := ℝ), ← div_pow, Real.log_pow]
      norm_num
    have ha := Real.log_le_sub_one_of_pos (show 0 < 1/t by positivity)
    unfold log2
    rw [← mul_div_assoc,he]
    apply div_le_div_of_nonneg_right _ hl.le
    nlinarith [mul_le_mul_of_nonneg_left ha ht0.le,mul_one_div_cancel ht0.ne']
  rw [entropy_spectrum _ hp.isHermitian _ hp.isHermitian.charpoly_eq,add_mul]
  refine (abs_sub_le _ (-log2 c + 2 * (∑ i, signal c (x i)) * log2 (1/ε)) _).trans
    (add_le_add hb ?_)
  have hv' : |(∑ i, signal c (x i)) - ε^2 * energy (leading c D X N)| ≤ C * (ε^2*t) := hv
  generalize ∑ i, signal c (x i) = S at hv' ⊢
  generalize energy (leading c D X N) = T at hv' ⊢
  rw [show -log2 c + 2*S*log2 (1/ε) - (-log2 c + 2*T*ε^2*log2 (1/ε)) =
    2 * (S - ε^2*T) * log2 (1/ε) by ring,abs_mul,abs_mul,abs_of_nonneg hl',
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ 2 * (C * (ε^2*t)) * log2 (1/ε) := by gcongr
    _ = 2*C*ε^2*(t*log2 (1/ε)) := by ring
    _ ≤ 2*C*ε^2*(2/Real.log 2) := by gcongr
    _ = _ := by ring

end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Spectral
