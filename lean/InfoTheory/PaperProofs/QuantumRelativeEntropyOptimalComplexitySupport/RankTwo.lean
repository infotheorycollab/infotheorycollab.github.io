import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Batch
import Mathlib.Analysis.Real.Pi.Bounds

/-! Theorem 5(a). Instead of differentiating through the small eigengap
we work with the shifted resolvent. All expressions depend only on the
three SWAP probabilities. Singular states are included. -/
noncomputable section
open scoped Matrix MatrixOrder ComplexOrder
open InfoTheory Real MeasureTheory Matrix Finset
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.RankTwo
variable {u v w z t γ K : ℝ}

def den (u t : ℝ) := t^2+t+u
def kernel (u t : ℝ) := u/(u+t)^2
def ratio (u w t : ℝ) := (t+w)/den u t

lemma kernel_integral (hu : 0 ≤ u) :
    ∃ c ≤ 1, evaluates (kernel u) c := by
  rcases hu.eq_or_lt with h|h
  · subst u
    exact ⟨0,zero_le_one,by rw [show kernel 0 = fun _ => 0 by funext s; simp [kernel]]; simp [evaluates,IntegrableOn]⟩
  refine ⟨1,le_rfl,(slope_eval h).congr ?_ rfl⟩
  intro t _
  simp only [kernel,div_eq_mul_inv,← inv_pow]
  ring

lemma smooth_kernel (hv : 0 ≤ v) (ht : 0 < t) :
    √v/den v t ≤ 2*kernel (√v) t := by
  unfold kernel den
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,mul_left_comm (2:ℝ) (√v)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith only [sq_sqrt hv,sq_nonneg (t-√v),ht]

lemma sharp_kernel (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : 0 < t) :
    √u/den u t * (√v/den v t) ≤ (kernel u t + kernel v t)/2 := by
  have h (x : ℝ) (hx : 0 ≤ x) : √x/den x t ≤ √x/(x+t) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by unfold den; nlinarith)
  apply (mul_le_mul (h u hu) (h v hv) (by unfold den; positivity) (by positivity)).trans
  have hs := sq_nonneg (√u/(u+t)-√v/(v+t))
  rw [sub_sq,div_pow,div_pow,sq_sqrt hu,sq_sqrt hv] at hs
  unfold kernel
  linarith

lemma root_change (hu : 0 ≤ u) (hv : 0 ≤ v) {a b c : ℝ}
    (hu' : √u ≤ a) (hv' : √v ≤ b) (hc : |√u-√v| ≤ c) :
    |u-v| ≤ c*(a+b) := by
  rw [show u-v = (√u-√v)*(√u+√v) by nlinarith [sq_sqrt hu,sq_sqrt hv],abs_mul,
    abs_of_nonneg (show 0 ≤ √u+√v by positivity)]
  exact mul_le_mul hc (add_le_add hu' hv') (by positivity) ((abs_nonneg _).trans hc)

lemma split_ratio (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : 0 < t) (hw : 0 ≤ w) (x : ℝ)
    (hx : 0 ≤ x) (hz : |w-z| ≤ 24*x*√v) (hd : |u-v| ≤ 8*x*√v)
    (hm : w*|u-v| ≤ 16*x*√u*√v) :
    |ratio u w t-ratio v z t| ≤
      64*x*kernel (√v) t + 8*x*(kernel u t+kernel v t) := by
  have ha : 0 < den u t := by unfold den; positivity
  have hb : 0 < den v t := by unfold den; positivity
  have he : ratio u w t-ratio v z t =
      (w-z)/den v t + t/den u t*((v-u)/den v t) + w*(v-u)/(den u t*den v t) := by
    unfold ratio
    field_simp
    unfold den
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  rw [abs_div,abs_mul,abs_div,abs_div,abs_div,abs_mul,abs_mul,abs_of_pos ha,abs_of_pos hb,
    abs_of_pos ht,abs_of_nonneg hw,abs_sub_comm v u]
  have ht' : t/den u t ≤ 1 := by rw [div_le_one ha]; unfold den; nlinarith
  have hc := div_le_div_of_nonneg_right hd hb.le
  apply add_le_add
  · apply (add_le_add (div_le_div_of_nonneg_right hz hb.le)
      (mul_le_mul ht' hc (by positivity) zero_le_one)).trans
    calc
      _ = 32*x*(√v/den v t) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (smooth_kernel hv ht)
        (by positivity : 0 ≤ 32*x)).trans_eq (by ring)
  · apply (div_le_div_of_nonneg_right hm (mul_pos ha hb).le).trans
    calc
      _ = 16*x*(√u/den u t * (√v/den v t)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (sharp_kernel hu hv ht)
        (by positivity : 0 ≤ 16*x)).trans_eq (by ring)

structure Valid (u w K : ℝ) : Prop where
  nonneg : 0 ≤ u
  lo : 0 ≤ w
  hi : w ≤ 1
  dom : √w ≤ 2*K*√u

lemma ratio_bound (h : Valid u w K) (h' : Valid v z K) (hk : 1 ≤ K)
    (hg : 0 ≤ γ) (hd : |√u-√v| ≤ 4*γ) (hz : |√w-√z| ≤ 6*γ)
    (huv : u ≤ v) (ht : 0 < t) :
    |ratio u w t-ratio v z t| ≤
      64*(γ*K)*kernel (√v) t + 8*(γ*K)*(kernel u t+kernel v t) := by
  have hp := zero_lt_one.trans_le hk
  have hr := sqrt_le_sqrt huv
  have ha : |u-v| ≤ 8*γ*√v :=
    (root_change h.nonneg h'.nonneg hr le_rfl hd).trans_eq (by ring)
  refine split_ratio h.nonneg h'.nonneg ht h.lo _ (by positivity) ?_ ?_ ?_
  · exact (root_change h.lo h'.lo
      (h.dom.trans (mul_le_mul_of_nonneg_left hr (by positivity))) h'.dom hz).trans_eq (by ring)
  · rw [show 8*(γ*K)*√v = 8*γ*√v*K by ring]
    exact ha.trans (le_mul_of_one_le_right (by positivity) hk)
  · have hw : w ≤ 2*K*√u := by
      have hs := sqrt_le_sqrt h.hi
      rw [sqrt_one] at hs
      exact le_trans (by nlinarith [sq_sqrt h.lo,sqrt_nonneg w] : w ≤ √w) h.dom
    exact (mul_le_mul hw ha (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem cross_ordered (h : Valid u w K) (h' : Valid v z K) (hk : 1 ≤ K)
    (hg : 0 ≤ γ) (hd : |√u-√v| ≤ 4*γ) (hz : |√w-√z| ≤ 6*γ)
    (huv : u ≤ v) {a b : ℝ}
    (ha : evaluates (fun t => ratio u w t-(1+t)⁻¹) a)
    (hb : evaluates (fun t => ratio v z t-(1+t)⁻¹) b) :
    |a-b| ≤ 80*γ*K := by
  obtain ⟨c,hc,fc⟩ := kernel_integral (sqrt_nonneg v)
  obtain ⟨e,he,fe⟩ := kernel_integral h.nonneg
  obtain ⟨f,hf,ff⟩ := kernel_integral h'.nonneg
  have major := (fc.mul (64*(γ*K))).add ((fe.add ff).mul (8*(γ*K)))
  have hp := zero_lt_one.trans_le hk
  rw [← (ha.sub hb).2]
  apply abs_integral_le_integral_abs.trans
  apply (integral_mono_ae (ha.sub hb).1.abs major.1 ?_).trans
  · rw [major.2]
    linarith only [mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ γ*K),
      mul_le_mul_of_nonneg_left (add_le_add he hf) (by positivity : 0 ≤ γ*K)]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [sub_sub_sub_cancel_right]
    exact ratio_bound h h' hk hg hd hz huv ht


variable {d : ℕ} {κ : ℝ}

def overlapDefect (A B : DensityMatrix d) := 1 - (A.mat*B.mat).trace.re
def det2 (B : DensityMatrix d) := overlapDefect B B/2
def rowMass (A B : DensityMatrix d) (i : Fin d) :=
  ∑ j, Complex.normSq (changeBasis A B i j)*eig A j

lemma row_nonneg (A B : DensityMatrix d) (i : Fin d) : 0 ≤ rowMass A B i :=
  sum_nonneg fun j _ => mul_nonneg (Complex.normSq_nonneg _) (A.posSemidef.eigenvalues_nonneg j)

lemma row_sum (A B : DensityMatrix d) : ∑ i, rowMass A B i = 1 :=
  (ns_left A B id).trans (eig_sum A)

lemma row_bound (A B : DensityMatrix d) (h : A.mat ≤ (κ:ℂ) • B.mat) (i : Fin d) :
    rowMass A B i ≤ κ*eig B i := by
  have he := dominated_spectral A B h (fun k => if k = i then 1 else 0)
  simpa [rowMass,mul_ite,Complex.star_def,mul_comm] using he

lemma row_self (B : DensityMatrix d) (i : Fin d) : rowMass B B i = eig B i := by
  simp [rowMass,changeBasis,basis_left,Matrix.one_apply]

lemma defect_formula (A B : DensityMatrix d) :
    overlapDefect A B = ∑ i, rowMass A B i*(1-eig B i) := by
  simp only [mul_sub,mul_one,sum_sub_distrib,row_sum]
  unfold overlapDefect
  congr 1
  rw [basis_diag A,basis_diag B,rotated_trace]
  simp only [rowMass,Finset.sum_mul]

lemma eig_one (B : DensityMatrix d) (i : Fin d) : eig B i ≤ 1 :=
  (single_le_sum (f:=eig B) (fun k _ => B.posSemidef.eigenvalues_nonneg k)
    (mem_univ i)).trans (eig_sum B).le

lemma defect_range (A B : DensityMatrix d) : overlapDefect A B ∈ Set.Icc (0:ℝ) 1 := by
  rw [defect_formula]
  refine ⟨sum_nonneg fun i _ => mul_nonneg (row_nonneg A B i)
    (sub_nonneg.mpr (eig_one B i)),?_⟩
  apply le_trans _ (row_sum A B).le
  exact sum_le_sum fun i _ => mul_le_of_le_one_right (row_nonneg A B i)
    (sub_le_self _ (B.posSemidef.eigenvalues_nonneg i))

lemma is_valid (A B : DensityMatrix d) (h : A.mat ≤ (κ:ℂ) • B.mat) (hk : 1 ≤ κ) :
    Valid (det2 B) (overlapDefect A B) (√κ) := by
  have h0 : 0 ≤ det2 B := div_nonneg (defect_range B B).1 (by norm_num)
  have hb : overlapDefect A B ≤ κ*overlapDefect B B := by
    rw [defect_formula,defect_formula,Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [row_self,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (row_bound A B h i) (sub_nonneg.mpr (eig_one B i))
  refine ⟨h0,(defect_range A B).1,(defect_range A B).2,?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_sqrt (defect_range A B).1,mul_pow,mul_pow,sq_sqrt h0,sq_sqrt (zero_le_one.trans hk),det2]
  linarith only [hb,(defect_range A B).1]

lemma rank_characteristic (B : DensityMatrix d) (hr : B.mat.rank ≤ 2)
    (i : Fin d) (hi : eig B i ≠ 0) : eig B i * (1-eig B i) = det2 B := by
  let U := univ.filter (fun j => eig B j ≠ 0)
  have hu : U.card ≤ 2 := by
    rw [B.posSemidef.1.rank_eq_card_non_zero_eigs,Fintype.card_subtype] at hr
    exact hr
  have hs : ∑ j ∈ U, eig B j = 1 := by
    unfold U; rw [sum_filter_ne_zero,eig_sum]
  have eq : ∑ j ∈ U, eig B j*(1-eig B j) = overlapDefect B B := by
    rw [defect_formula]
    simp_rw [row_self]
    apply sum_subset (filter_subset _ _)
    intro j _ hj
    simp [U] at hj
    simp [hj]
  have hi' : i ∈ U := by simp [U,hi]
  rw [det2,← eq]
  by_cases h : ∃ j ∈ U, j ≠ i
  · obtain ⟨j,hj,hji⟩ := h
    have he : ({j,i}:Finset (Fin d)) = U := eq_of_subset_of_card_le
      (by intro k hk; simp only [mem_insert,mem_singleton] at hk; rcases hk with rfl|rfl <;> assumption) (by simpa [hji] using hu)
    rw [← he,sum_pair hji] at hs ⊢
    rw [show eig B j = 1-eig B i by linarith]
    ring
  · have he : U = {i} := by
      ext j
      simp only [mem_singleton]
      exact ⟨fun hj => by_contra fun hij => h ⟨j,hj,hij⟩,fun hij => hij.symm ▸ hi'⟩
    rw [he,sum_singleton] at hs ⊢
    rw [hs]
    norm_num

lemma cross_eval (A B : DensityMatrix d) (h : A.mat ≤ (κ:ℂ) • B.mat) (hr : B.mat.rank ≤ 2) :
    evaluates (fun t => ratio (det2 B) (overlapDefect A B) t-(1+t)⁻¹)
      (-(A.mat*stateLog B).trace.re) := by
  have hs := spectral_support _ _ _ _ A.posSemidef.eigenvalues_nonneg (dominated_spectral A B h)
  refine (normalized_eval A B hs).congr ?_ rfl
  intro t ht
  rw [normalizedRes,ns_res A B ht,ratio,defect_formula]
  congr 1
  have hu : 0 ≤ det2 B := div_nonneg (defect_range B B).1 (by norm_num)
  rw [eq_div_iff (show den (det2 B) t ≠ 0 by unfold den; positivity)]
  have hx : t = ∑ i, rowMass A B i*t := by rw [← sum_mul,row_sum,one_mul]
  conv_rhs => rw [hx,← sum_add_distrib]
  unfold nsSum
  rw [Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp only [← mul_assoc,← Finset.sum_mul]
  change rowMass A B i * (eig B i+t)⁻¹ * den (det2 B) t = _
  by_cases hi : eig B i = 0
  · have hz : rowMass A B i = 0 := sum_eq_zero fun j _ => hs i j hi
    simp [hz]
  · have hp := eig_shift B ht i
    rw [den,← rank_characteristic B hr i hi]
    field_simp
    ring

def good (s γ a : ℝ) := |a-s| ≤ γ*√s+γ^2

lemma same_observation {a : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hg : 0 ≤ γ)
    (h1 : good u γ a) (h2 : good v γ a) : |√u-√v| ≤ 4*γ := by
  have h : |u-v| ≤ γ*√u+γ^2 + (γ*√v+γ^2) := by
    apply (abs_sub_le _ a _).trans
    rw [abs_sub_comm u a]
    exact add_le_add h1 h2
  rcases le_or_gt (√u+√v) γ with hs|hs
  · exact abs_le.mpr ⟨by linarith [sqrt_nonneg u],by linarith [sqrt_nonneg v]⟩
  rw [show u-v = (√u-√v)*(√u+√v) by nlinarith [sq_sqrt hu,sq_sqrt hv],abs_mul,
    abs_of_nonneg (show 0 ≤ √u+√v by positivity)] at h
  apply le_of_mul_le_mul_right _ (hg.trans_lt hs)
  nlinarith only [h,mul_le_mul_of_nonneg_left hs.le hg,sq_nonneg γ]

lemma same_half {a : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hg : 0 ≤ γ)
    (h1 : good (u/2) γ a) (h2 : good (v/2) γ a) : |√u-√v| ≤ 6*γ := by
  have h := same_observation (by positivity) (by positivity) hg h1 h2
  rw [sqrt_div hu,sqrt_div hv,← sub_div,abs_div,abs_of_pos (by positivity : 0 < √(2:ℝ)),
      div_le_iff₀ (by positivity)] at h
  have hs : √(2:ℝ) ≤ 3/2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  exact h.trans (by linarith only [mul_le_mul_of_nonneg_left hs hg])

theorem cross_close {a b : ℝ} {A B C D : DensityMatrix d} (hk : 1 ≤ κ) (hg : 0 ≤ γ)
    (h : A.mat ≤ (κ:ℂ) • B.mat) (h' : C.mat ≤ (κ:ℂ) • D.mat)
    (hr : B.mat.rank ≤ 2) (hr' : D.mat.rank ≤ 2)
    (ha : good (det2 B) γ a) (ha' : good (det2 D) γ a)
    (hb : good (overlapDefect A B/2) γ b) (hb' : good (overlapDefect C D/2) γ b) :
    |-(A.mat*stateLog B).trace.re - -(C.mat*stateLog D).trace.re| ≤ 80*γ*√κ := by
  have h₁ := is_valid A B h hk
  have h₂ := is_valid C D h' hk
  have hk' : 1 ≤ √κ := by simpa using sqrt_le_sqrt hk
  rcases le_total (det2 B) (det2 D) with ht|ht
  · exact cross_ordered h₁ h₂ hk' hg
      (same_observation h₁.nonneg h₂.nonneg hg ha ha') (same_half h₁.lo h₂.lo hg hb hb')
      ht (cross_eval A B h hr) (cross_eval C D h' hr')
  rw [abs_sub_comm]
  exact cross_ordered h₂ h₁ hk' hg
    (same_observation h₂.nonneg h₁.nonneg hg ha' ha) (same_half h₂.lo h₁.lo hg hb' hb)
    ht (cross_eval C D h' hr') (cross_eval A B h hr)

def consistent (κ γ a b c : ℝ) (A B : DensityMatrix d) :=
  A.mat ≤ (κ:ℂ) • B.mat ∧ B.mat.rank ≤ 2 ∧
  good (det2 A) γ a ∧ good (det2 B) γ b ∧ good (overlapDefect A B/2) γ c

lemma self_dom (A : DensityMatrix d) (hk : 1 ≤ κ) : A.mat ≤ (κ:ℂ) • A.mat := by
  rw [Matrix.le_iff,show (κ:ℂ) • A.mat - A.mat = ((κ-1:ℝ):ℂ) • A.mat by push_cast; module]
  exact A.posSemidef.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr hk))

lemma rank_first {A B : DensityMatrix d} (h : A.mat ≤ (κ:ℂ) • B.mat) (hr : B.mat.rank ≤ 2) :
    A.mat.rank ≤ 2 := by
  have ht : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hp := (Mixture.path_rank A B h ht).trans hr
  simpa [path_mat A B ht] using hp

theorem diameter {a b c : ℝ} {A B C D : DensityMatrix d} (hk : 1 ≤ κ) (hg : 0 ≤ γ)
    (h : consistent κ γ a b c A B) (h' : consistent κ γ a b c C D) :
    |entropyD A B-entropyD C D| ≤ 160*γ*√κ := by
  obtain ⟨hd,hr,ha,hb,hc⟩ := h
  obtain ⟨hd',hr',ha',hb',hc'⟩ := h'
  have hx := abs_le.mp (cross_close hk hg hd hd' hr hr' hb hb' hc hc')
  have hy := abs_le.mp (cross_close hk hg (self_dom A hk) (self_dom C hk)
    (rank_first hd hr) (rank_first hd' hr') ha ha' ha ha')
  simp only [entropyD,Matrix.mul_sub,trace_sub,Complex.sub_re]
  exact abs_le.mpr ⟨by linarith only [hx,hy],by linarith only [hx,hy]⟩

theorem readout (d : ℕ) (hk : 1 ≤ κ) (hg : 0 ≤ γ) :
    ∃ f : ℝ → ℝ → ℝ → ℝ, ∀ a b c (A B : DensityMatrix d),
      consistent κ γ a b c A B → |f a b c - entropyD A B| ≤ 160*γ*√κ := by
  classical
  suffices ∀ a b c, ∃ y, ∀ A B : DensityMatrix d, consistent κ γ a b c A B →
      |y-entropyD A B| ≤ 160*γ*√κ by
    choose f hf using this
    exact ⟨f,hf⟩
  intro a b c
  by_cases h : ∃ C D : DensityMatrix d, consistent κ γ a b c C D
  · obtain ⟨C,D,hcd⟩ := h
    exact ⟨entropyD C D,fun _ _ hab => diameter hk hg hcd hab⟩
  exact ⟨0,fun A B hab => (h ⟨A,B,hab⟩).elim⟩

open scoped Kronecker

def swap (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun i j => if i.swap = j then 1 else 0

def anti (d : ℕ) := ((1/2:ℂ)) • (1-swap d)

lemma apply_swap (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (i j : Fin d × Fin d) :
    (swap d * X) i j = X i.swap j := by
  simp [Matrix.mul_apply,swap,ite_mul]

lemma anti_projector (d : ℕ) : IsStarProjection (anti d) := by
  have hs : swap d * swap d = 1 := by
    ext i j
    rw [apply_swap]; simp [swap,Matrix.one_apply]
  have ha : star (swap d) = swap d := by
    rw [Matrix.star_eq_conjTranspose]
    ext i j
    have he : j.swap = i ↔ i.swap = j := by
      constructor <;> intro h <;> simp [← h]
    simp [swap,he]
  constructor
  · show anti d * anti d = _
    rw [anti,Matrix.smul_mul,Matrix.mul_smul,Matrix.sub_mul,Matrix.mul_sub (swap d),hs,
      Matrix.one_mul,Matrix.mul_one]
    module
  · show star (anti d) = _
    simp [anti,star_smul,ha]

lemma swap_probability (A B : DensityMatrix d) :
    (anti d * (A.mat ⊗ₖ B.mat)).trace.re = overlapDefect A B / 2 := by
  have h : (swap d * (A.mat ⊗ₖ B.mat)).trace = (A.mat * B.mat).trace := by
    simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type,apply_swap,
      Matrix.kroneckerMap_apply,Prod.swap_prod_mk]
    rw [sum_comm]
    simp [Matrix.mul_apply]
  rw [anti,Matrix.smul_mul,Matrix.sub_mul,Matrix.one_mul,Matrix.trace_smul,
    Matrix.trace_sub,Matrix.trace_kronecker,h,A.trace_one,B.trace_one]
  simp [overlapDefect,Complex.mul_re]
  ring

variable {E : Type} [Fintype E] [DecidableEq E] {j : Fin d × E}

open Batch

/-- The only external algorithmic input. BHMT Theorem 12 with k=6
on two preparations, measuring the antisymmetric subspace. The failure
bound is 1/(2(k-1)). The distinguished input, circuit and measurement
are fixed before both oracles. -/
structure Amplitude (j : Fin d × E) (M : ℕ) where
  dim : ℕ
  size : ℕ
  cost : ℕ
  price : cost ≤ 4*M
  init : Fin dim
  circuit : (Bool → Mixture.Op (Fin d × E)) → Mixture.Op (Fin dim)
  budget : Circuit Bool (Fin d × E) cost circuit
  measurement : Fin size → Mixture.Op (Fin dim)
  physical : POVM measurement
  val : Fin size → ℝ
  prob : Oracle d E j → Oracle d E j → Fin size → ℝ
  born : ∀ a b i, prob a b i = Born init (measurement i) (circuit (inputs a b))
  nonneg : ∀ a b i, 0 ≤ prob a b i
  norm : ∀ a b, ∑ i, prob a b i = 1
  bhmt : ∀ a b : Oracle d E j,
    let s := (anti d * (a.state.mat ⊗ₖ b.state.mat)).trace.re
    9/10 ≤ ∑ i, if |val i-s| ≤ 2*π*6*√(s*(1-s))/M + 6^2*π^2/M^2 then prob a b i else 0

open scoped Classical in
lemma amplitude_good {M : ℕ} (hm : 0 < M) (T : Amplitude j M) (a b : Oracle d E j) :
    9/10 ≤ ∑ i, if good (overlapDefect a.state b.state/2) (40/M) (T.val i)
      then T.prob a b i else 0 := by
  have h := T.bhmt a b
  rw [swap_probability] at h
  let s := overlapDefect a.state b.state/2
  have hs : 0 ≤ s := div_nonneg (defect_range a.state b.state).1 (by norm_num)
  have he : 2*π*6*√(s*(1-s))/M + 6^2*π^2/M^2 ≤ 40/M*√s + (40/M)^2 := by
    rw [div_pow,div_mul_eq_mul_div (40:ℝ) M (√s)]
    apply add_le_add
    · apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul (by linarith [pi_lt_d2])
        (sqrt_le_sqrt (mul_le_of_le_one_right hs (by linarith))) (by positivity) (by norm_num)
    · apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [pi_lt_d2,pi_pos]
  apply h.trans
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · next hi => rw [if_pos (show good s (40/M) (T.val i) from hi.trans he)]
  · split
    · exact T.nonneg _ _ _
    · exact le_rfl

open scoped Classical in
theorem three_tests {M : ℕ} (hm : 0 < M) (T : Amplitude j M)
    (hk : 2 ≤ κ) {ε : ℝ} (he : 0 < ε) (hM : 8000*√κ/ε ≤ M) :
    ∃ out : Fin T.size × Fin T.size × Fin T.size → ℝ,
    ∀ a b : Oracle d E j, a.state.mat ≤ (κ:ℂ) • b.state.mat → b.state.mat.rank ≤ 2 →
      2/3 ≤ ∑ p, if |out p-entropyD a.state b.state| ≤ ε then
        T.prob a a p.1 * (T.prob b b p.2.1 * T.prob a b p.2.2) else 0 := by
  have hk' : 1 ≤ κ := by linarith
  have hg : 0 ≤ (40:ℝ)/M := by positivity
  have hacc : 160*(40/(M:ℝ))*√κ ≤ ε := by
    have ha := (div_le_iff₀ he).mp hM
    rw [show 160*(40/(M:ℝ))*√κ = 6400*√κ/M by ring,div_le_iff₀ (by positivity)]
    linarith [sqrt_nonneg κ]
  obtain ⟨f,hf⟩ := readout d hk' hg
  refine ⟨fun p => f (T.val p.1) (T.val p.2.1) (T.val p.2.2),?_⟩
  intro a b hd hr
  let hit (x y : Oracle d E j) (i : Fin T.size) :=
    good (overlapDefect x.state y.state/2) (40/M) (T.val i)
  let p (x y : Oracle d E j) (i : Fin T.size) := if hit x y i then T.prob x y i else 0
  have hp (x y) : 9/10 ≤ ∑ i, p x y i := amplitude_good hm T x y
  have hprod : 2/3 ≤ (∑ i, p a a i) * ((∑ i, p b b i) * (∑ i, p a b i)) := by
    have hbc := mul_le_mul (hp b b) (hp a b) (by norm_num) (by linarith [hp b b])
    exact le_trans (by norm_num : (2:ℝ)/3 ≤ 9/10*(9/10*(9/10)))
      (mul_le_mul (hp a a) hbc (by norm_num) (by linarith [hp a a]))
  apply hprod.trans
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun l _ => ?_
  have hn : 0 ≤ T.prob a a i * (T.prob b b k * T.prob a b l) :=
    mul_nonneg (T.nonneg _ _ _) (mul_nonneg (T.nonneg _ _ _) (T.nonneg _ _ _))
  dsimp only [p]
  by_cases hits : hit a a i ∧ hit b b k ∧ hit a b l
  · have h := (hf _ _ _ a.state b.state ⟨hd,hr,hits⟩).trans hacc
    rw [if_pos hits.1,if_pos hits.2.1,if_pos hits.2.2,if_pos h]
  · rw [ite_zero_mul_ite_zero,ite_zero_mul_ite_zero,if_neg hits]
    split; exact hn; exact le_rfl

theorem rank_two_bound (source : ∀ M : ℕ, 0 < M → Amplitude j M)
    (hk : 2 ≤ κ) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ (M : ℕ) (T : Amplitude j M), (3*T.cost:ℝ) ≤ 96012*√κ/ε ∧
      ∃ out : Fin T.size × Fin T.size × Fin T.size → ℝ,
      ∀ a b : Oracle d E j, a.state.mat ≤ (κ:ℂ) • b.state.mat → b.state.mat.rank ≤ 2 →
        2/3 ≤ ∑ p, if |out p-entropyD a.state b.state| ≤ ε then
          T.prob a a p.1 * (T.prob b b p.2.1 * T.prob a b p.2.2) else 0 := by
  let M := ⌈8000*√κ/ε⌉₊
  have hp : 0 < κ := by linarith
  have hm : 0 < M := Nat.ceil_pos.mpr (by positivity)
  let T := source M hm
  refine ⟨M,T,?_,three_tests hm T hk he (Nat.le_ceil _)⟩
  have hs : 1 ≤ √κ := by simpa using sqrt_le_sqrt (show 1 ≤ κ by linarith)
  have hM : (M:ℝ) < 8000*√κ/ε+1 := Nat.ceil_lt_add_one (by positivity)
  have hc : (T.cost:ℝ) ≤ 4*M := by exact_mod_cast T.price
  have h1 : 1 ≤ √κ/ε := (le_div_iff₀ he).mpr (by linarith)
  rw [mul_div_assoc] at hM ⊢
  linarith only [h1,hM,hc]

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.RankTwo
