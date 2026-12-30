import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.NearBellOps
import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.NearBellEntropy
import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.MatrixConverse
import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.Bridge

/-!
# Theorem 4: the uniform `d`-dimensional near-Bell excess bound
-/

noncomputable section

namespace InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity

open Matrix
open scoped Matrix ComplexOrder ComplexConjugate BigOperators

/-- Minkowski in `ℓ²` for the coupled inequalities `Aᵢ ≤ η Bᵢ + zᵢ`. -/
theorem l2_tri {ι : Type} (s : Finset ι) (A B z : ι → ℝ) (hA : ∀ i ∈ s, 0 ≤ A i)
    (hB : ∀ i ∈ s, 0 ≤ B i) (hz : ∀ i ∈ s, 0 ≤ z i) {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ i ∈ s, A i ≤ η * B i + z i) :
    Real.sqrt (∑ i ∈ s, A i ^ 2) ≤
      η * Real.sqrt (∑ i ∈ s, B i ^ 2) + Real.sqrt (∑ i ∈ s, z i ^ 2) := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt s B z
  set SB := Real.sqrt (∑ i ∈ s, B i ^ 2)
  set Sz := Real.sqrt (∑ i ∈ s, z i ^ 2)
  have hSB : SB ^ 2 = ∑ i ∈ s, B i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hSz : Sz ^ 2 = ∑ i ∈ s, z i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have h1 : ∑ i ∈ s, A i ^ 2 ≤ ∑ i ∈ s, (η * B i + z i) ^ 2 :=
    Finset.sum_le_sum fun i hi => pow_le_pow_left₀ (hA i hi) (h i hi) 2
  have h2 : ∑ i ∈ s, (η * B i + z i) ^ 2 =
      η ^ 2 * ∑ i ∈ s, B i ^ 2 + 2 * η * ∑ i ∈ s, B i * z i + ∑ i ∈ s, z i ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Real.sqrt_le_left (by positivity)]
  have := mul_le_mul_of_nonneg_left hcs (by positivity : (0 : ℝ) ≤ 2 * η)
  nlinarith

variable {R X Y : Type} [Fintype R] [DecidableEq R] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y]

/-- `d^{-1/2}` with `d = |R|`. -/
def sd (R : Type) [Fintype R] : ℝ := (Real.sqrt (Fintype.card R))⁻¹

/-- The Bell coefficient matrix `C(x, y) = d^{-1/2} ∑ₐ M(a,x)(a,y)`. -/
def Bmat (M : Matrix (R × X) (R × Y) ℂ) : Matrix X Y ℂ :=
  Matrix.of fun x y => (sd R : ℂ) * ∑ a, M (a, x) (a, y)

/-- The Bell component `M₀ = d^{-1/2} (I ⊗ C)`. -/
def M0 (M : Matrix (R × X) (R × Y) ℂ) : Matrix (R × X) (R × Y) ℂ :=
  (sd R : ℂ) • Smat (R := R) (Bmat M)

theorem sd_sq (hR : 0 < Fintype.card R) : sd R ^ 2 * Fintype.card R = 1 := by
  have hd : (0 : ℝ) < Fintype.card R := by exact_mod_cast hR
  rw [sd, inv_pow, Real.sq_sqrt hd.le, inv_mul_cancel₀ hd.ne']

theorem M0_adj (M : Matrix (R × X) (R × Y) ℂ) :
    (M0 M)ᴴ = (sd R : ℂ) • Smat (R := R) (Bmat M)ᴴ := by
  ext c r
  simp only [M0, Smat, conjTranspose_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  by_cases h : r.1 = c.1
  · rw [if_pos h, if_pos h.symm, star_mul', Complex.star_def, Complex.conj_ofReal]
  · rw [if_neg h, if_neg (Ne.symm h)]; simp

/-- `‖M - M₀‖_F² = ‖M‖_F² - ‖C‖_F²`. -/
theorem frob_sub_M0 (hR : 0 < Fintype.card R) (M : Matrix (R × X) (R × Y) ℂ) :
    frob (M - M0 M) = frob M - frob (Bmat M) := by
  set C := Bmat M
  set s : ℂ := (sd R : ℂ) with hsdef
  have hs : star s = s := by simp [s, Complex.star_def]
  have hss : s * s * (Fintype.card R : ℂ) = 1 := by
    have := sd_sq hR; simp only [s]; exact_mod_cast (by rw [← this]; ring)
  -- termwise expansion
  have hterm : ∀ r c, ‖(M - M0 M) r c‖ ^ 2 =
      ‖M r c‖ ^ 2 + ‖M0 M r c‖ ^ 2 - 2 * (star (M0 M r c) * M r c).re := by
    intro r c
    simp only [Matrix.sub_apply, Complex.sq_norm]
    rw [sub_eq_add_neg, Complex.normSq_add, Complex.normSq_neg]
    simp [Complex.mul_re]; ring
  have hn : ‖s‖ ^ 2 * (Fintype.card R : ℝ) = 1 := by
    simp only [s, Complex.norm_real, Real.norm_eq_abs, sq_abs]; exact sd_sq hR
  have hM0 : ∑ r, ∑ c, ‖M0 M r c‖ ^ 2 = frob C := by
    have inner : ∀ (a : R) (x : X),
        ∑ c : R × Y, ‖M0 M (a, x) c‖ ^ 2 = ‖s‖ ^ 2 * ∑ y, ‖C x y‖ ^ 2 := by
      intro a x
      rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [M0, Smat, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, if_pos rfl,
          ↓reduceIte]
        rw [← hsdef, norm_mul, mul_pow]
        try rfl
      · intro b _ hb
        refine Finset.sum_eq_zero fun y _ => ?_
        simp [M0, Smat, Ne.symm hb]
      · simp
    rw [Fintype.sum_prod_type]
    simp only [inner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm (Fintype.card R : ℝ), hn, one_mul, frob]
  have hcross : ∑ r, ∑ c, (star (M0 M r c) * M r c).re = frob C := by
    simp only [← Complex.re_sum]
    have e : ∑ r, ∑ c, star (M0 M r c) * M r c = ∑ x, ∑ y, star (C x y) * C x y := by
      have inner : ∀ (a : R) (x : X), ∑ c : R × Y, star (M0 M (a, x) c) * M (a, x) c =
          ∑ y, s * star (C x y) * M (a, x) (a, y) := by
        intro a x
        rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
        · refine Finset.sum_congr rfl fun y _ => ?_
          simp only [M0, Smat, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, if_pos rfl,
            ↓reduceIte]
          rw [← hsdef, star_mul', hs]
          try rfl
        · intro b _ hb
          refine Finset.sum_eq_zero fun y _ => ?_
          simp [M0, Smat, Ne.symm hb]
        · simp
      rw [Fintype.sum_prod_type]
      simp only [inner]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hC : C x y = s * ∑ a, M (a, x) (a, y) := rfl
      rw [show star (C x y) * C x y = star (C x y) * (s * ∑ a, M (a, x) (a, y)) by rw [← hC],
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    rw [e, frob]
    simp only [Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  unfold frob
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hM0, hcross]
  unfold frob; ring

theorem frob_of_refMarg {M : Matrix (R × X) (R × Y) ℂ} {w : R → ℝ} (hM : RefMarg M w)
    (hw : ∑ a, w a = 1) : frob M = 1 := by
  have h := sum_sv_eq_one hM hw
  rw [sum_sv] at h
  unfold frob
  rw [← h]

theorem sv_le_frob (M : Matrix (R × X) (R × Y) ℂ) (i : R × X) : sv M i ≤ frob M := by
  rw [frob, ← sum_sv]
  exact Finset.single_le_sum (fun j _ => sv_nonneg M j) (Finset.mem_univ i)

/-- `M wᵢ = λᵢ uᵢ` and `wᵢ = Mᴴ uᵢ`. -/
theorem wvec_eq (M : Matrix (R × X) (R × Y) ℂ) (i : R × X) : wvec M i = Mᴴ *ᵥ lvec M i := rfl

set_option maxHeartbeats 1000000 in
/-- **Theorem 4 (excess bound), matrix form.** -/
theorem excess_bound (hR : 0 < Fintype.card R) {M : Matrix (R × X) (R × Y) ℂ}
    (hM : RefMarg M (fun _ => 1 / (Fintype.card R : ℝ))) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hdε : (Fintype.card R : ℝ) * ε ≤ 1 / 64) (hC : 1 - ε ≤ frob (Bmat M)) :
    ∑ i, max (sv M i - 1 / Fintype.card R) 0 ≤
      ε / (1 - Real.sqrt (2 * Real.sqrt (Fintype.card R * ε))) ^ 2 := by
  classical
  set d : ℝ := (Fintype.card R : ℝ) with hddef
  have hd : 0 < d := by rw [hddef]; exact_mod_cast hR
  set C := Bmat M
  set Z := M - M0 M
  set e := Real.sqrt (d * ε)
  set η := Real.sqrt (2 * e)
  have he0 : 0 ≤ e := Real.sqrt_nonneg _
  have he2 : e ^ 2 = d * ε := Real.sq_sqrt (by positivity)
  have he8 : e ≤ 1 / 8 := by nlinarith
  have hη2 : η ^ 2 = 2 * e := Real.sq_sqrt (by positivity)
  have hη0 : 0 ≤ η := Real.sqrt_nonneg _
  have hη : η ≤ 1 / 2 := by nlinarith
  have hw1 : ∑ _a : R, (1 / d) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hddef, mul_one_div_cancel hd.ne']
  have hfM : frob M = 1 := frob_of_refMarg hM hw1
  have hfZ : frob Z = 1 - frob C := by rw [frob_sub_M0 hR, hfM]
  have hZε : frob Z ≤ ε := by linarith
  have hZ0 : 0 ≤ frob Z := frob_nonneg Z
  have hτ0 : 0 ≤ ε / (1 - η) ^ 2 := by positivity
  -- the index set of eigenvalues above `1/d`
  set I := Finset.univ.filter fun i => 1 / d < sv M i
  have hmax : ∑ i, max (sv M i - 1 / d) 0 = ∑ i ∈ I, (sv M i - 1 / d) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · exact max_eq_left (by linarith)
    · exact max_eq_right (by push Not at h; linarith)
  rw [hmax]
  rcases I.eq_empty_or_nonempty with hI | ⟨i0, hi0⟩
  · rw [hI, Finset.sum_empty]; exact hτ0
  have hi0' : 1 / d < sv M i0 := (Finset.mem_filter.1 hi0).2
  -- top singular value of `C`
  obtain ⟨j₁, -, hj₁⟩ := Finset.exists_max_image Finset.univ (sv C) ⟨i0.2, Finset.mem_univ _⟩
  set κ := sv C j₁
  have hκ0 : 0 ≤ κ := sv_nonneg C j₁
  have hsC : ∑ j, sv C j = frob C := by rw [sum_sv]; rfl
  -- generic bounds for `λ > 1/d`
  have hsd2 : ‖(sd R : ℂ)‖ ^ 2 = 1 / d := by
    have := sd_sq hR
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    field_simp; linarith
  have hM0v : ∀ v, M0 M *ᵥ v = (sd R : ℂ) • (Smat (R := R) C *ᵥ v) := by
    intro v; simp only [M0]; rw [Matrix.smul_mulVec]
  have hM0h : ∀ v, (M0 M)ᴴ *ᵥ v = (sd R : ℂ) • (Smat (R := R) Cᴴ *ᵥ v) := by
    intro v; rw [M0_adj, Matrix.smul_mulVec]
  have hsplit : ∀ v, M *ᵥ v = M0 M *ᵥ v + Z *ᵥ v := by
    intro v; rw [← Matrix.add_mulVec]; simp [Z]
  have hsplitH : ∀ v, Mᴴ *ᵥ v = (M0 M)ᴴ *ᵥ v + Zᴴ *ᵥ v := by
    intro v; rw [← Matrix.add_mulVec, ← Matrix.conjTranspose_add]; simp [Z]
  have hMW : ∀ i, M *ᵥ wvec M i = (sv M i : ℂ) • lvec M i := fun i => mulVec_wvec M i
  have hnsqMW : ∀ i, nsq (M *ᵥ wvec M i) = sv M i ^ 2 := by
    intro i; rw [hMW, nsq_smul, nsq_lvec, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_one]
  -- c₁ bound from `i0`
  have hκbig : 1 - e < Real.sqrt κ := by
    set lam := sv M i0
    have hl0 : 0 < lam := lt_trans (by positivity) hi0'
    have hW : nsq (wvec M i0) = lam := nsq_wvec M i0
    have h1 := nsq_add_le (M0 M *ᵥ wvec M i0) (Z *ᵥ wvec M i0)
    rw [← hsplit, hnsqMW, Real.sqrt_sq hl0.le] at h1
    have h2 : nsq (M0 M *ᵥ wvec M i0) ≤ κ * lam / d := by
      rw [hM0v, nsq_smul, hsd2]
      have := nsq_Smat_le (R := R) C (t := κ) (fun j => hj₁ j (Finset.mem_univ j)) hκ0
        (wvec M i0)
      rw [hW] at this
      calc 1 / d * nsq (Smat C *ᵥ wvec M i0) ≤ 1 / d * (κ * lam) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = κ * lam / d := by ring
    have h3 : nsq (Z *ᵥ wvec M i0) ≤ ε * lam := by
      have := nsq_mulVec_frob Z (wvec M i0)
      rw [hW] at this
      exact this.trans (mul_le_mul_of_nonneg_right hZε hl0.le)
    have h4 : lam ≤ Real.sqrt (κ * lam / d) + Real.sqrt (ε * lam) :=
      h1.trans (add_le_add (Real.sqrt_le_sqrt h2) (Real.sqrt_le_sqrt h3))
    have hsl := Real.sq_sqrt hl0.le
    have hsl0 : 0 < Real.sqrt lam := Real.sqrt_pos.2 hl0
    rw [show κ * lam / d = (κ / d) * lam by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_mul hε0] at h4
    have h5 : Real.sqrt lam ≤ Real.sqrt (κ / d) + Real.sqrt ε := by
      nlinarith [Real.sqrt_nonneg (κ / d), Real.sqrt_nonneg ε]
    have h6 : 1 / Real.sqrt d < Real.sqrt lam := by
      rw [← Real.sqrt_one, ← Real.sqrt_div' 1 hd.le]
      exact Real.sqrt_lt_sqrt (by positivity) hi0'
    rw [Real.sqrt_div' κ hd.le] at h5
    have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 hd
    have h7 : 1 < Real.sqrt κ + Real.sqrt d * Real.sqrt ε := by
      have := lt_of_lt_of_le h6 h5
      rw [div_lt_iff₀ hsd] at this
      have e' : (Real.sqrt κ / Real.sqrt d + Real.sqrt ε) * Real.sqrt d =
          Real.sqrt κ + Real.sqrt d * Real.sqrt ε := by field_simp
      linarith
    rw [← Real.sqrt_mul hd.le] at h7
    linarith
  have hκpos : 0 < κ := by
    have : 0 < Real.sqrt κ := by linarith
    exact Real.sqrt_pos.1 this
  -- the second singular value
  have hc2 : ∀ j, j ≠ j₁ → sv C j ≤ 1 - κ := by
    intro j hj
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {j, j₁})
      (fun k _ _ => sv_nonneg C k)
    rw [Finset.sum_pair hj, hsC] at this
    linarith [show frob C ≤ 1 by linarith]
  have hc2η : 1 - κ ≤ η ^ 2 := by
    have hk := Real.sq_sqrt hκ0
    have : (1 - e) ^ 2 ≤ Real.sqrt κ ^ 2 := pow_le_pow_left₀ (by linarith) hκbig.le 2
    nlinarith
  have h1κ : 0 ≤ 1 - κ := by
    have := hc2 -- `κ ≤ frob C ≤ 1`
    have : κ ≤ ∑ j, sv C j := Finset.single_le_sum (fun k _ => sv_nonneg C k) (Finset.mem_univ j₁)
    linarith [show frob C ≤ 1 by linarith]
  set c2 := Real.sqrt (1 - κ)
  have hc2le : c2 ≤ η := by
    rw [show η = Real.sqrt (η ^ 2) from (Real.sqrt_sq hη0).symm]
    exact Real.sqrt_le_sqrt hc2η
  set x₁ := lvec C j₁
  set w₁ := wvec C j₁
  have hx₁ : nsq x₁ = 1 := nsq_lvec C j₁
  have hw₁ : nsq w₁ = κ := nsq_wvec C j₁
  -- the per-index quantities
  set A : R × X → ℝ := fun i => Real.sqrt (sv M i) * Real.sqrt (nsq (Pv x₁ (lvec M i)))
  set B : R × X → ℝ := fun i => Real.sqrt (nsq (Qv w₁ κ (wvec M i)))
  set z : R × X → ℝ := fun i => Real.sqrt (nsq (Z *ᵥ wvec M i)) / Real.sqrt (sv M i)
  set z' : R × X → ℝ := fun i => Real.sqrt (nsq (Zᴴ *ᵥ lvec M i))
  have hfactor : ∀ i ∈ I, c2 * Real.sqrt (1 / d) / Real.sqrt (sv M i) ≤ η := by
    intro i hi
    have hl : 1 / d < sv M i := (Finset.mem_filter.1 hi).2
    have hl0 : 0 < sv M i := lt_trans (by positivity) hl
    rw [div_le_iff₀ (Real.sqrt_pos.2 hl0)]
    have : Real.sqrt (1 / d) ≤ Real.sqrt (sv M i) := Real.sqrt_le_sqrt hl.le
    have hc0 : 0 ≤ c2 := Real.sqrt_nonneg _
    calc c2 * Real.sqrt (1 / d) ≤ c2 * Real.sqrt (sv M i) := mul_le_mul_of_nonneg_left this hc0
      _ ≤ η * Real.sqrt (sv M i) := mul_le_mul_of_nonneg_right hc2le (Real.sqrt_nonneg _)
  -- `M₀`-parts on the projected vectors
  have hPM0 : ∀ v, nsq (Pv x₁ (M0 M *ᵥ v)) ≤ (1 - κ) / d * nsq (Qv w₁ κ v) := by
    intro v
    rw [hM0v, Pv_smul, nsq_smul, hsd2, Pv_Smat C j₁ hκpos, nsq_Smat_mulVec, nsq_prod (R := R),
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have := nsq_mulVec_perp C j₁ h1κ hc2 _ (ip_Qv_slice w₁ hκpos hw₁ v a)
    calc 1 / d * nsq (C *ᵥ fun y => Qv w₁ κ v (a, y))
        ≤ 1 / d * ((1 - κ) * nsq fun y => Qv w₁ κ v (a, y)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = (1 - κ) / d * nsq fun y => Qv w₁ κ v (a, y) := by ring
  have hQM0 : ∀ u, nsq (Qv w₁ κ ((M0 M)ᴴ *ᵥ u)) ≤ (1 - κ) / d * nsq (Pv x₁ u) := by
    intro u
    rw [hM0h, Qv_smul, nsq_smul, hsd2, Qv_Smat_adj C j₁ hκpos, nsq_Smat_mulVec,
      nsq_prod (R := R) (Pv x₁ u), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have := nsq_adj_perp C j₁ h1κ hc2 _ (ip_Pv_slice x₁ hx₁ u a)
    calc 1 / d * nsq (Cᴴ *ᵥ fun x => Pv x₁ u (a, x))
        ≤ 1 / d * ((1 - κ) * nsq fun x => Pv x₁ u (a, x)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = (1 - κ) / d * nsq fun x => Pv x₁ u (a, x) := by ring
  have hsq1κ : Real.sqrt ((1 - κ) / d) = c2 * Real.sqrt (1 / d) := by
    rw [show (1 - κ) / d = (1 - κ) * (1 / d) by ring, Real.sqrt_mul h1κ]
  -- the coupled inequalities
  have hAB : ∀ i ∈ I, A i ≤ η * B i + z i := by
    intro i hi
    have hl : 1 / d < sv M i := (Finset.mem_filter.1 hi).2
    have hl0 : 0 < sv M i := lt_trans (by positivity) hl
    have hsl0 : 0 < Real.sqrt (sv M i) := Real.sqrt_pos.2 hl0
    have hsl := Real.mul_self_sqrt hl0.le
    have e1 : Pv x₁ (M *ᵥ wvec M i) = Pv x₁ (M0 M *ᵥ wvec M i) + Pv x₁ (Z *ᵥ wvec M i) := by
      rw [hsplit, Pv_add]
    have e2 : Real.sqrt (nsq (Pv x₁ (M *ᵥ wvec M i))) =
        sv M i * Real.sqrt (nsq (Pv x₁ (lvec M i))) := by
      rw [hMW, Pv_smul, nsq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hl0.le]
    have h1 := nsq_add_le (Pv x₁ (M0 M *ᵥ wvec M i)) (Pv x₁ (Z *ᵥ wvec M i))
    rw [← e1, e2] at h1
    have h2 : Real.sqrt (nsq (Pv x₁ (M0 M *ᵥ wvec M i))) ≤ c2 * Real.sqrt (1 / d) * B i := by
      rw [← hsq1κ, ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (hPM0 _)
    have h3 : Real.sqrt (nsq (Pv x₁ (Z *ᵥ wvec M i))) ≤ Real.sqrt (nsq (Z *ᵥ wvec M i)) :=
      Real.sqrt_le_sqrt (nsq_Pv_le x₁ hx₁ _)
    have h4 : sv M i * Real.sqrt (nsq (Pv x₁ (lvec M i))) ≤
        c2 * Real.sqrt (1 / d) * B i + Real.sqrt (nsq (Z *ᵥ wvec M i)) := by linarith
    have hf := hfactor i hi
    have hB0 : 0 ≤ B i := Real.sqrt_nonneg _
    simp only [A, z]
    rw [← hsl] at h4
    rw [div_le_iff₀ hsl0] at hf
    have h5 : c2 * Real.sqrt (1 / d) * B i ≤ η * Real.sqrt (sv M i) * B i :=
      mul_le_mul_of_nonneg_right hf hB0
    rw [← sub_nonneg]
    have e3 : η * B i + Real.sqrt (nsq (Z *ᵥ wvec M i)) / Real.sqrt (sv M i) -
        Real.sqrt (sv M i) * Real.sqrt (nsq (Pv x₁ (lvec M i))) =
        (η * Real.sqrt (sv M i) * B i + Real.sqrt (nsq (Z *ᵥ wvec M i)) -
          Real.sqrt (sv M i) * Real.sqrt (sv M i) * Real.sqrt (nsq (Pv x₁ (lvec M i)))) /
          Real.sqrt (sv M i) := by
      field_simp
    rw [e3]
    exact div_nonneg (by linarith) hsl0.le
  have hBA : ∀ i ∈ I, B i ≤ η * A i + z' i := by
    intro i hi
    have hl : 1 / d < sv M i := (Finset.mem_filter.1 hi).2
    have hl0 : 0 < sv M i := lt_trans (by positivity) hl
    have hsl0 : 0 < Real.sqrt (sv M i) := Real.sqrt_pos.2 hl0
    have e1 : Qv w₁ κ (wvec M i) =
        Qv w₁ κ ((M0 M)ᴴ *ᵥ lvec M i) + Qv w₁ κ (Zᴴ *ᵥ lvec M i) := by
      rw [wvec_eq, hsplitH, Qv_add]
    have h1 := nsq_add_le (Qv w₁ κ ((M0 M)ᴴ *ᵥ lvec M i)) (Qv w₁ κ (Zᴴ *ᵥ lvec M i))
    rw [← e1] at h1
    have h2 : Real.sqrt (nsq (Qv w₁ κ ((M0 M)ᴴ *ᵥ lvec M i))) ≤
        c2 * Real.sqrt (1 / d) * Real.sqrt (nsq (Pv x₁ (lvec M i))) := by
      rw [← hsq1κ, ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (hQM0 _)
    have h3 : Real.sqrt (nsq (Qv w₁ κ (Zᴴ *ᵥ lvec M i))) ≤ z' i :=
      Real.sqrt_le_sqrt (nsq_Qv_le w₁ hκpos hw₁ _)
    have hf := hfactor i hi
    have hP0 : 0 ≤ Real.sqrt (nsq (Pv x₁ (lvec M i))) := Real.sqrt_nonneg _
    have h4 : c2 * Real.sqrt (1 / d) * Real.sqrt (nsq (Pv x₁ (lvec M i))) ≤ η * A i := by
      simp only [A]
      rw [div_le_iff₀ hsl0] at hf
      nlinarith
    simp only [B]; linarith
  -- `ℓ²` sums
  have hz2 : ∑ i ∈ I, z i ^ 2 ≤ ε := by
    have h := sum_nsq_mulVec_wvec_div Z M
    have : ∑ i ∈ I, z i ^ 2 ≤ ∑ i, nsq (Z *ᵥ wvec M i) / sv M i := by
      refine (Finset.sum_le_sum fun i hi => le_of_eq ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
          fun i _ _ => div_nonneg (nsq_nonneg _) (sv_nonneg M i))
      have hl0 : 0 < sv M i := lt_trans (by positivity) (Finset.mem_filter.1 hi).2
      simp only [z]
      rw [div_pow, Real.sq_sqrt (nsq_nonneg _), Real.sq_sqrt hl0.le]
    calc ∑ i ∈ I, z i ^ 2 ≤ _ := this
      _ ≤ frob Z := h
      _ ≤ ε := hZε
  have hz'2 : ∑ i ∈ I, z' i ^ 2 ≤ ε := by
    have h := sum_nsq_adj_lvec_gen Z M
    have : ∑ i ∈ I, z' i ^ 2 ≤ ∑ i, nsq (Zᴴ *ᵥ lvec M i) := by
      refine (Finset.sum_le_sum fun i _ => le_of_eq ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
          fun i _ _ => nsq_nonneg _)
      simp only [z']; rw [Real.sq_sqrt (nsq_nonneg _)]
    calc ∑ i ∈ I, z' i ^ 2 ≤ _ := this
      _ = frob Z := h
      _ ≤ ε := hZε
  have hA0 : ∀ i ∈ I, 0 ≤ A i := fun i _ => by positivity
  have hB0 : ∀ i ∈ I, 0 ≤ B i := fun i _ => Real.sqrt_nonneg _
  have hz0 : ∀ i ∈ I, 0 ≤ z i := fun i _ => by positivity
  have hz'0 : ∀ i ∈ I, 0 ≤ z' i := fun i _ => Real.sqrt_nonneg _
  have t1 := l2_tri I A B z hA0 hB0 hz0 hη0 hAB
  have t2 := l2_tri I B A z' hB0 hA0 hz'0 hη0 hBA
  have s1 : Real.sqrt (∑ i ∈ I, z i ^ 2) ≤ Real.sqrt ε := Real.sqrt_le_sqrt hz2
  have s2 : Real.sqrt (∑ i ∈ I, z' i ^ 2) ≤ Real.sqrt ε := Real.sqrt_le_sqrt hz'2
  set SA := Real.sqrt (∑ i ∈ I, A i ^ 2)
  set SB := Real.sqrt (∑ i ∈ I, B i ^ 2)
  have hSA0 : 0 ≤ SA := Real.sqrt_nonneg _
  have hSB0 : 0 ≤ SB := Real.sqrt_nonneg _
  have hSA : SA * (1 - η) ≤ Real.sqrt ε := by nlinarith
  have hSA2 : ∑ i ∈ I, A i ^ 2 ≤ ε / (1 - η) ^ 2 := by
    rw [le_div_iff₀ (by nlinarith)]
    have hsa := Real.sq_sqrt (Finset.sum_nonneg fun i (_ : i ∈ I) => sq_nonneg (A i))
    have hse := Real.sq_sqrt hε0
    have : (SA * (1 - η)) ^ 2 ≤ Real.sqrt ε ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hSA0 (by linarith)) hSA 2
    nlinarith
  -- `λᵢ - 1/d ≤ Aᵢ²`
  have hlam : ∀ i ∈ I, sv M i - 1 / d ≤ A i ^ 2 := by
    intro i hi
    have hl0 : 0 < sv M i := lt_trans (by positivity) (Finset.mem_filter.1 hi).2
    have hsb := slice_bound (w := fun _ => 1 / d) hM (wmax := 1 / d) (fun _ => le_refl (1 / d))
      (by positivity) x₁ hx₁ i
    simp only [A]
    rw [mul_pow, Real.sq_sqrt hl0.le, Real.sq_sqrt (nsq_nonneg _), nsq_Pv x₁ hx₁, nsq_lvec]
    nlinarith
  exact (Finset.sum_le_sum hlam).trans hSA2

end InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity
