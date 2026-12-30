-- Imports legacy (non-module) operational statements.
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Function.L2Space
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.UniformQuantization

/-!
# Scaled reproductions at zero communication rate

The operational W₂ theorem at zero communication rate for arbitrary
finite shared and private seed budgets. Rescaling a finite reproduction
list preserves its two-seed implementation.
-/

open scoped BigOperators ENNReal NNReal
open InfoTheory InfoTheory.Bridge MeasureTheory ProbabilityTheory Filter Topology

namespace InfoTheory.PaperProofs.RdpLimitedCommonRandomness
open Classical

private abbrev Block (d n : ℕ) := Fin n → Fin d → ℝ

private noncomputable def energy {d n : ℕ} (x : Block d n) : ℝ≥0∞ :=
  ∑ t, sqEuclidDist (x t) 0

private noncomputable def cost {d n : ℕ} (p : Block d n × Block d n) : ℝ≥0∞ :=
  ∑ t, sqEuclidDist (p.1 t) (p.2 t)

private lemma energy_meas {d n : ℕ} : Measurable (energy (d := d) (n := n)) := by
  unfold energy Block sqEuclidDist; fun_prop

private lemma cost_meas {d n : ℕ} : Measurable (cost (d := d) (n := n)) := by
  unfold cost Block sqEuclidDist; fun_prop

private lemma scalar_shift {v : ℝ} (hv : 0 < v) (y : ℝ) :
    (∫⁻ x, ENNReal.ofReal ((x-y)^2) ∂gaussianReal 0 v.toNNReal) =
      ENNReal.ofReal (v+y^2) := by
  let μ := gaussianReal 0 v.toNNReal
  have hm : Integrable (fun x : ℝ => x) μ :=
    (memLp_id_gaussianReal 2).integrable (by norm_num)
  have h2 : Integrable (fun x : ℝ => x ^ 2) μ :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hs : Integrable (fun x : ℝ => (x-y)^2) μ := by
    have h := (h2.sub (hm.mul_const (2*y))).add (integrable_const (y^2))
    convert h using 1
    funext x
    simp only [Pi.sub_apply,Pi.add_apply]
    ring
  have hvar : Var[fun t : ℝ => t; gaussianReal 0 v.toNNReal] = (v.toNNReal : ℝ) :=
    variance_fun_id_gaussianReal
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
  have hv2 : (∫ x : ℝ, x ^ 2 ∂μ) = v := by simpa [μ,Real.coe_toNNReal _ hv.le] using hvar
  rw [← ofReal_integral_eq_lintegral_ofReal hs (Eventually.of_forall fun _ => sq_nonneg _)]
  have he : (fun x : ℝ => (x-y)^2) = fun x => x^2 - x*(2*y) + y^2 := by funext x; ring
  rw [he, integral_add (f := fun x => x^2-x*(2*y)) (h2.sub (hm.mul_const (2*y))) (integrable_const _),
    integral_sub h2 (hm.mul_const (2*y)),integral_mul_const,hv2,integral_const]
  simp [μ,integral_id_gaussianReal]


private lemma gaussian_shift {d : ℕ} {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i)
    (y : Fin d → ℝ) :
    (∫⁻ x, sqEuclidDist x y ∂vecGaussMeasure lam) =
      ENNReal.ofReal (∑ i, lam i) + sqEuclidDist y 0 := by
  let f := fun i (x : Fin d → ℝ) => ENNReal.ofReal ((x i-y i)^2)
  have h : ∀ i, (∫⁻ x, f i x ∂vecGaussMeasure lam) =
      ENNReal.ofReal (lam i + (y i)^2) := by
    intro i
    refine Eq.trans ?_ (scalar_shift (hlam i) (y i))
    exact (measurePreserving_eval (fun j => gaussianReal 0 (lam j).toNNReal) i).lintegral_comp
      (f := fun x => ENNReal.ofReal ((x-y i)^2)) (by fun_prop)
  have hf : ∀ x, sqEuclidDist x y = ∑ i, f i x := fun x =>
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)
  simp_rw [hf]
  rw [lintegral_finsetSum _ (fun i _ => show Measurable (f i) by unfold f; fun_prop)]
  simp only [h, sqEuclidDist, Pi.zero_apply, sub_zero]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => add_nonneg (hlam i).le (sq_nonneg _)),
    Finset.sum_add_distrib, ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => (hlam i).le)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)]


private lemma gaussian_block_shift {d n : ℕ} {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i)
    (y : Block d n) :
    (∫⁻ x, cost (x,y) ∂GeneralCode.iidMeasure (vecGaussMeasure lam) n) =
      n * ENNReal.ofReal (∑ i, lam i) + energy y := by
  let μ := vecGaussMeasure lam
  let f := fun t (x : Block d n) => sqEuclidDist (x t) (y t)
  have h : ∀ t, (∫⁻ x, f t x ∂GeneralCode.iidMeasure μ n) =
      ENNReal.ofReal (∑ i, lam i) + sqEuclidDist (y t) 0 := by
    intro t
    refine Eq.trans ?_ (gaussian_shift hlam (y t))
    exact (measurePreserving_eval (fun _ : Fin n => μ) t).lintegral_comp
      (f := fun x => sqEuclidDist x (y t)) (by unfold sqEuclidDist; fun_prop)
  change (∫⁻ x, ∑ t, f t x ∂GeneralCode.iidMeasure μ n) = _
  rw [lintegral_finsetSum _ (fun t _ => show Measurable (f t) by unfold f Block sqEuclidDist; fun_prop)]
  simp only [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, energy]


private lemma independent_output {d n : ℕ} {Rc : ℝ} {Rd : WithTop ℝ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (C : GeneralCode (Fin d → ℝ) n 0 Rc Rd) :
    C.distortion μ sqEuclidDist =
      ((n : ℝ≥0∞)⁻¹ * ∫⁻ y, ∫⁻ x, cost (x,y) ∂GeneralCode.iidMeasure μ n
        ∂C.outputMeasure μ).toEReal := by
  have hM : C.M = 1 := by
    have h := C.hM_le
    simp [floorPow2] at h
    exact le_antisymm h C.hM_pos
  let m : Fin C.M := ⟨0,C.hM_pos⟩
  let _ : Unique (Fin C.M) :=
    { default := m, uniq := by intro i; apply Fin.ext; have := i.isLt; unfold m; simp; omega }
  have he : ∀ x k (i : Fin C.M), ENNReal.ofReal ((C.enc x k).pmf i) = 1 := by
    intro x k i
    have h := (C.enc x k).sum_one
    rw [Fintype.sum_unique] at h
    rw [Unique.eq_default i, h, ENNReal.ofReal_one]
  have hP : IsProbabilityMeasure (GeneralCode.iidMeasure μ n) := by
    unfold GeneralCode.iidMeasure; infer_instance
  unfold GeneralCode.distortion GeneralCode.outputMeasure
  congr 2
  simp only [lintegral_finsetSum_measure, lintegral_smul_measure, smul_eq_mul,
    GeneralCode.msgSeedProb, he, lintegral_const, measure_univ, mul_one, one_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  have := C.hDecProb (i,k)
  congr 1
  exact lintegral_lintegral_swap (f := fun x y : Block d n => cost (x,y)) cost_meas.aemeasurable


/-- At zero communication rate the Gaussian distortion is the sum of
the source and reproduction energies, even for general decoder kernels. -/
theorem gauss_zero_distortion {d n : ℕ} {Rc : ℝ} {Rd : WithTop ℝ}
    {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i) (hn : 0 < n) (hRc : 0 ≤ Rc)
    (C : GeneralCode (Fin d → ℝ) n 0 Rc Rd) :
    C.distortion (vecGaussMeasure lam) sqEuclidDist =
      (ENNReal.ofReal (∑ i, lam i) + (n : ℝ≥0∞)⁻¹ *
        ∫⁻ y, (∑ t, sqEuclidDist (y t) 0) ∂C.outputMeasure (vecGaussMeasure lam)).toEReal := by
  have := C.isProbabilityMeasure_outputMeasure (vecGaussMeasure lam) hRc
  rw [independent_output]
  simp_rw [gaussian_block_shift hlam]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    mul_add, ← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (by simp), one_mul]
  rfl


private lemma scale_code {d n : ℕ} {Rc Rd : ℝ}
    (μ : Measure (Fin d → ℝ)) (C : GeneralCode (Fin d → ℝ) n 0 Rc (Rd : ℝ))
    (a : ℝ) :
    ∃ B : GeneralCode (Fin d → ℝ) n 0 Rc (Rd : ℝ),
      B.outputMeasure μ = (C.outputMeasure μ).map (fun y => a • y) := by
  let f := fun y : Block d n => a • y
  have hf : Measurable f := by unfold f Block; fun_prop
  let B : GeneralCode (Fin d → ℝ) n 0 Rc (Rd : ℝ) :=
    { C with
      dec := fun mk => (C.dec mk).map f
      hDecProb := by
        intro mk
        have := C.hDecProb mk
        exact (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr this
      hRd := by
        intro r hr hr'
        obtain ⟨g,hg⟩ := C.hRd r hr hr'
        refine ⟨f ∘ g, ?_⟩
        intro i k
        rw [hg,Measure.map_smul _ hf.aemeasurable]
        congr 1
        ext A hA
        rw [Measure.map_apply hf hA]
        simp only [FunLike.coe_sum, Finset.sum_apply, Measure.dirac_apply' _ (hf hA),
          Measure.dirac_apply' _ hA, Function.comp_apply]
        rfl }
  refine ⟨B, ?_⟩
  ext A hA
  rw [Measure.map_apply hf hA]
  unfold GeneralCode.outputMeasure
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  change C.msgSeedProb μ i k * (C.dec (i,k)).map f A = _
  rw [Measure.map_apply hf hA]

private lemma energy_scale {d n : ℕ} (a : ℝ) (y : Block d n) :
    energy (a • y) = ENNReal.ofReal (a^2) * energy y := by
  simp only [energy,sqEuclidDist,Pi.zero_apply,sub_zero,Pi.smul_apply,smul_eq_mul,
    mul_pow, ← Finset.mul_sum, ENNReal.ofReal_mul (sq_nonneg a)]


private lemma cost_scale {d n : ℕ} {a : ℝ} (ha : 0 ≤ a) (x y : Block d n) :
    cost (x,a • y) + ENNReal.ofReal a * energy x + ENNReal.ofReal a * energy y =
      energy x + ENNReal.ofReal (a^2) * energy y + ENNReal.ofReal a * cost (x,y) := by
  simp only [cost, energy, sqEuclidDist, Pi.zero_apply, sub_zero, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul (sq_nonneg a)]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring


private lemma integral_scale {d n : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (π : Measure (Block d n × Block d n)) :
    (∫⁻ p, cost (p.1,a • p.2) ∂π) +
        ENNReal.ofReal a * (∫⁻ p, energy p.1 ∂π) + ENNReal.ofReal a * (∫⁻ p, energy p.2 ∂π) =
      (∫⁻ p, energy p.1 ∂π) + ENNReal.ofReal (a^2) * (∫⁻ p, energy p.2 ∂π) +
        ENNReal.ofReal a * (∫⁻ p, cost p ∂π) := by
  have H := lintegral_congr (μ := π) (fun p => cost_scale ha p.1 p.2)
  rw [lintegral_add_right _ (by unfold energy Block sqEuclidDist; fun_prop),
    lintegral_add_right _ (by unfold energy Block sqEuclidDist; fun_prop),
    lintegral_add_right _ (by unfold cost Block sqEuclidDist; fun_prop),
    lintegral_add_right _ (by unfold energy Block sqEuclidDist; fun_prop)] at H
  simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at H
  exact H


set_option maxHeartbeats 1200000 in
private lemma scale_perception {d n : ℕ} {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i)
    (hn : 0 < n) (Q : Measure (Block d n)) {a w P : ℝ} (ha : 0 ≤ a) (hw : 0 ≤ w)
    (hQ : (n : ℝ≥0∞)⁻¹ * (∫⁻ y, energy y ∂Q) = ENNReal.ofReal w)
    (hp : generalPerW2 (vecGaussMeasure lam) n Q < (P : EReal)) :
    generalPerW2 (vecGaussMeasure lam) n (Q.map (fun y => a • y)) ≤
      (((∑ i, lam i) + a^2*w - a*((∑ i, lam i)+w-P) : ℝ) : EReal) := by
  let V := ∑ i, lam i
  have hV : 0 ≤ V := Finset.sum_nonneg fun i _ => (hlam i).le
  obtain ⟨_, ⟨π,hπ,rfl⟩,hcost⟩ := sInf_lt_iff.mp hp
  let f := fun y : Block d n => a • y
  let g := fun p : Block d n × Block d n => (p.1, f p.2)
  have hf : Measurable f := by unfold f Block; fun_prop
  have hg : Measurable g := measurable_fst.prodMk (hf.comp measurable_snd)
  have hπ' : IsCoupling (GeneralCode.iidMeasure (vecGaussMeasure lam) n)
      (Q.map f) (π.map g) := by
    have := hπ.1
    refine ⟨(Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr this, ?_, ?_⟩
    · rw [Measure.map_map measurable_fst hg]
      exact hπ.2.1
    · rw [Measure.map_map measurable_snd hg, ← hπ.2.2, Measure.map_map hf measurable_snd]
      rfl
  let v := (n : ℝ≥0∞)⁻¹
  let c := v * ∫⁻ p, cost p ∂π
  let c' := v * ∫⁻ p, cost (p.1,f p.2) ∂π
  have hfin : c ≠ ⊤ := (not_congr EReal.coe_ennreal_eq_top_iff).mp (lt_top_iff_ne_top.mp
    (lt_trans hcost (EReal.coe_lt_top _)))
  have hc : c.toReal < P := EReal.coe_lt_coe_iff.mp
    ((EReal.coe_ennreal_toReal hfin).trans_lt hcost)
  have hX : v * (∫⁻ p, energy p.1 ∂π) = ENNReal.ofReal V := by
    rw [← lintegral_map energy_meas measurable_fst,hπ.2.1]
    have h := gaussian_block_shift (n := n) hlam 0
    have hz : energy (0 : Block d n) = 0 := by simp [energy,sqEuclidDist]
    rw [hz,add_zero] at h
    unfold v
    rw [show (∫⁻ x, energy x ∂GeneralCode.iidMeasure (vecGaussMeasure lam) n) =
        n * ENNReal.ofReal V from h,
        ← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (by simp),one_mul]
  have hY : v * (∫⁻ p, energy p.2 ∂π) = ENNReal.ofReal w := by
    rw [← lintegral_map energy_meas measurable_snd,hπ.2.2]; exact hQ
  have heq : c' + ENNReal.ofReal a * ENNReal.ofReal V + ENNReal.ofReal a * ENNReal.ofReal w =
      ENNReal.ofReal V + ENNReal.ofReal (a^2) * ENNReal.ofReal w + ENNReal.ofReal a * c := by
    have h := congrArg (fun r => v*r) (integral_scale ha π)
    simp only [mul_add] at h
    rw [← hX, ← hY]
    unfold c' c f
    convert h using 1 <;> ac_rfl
  have hfin' : c' ≠ ⊤ := by
    have h : c' + ENNReal.ofReal a * ENNReal.ofReal V +
        ENNReal.ofReal a * ENNReal.ofReal w ≠ ⊤ := by rw [heq]; finiteness
    exact ne_top_of_le_ne_top h (le_self_add.trans le_self_add)
  have heq' := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)] at heq'
  simp only [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hV,ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hw,
    ENNReal.toReal_ofReal (sq_nonneg a)] at heq'
  have hle : generalPerW2 (vecGaussMeasure lam) n (Q.map f) ≤ (c' : EReal) := by
    apply sInf_le
    refine ⟨π.map g,hπ',?_⟩
    change (c' : EReal) = (v * ∫⁻ p, cost p ∂π.map g).toEReal
    rw [lintegral_map cost_meas hg]
  rw [← EReal.coe_ennreal_toReal hfin'] at hle
  refine hle.trans (EReal.coe_le_coe_iff.mpr ?_)
  change c'.toReal ≤ V + a^2*w-a*(V+w-P)
  nlinarith [mul_le_mul_of_nonneg_left hc.le ha]


set_option maxHeartbeats 800000 in
private theorem rescale_zero {d n : ℕ} {Rc Rd : ℝ}
    {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i) (hn : 0 < n) (hRc : 0 ≤ Rc)
    (C : GeneralCode (Fin d → ℝ) n 0 Rc (Rd : ℝ)) {D P : ℝ}
    (hd : C.distortion (vecGaussMeasure lam) sqEuclidDist ≤ (D : EReal))
    (hp : generalPerW2 (vecGaussMeasure lam) n (C.outputMeasure (vecGaussMeasure lam)) <
      (P : EReal)) :
    ∃ w : ℝ, 0 ≤ w ∧ (∑ i, lam i) + w ≤ D ∧ ∀ a : ℝ, 0 ≤ a →
      ∃ B : GeneralCode (Fin d → ℝ) n 0 Rc (Rd : ℝ),
        B.distortion (vecGaussMeasure lam) sqEuclidDist =
          (((∑ i, lam i) + a^2*w : ℝ) : EReal) ∧
        generalPerW2 (vecGaussMeasure lam) n (B.outputMeasure (vecGaussMeasure lam)) ≤
          (((∑ i, lam i) + a^2*w - a*((∑ i, lam i)+w-P) : ℝ) : EReal) := by
  let μ := vecGaussMeasure lam
  let Q := C.outputMeasure μ
  let V := ∑ i, lam i
  let W := (n : ℝ≥0∞)⁻¹ * ∫⁻ y, energy y ∂Q
  have hV : 0 ≤ V := Finset.sum_nonneg fun i _ => (hlam i).le
  rw [gauss_zero_distortion hlam hn hRc] at hd
  change ((ENNReal.ofReal V + W : ℝ≥0∞) : EReal) ≤ _ at hd
  have hW : W ≠ ⊤ := ne_top_of_le_ne_top
    ((not_congr EReal.coe_ennreal_eq_top_iff).mp (hd.trans_lt (EReal.coe_lt_top _)).ne) le_add_self
  let w := W.toReal
  have hw : 0 ≤ w := ENNReal.toReal_nonneg
  have hQ : W = ENNReal.ofReal w := (ENNReal.ofReal_toReal hW).symm
  rw [hQ, ← ENNReal.ofReal_add hV hw,EReal.coe_ennreal_ofReal,max_eq_left (add_nonneg hV hw)] at hd
  refine ⟨w,hw,EReal.coe_le_coe_iff.mp hd, ?_⟩
  intro a ha
  obtain ⟨B,hB⟩ := scale_code μ C a
  refine ⟨B,?_,?_⟩
  · rw [gauss_zero_distortion hlam hn hRc]
    change (ENNReal.ofReal V + (n : ℝ≥0∞)⁻¹ * ∫⁻ y, energy y ∂B.outputMeasure μ).toEReal = _
    rw [hB,lintegral_map energy_meas (by fun_prop)]
    simp_rw [energy_scale]
    rw [lintegral_const_mul _ energy_meas, mul_left_comm, show (n : ℝ≥0∞)⁻¹ *
        (∫⁻ y, energy y ∂C.outputMeasure μ) = ENNReal.ofReal w from hQ,
      ← ENNReal.ofReal_mul (sq_nonneg a), ← ENNReal.ofReal_add hV (by positivity),
      EReal.coe_ennreal_ofReal,max_eq_left (by positivity)]
  · change generalPerW2 μ n (B.outputMeasure μ) ≤ _
    rw [hB]
    exact scale_perception hlam hn Q ha hw hQ hp


private lemma choose_scale {V E P w : ℝ} (hEP : E ≤ P) (_hEV : E ≤ V) (hw : 0 ≤ w) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 2 ∧
      a^2*w ≤ (max (Real.sqrt (V-E)-Real.sqrt (P-E)) 0)^2 ∧
      V + a^2*w - a*(V+w-E) ≤ P := by
  by_cases hv : V ≤ P
  · exact ⟨0, le_rfl, by norm_num, by simp, by simpa using hv⟩
  let x := Real.sqrt (V-E)
  let y := Real.sqrt (P-E)
  have hx : x^2 = V-E := Real.sq_sqrt (by linarith)
  have hy : y^2 = P-E := Real.sq_sqrt (by linarith)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hxy : y < x := by nlinarith
  let b := x-y
  have hb : 0 < b := sub_pos.mpr hxy
  let a := 2*x*b/(x^2+w)
  have hpos : 0 < x^2+w := by nlinarith
  have ha : 0 ≤ a := by unfold a; positivity
  have heq : a*(x^2+w) = 2*x*b := div_mul_cancel₀ _ hpos.ne'
  have hal : a ≤ 2 := by
    apply (div_le_iff₀ hpos).mpr
    unfold b
    nlinarith
  have h1 : a^2*w ≤ b^2 := by
    nlinarith [sq_nonneg (a*x-b),congrArg (fun t => a*t) heq]
  refine ⟨a,ha,hal,?_,?_⟩
  · rw [max_eq_left (show 0 ≤ x-y from hb.le)]
    exact h1
  · have h2 : a*(V+w-E) = 2*x*b := by rw [← heq]; congr 1; linarith
    rw [h2]
    unfold b at *
    nlinarith


private lemma scale_converse {V E P D : ℝ} (hEP : E ≤ P) (hEV : E ≤ V) (hD : V ≤ D)
    (h : ∀ a : ℝ, 1 ≤ a → E ≤ V + (a^2-a)*(D-V) - a*(V-P)) :
    V + (max (Real.sqrt (V-E)-Real.sqrt (P-E)) 0)^2 ≤ D := by
  let x := Real.sqrt (V-E)
  let y := Real.sqrt (P-E)
  have hx : x^2 = V-E := Real.sq_sqrt (by linarith)
  have hy : y^2 = P-E := Real.sq_sqrt (by linarith)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  change V + (max (x-y) 0)^2 ≤ D
  by_cases hxy : x ≤ y
  · simpa [max_eq_right (sub_nonpos.mpr hxy)] using hD
  rw [max_eq_left (by linarith : 0 ≤ x-y)]
  by_contra! hlt
  let w := Real.sqrt (D-V)
  have hw : w^2 = D-V := Real.sq_sqrt (by linarith)
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hwxy : w < x-y := by nlinarith
  by_cases hw' : w = 0
  · have hd : D-V = 0 := by rw [← hw,hw']; ring
    have hv : 0 < V-P := by nlinarith
    have h1 := h (1+(V-E)/(V-P)) (by exact le_add_of_nonneg_right (div_nonneg (by linarith) hv.le))
    rw [hd, mul_zero,add_mul,div_mul_cancel₀ _ hv.ne'] at h1
    linarith
  have hwpos : 0 < w := lt_of_le_of_ne hw0 (Ne.symm hw')
  let a := x/w
  have ha : 1 ≤ a := (one_le_div hwpos).mpr (by linarith)
  have haw : a*w = x := div_mul_cancel₀ _ hwpos.ne'
  have h1 := h a ha
  rw [← hw,sub_mul,← mul_pow,haw,show a*w^2 = x*w by rw [sq w,← mul_assoc,haw]] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hw0
  have heq : V-P = x^2-y^2 := by linarith
  rw [heq] at h2
  have hxpos : 0 < x := by linarith
  have hneg : 0 < x*((x-w)^2-y^2) := mul_pos hxpos (by nlinarith)
  nlinarith [congrArg (fun t => t*(x^2-y^2)) haw, congrArg (fun t => w*t) hx]


private theorem gauss_zero_upper {d : ℕ} {Rc Rd P E : ℝ}
    {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i) (hRc : 0 ≤ Rc)
    (hEP : E ≤ P) (hEV : E ≤ ∑ i, lam i)
    (hex : ∃ D : ℝ, GeneralAchievable (vecGaussMeasure lam) sqEuclidDist
      (generalPerW2 (vecGaussMeasure lam)) 0 Rc (Rd : ℝ) D E) :
    GeneralAchievable (vecGaussMeasure lam) sqEuclidDist
      (generalPerW2 (vecGaussMeasure lam)) 0 Rc (Rd : ℝ)
      ((∑ i, lam i) + (max (Real.sqrt ((∑ i, lam i)-E)-Real.sqrt (P-E)) 0)^2) P := by
  obtain ⟨D,C,hD,hP⟩ := hex
  let μ := vecGaussMeasure lam
  let V := ∑ i, lam i
  unfold GeneralAchievable
  apply diagonal_codes (A := fun n => GeneralCode (Fin d → ℝ) (n+1) 0 Rc (Rd : ℝ))
    (D := fun n B => B.distortion μ sqEuclidDist)
    (P := fun n B => generalPerW2 μ (n+1) (B.outputMeasure μ))
  · exact fun n => ⟨C n⟩
  intro ε hε
  filter_upwards [eventually_le_of_limsup_le (show (0 : ℝ) < 1 by norm_num) hD,
    eventually_le_of_limsup_le (show 0 < ε/4 by positivity) hP] with n hn hp
  obtain ⟨w,hw,_,hs⟩ := rescale_zero hlam (Nat.succ_pos n) hRc (C n) hn
    (hp.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith : E+ε/4 < E+ε/2)))
  obtain ⟨a,ha,ha2,h1,h2⟩ := choose_scale hEP hEV hw
  obtain ⟨B,hB,hBp⟩ := hs a ha
  refine ⟨B, hB.le.trans (EReal.coe_le_coe_iff.mpr (add_le_add le_rfl h1)),
    hBp.trans (EReal.coe_le_coe_iff.mpr ?_)⟩
  nlinarith [mul_le_mul_of_nonneg_right ha2 hε.le]


private theorem gauss_zero_lower {d : ℕ} {Rc Rd D P : ℝ}
    {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i) (hRc : 0 ≤ Rc) (hRd : 0 ≤ Rd)
    (hRD : CitedShannonRDGauss lam (0+Rc+Rd)) (hEV : gaussDR lam (0+Rc+Rd) ≤ ∑ i, lam i)
    (h : GeneralAchievable (vecGaussMeasure lam) sqEuclidDist
      (generalPerW2 (vecGaussMeasure lam)) 0 Rc (Rd : ℝ) D P) :
    (∑ i, lam i) + (max (Real.sqrt ((∑ i, lam i)-gaussDR lam (0+Rc+Rd))-
      Real.sqrt (P-gaussDR lam (0+Rc+Rd))) 0)^2 ≤ D := by
  have hEP := gauss_w2_perception_floor le_rfl hRc hRd hRD h
  let V := ∑ i, lam i
  let μ := vecGaussMeasure lam
  obtain ⟨C,hD,hP⟩ := h
  have hex : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∃ w : ℝ, 0 ≤ w ∧ V + w ≤ D + ε ∧ ∀ a : ℝ, 0 ≤ a →
        ∃ B : GeneralCode (Fin d → ℝ) (n+1) 0 Rc (Rd : ℝ),
          B.distortion μ sqEuclidDist = ((V + a^2*w : ℝ) : EReal) ∧
          generalPerW2 μ (n+1) (B.outputMeasure μ) ≤
            ((V + a^2*w - a*(V+w-(P+ε)) : ℝ) : EReal) := by
    intro ε he
    filter_upwards [eventually_le_of_limsup_le he hD,
      eventually_le_of_limsup_le (half_pos he) hP] with n hn hp
    exact rescale_zero hlam (Nat.succ_pos n) hRc (C n) hn
      (hp.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith : P+ε/2 < P+ε)))
  have hVD : V ≤ D := by
    apply le_of_forall_pos_le_add
    intro ε he
    obtain ⟨n,w,hw,hw',_⟩ := (hex ε he).exists
    exact le_trans (le_add_of_nonneg_right hw) hw'
  apply scale_converse hEP hEV hVD
  intro a ha
  have ha0 : 0 ≤ a := by linarith
  have ha2 : 0 ≤ a^2-a := by nlinarith
  apply le_of_forall_pos_le_add
  intro ε he
  let δ := ε / (a^2+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδeq : δ * (a^2+1) = ε := div_mul_cancel₀ _ (by positivity)
  let Bnd := V + (a^2-a)*(D-V) - a*(V-P) + ε
  let M := V + a^2*(D+δ-V)
  have hev : ∀ᶠ n in atTop, ∃ B : GeneralCode (Fin d → ℝ) (n+1) 0 Rc (Rd : ℝ),
      B.distortion μ sqEuclidDist ≤ (M : EReal) ∧
      generalPerW2 μ (n+1) (B.outputMeasure μ) ≤ (Bnd : EReal) := by
    filter_upwards [hex δ hδ] with n hn
    obtain ⟨w,_,hw,hs⟩ := hn
    obtain ⟨B,hB,hBp⟩ := hs a ha0
    refine ⟨B,hB.le.trans (EReal.coe_le_coe_iff.mpr ?_),hBp.trans (EReal.coe_le_coe_iff.mpr ?_)⟩
    · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
    · unfold Bnd
      linarith [mul_le_mul_of_nonneg_left (show w ≤ D+δ-V by linarith) ha2]
  obtain ⟨N,hN⟩ := eventually_atTop.mp hev
  let B := fun n => if hn : N ≤ n then (hN n hn).choose else C n
  apply gauss_w2_perception_floor (D := M) le_rfl hRc hRd hRD
  refine ⟨B,limsup_le_of_eventually_le ?_,limsup_le_of_eventually_le ?_⟩
  · filter_upwards [eventually_ge_atTop N] with n hn
    simpa only [B,dite_eq_left hn] using (hN n hn).choose_spec.1
  · filter_upwards [eventually_ge_atTop N] with n hn
    simpa only [B,dite_eq_left hn] using (hN n hn).choose_spec.2


/-- The exact vector W₂ distortion at zero communication rate on the
feasible range. The only coding input is ordinary Shannon rate-distortion. -/
theorem gauss_w2_zero_communication {d : ℕ} {Rc Rd P : ℝ}
    {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i) (hRc : 0 ≤ Rc) (hRd : 0 ≤ Rd)
    (hRD : ∀ S, 0 ≤ S → S ≤ Rc+Rd → CitedShannonRDGauss lam S)
    (hEP : gaussDR lam (Rc+Rd) ≤ P) :
    generalDStar (vecGaussMeasure lam) sqEuclidDist
      (generalPerW2 (vecGaussMeasure lam)) 0 Rc (Rd : ℝ) P =
    (((∑ i, lam i) + (max (Real.sqrt ((∑ i, lam i)-gaussDR lam (Rc+Rd))-
      Real.sqrt (P-gaussDR lam (Rc+Rd))) 0)^2 : ℝ) : EReal) := by
  have hT := add_nonneg hRc hRd
  have hEV : gaussDR lam (Rc+Rd) ≤ ∑ i, lam i := by
    obtain ⟨u,hu,_,heq⟩ := gaussDR_attained hlam hT
    rw [← heq]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := rpow_neg_two_anti (hu i)
    simp at h
    exact mul_le_of_le_one_right (hlam i).le h
  have hRD' : CitedShannonRDGauss lam (0+Rc+Rd) := by
    simpa only [zero_add] using hRD _ hT le_rfl
  have hev : gaussDR lam (0+Rc+Rd) ≤ ∑ i, lam i := by simpa only [zero_add] using hEV
  apply le_antisymm
  · have hex : ∃ D, GeneralAchievable (vecGaussMeasure lam) sqEuclidDist
        (generalPerW2 (vecGaussMeasure lam)) 0 Rc (Rd : ℝ) D (gaussDR lam (Rc+Rd)) := by
      by_cases ht : 0 < Rc+Rd
      · simpa only [zero_add] using gauss_w2_floor_attainable hlam (le_refl 0) hRc hRd
          (by simpa only [zero_add] using ht)
          (fun S hS hst => hRD S hS (by simpa only [zero_add] using hst.le))
      have hc : Rc = 0 := by linarith
      have hd : Rd = 0 := by linarith
      subst Rc Rd
      rw [zero_add]
      obtain ⟨C,hC⟩ := (hRD 0 le_rfl (by simp)).achievable
      exact ⟨_,C,hC,(limsup_le_limsup (Eventually.of_forall fun n =>
        generalPerW2_le_distortion _ (C n) le_rfl)).trans hC⟩
    exact sInf_le ⟨_,rfl,gauss_zero_upper hlam hRc hEP hEV hex⟩
  · apply le_sInf
    rintro _ ⟨D,rfl,h⟩
    apply EReal.coe_le_coe_iff.mpr
    simpa only [zero_add] using gauss_zero_lower hlam hRc hRd hRD' hev h



/-! ### Total variation via concentration of the source energy -/

private noncomputable def power {d : ℕ} (x : Fin d → ℝ) : ℝ := ∑ i, (x i)^2

private theorem power_L2 {d : ℕ} (lam : Fin d → ℝ) :
    MemLp power 2 (vecGaussMeasure lam) := by
  unfold power
  apply memLp_finsetSum
  intro i _
  have h2 : MemLp (fun x : ℝ => x^2) 2 (gaussianReal 0 (lam i).toNNReal) := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
    have h4 : MemLp id ((4 : ℕ) : ℝ≥0∞) (gaussianReal 0 (lam i).toNNReal) :=
      memLp_id_gaussianReal _
    refine (h4.integrable_norm_pow (by norm_num)).congr (Eventually.of_forall fun x => ?_)
    simp only [id_eq,Real.norm_eq_abs]
    calc
      |x|^4 = (|x|^2)^2 := by ring
      _ = _ := by rw [sq_abs]
  exact h2.comp_measurePreserving (measurePreserving_eval
    (fun j => gaussianReal 0 (lam j).toNNReal) i)


private theorem mean_power {d : ℕ} {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i) :
    (∫ x, power x ∂vecGaussMeasure lam) = ∑ i, lam i := by
  unfold power vecGaussMeasure
  have h2 : ∀ i, Integrable (fun x : ℝ => x^2) (gaussianReal 0 (lam i).toNNReal) :=
    fun i => (memLp_id_gaussianReal 2).integrable_sq
  rw [integral_finsetSum _ (fun i _ => integrable_comp_eval
    (μ := fun j => gaussianReal 0 (lam j).toNNReal) (i := i) (h2 i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_comp_eval (μ := fun j => gaussianReal 0 (lam j).toNNReal)
    (f := fun t : ℝ => t ^ 2) (measurable_id.pow_const 2).aestronglyMeasurable]
  have hvar : Var[fun t : ℝ => t; gaussianReal 0 (lam i).toNNReal] = ((lam i).toNNReal : ℝ) :=
    variance_fun_id_gaussianReal
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
  simpa [Real.coe_toNNReal _ (hlam i).le] using hvar


set_option maxHeartbeats 800000 in
private theorem shell_probability {d : ℕ} {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      1 - δ ≤ ((GeneralCode.iidMeasure (vecGaussMeasure lam) n)
        {x | (n : ℝ) * ((∑ i, lam i) - δ) ≤ ∑ t, power (x t)}).toReal := by
  let μ := vecGaussMeasure lam
  let V := ∑ i, lam i
  have hlim := tendsto_const_div_atTop_nhds_zero_nat (variance power μ / δ^2)
  filter_upwards [hlim.eventually (gt_mem_nhds hδ),eventually_gt_atTop 0] with n hsmall hn
  let M := GeneralCode.iidMeasure μ n
  have : IsProbabilityMeasure M := by unfold M GeneralCode.iidMeasure; infer_instance
  let Y := fun x : Fin n → Fin d → ℝ => ∑ t, power (x t)
  let A := {x | (n : ℝ) * (V-δ) ≤ Y x}
  have hm : MeasurableSet A := measurableSet_le measurable_const (by unfold Y power; fun_prop)
  have h2 := power_L2 lam
  have ht : ∀ t : Fin n, MemLp (fun x => power (x t)) 2 M :=
    fun t => h2.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => μ) t)
  have hy : MemLp Y 2 M := memLp_finsetSum Finset.univ fun t _ => ht t
  have he : (∫ x, Y x ∂M) = n * V := by
    unfold Y
    rw [integral_finsetSum _ (fun t _ => (ht t).integrable (by norm_num))]
    have hsingle (t : Fin n) : (∫ x, power (x t) ∂M) = V := by
      unfold M GeneralCode.iidMeasure
      rw [integral_comp_eval (μ := fun _ : Fin n => μ) (i := t)
        (f := power) h2.aestronglyMeasurable]
      exact mean_power hlam
    simp only [hsingle, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hv : variance Y M = n * variance power μ := by
    have h := variance_sum_pi (μ := fun _ : Fin n => μ) (X := fun _ => power) (fun _ => h2)
    have heq : (∑ t : Fin n, (fun x : Fin n → Fin d → ℝ => power (x t))) = Y := by
      funext x
      simp [Y,Finset.sum_apply]
    rw [heq] at h
    simpa only [M,GeneralCode.iidMeasure,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using h
  have hn' : (0 : ℝ) < n := by positivity
  have hbad : M Aᶜ ≤ ENNReal.ofReal δ := by
    refine le_trans ?_ ((meas_ge_le_variance_div_sq hy (mul_pos hn' hδ)).trans ?_)
    · apply measure_mono
      intro x hx
      change ¬ (n : ℝ) * (V-δ) ≤ Y x at hx
      change (n : ℝ)*δ ≤ |Y x - (∫ x,Y x ∂M)|
      rw [he]
      exact (show (n : ℝ)*δ ≤ -(Y x-n*V) by linarith).trans (neg_le_abs _)
    · rw [hv]
      apply ENNReal.ofReal_le_ofReal
      convert hsmall.le using 1
      field_simp
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad
  rw [ENNReal.toReal_ofReal hδ.le,prob_compl_eq_one_sub hm,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one] at hr
  change 1-δ ≤ (M A).toReal
  linarith


private lemma tv_event {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {A : Set X} (hA : MeasurableSet A) :
    (μ A).toReal - (ν A).toReal ≤ tvMeasure μ ν := by
  refine (le_abs_self _).trans (le_csSup ?_ ⟨A,hA,rfl⟩)
  refine ⟨1, ?_⟩
  rintro _ ⟨B,_,rfl⟩
  have h1 : (μ B).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ) (s := B))
  have h2 : (ν B).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := ν) (s := B))
  rw [abs_le]
  constructor <;> linarith [ENNReal.toReal_nonneg (a := μ B), ENNReal.toReal_nonneg (a := ν B)]


private theorem shell_converse {d n : ℕ} {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) (hn : 0 < n) {Rc P D δ : ℝ} (hRc : 0 ≤ Rc)
    (hP : 0 ≤ 1-P-2*δ) (hv : δ ≤ ∑ i, lam i)
    (C : GeneralCode (Fin d → ℝ) n 0 Rc ⊤)
    (hshell : 1 - δ ≤ ((GeneralCode.iidMeasure (vecGaussMeasure lam) n)
      {x | (n : ℝ) * ((∑ i, lam i) - δ) ≤ ∑ t, power (x t)}).toReal)
    (hD : C.distortion (vecGaussMeasure lam) sqEuclidDist ≤ (D : EReal))
    (hp : generalPerTV (vecGaussMeasure lam) n (C.outputMeasure (vecGaussMeasure lam)) ≤
      ((P+δ : ℝ) : EReal)) :
    (∑ i, lam i) + ((∑ i, lam i)-δ)*(1-P-2*δ) ≤ D := by
  let μ := vecGaussMeasure lam
  let M := GeneralCode.iidMeasure μ n
  let Q := C.outputMeasure μ
  let V := ∑ i,lam i
  let A := {x : Fin n → Fin d → ℝ | (n : ℝ) * (V-δ) ≤ ∑ t, power (x t)}
  have : IsProbabilityMeasure Q := C.isProbabilityMeasure_outputMeasure μ hRc
  have : IsProbabilityMeasure M := by unfold M GeneralCode.iidMeasure; infer_instance
  have hA : MeasurableSet A := measurableSet_le measurable_const (by unfold power; fun_prop)
  have hq : ENNReal.ofReal (1-P-2*δ) ≤ Q A := by
    have hv' := (tv_event M Q hA).trans (EReal.coe_le_coe_iff.mp hp)
    change 1-δ ≤ (M A).toReal at hshell
    exact ENNReal.ofReal_le_iff_le_toReal (measure_ne_top Q A) |>.mpr (by linarith)
  have he : 0 ≤ V-δ := sub_nonneg.mpr hv
  have hV : 0 ≤ V := Finset.sum_nonneg fun i _ => (hlam i).le
  have henergy : ENNReal.ofReal ((V-δ)*(1-P-2*δ)) ≤
      (n : ℝ≥0∞)⁻¹ * (∫⁻ y, (∑ t, sqEuclidDist (y t) 0) ∂Q) := by
    rw [← ENNReal.mul_le_mul_iff_right (by exact_mod_cast hn.ne' : (n : ℝ≥0∞) ≠ 0)
      (by simp), ENNReal.mul_inv_cancel_left (by exact_mod_cast hn.ne') (by simp),
      ENNReal.ofReal_mul he, ← mul_assoc]
    let c := ENNReal.ofReal ((n : ℝ)*(V-δ))
    rw [show (n : ℝ≥0∞) * ENNReal.ofReal (V-δ) = c by
      unfold c; rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]]
    refine (mul_le_mul_right hq c).trans ?_
    rw [← setLIntegral_const, ← lintegral_indicator hA]
    apply lintegral_mono
    intro y
    by_cases hy : y ∈ A
    · rw [Set.indicator_of_mem hy]
      have h : (n : ℝ) * (V-δ) ≤ ∑ t, power (y t) := hy
      refine (ENNReal.ofReal_le_ofReal h).trans ?_
      unfold power
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      simp [sqEuclidDist]
    · rw [Set.indicator_of_notMem hy]; exact bot_le
  rw [gauss_zero_distortion hlam hn hRc] at hD
  have h := (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    (add_le_add (le_refl (ENNReal.ofReal V)) henergy)).trans hD
  rw [← ENNReal.ofReal_add hV (mul_nonneg he hP),EReal.coe_ennreal_ofReal,
    max_eq_left (add_nonneg hV (mul_nonneg he hP))] at h
  exact EReal.coe_le_coe_iff.mp h


theorem zero_message_output {d n : ℕ} {Rc : ℝ} (hRc : 0 ≤ Rc)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (Q : Measure (Fin n → Fin d → ℝ)) [IsProbabilityMeasure Q] :
    ∃ C : GeneralCode (Fin d → ℝ) n 0 Rc ⊤, C.outputMeasure μ = Q := by
  let C : GeneralCode (Fin d → ℝ) n 0 Rc ⊤ :=
    { M := 1
      hM_pos := Nat.zero_lt_one
      hM_le := floorPow2_pos n le_rfl
      enc := fun _ _ => pointDist 0
      hEncMeas := fun _ _ => measurable_const
      dec := fun _ => Q
      hDecProb := fun _ => inferInstance
      hRd := fun _ h => absurd h (by simp) }
  refine ⟨C, ?_⟩
  have h := C.sum_msgSeedProb μ hRc
  unfold GeneralCode.outputMeasure
  change (∑ i, ∑ k, C.msgSeedProb μ i k • Q) = Q
  simp_rw [← Finset.sum_smul, h, one_smul]


private theorem tv_mixture {d n : ℕ} {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) (hn : 0 < n) {Rc P : ℝ} (hRc : 0 ≤ Rc)
    (hP : 0 ≤ P) (hP1 : P ≤ 1) :
    ∃ C : GeneralCode (Fin d → ℝ) n 0 Rc ⊤,
      C.distortion (vecGaussMeasure lam) sqEuclidDist =
        (((2-P)*(∑ i, lam i) : ℝ) : EReal) ∧
      generalPerTV (vecGaussMeasure lam) n (C.outputMeasure (vecGaussMeasure lam)) ≤
        (P : EReal) := by
  let μ := vecGaussMeasure lam
  let M := GeneralCode.iidMeasure μ n
  let Q := ENNReal.ofReal (1-P) • M + ENNReal.ofReal P • (Measure.dirac 0 : Measure (Fin n → Fin d → ℝ))
  let V := ∑ i,lam i
  have hV : 0 ≤ V := Finset.sum_nonneg fun i _ => (hlam i).le
  have hp : 0 ≤ 1-P := sub_nonneg.mpr hP1
  have : IsProbabilityMeasure M := by unfold M GeneralCode.iidMeasure; infer_instance
  have : IsProbabilityMeasure Q := by
    constructor
    simp [Q,smul_apply,← ENNReal.ofReal_add hp hP]
  obtain ⟨C,hC⟩ := zero_message_output hRc μ Q
  refine ⟨C,?_,?_⟩
  · have hm : (∫⁻ y, ∑ t, sqEuclidDist (y t) 0 ∂M) = n * ENNReal.ofReal V := by
      have h := gaussian_block_shift (n := n) hlam 0
      have hz : energy (0 : Block d n) = 0 := by simp [energy,sqEuclidDist]
      rw [hz,add_zero] at h
      exact h
    rw [gauss_zero_distortion hlam hn hRc]
    change (ENNReal.ofReal V + (n : ℝ≥0∞)⁻¹ *
      ∫⁻ y, (∑ t, sqEuclidDist (y t) 0) ∂C.outputMeasure μ).toEReal = _
    rw [hC]
    unfold Q
    rw [lintegral_add_measure,lintegral_smul_measure,lintegral_smul_measure,hm,lintegral_dirac]
    simp only [Pi.zero_apply,show sqEuclidDist (0 : Fin d → ℝ) 0 = 0 by simp [sqEuclidDist],
      Finset.sum_const_zero,smul_eq_mul,mul_zero,add_zero]
    rw [mul_left_comm, ← mul_assoc (n : ℝ≥0∞)⁻¹ (n : ℝ≥0∞), ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (by simp),
      one_mul,← ENNReal.ofReal_mul hp,← ENNReal.ofReal_add hV (mul_nonneg hp hV),
      EReal.coe_ennreal_ofReal,max_eq_left (add_nonneg hV (mul_nonneg hp hV))]
    apply EReal.coe_eq_coe_iff.mpr
    change V + (1-P)*V = (2-P)*V
    ring
  · have h0 : tvMeasure M M ≤ 0 := by
      unfold tvMeasure
      refine csSup_le ⟨0,∅,MeasurableSet.empty,by simp⟩ ?_
      rintro _ ⟨A,_,rfl⟩
      simp
    apply EReal.coe_le_coe_iff.mpr
    change tvMeasure M (C.outputMeasure μ) ≤ P
    rw [hC]
    exact (tvMeasure_mix_le M M (Measure.dirac 0) hP hP1).trans
      (by linarith [mul_nonpos_of_nonneg_of_nonpos hp h0])


/-- The exact zero-message TV tradeoff, with an unrestricted private
decoder. No channel synthesis or overlap premise is required. -/
theorem gauss_tv_zero_communication {d : ℕ} {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) {Rc P : ℝ} (hRc : 0 ≤ Rc) (hP : 0 ≤ P) :
    generalDStar (vecGaussMeasure lam) sqEuclidDist
      (generalPerTV (vecGaussMeasure lam)) 0 Rc ⊤ P =
      (((2-min P 1)*(∑ i, lam i) : ℝ) : EReal) := by
  let V := ∑ i,lam i
  let p := min P 1
  have hV : 0 ≤ V := Finset.sum_nonneg fun i _ => (hlam i).le
  have hp : 0 ≤ p := le_min hP (by norm_num)
  have hp1 : p ≤ 1 := min_le_right _ _
  apply le_antisymm
  · choose C hD hper using fun n => tv_mixture hlam (Nat.succ_pos n) hRc hp hp1
    refine sInf_le ⟨_, rfl, C,limsup_le_of_eventually_le ?_,limsup_le_of_eventually_le ?_⟩
    · exact Eventually.of_forall fun n => (hD n).le
    · exact Eventually.of_forall fun n => (hper n).trans (EReal.coe_le_coe_iff.mpr (min_le_left _ _))
  · apply le_sInf
    rintro _ ⟨D,rfl,C,hD,hper⟩
    apply EReal.coe_le_coe_iff.mpr
    have hVD : V ≤ D := by
      apply le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨n,hn⟩ := (eventually_le_of_limsup_le hε hD).exists
      rw [gauss_zero_distortion hlam (Nat.succ_pos _) hRc] at hn
      have h := (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
        (show ENNReal.ofReal V ≤ _ from le_self_add)).trans hn
      rw [EReal.coe_ennreal_ofReal,max_eq_left hV] at h
      exact EReal.coe_le_coe_iff.mp h
    change (2-p)*V ≤ D
    by_cases hv : V = 0
    · rw [hv] at hVD ⊢; simpa using hVD
    by_cases hp' : 1 ≤ P
    · rw [show p = 1 from min_eq_right hp']; linarith
    rw [show p = P from min_eq_left (le_of_not_ge hp')]
    apply le_of_forall_pos_le_add
    intro ε he
    let δ := min V (min ((1-P)/2) (ε/(2*V+2)))
    have hδ : 0 < δ := lt_min (lt_of_le_of_ne hV (Ne.symm hv))
      (lt_min (by linarith) (div_pos he (by linarith)))
    have hdV : δ ≤ V := min_le_left _ _
    have hdp : δ ≤ (1-P)/2 := (min_le_right _ _).trans (min_le_left _ _)
    have hde : δ * (2*V+2) ≤ ε := (le_div_iff₀ (by linarith)).mp
      ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨n,hd,hp'',hs⟩ := ((eventually_le_of_limsup_le hδ hD).and
      ((eventually_le_of_limsup_le hδ hper).and
       ((tendsto_add_atTop_nat 1).eventually (shell_probability hlam hδ)))).exists
    have lower := shell_converse hlam (Nat.succ_pos n) hRc (by linarith : 0 ≤ 1-P-2*δ)
      hdV (C n) hs hd hp''
    change V + (V-δ)*(1-P-2*δ) ≤ D+δ at lower
    nlinarith [mul_nonneg hδ.le hP]


/-- The exact perfect-realism synthesis premise at zero communication rate. -/
theorem gauss_perf_realism_zero {d : ℕ} {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) {Rc : ℝ} (hRc : 0 ≤ Rc) :
    GaussPerfRealismCode lam 0 Rc := by
  obtain ⟨p,hr,_,hrsum,_,heq⟩ := gaussDPerf_attained hlam (le_refl 0) hRc
  have hzero : ∀ i, p.1 i = 0 := by
    intro i
    exact le_antisymm ((Finset.single_le_sum (f := p.1)
      (fun j _ => hr j) (Finset.mem_univ i)).trans hrsum) (hr i)
  have hval : gaussDPerf lam 0 Rc = 2 * ∑ i, lam i := by
    rw [← heq]
    simp [gaussDPerfObj,hzero,Finset.mul_sum]
  choose C hD hP using fun n => tv_mixture hlam (Nat.succ_pos n) hRc (le_refl 0) (by norm_num)
  constructor
  rw [hval]
  refine ⟨C,limsup_le_of_eventually_le ?_,limsup_le_of_eventually_le ?_⟩
  · exact Eventually.of_forall fun n => by simpa using (hD n).le
  · exact Eventually.of_forall hP

end InfoTheory.PaperProofs.RdpLimitedCommonRandomness
