import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.GammaBetaRatio
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.GramSchmidtGeometry

open MeasureTheory ProbabilityTheory InnerProductSpace Submodule Module Set

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The squared norm of the next QR residual has the corresponding chi-square law
    for every fixed preceding independent column family. -/
theorem real_qr_last_residual_law {n : ℕ} (hn : n < finrank ℝ E)
    (f : Fin n → E) (hf : LinearIndependent ℝ f) :
    (stdGaussian E).map (fun x => ‖gramSchmidt ℝ (Fin.snoc f x) (Fin.last n)‖ ^ 2) =
      gammaMeasure (((finrank ℝ E - n : ℕ) : ℝ) / 2) (1 / 2) := by
  let V := span ℝ (range f)
  have hs (x : E) : Fin.snoc f x '' Iio (Fin.last n) = range f := by
    ext y
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hi' : (i : ℕ) < n := hi
      let j : Fin n := ⟨i, hi'⟩
      have he : j.castSucc = i := Fin.ext rfl
      exact ⟨j, by rw [← he, Fin.snoc_castSucc]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.castSucc, by simp, by simp⟩
  have hV : finrank ℝ V = n := by
    change Set.finrank ℝ (range f) = n
    simpa using (linearIndependent_iff_card_eq_finrank_span.mp hf).symm
  have hC : finrank ℝ Vᗮ = finrank ℝ E - n := by
    have H := V.finrank_add_finrank_orthogonal
    omega
  have hre : ∀ x, ‖gramSchmidt ℝ (Fin.snoc f x) (Fin.last n)‖ ^ 2 =
      ‖Vᗮ.orthogonalProjectionOnto x‖ ^ 2 := by
    intro x
    rw [gramSchmidt_eq_starProjection_orthogonal, hs, Fin.snoc_last]
    rfl
  simp_rw [hre]
  have hC' : 1 ≤ finrank ℝ Vᗮ := by omega
  rw [stdGaussian_map_projection_energy Vᗮ hC', hC]

/-- The first `n` residuals are unaffected by extending a sequence by one column. -/
theorem gramSchmidt_snoc_castSucc {n : ℕ} {𝕜 F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (f : Fin n → F) (x : F) (j : Fin n) :
    gramSchmidt 𝕜 (Fin.snoc f x) j.castSucc = gramSchmidt 𝕜 f j := by
  have hs : Fin.snoc f x '' Iio j.castSucc = f '' Iio j := by
    ext y
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hi' : (i : ℕ) < j := hi
      let k : Fin n := ⟨i, hi'.trans j.isLt⟩
      have he : k.castSucc = i := Fin.ext rfl
      exact ⟨k, hi', by rw [← he, Fin.snoc_castSucc]⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i.castSucc, hi, by simp⟩
  rw [gramSchmidt_eq_starProjection_orthogonal, gramSchmidt_eq_starProjection_orthogonal,
    Fin.snoc_castSucc, hs]

/-- Splitting off the last coordinate of a product measure preserves the product law. -/
private theorem measurePreserving_fin_snoc {n : ℕ} {F : Type*} [MeasurableSpace F]
    (μ : Fin (n + 1) → Measure F) [∀ i, SigmaFinite (μ i)] :
    MeasurePreserving (fun q : (Fin n → F) × F => Fin.snoc q.1 q.2)
      ((Measure.pi (fun i => μ (Fin.castSucc i))).prod (μ (Fin.last n))) (Measure.pi μ) := by
  have h := ((measurePreserving_piFinSuccAbove μ (Fin.last n)).symm).comp Measure.measurePreserving_swap
  simpa [Fin.succAbove_last, Function.comp_def, Prod.swap, MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv, Fin.insertNth_last] using h

/-- Independent QR energy laws follow when adding a column to any full-rank family
    gives a residual energy law depending only on its dimension. -/
theorem qr_scaled_residuals_product_law {𝕜 : Type*} [RCLike 𝕜]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [FiniteDimensional 𝕜 F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology 𝕜] [SecondCountableTopology F]
    (κ : Measure F) [IsProbabilityMeasure κ] (scale : ℝ)
    (law : ℕ → Measure ℝ)
    (hprob : ∀ j < finrank 𝕜 F, IsProbabilityMeasure (law j))
    (hsupp : ∀ j < finrank 𝕜 F, law j (Iic 0) = 0)
    (hfiber : ∀ {r}, r < finrank 𝕜 F → ∀ f : Fin r → F, LinearIndependent 𝕜 f →
      κ.map (fun x => scale * ‖gramSchmidt 𝕜 (Fin.snoc f x) (Fin.last r)‖ ^ 2) = law r)
    {n : ℕ} (hn : n ≤ finrank 𝕜 F) :
    (Measure.pi (fun _ : Fin n => κ)).map
      (fun f j => scale * ‖gramSchmidt 𝕜 f j‖ ^ 2) =
      Measure.pi (fun j : Fin n => law j.val) := by
  classical
  let D := finrank 𝕜 F
  let ν (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi (fun j => law j.val)
  let μ (n : ℕ) : Measure (Fin n → F) := Measure.pi (fun _ => κ)
  let G (n : ℕ) (f : Fin n → F) (j : Fin n) := scale * ‖gramSchmidt 𝕜 f j‖ ^ 2
  have hG (n : ℕ) : Measurable (G n) :=
    Measurable.of_eval (fun j => measurable_const.mul ((measurable_gramSchmidt_fin j).norm.pow_const 2))
  change (μ n).map (G n) = ν n
  induction n with
  | zero =>
    have : IsProbabilityMeasure ((μ 0).map (G 0)) :=
      (Measure.isProbabilityMeasure_map_iff (hG 0).aemeasurable).2 inferInstance
    haveI (i : Fin 0) : SigmaFinite (law i.val) := Fin.elim0 i
    symm
    apply Measure.pi_eq
    intro s hs
    have hempty : (Set.univ.pi s : Set (Fin 0 → ℝ)) = Set.univ := by
      ext
      simp
    simp [hempty]
  | succ n ih =>
    have hD : n < D := hn
    haveI hprobN (j : Fin (n + 1)) : IsProbabilityMeasure (law j.val) := hprob j (j.isLt.trans_le hn)
    haveI hprobNm (j : Fin n) : IsProbabilityMeasure (law j.val) := hprob j (j.isLt.trans hD)
    haveI hprobLast : IsProbabilityMeasure (law n) := hprob n hD
    have ih' : (μ n).map (G n) = ν n := ih (Nat.le_of_succ_le hn)
    have hpos : ∀ᵐ w ∂ν n, ∀ j : Fin n, 0 < w j := by
      rw [ae_all_iff]
      intro j
      have heval := (measurePreserving_eval (fun i : Fin n => law i.val) j).map_eq
      have hzero : law j.val (Iic 0) = 0 := hsupp j (j.isLt.trans hD)
      change ∀ᵐ w ∂ν n, 0 < Function.eval j w
      have hp : ∀ᵐ x ∂(ν n).map (Function.eval j), 0 < x := by
        rw [heval, ae_iff]
        simp only [not_lt]
        exact hzero
      exact ae_of_ae_map (measurable_pi_apply j).aemeasurable hp
    let L (q : (Fin n → F) × F) := G (n + 1) (Fin.snoc q.1 q.2) (Fin.last n)
    have hin := measurePreserving_fin_snoc (fun _ : Fin (n + 1) => κ)
    have hout := measurePreserving_fin_snoc (fun i : Fin (n + 1) => law i.val)
    have hL : Measurable L := (measurable_pi_apply (Fin.last n)).comp ((hG (n+1)).comp hin.measurable)
    have hlast : ∀ᵐ f ∂μ n, (κ).map (fun x => L (f, x)) = law n := by
      rw [← ih'] at hpos
      filter_upwards [ae_of_ae_map (hG n).aemeasurable hpos] with f hf
      have hne (j : Fin n) : gramSchmidt 𝕜 f j ≠ 0 := by
        intro hz
        simpa [G, hz] using hf j
      have hli : LinearIndependent 𝕜 (gramSchmidt 𝕜 f) :=
        linearIndependent_of_ne_zero_of_inner_eq_zero hne (gramSchmidt_pairwise_orthogonal 𝕜 f)
      have hfli : LinearIndependent 𝕜 f := by
        apply linearIndependent_iff_card_eq_finrank_span.mpr
        change Fintype.card (Fin n) = Module.finrank 𝕜 (span 𝕜 (range f))
        rw [← span_gramSchmidt 𝕜]
        exact linearIndependent_iff_card_eq_finrank_span.mp hli
      exact hfiber hD f hfli
    have hprod := map_prod_of_ae_fiber_law (μ n) (κ) (law n) (hG n) hL hlast
    rw [ih'] at hprod
    have hout' : ((ν n).prod (law n)).map (fun q => Fin.snoc q.1 q.2) = ν (n + 1) :=
      hout.map_eq
    calc
      _ = ((μ n).prod (κ)).map (G (n + 1) ∘ fun q => Fin.snoc q.1 q.2) := by
        rw [← Measure.map_map (hG (n + 1)) hin.measurable, hin.map_eq]
      _ = ((μ n).prod (κ)).map ((fun q => Fin.snoc q.1 q.2) ∘
          fun q => (G n q.1, L q)) := by
        congr 1
        funext z j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp [L]
        · simp [G, gramSchmidt_snoc_castSucc]
      _ = _ := by
        have hm : Measurable (fun q : (Fin n → F) × F => (G n q.1, L q)) :=
          (hG n).comp measurable_fst |>.prodMk hL
        rw [← Measure.map_map hout.measurable hm, hprod, hout']

/-- Real QR residuals squared, in column order, are independent chi-square variables. -/
theorem real_qr_residuals_product_law {n : ℕ} (hn : n ≤ finrank ℝ E) :
    (Measure.pi (fun _ : Fin n => stdGaussian E)).map
      (fun f j => ‖gramSchmidt ℝ f j‖ ^ 2) =
      Measure.pi (fun j : Fin n => gammaMeasure (((finrank ℝ E - j.val : ℕ) : ℝ) / 2) (1 / 2)) := by
  let law (j : ℕ) := gammaMeasure (((finrank ℝ E - j : ℕ) : ℝ) / 2) (1 / 2)
  have hprob (j : ℕ) (hj : j < finrank ℝ E) : IsProbabilityMeasure (law j) := by
    apply isProbabilityMeasure_gammaMeasure _ (by norm_num)
    change 0 < (((finrank ℝ E - j : ℕ) : ℝ) / 2)
    have hpos := Nat.sub_pos_of_lt hj
    positivity
  have hpos (j : ℕ) (_ : j < finrank ℝ E) : law j (Iic 0) = 0 := by
    dsimp [law]
    rw [gammaMeasure, withDensity_apply _ measurableSet_Iic,
      Measure.restrict_congr_set Iio_ae_eq_Iic.symm, lintegral_gammaPDF_of_nonpos le_rfl]
  have hfiber {r : ℕ} (hr : r < finrank ℝ E) (f : Fin r → E) (hf : LinearIndependent ℝ f) :
      (stdGaussian E).map (fun x => (1 : ℝ) * ‖gramSchmidt ℝ (Fin.snoc f x) (Fin.last r)‖ ^ 2) =
        law r := by
    simpa only [one_mul] using real_qr_last_residual_law hr f hf
  simpa only [one_mul] using
    qr_scaled_residuals_product_law (stdGaussian E) 1 law hprob hpos hfiber hn

/-- The squared real Gaussian determinant is distributed as the product of the independent
chi-square variables with one through `d` degrees of freedom. -/
theorem real_gaussian_det_sq_law {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) :
    (Measure.pi (fun _ : Fin d => stdGaussian E)).map (fun f => (b.toBasis.det f) ^ 2) =
      (Measure.pi (fun j : Fin d => gammaMeasure (((j.val + 1 : ℕ) : ℝ) / 2) (1 / 2))).map
        (fun w => ∏ j : Fin d, w j) := by
  classical
  let μ : Measure (Fin d → E) := Measure.pi (fun _ => stdGaussian E)
  let reg (j : Fin d) := gammaMeasure (((j.val + 1 : ℕ) : ℝ) / 2) (1 / 2)
  let rev := (Fin.revPerm : Equiv.Perm (Fin d))
  let reindex := MeasurableEquiv.piCongrLeft (fun _ : Fin d => ℝ) rev
  let g (w : Fin d → ℝ) := ∏ j, w j
  let G (f : Fin d → E) (j : Fin d) := ‖gramSchmidt ℝ f j‖ ^ 2
  have hdim : finrank ℝ E = d := by simpa using Module.finrank_eq_card_basis b.toBasis
  have hG : Measurable G := Measurable.of_eval (fun j => (measurable_gramSchmidt_fin j).norm.pow_const 2)
  have hg : Measurable g := by fun_prop
  have hdet : (fun f : Fin d → E => (b.toBasis.det f) ^ 2) = g ∘ G := by
    funext f
    have hnorm := norm_det_eq_prod_gramSchmidt b f
    rw [Real.norm_eq_abs] at hnorm
    change (b.toBasis.det f) ^ 2 = ∏ j, ‖gramSchmidt ℝ f j‖ ^ 2
    rw [← sq_abs, hnorm, Finset.prod_pow]
  haveI (j : Fin d) : IsProbabilityMeasure (reg j) := isProbabilityMeasure_gammaMeasure
    (by change 0 < (((j.val + 1 : ℕ) : ℝ) / 2); positivity) (by norm_num)
  have hLaw := real_qr_residuals_product_law (E := E) (le_of_eq hdim.symm)
  rw [hdim] at hLaw
  have hreg (j : Fin d) : reg (rev j) = gammaMeasure (((d - j.val : ℕ) : ℝ) / 2) (1 / 2) := by
    have H : (rev j).val + 1 = d - j.val := by dsimp [rev, Fin.revPerm, Fin.rev]; omega
    dsimp only [reg]
    rw [H]
  have hgr : g ∘ reindex = g := by
    funext w
    have H := Equiv.prod_comp rev (fun j => reindex w j)
    simpa only [g, Function.comp_def, reindex, MeasurableEquiv.piCongrLeft_apply_apply] using H.symm
  have hLaw' : μ.map G = Measure.pi (fun j => reg (rev j)) := by
    simpa only [hreg] using hLaw
  have hreindex : (Measure.pi (fun j => reg (rev j))).map reindex = Measure.pi reg :=
    Measure.pi_map_piCongrLeft rev reg
  change μ.map (fun f => (b.toBasis.det f) ^ 2) = (Measure.pi reg).map g
  calc
    _ = (μ.map G).map g := by rw [hdet, Measure.map_map hg hG]
    _ = _ := by rw [hLaw', ← hreindex, Measure.map_map hg reindex.measurable, hgr]

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
