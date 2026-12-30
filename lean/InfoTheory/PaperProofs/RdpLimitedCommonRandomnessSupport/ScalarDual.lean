import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.TiltedGaussian

/-!
# A finite Gaussian list bound and a dual converse for scalar W₂

A single quadratic exponential test produces an integrable lower envelope
for every codeword cost in a finite list. Combining three such envelopes
at different rates handles both levels of the decoder randomness.
-/

open scoped BigOperators ENNReal NNReal
open InfoTheory InfoTheory.Bridge MeasureTheory ProbabilityTheory Filter Topology
namespace InfoTheory.PaperProofs.RdpLimitedCommonRandomness.ScalarDual
open Classical

abbrev Word (n : ℕ) := Fin n → Fin 1 → ℝ
noncomputable def law (v : ℝ) (n : ℕ) :=
  GeneralCode.iidMeasure (vecGaussMeasure (fun _ : Fin 1 => v)) n

instance (v : ℝ) (n : ℕ) : IsProbabilityMeasure (law v n) := by
  unfold law GeneralCode.iidMeasure; infer_instance

noncomputable def normSq {n : ℕ} (x : Word n) : ℝ := ∑ t, (x t 0)^2

noncomputable def loss {n : ℕ} (x y : Word n) : ℝ := ∑ t, (x t 0 - y t 0)^2

lemma normSq_integrable {n : ℕ} {v : ℝ} (hv : 0 < v) :
    Integrable normSq (law v n) ∧ (∫ x, normSq x ∂law v n) = n*v := by
  let μ := vecGaussMeasure (fun _ : Fin 1 => v)
  have h : Integrable (fun x : Fin 1 → ℝ => (x 0)^2) μ :=
    integrable_comp_eval (μ := fun _ : Fin 1 => gaussianReal 0 v.toNNReal)
      (f := fun x : ℝ => x^2) (i := 0) (memLp_id_gaussianReal 2).integrable_sq
  have ht : ∀ t : Fin n, Integrable (fun x : Word n => (x t 0)^2) (law v n) :=
    fun t => integrable_comp_eval (μ := fun _ : Fin n => μ) (i := t) h
  refine ⟨integrable_finsetSum _ (fun i _ => ht i),?_⟩
  have he : ∀ t : Fin n, (∫ x : Word n, (x t 0)^2 ∂law v n) = v := by
    intro t
    unfold law GeneralCode.iidMeasure
    rw [integral_comp_eval (μ := fun _ : Fin n => vecGaussMeasure (fun _ : Fin 1 => v))
      (i := t) (f := fun x : Fin 1 → ℝ => (x 0)^2) h.aestronglyMeasurable]
    unfold vecGaussMeasure
    rw [integral_comp_eval (μ := fun _ : Fin 1 => gaussianReal 0 v.toNNReal)
      (i := 0) (f := fun t : ℝ => t^2) (measurable_id.pow_const 2).aestronglyMeasurable]
    have hvar : Var[fun t : ℝ => t; gaussianReal 0 v.toNNReal] = (v.toNNReal : ℝ) :=
      variance_fun_id_gaussianReal
    rw [variance_eq_integral measurable_id'.aemeasurable,integral_id_gaussianReal] at hvar
    simpa [Real.coe_toNNReal _ hv.le] using hvar
  unfold normSq
  rw [integral_finsetSum _ (fun i _ => ht i)]
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]


private lemma scalar_exp_integral {v R : ℝ} (hv : 0 < v) (y : ℝ) :
    (∫ x, Real.exp (x^2/(2*v) - (x-y)^2/(2*scalarW2F v R))
      ∂gaussianReal 0 v.toNNReal) = (2 : ℝ)^(-R) := by
  let F := scalarW2F v R
  let u := (2:ℝ)^(-R)
  have hu : 0 < u := by unfold u; positivity
  have hF : F = v*u^2 := by
    unfold F scalarW2F u
    rw [sq,← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    ring_nf
  have hf : 0 < F := by rw [hF]; positivity
  have hvn : v.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
  have hfn : F.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hf).ne'
  have hex : ∀ x : ℝ, gaussianPDFReal 0 v.toNNReal x *
      Real.exp (x^2/(2*v)-(x-y)^2/(2*F)) = u * gaussianPDFReal y F.toNNReal x := by
    intro x
    unfold gaussianPDFReal
    rw [Real.coe_toNNReal _ hv.le,Real.coe_toNNReal _ hf.le,sub_zero,
      mul_assoc,← Real.exp_add,
      show -x^2/(2*v)+(x^2/(2*v)-(x-y)^2/(2*F)) = -(x-y)^2/(2*F) by ring,
      ← mul_assoc u]
    congr 1
    rw [hF,← mul_assoc,Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi * v),Real.sqrt_sq hu.le,
      mul_inv_rev,← mul_assoc,mul_inv_cancel₀ hu.ne',one_mul]
  rw [integral_gaussianReal_eq_integral_smul hvn]
  change (∫ x, gaussianPDFReal 0 v.toNNReal x *
    Real.exp (x^2/(2*v)-(x-y)^2/(2*F))) = u
  simp_rw [hex,integral_const_mul,integral_gaussianPDFReal_eq_one y hfn,mul_one]


private lemma exp_integral {n : ℕ} {v R : ℝ} (hv : 0 < v) (y : Word n) :
    (∫ x, Real.exp (normSq x/(2*v) - loss x y/(2*scalarW2F v R))
      ∂law v n) = (2 : ℝ)^(-((n:ℝ)*R)) := by
  let μ := vecGaussMeasure (fun _ : Fin 1 => v)
  let g := fun (t : Fin n) (x : Fin 1 → ℝ) =>
    Real.exp ((x 0)^2/(2*v) - (x 0-y t 0)^2/(2*scalarW2F v R))
  have h : ∀ t, (∫ x, g t x ∂μ) = (2 : ℝ)^(-R) := by
    intro t
    unfold g μ vecGaussMeasure
    rw [integral_comp_eval (μ := fun _ : Fin 1 => gaussianReal 0 v.toNNReal)
      (i := 0) (f := fun x : ℝ => Real.exp (x^2/(2*v)-(x-y t 0)^2/(2*scalarW2F v R)))
      (by apply Measurable.aestronglyMeasurable; fun_prop)]
    exact scalar_exp_integral hv _
  simp only [normSq,loss,Finset.sum_div,← Finset.sum_sub_distrib,Real.exp_sum]
  change (∫ x, ∏ t, g t (x t) ∂Measure.pi (fun _ : Fin n => μ)) = _
  rw [integral_fintype_prod_eq_prod g]
  simp only [h,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  ring


/-- A common source test bounds every list distortion pointwise. -/
theorem list_test {n : ℕ} {I : Type*} [Fintype I]
    {v R : ℝ} (hv : 0 < v) (hI : (Fintype.card I : ℝ) ≤ 2^((n:ℝ)*R))
    (y : I → Word n) :
    ∃ g : Word n → ℝ, Integrable g (law v n) ∧
      n * scalarW2F v R ≤ (∫ x,g x ∂law v n) ∧ ∀ x i, g x ≤ loss x (y i) := by
  let F := scalarW2F v R
  have hf : 0 < F := by unfold F scalarW2F; positivity
  let A := fun i (x : Word n) => Real.exp (normSq x/(2*v)-loss x (y i)/(2*F))
  have hA : ∀ i, (∫ x, A i x ∂law v n) = (2:ℝ)^(-((n:ℝ)*R)) :=
    fun i => exp_integral hv (y i)
  have hi : ∀ i, Integrable (A i) (law v n) := by
    intro i
    exact Integrable.of_integral_ne_zero (by rw [hA]; positivity)
  let T := fun x => ∑ i,A i x
  have hT : Integrable T (law v n) := integrable_finsetSum _ fun i _ => hi i
  have ht : (∫ x,T x ∂law v n) ≤ 1 := by
    unfold T
    rw [integral_finsetSum _ (fun i _ => hi i)]
    simp only [hA,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),← div_eq_mul_inv,div_le_iff₀ (by positivity),
      one_mul]
    exact hI
  obtain ⟨hX,hx⟩ := normSq_integrable (n := n) hv
  let g := fun x => 2*F*(normSq x/(2*v)-(T x-1))
  have hg : Integrable g (law v n) :=
    ((hX.div_const _).sub (hT.sub (integrable_const _))).const_mul _
  refine ⟨g,hg,?_,?_⟩
  · unfold g
    rw [integral_const_mul,integral_sub (hX.div_const _)
      (show Integrable (fun x => T x - 1) _ from hT.sub (integrable_const _)),
      integral_sub hT (integrable_const _),integral_const,integral_div,hx,
      probReal_univ,smul_eq_mul,one_mul,show n*v/(2*v) = (n:ℝ)/2 by field_simp]
    change n*F ≤ _
    nlinarith [mul_le_mul_of_nonneg_left ht hf.le]
  · intro x i
    have hle : A i x ≤ T x :=
      Finset.single_le_sum (f := fun j => A j x) (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ _)
    have he := (Real.add_one_le_exp (normSq x/(2*v)-loss x (y i)/(2*F))).trans hle
    calc
      g x ≤ 2*F*(loss x (y i)/(2*F)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := mul_div_cancel₀ _ (by positivity)



private lemma signed_sum_le {I : Type*} [Fintype I] {f : I → ℝ} {g : I → ℝ≥0∞}
    (h : ∀ i, ENNReal.ofReal (f i) ≤ g i) :
    ENNReal.ofReal (∑ i, f i) ≤ ∑ i, g i := by
  have hh : ∀ s : Finset I, ENNReal.ofReal (∑ i ∈ s, f i) ≤ ∑ i ∈ s, g i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi]
      exact ENNReal.ofReal_add_le.trans (add_le_add (h i) ih)
  exact hh _


private lemma signed_integral_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} {g : X → ℝ≥0∞} (hi : Integrable f μ)
    (h : ∀ᵐ x ∂μ, ENNReal.ofReal (f x) ≤ g x) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, g x ∂μ := by
  have hpos : Integrable (fun x => max (f x) 0) μ := hi.sup (integrable_zero _ _ _)
  have hle := integral_mono hi hpos (fun x => le_max_left _ _)
  refine (ENNReal.ofReal_le_ofReal hle).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hpos (Eventually.of_forall fun x => le_max_right _ _)]
  apply lintegral_mono_ae
  filter_upwards [h] with x hx
  simpa using hx


private theorem source_bound {n : ℕ} {v R Rc Rd D A : ℝ}
    (C : GeneralCode (Fin 1 → ℝ) n R Rc (Rd : ℝ))
    (hn : 0 < n) (hRc : 0 ≤ Rc) (hRd : 0 ≤ Rd)
    (hD : C.distortion (vecGaussMeasure (fun _ => v)) sqEuclidDist ≤ (D : EReal))
    (u : Fin (floorPow2 n Rc) → Word n → ℝ) (t : Word n → ℝ)
    (hu : ∀ k, Integrable (u k) (law v n)) (hA : ∀ k, A ≤ ∫ x, u k x ∂law v n)
    (ht : ∀ m k x, ENNReal.ofReal (u k x + ∫ y, t y ∂C.dec (m,k)) ≤
      ∫⁻ y, (∑ j, sqEuclidDist (x j) (y j)) ∂C.dec (m,k)) :
    let Q := C.outputMeasure (vecGaussMeasure (fun _ => v))
    Integrable t Q ∧ A + (∫ y,t y ∂Q) ≤ n*D := by
  intro Q
  let μ := vecGaussMeasure (fun _ : Fin 1 => v)
  let p := law v n
  let K := floorPow2 n Rc
  have hK : 0 < K := floorPow2_pos n hRc
  have hK0 : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast hK.ne'
  let w := fun (m : Fin C.M) (k : Fin K) x => ENNReal.ofReal ((C.enc x k).pmf m)
  have hw : ∀ m k, Measurable (w m k) := fun m k => (C.hEncMeas k m).ennreal_ofReal
  let cell := fun m k => p.withDensity (w m k)
  have hsum : ∀ k, ∑ m, cell m k = p := by
    intro k
    ext S hS
    simp only [cell,FunLike.coe_sum,Finset.sum_apply,withDensity_apply _ hS]
    rw [← lintegral_finsetSum _ (fun m _ => hw m k)]
    have h : ∀ x, ∑ m,w m k x = 1 := by
      intro x
      unfold w
      rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ => (C.enc x k).nonneg m),
        (C.enc x k).sum_one,ENNReal.ofReal_one]
    simp [h]
  have hcell : ∀ m k, cell m k ≤ p := by
    intro m k
    rw [← hsum k]
    exact Finset.single_le_sum (f := fun i => cell i k) (fun _ _ => bot_le) (Finset.mem_univ m)
  have hi : ∀ m k, Integrable (u k) (cell m k) :=
    fun m k => (hu k).mono_measure (hcell m k)
  have ht' : ∀ m k, Integrable t (C.msgSeedProb μ m k • C.dec (m,k)) := by
    obtain ⟨f,hf⟩ := C.hRd Rd rfl hRd
    intro m k
    have hfin : C.msgSeedProb μ m k ≠ ⊤ := by
      have h := C.sum_msgSeedProb μ hRc
      exact ne_top_of_le_ne_top ENNReal.one_ne_top (by
        rw [← h]
        exact (Finset.single_le_sum (f := fun j => C.msgSeedProb μ m j)
          (fun _ _ => bot_le) (Finset.mem_univ k)).trans
            (Finset.single_le_sum (f := fun i => ∑ j,C.msgSeedProb μ i j)
              (fun _ _ => bot_le) (Finset.mem_univ m)))
    rw [hf]
    exact ((integrable_finsetSum_measure.mpr fun j _ => integrable_dirac (by simp)).smul_measure
      (ENNReal.inv_ne_top.mpr (by exact_mod_cast (floorPow2_pos n hRd).ne'))).smul_measure hfin
  have htk : ∀ m, Integrable t (∑ k, C.msgSeedProb μ m k • C.dec (m,k)) :=
    fun m => integrable_finsetSum_measure.mpr fun k _ => ht' m k
  refine ⟨integrable_finsetSum_measure.mpr fun m _ => htk m, ?_⟩
  let b := fun m k => ∫ y,t y ∂C.dec (m,k)
  let J := fun m k => ∫ x, u k x + b m k ∂cell m k
  let U := fun m k => (K : ℝ)⁻¹ * J m k
  have hu' : ∀ m k, U m k = (K : ℝ)⁻¹ * (∫ x, u k x ∂cell m k) +
      ∫ y,t y ∂(C.msgSeedProb μ m k • C.dec (m,k)) := by
    intro m k
    have : IsFiniteMeasure (cell m k) := isFiniteMeasure_of_le _ (hcell m k)
    unfold U J
    rw [integral_add (hi m k) (integrable_const _),integral_const,measureReal_def,
      integral_smul_measure,smul_eq_mul,smul_eq_mul,mul_add]
    unfold cell GeneralCode.msgSeedProb
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,ENNReal.toReal_mul,
      ENNReal.toReal_inv,ENNReal.toReal_natCast,mul_assoc]
    rfl
  have hA' : A + (∫ y,t y ∂Q) ≤ ∑ m,∑ k,U m k := by
    simp only [hu',Finset.sum_add_distrib]
    unfold Q GeneralCode.outputMeasure
    rw [integral_finsetSum_measure (fun m _ => htk m)]
    refine add_le_add ?_ (le_of_eq (Finset.sum_congr rfl fun m _ =>
      integral_finsetSum_measure (fun k _ => ht' m k)))
    rw [Finset.sum_comm]
    calc
      _ = ∑ _ : Fin K, (K : ℝ)⁻¹ * A := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
          ← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [← Finset.mul_sum,← integral_finsetSum_measure (fun m _ => hi m k),hsum]
        exact mul_le_mul_of_nonneg_left (hA k) (by positivity)
  have hD0 : 0 ≤ D := EReal.coe_nonneg.mp
    ((EReal.coe_ennreal_nonneg _).trans hD)
  have hD' := hD
  unfold GeneralCode.distortion at hD'
  rw [show (D:EReal) = (ENNReal.ofReal D).toEReal by rw [EReal.coe_ennreal_ofReal,max_eq_left hD0],
    EReal.coe_ennreal_le_coe_ennreal_iff,ENNReal.inv_mul_le_iff
      (by exact_mod_cast hn.ne') (by simp)] at hD'
  apply hA'.trans
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg n) hD0)).mp
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  refine le_trans ?_ hD'
  refine signed_sum_le fun m => signed_sum_le fun k => ?_
  have : IsFiniteMeasure (cell m k) := isFiniteMeasure_of_le _ (hcell m k)
  have hi' : Integrable (fun x => u k x + b m k) (cell m k) := (hi m k).add (integrable_const _)
  have h := signed_integral_le hi' (Eventually.of_forall (ht m k))
  unfold U
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_natCast]
  refine mul_le_mul_right (h.trans ?_) _
  have := C.hDecProb (m,k)
  unfold cell
  rw [lintegral_withDensity_eq_lintegral_mul _ (hw m k)
    (Measurable.lintegral_prod_right' (f := fun z : Word n × Word n =>
      ∑ j,sqEuclidDist (z.1 j) (z.2 j)) (by unfold Word sqEuclidDist; fun_prop))]
  exact le_rfl


private theorem target_bound {n : ℕ} {v P B k : ℝ} (hn : 0 < n) (hk : 0 ≤ k)
    (Q : Measure (Word n)) (t u : Word n → ℝ)
    (ht : Integrable t Q) (hu : Integrable u (law v n)) (hB : B ≤ ∫ z,u z ∂law v n)
    (hP : generalPerW2 (vecGaussMeasure (fun _ => v)) n Q < (P : EReal))
    (h : ∀ᵐ y ∂Q, ∀ z, u z + t y ≤ k*loss z y) :
    B + (∫ y,t y ∂Q) ≤ k*(n*P) := by
  obtain ⟨_,⟨π,hπ,rfl⟩,hc⟩ := sInf_lt_iff.mp hP
  have hf : π.map Prod.fst = law v n := hπ.2.1
  have hs : π.map Prod.snd = Q := hπ.2.2
  have hu' : Integrable u (π.map Prod.fst) := by rw [hf]; exact hu
  have ht' : Integrable t (π.map Prod.snd) := by rw [hs]; exact ht
  have hu'' : Integrable (fun z => u z.1) π := hu'.comp_measurable measurable_fst
  have ht'' : Integrable (fun z => t z.2) π := ht'.comp_measurable measurable_snd
  have hh : ∀ᵐ z ∂π, u z.1 + t z.2 ≤ k*loss z.1 z.2 := by
    rw [← hs] at h
    filter_upwards [ae_of_ae_map measurable_snd.aemeasurable h] with z hz
    exact hz z.1
  have hp : 0 ≤ P := EReal.coe_nonneg.mp ((EReal.coe_ennreal_nonneg _).trans hc.le)
  rw [show (P:EReal) = (ENNReal.ofReal P).toEReal by rw [EReal.coe_ennreal_ofReal,max_eq_left hp],
    EReal.coe_ennreal_lt_coe_ennreal_iff] at hc
  have hc' := (ENNReal.inv_mul_le_iff (by exact_mod_cast hn.ne') (by simp)).mp hc.le
  refine (add_le_add hB le_rfl).trans ?_
  rw [← hf, ← hs,integral_map measurable_fst.aemeasurable hu'.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable ht'.aestronglyMeasurable,
    ← integral_add hu'' ht'']
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ k*(n*P))).mp
  rw [ENNReal.ofReal_mul hk, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  refine le_trans ?_ (mul_le_mul_right hc' _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply signed_integral_le (hu''.add ht'')
  filter_upwards [hh] with z hz
  refine (ENNReal.ofReal_le_ofReal hz).trans ?_
  rw [ENNReal.ofReal_mul hk]
  unfold loss
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  simp [sqEuclidDist]



private theorem combine_tests {n : ℕ} {v R Rc Rd D P A B k : ℝ}
    (C : GeneralCode (Fin 1 → ℝ) n R Rc (Rd : ℝ))
    (hn : 0 < n) (hRc : 0 ≤ Rc) (hRd : 0 ≤ Rd) (hk : 0 ≤ k)
    (hD : C.distortion (vecGaussMeasure (fun _ => v)) sqEuclidDist ≤ (D : EReal))
    (hP : generalPerW2 (vecGaussMeasure (fun _ => v)) n
      (C.outputMeasure (vecGaussMeasure (fun _ => v))) < (P : EReal))
    (f : Fin C.M × Fin (floorPow2 n Rc) × Fin (floorPow2 n Rd) → Word n)
    (hf : ∀ m r, C.dec (m,r) = (floorPow2 n Rd : ℝ≥0∞)⁻¹ •
      ∑ j, Measure.dirac (f (m,r,j)))
    (u : Fin (floorPow2 n Rc) → Word n → ℝ) (w : Word n → ℝ)
    (hu : ∀ r, Integrable (u r) (law v n)) (hw : Integrable w (law v n))
    (hA : ∀ r, A ≤ ∫ x, u r x ∂law v n) (hB : B ≤ ∫ z, w z ∂law v n)
    (b : Fin C.M × Fin (floorPow2 n Rc) × Fin (floorPow2 n Rd) → ℝ)
    (hs : ∀ m r x, (floorPow2 n Rd : ℝ) * u r x ≤
      ∑ j, (loss x (f (m,r,j)) + b (m,r,j)))
    (ht : ∀ i z, w z + b i ≤ k * loss z (f i)) :
    A + B ≤ n * (D + k * P) := by
  let μ := vecGaussMeasure (fun _ : Fin 1 => v)
  let Q := C.outputMeasure μ
  let I := Fin C.M × Fin (floorPow2 n Rc) × Fin (floorPow2 n Rd)
  have hmax : ∀ y ∈ Set.range f, ∃ i, f i = y ∧ ∀ j, f j = y → b j ≤ b i := by
    rintro y ⟨i,rfl⟩
    obtain ⟨j,hj,hm⟩ := Finset.exists_max_image
      (Finset.univ.filter (fun j => f j = f i)) b ⟨i,by simp⟩
    exact ⟨j,(Finset.mem_filter.mp hj).2,fun l hl => hm l (by simp [hl])⟩
  let t := fun y => if h : y ∈ Set.range f then -b (hmax y h).choose else 0
  have hti : ∀ i, t (f i) ≤ -b i := by
    intro i
    have h := Set.mem_range_self (f := f) i
    simp only [t,dite_eq_left h,neg_le_neg_iff]
    exact (hmax _ h).choose_spec.2 i rfl
  have hcond : ∀ m r x, ENNReal.ofReal (u r x + ∫ y,t y ∂C.dec (m,r)) ≤
      ∫⁻ y, (∑ i,sqEuclidDist (x i) (y i)) ∂C.dec (m,r) := by
    intro m r x
    let L := floorPow2 n Rd
    have hL : 0 < (L : ℝ) := by exact_mod_cast floorPow2_pos n hRd
    have h : (L : ℝ) * u r x + (∑ j,t (f (m,r,j))) ≤ ∑ j,loss x (f (m,r,j)) := by
      have hp := hs m r x
      rw [Finset.sum_add_distrib] at hp
      have hm := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hti (m,r,j))
      rw [Finset.sum_neg_distrib] at hm
      unfold L
      linarith
    rw [hf,integral_smul_measure, integral_finsetSum_measure (fun j _ => integrable_dirac (by simp)),
      lintegral_smul_measure,lintegral_finsetSum_measure]
    simp only [integral_dirac,lintegral_dirac,ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul]
    have hh : u r x + (L : ℝ)⁻¹ * ∑ j,t (f (m,r,j)) ≤
        (L : ℝ)⁻¹ * ∑ j,loss x (f (m,r,j)) := by
      apply (mul_le_mul_iff_right₀ hL).mp
      rw [mul_add,← mul_assoc,mul_inv_cancel₀ hL.ne',one_mul,
        ← mul_assoc,mul_inv_cancel₀ hL.ne',one_mul]
      exact h
    refine (ENNReal.ofReal_le_ofReal hh).trans ?_
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_inv_of_pos hL,ENNReal.ofReal_natCast]
    apply mul_le_mul_right
    apply signed_sum_le
    intro j
    unfold loss
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    simp [sqEuclidDist]
  obtain ⟨hti',h1⟩ := source_bound C hn hRc hRd hD u t hu hA hcond
  have hq : ∀ᵐ y ∂Q, ∀ z, w z + (-t y) ≤ k * loss z y := by
    have hmem : ∀ᵐ y ∂Q, y ∈ Set.range f := by
      change Q (Set.range f)ᶜ = 0
      unfold Q GeneralCode.outputMeasure
      simp only [FunLike.coe_sum,Finset.sum_apply,smul_apply,smul_eq_mul]
      refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun r _ => ?_
      rw [hf]
      simp only [FunLike.coe_sum,Finset.sum_apply,smul_apply,smul_eq_mul]
      have he : (∑ j, Measure.dirac (f (m,r,j)) (Set.range f)ᶜ) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [Measure.dirac_apply' _ (Set.finite_range f).measurableSet.compl]
        exact Set.indicator_of_notMem (not_not.mpr (Set.mem_range_self (m,r,j))) _
      rw [he,mul_zero,mul_zero]
    filter_upwards [hmem] with y hy
    intro z
    simp only [t,dite_eq_left hy,neg_neg]
    have h := ht (hmax y hy).choose z
    rw [(hmax y hy).choose_spec.1] at h
    exact h
  have h2 := target_bound hn hk Q (fun y => -t y) w hti'.neg hw hB hP hq
  rw [integral_neg] at h2
  change A + (∫ y,t y ∂Q) ≤ n*D at h1
  linarith


private noncomputable def residual {n : ℕ} (k β γ : ℝ) (y m : Word n) :=
  ∑ i, k * ((1-β)*(m i 0)^2 + (1-γ)*(y i 0-m i 0)^2 +
    2*(1-β)*m i 0*(y i 0-m i 0))

private lemma primal_split {n L : ℕ} {k α β γ : ℝ} (hα : 0 < α)
    (ha : α+k*β = 1+k) (hc : k*γ = 1+k)
    (x m : Word n) (y : Fin L → Word n)
    (hm : ∀ i, ∑ j, y j i 0 = (L : ℝ)*m i 0) :
    (L : ℝ) * (α⁻¹ * loss x (α • m) + (1-α⁻¹) * normSq x) =
      ∑ j, (loss x (y j) + residual k β γ (y j) m) := by
  have hpoint : ∀ i j, (x i 0-y j i 0)^2 +
      k*((1-β)*(m i 0)^2+(1-γ)*(y j i 0-m i 0)^2+
        2*(1-β)*m i 0*(y j i 0-m i 0)) =
      α⁻¹*(x i 0-α*m i 0)^2+(1-α⁻¹)*(x i 0)^2 +
        2*(α*m i 0-x i 0)*(y j i 0-m i 0) := by
    intro i j
    have ha' : k*β = 1+k-α := by linarith
    linear_combination
      (-(m i 0)^2 - 2*m i 0*(y j i 0-m i 0)) * ha' -
      (y j i 0-m i 0)^2 * hc +
      (2*x i 0*m i 0-α*(m i 0)^2) * inv_mul_cancel₀ hα.ne'
  simp only [loss,residual,normSq,Pi.smul_apply,smul_eq_mul,
    Finset.mul_sum,← Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin L))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,hm]
  simp [Finset.sum_const,nsmul_eq_mul,mul_add]


private lemma dual_split {n : ℕ} {k β γ : ℝ} (hb : 0 < β) (hc : 0 < γ)
    (z m y : Word n) :
    k * (γ⁻¹ * loss z (β • m + γ • (y - m)) +
      (β⁻¹-γ⁻¹) * loss z (β • m) + (1-β⁻¹)*normSq z) +
      residual k β γ y m = k * loss z y := by
  simp only [loss,residual,normSq,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,
    Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp
  ring


private lemma list_sizes {n : ℕ} {R Rc Rd : ℝ}
    (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hRd : 0 ≤ Rd)
    (C : GeneralCode (Fin 1 → ℝ) n R Rc (Rd : ℝ)) :
    ((C.M : ℝ) ≤ 2^((n:ℝ)*R)) ∧
    ((Fintype.card (Fin C.M × Fin (floorPow2 n Rc)) : ℝ) ≤ 2^((n:ℝ)*(R+Rc))) ∧
    ((Fintype.card (Fin C.M × Fin (floorPow2 n Rc) × Fin (floorPow2 n Rd)) : ℝ)
      ≤ 2^((n:ℝ)*(R+Rc+Rd))) := by
  have hm : (C.M : ℝ) ≤ 2^((n:ℝ)*R) :=
    (Nat.cast_le.mpr C.hM_le).trans (floorPow2_le n hR)
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,mul_add,
    Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  refine ⟨hm,mul_le_mul hm (floorPow2_le n hRc) (by positivity) (by positivity),?_⟩
  rw [mul_assoc]
  exact mul_le_mul hm (mul_le_mul (floorPow2_le n hRc) (floorPow2_le n hRd)
    (by positivity) (by positivity)) (by positivity) (by positivity)


set_option maxHeartbeats 1800000 in
theorem finite_dual {n : ℕ} {v R Rc Rd D P k α β γ : ℝ}
    (C : GeneralCode (Fin 1 → ℝ) n R Rc (Rd : ℝ))
    (hn : 0 < n) (hv : 0 < v) (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hRd : 0 ≤ Rd)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hk : 0 ≤ k)
    (hαβ : α+k*β = 1+k) (hγk : k*γ = 1+k) (hβγ : β ≤ γ)
    (hD : C.distortion (vecGaussMeasure (fun _ => v)) sqEuclidDist ≤ (D : EReal))
    (hP : generalPerW2 (vecGaussMeasure (fun _ => v)) n
      (C.outputMeasure (vecGaussMeasure (fun _ => v))) < (P : EReal)) :
    α⁻¹ * scalarW2F v R + (1-α⁻¹)*v + k * (γ⁻¹ * scalarW2F v (R+Rc+Rd) +
      (β⁻¹-γ⁻¹)*scalarW2F v (R+Rc) + (1-β⁻¹)*v) ≤ D+k*P := by
  obtain ⟨f,hf⟩ := C.hRd Rd rfl hRd
  let K := Fin (floorPow2 n Rc)
  let L := floorPow2 n Rd
  have hL : 0 < (L:ℝ) := by exact_mod_cast floorPow2_pos n hRd
  let m := fun (i : Fin C.M) (r : K) => (L : ℝ)⁻¹ • ∑ j, f (i,r,j)
  have hm : ∀ i r t, ∑ j, f (i,r,j) t 0 = (L:ℝ)*m i r t 0 := by
    intro i r t
    simp only [m,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,
      ← mul_assoc,mul_inv_cancel₀ hL.ne',one_mul]
  obtain ⟨h1,h2,h3⟩ := list_sizes hR hRc hRd C
  choose g hgi hgb hgl using fun r : K =>
    list_test hv (I := Fin C.M) (R := R) (by simpa using h1) (fun i => α • m i r)
  obtain ⟨s,hsi,hsb,hsl⟩ := list_test hv h2 (fun p => β • m p.1 p.2)
  obtain ⟨t,hti,htb,htl⟩ := list_test hv h3
    (fun p => β • m p.1 p.2.1 + γ • (f p - m p.1 p.2.1))
  obtain ⟨hXi,hXe⟩ := normSq_integrable (n := n) hv
  let u := fun r x => α⁻¹*g r x + (1-α⁻¹)*normSq x
  let w := fun z => k*(γ⁻¹*t z + (β⁻¹-γ⁻¹)*s z + (1-β⁻¹)*normSq z)
  let b := fun p => residual k β γ (f p) (m p.1 p.2.1)
  let A := (n:ℝ) * (α⁻¹*scalarW2F v R + (1-α⁻¹)*v)
  let B := (n:ℝ) * (k * (γ⁻¹ * scalarW2F v (R+Rc+Rd) +
    (β⁻¹-γ⁻¹)*scalarW2F v (R+Rc) + (1-β⁻¹)*v))
  have hinv : 0 ≤ β⁻¹-γ⁻¹ := sub_nonneg.mpr (inv_anti₀ hβ hβγ)
  apply (mul_le_mul_iff_right₀ (show 0 < (n:ℝ) by positivity)).mp
  rw [mul_add]
  refine combine_tests (A := A) (B := B) C hn hRc hRd hk hD hP f hf u w ?_ ?_ ?_ ?_ b ?_ ?_
  · exact fun r => ((hgi r).const_mul _).add (hXi.const_mul _)
  · exact (((hti.const_mul _).add (hsi.const_mul _)).add (hXi.const_mul _)).const_mul _
  · intro r
    unfold u A
    rw [integral_add ((hgi r).const_mul _) (hXi.const_mul _),integral_const_mul,
      integral_const_mul,hXe]
    linarith [mul_le_mul_of_nonneg_left (hgb r) (inv_nonneg.mpr hα.le)]
  · unfold w B
    rw [integral_const_mul, integral_add
      (show Integrable (fun z => γ⁻¹*t z + (β⁻¹-γ⁻¹)*s z) _ from
        (hti.const_mul _).add (hsi.const_mul _)) (hXi.const_mul _),
      integral_add (hti.const_mul _) (hsi.const_mul _),integral_const_mul,
      integral_const_mul,integral_const_mul,hXe]
    linarith [mul_le_mul_of_nonneg_left hsb (mul_nonneg hk hinv),
      mul_le_mul_of_nonneg_left htb (mul_nonneg hk (inv_nonneg.mpr hγ.le))]
  · intro i r x
    refine le_trans ?_ (primal_split hα hαβ hγk x (m i r) (fun j => f (i,r,j)) (hm i r)).le
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (hgl r x i) (inv_nonneg.mpr hα.le)) le_rfl) hL.le
  · intro i z
    rw [← dual_split (k := k) hβ hγ z (m i.1 i.2.1) (f i)]
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (htl z i) (inv_nonneg.mpr hγ.le))
      (mul_le_mul_of_nonneg_left (hsl z (i.1,i.2.1)) hinv)) le_rfl) hk) le_rfl



private lemma optimize_dual {F G E D P : ℝ} (heg : E ≤ G)
    (h : ∀ k : ℝ, 0 < k → F+k*E + k/(1+k)*(G-E) ≤ D+k*P) :
    E ≤ P ∧ F + (max (Real.sqrt (G-E)-Real.sqrt (P-E)) 0)^2 ≤ D := by
  have h' : ∀ k : ℝ, 0 < k → F+k*E ≤ D+k*P := by
    intro k hk
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (by positivity)
      (sub_nonneg.mpr heg))) (h k hk)
  have hEP : E ≤ P := by
    by_contra! hlt
    let k := (|D-F|+1)/(E-P)
    have hk : 0 < k := by unfold k; exact div_pos (by positivity) (by linarith)
    have heq : k*(E-P) = |D-F|+1 := div_mul_cancel₀ _ (by linarith)
    linarith [h' k hk,le_abs_self (D-F)]
  have hFD : F ≤ D := by
    by_contra! hlt
    let k := (F-D)/(P-E+1)
    have hk : 0 < k := div_pos (by linarith) (by linarith)
    have heq : k*(P-E+1) = F-D := div_mul_cancel₀ _ (by linarith)
    linarith [h' k hk]
  let x := Real.sqrt (D-F)
  let y := Real.sqrt (P-E)
  have hx : x^2 = D-F := Real.sq_sqrt (by linarith)
  have hy : y^2 = P-E := Real.sq_sqrt (by linarith)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hs : Real.sqrt (G-E) ≤ x+y := by
    apply le_of_forall_pos_le_add
    intro ε he
    let X := x+ε/2
    let Y := y+ε/2
    have hX : 0 < X := by unfold X; linarith
    have hY : 0 < Y := by unfold Y; linarith
    let k := X/Y
    have hk : 0 < k := div_pos hX hY
    have h1 : k/(1+k)*(G-E) ≤ X^2+k*Y^2 := by
      have h2 : D-F ≤ X^2 := by unfold X; nlinarith
      have h3 : P-E ≤ Y^2 := by unfold Y; nlinarith
      linarith [h k hk,mul_le_mul_of_nonneg_left h3 hk.le]
    have h2 : G-E ≤ (X+Y)^2 := by
      have heq : X^2+k*Y^2 = k/(1+k)*(X+Y)^2 := by
        unfold k
        field_simp
        ring
      rw [heq] at h1
      exact (mul_le_mul_iff_right₀ (by positivity : 0 < k/(1+k))).mp h1
    rw [show x+y+ε = X+Y by unfold X Y; ring]
    exact (Real.sqrt_le_sqrt h2).trans (Real.sqrt_sq (by positivity : 0 ≤ X+Y)).le
  have hmax : max (Real.sqrt (G-E)-y) 0 ≤ x := max_le (by linarith) hx0
  refine ⟨hEP,?_⟩
  change F + (max (Real.sqrt (G-E)-y) 0)^2 ≤ D
  nlinarith [sq_le_sq₀ (show 0 ≤ max (Real.sqrt (G-E)-y) 0 from le_max_right _ _) hx0 |>.mpr hmax]


private lemma evaluated_dual {v R Rc Rd D P k : ℝ} (hv : 0 < v) (hR : 0 < R)
    (hRc : 0 ≤ Rc) (hk : 0 < k)
    (h : ∀ α β γ : ℝ, 0 < α → 0 < β → 0 < γ →
      α+k*β = 1+k → k*γ = 1+k → β ≤ γ →
      α⁻¹ * scalarW2F v R + (1-α⁻¹)*v + k * (γ⁻¹ * scalarW2F v (R+Rc+Rd) +
        (β⁻¹-γ⁻¹)*scalarW2F v (R+Rc) + (1-β⁻¹)*v) ≤ D+k*P) :
    scalarW2F v R + k*scalarW2E v R Rc Rd +
      k/(1+k)*(scalarW2G v R Rc-scalarW2E v R Rc Rd) ≤ D+k*P := by
  let A := w2A v R
  let B := w2B v (R+Rc)
  have h1 : 0 < A := by
    have hlt : (2:ℝ)^(-(2*R)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    exact Real.sqrt_pos_of_pos (mul_pos hv (sub_pos.mpr hlt))
  have h2 : A ≤ B := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (rpow_neg_two_anti (show R ≤ R+Rc by linarith)) _) hv.le)
  have h3 := lt_of_lt_of_le h1 h2
  have hF : scalarW2F v R = v-A^2 := by
    unfold A scalarW2F
    rw [w2A_sq hv.le hR.le]; ring
  have hH : scalarW2F v (R+Rc) = v-B^2 := by
    unfold B scalarW2F
    rw [w2B_sq hv.le (by linarith)]; ring
  have hG : scalarW2G v R Rc = v+A^2-2*A*B := by
    have hAB : A*B = v * Real.sqrt ((1-(2:ℝ)^(-(2*R)))*(1-(2:ℝ)^(-(2*(R+Rc)))) ) := by
      unfold A B w2A w2B
      rw [← Real.sqrt_mul (mul_nonneg hv.le (sub_nonneg.mpr (rpow_neg_two_le_one hR.le))),
        mul_mul_mul_comm,← sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hv.le]
    rw [mul_assoc 2 A B,hAB]
    unfold scalarW2G A
    rw [w2A_sq hv.le hR.le]; ring
  let α := (1+k)*A/(A+k*B)
  let β := (1+k)*B/(A+k*B)
  let γ := (1+k)/k
  have ha : 0 < α := by unfold α; positivity
  have hb : 0 < β := by unfold β; positivity
  have hc : 0 < γ := by unfold γ; positivity
  have hab : α+k*β = 1+k := by unfold α β; field_simp
  have hbc : β ≤ γ := by
    unfold β γ
    rw [div_le_div_iff₀ (by positivity) hk]
    nlinarith
  refine le_trans ?_ (h α β γ ha hb hc hab (mul_div_cancel₀ _ hk.ne') hbc)
  rw [hF,hH,hG]
  change _ ≤ α⁻¹ * _ + _ + k*(γ⁻¹*scalarW2E v R Rc Rd + _ + _)
  unfold α β γ
  apply le_of_eq
  field_simp
  ring


theorem scalar_w2_converse {n : ℕ} {v R Rc Rd D P : ℝ}
    (C : GeneralCode (Fin 1 → ℝ) n R Rc (Rd : ℝ))
    (hn : 0 < n) (hv : 0 < v) (hR : 0 < R) (hRc : 0 ≤ Rc) (hRd : 0 ≤ Rd)
    (hD : C.distortion (vecGaussMeasure (fun _ => v)) sqEuclidDist ≤ (D : EReal))
    (hP : generalPerW2 (vecGaussMeasure (fun _ => v)) n
      (C.outputMeasure (vecGaussMeasure (fun _ => v))) ≤ (P : EReal)) :
    scalarW2E v R Rc Rd ≤ P ∧ scalarW2F v R +
      (max (Real.sqrt (scalarW2G v R Rc-scalarW2E v R Rc Rd) -
        Real.sqrt (P-scalarW2E v R Rc Rd)) 0)^2 ≤ D := by
  apply optimize_dual (scalarW2_gap_nonneg hv hR.le hRc hRd)
  intro k hk
  apply evaluated_dual hv hR hRc hk
  intro α β γ ha hb hc h1 h2 h3
  apply le_of_forall_pos_le_add
  intro ε he
  have h := finite_dual C hn hv hR.le hRc hRd ha hb hc hk.le h1 h2 h3 hD
    (hP.trans_lt (EReal.coe_lt_coe_iff.mpr (show P < P+ε/k from lt_add_of_pos_right _ (div_pos he hk))))
  rwa [mul_add k P,mul_div_cancel₀ _ hk.ne',← add_assoc] at h



/-- Right-continuity extends the bound to zero communication. -/
theorem scalar_w2_all_rates {n : ℕ} {v R Rc Rd D P : ℝ}
    (C : GeneralCode (Fin 1 → ℝ) n R Rc (Rd : ℝ))
    (hn : 0 < n) (hv : 0 < v) (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hRd : 0 ≤ Rd)
    (hD : C.distortion (vecGaussMeasure (fun _ => v)) sqEuclidDist ≤ (D : EReal))
    (hP : generalPerW2 (vecGaussMeasure (fun _ => v)) n
      (C.outputMeasure (vecGaussMeasure (fun _ => v))) ≤ (P : EReal)) :
    scalarW2E v R Rc Rd ≤ P ∧ scalarW2F v R +
      (max (Real.sqrt (scalarW2G v R Rc-scalarW2E v R Rc Rd) -
        Real.sqrt (P-scalarW2E v R Rc Rd)) 0)^2 ≤ D := by
  let a := fun r => scalarW2E v r Rc Rd
  let b := fun r => scalarW2F v r +
    (max (Real.sqrt (scalarW2G v r Rc-a r) - Real.sqrt (P-a r)) 0)^2
  have h : ∀ᶠ r in 𝓝[>] R, a r ≤ P ∧ b r ≤ D := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hlt : R < r := hr
    have hm : C.M ≤ floorPow2 n r := C.hM_le.trans (Nat.floor_mono
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg n))))
    let C' : GeneralCode (Fin 1 → ℝ) n r Rc (Rd : ℝ) :=
      ⟨C.M,C.hM_pos,hm,C.enc,C.hEncMeas,C.dec,C.hDecProb,C.hRd⟩
    exact scalar_w2_converse C' hn hv (hR.trans_lt hlt) hRc hRd hD hP
  have ha : Continuous a := by unfold a scalarW2E; fun_prop (disch := norm_num)
  have hb : Continuous b := by unfold b scalarW2F scalarW2G; fun_prop (disch := norm_num)
  exact ⟨le_of_tendsto (ha.continuousWithinAt (x := R)) (h.mono fun _ t => t.1),
    le_of_tendsto (hb.continuousWithinAt (x := R)) (h.mono fun _ t => t.2)⟩

/-- The scalar finite-block converse premise needs no external coding or
Gaussian projection hypotheses. Witnesses use the saturated rate tuple. -/
theorem scalar_bridge {v R Rc Rd : ℝ}
    (hv : 0 < v) (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hRd : 0 ≤ Rd) :
    GaussW2CodeConverseBridge (fun _ : Fin 1 => v) R Rc Rd := by
  constructor
  intro n C D P hD hP
  obtain ⟨hEP,hDP⟩ := scalar_w2_all_rates C (Nat.succ_pos n) hv hR hRc hRd hD hP
  let a := w2A v R
  let b := w2B v (R+Rc)
  let c := w2C v (R+Rc) Rd
  let E := scalarW2E v R Rc Rd
  let G := scalarW2G v R Rc
  have hE : 0 ≤ E := by unfold E scalarW2E; positivity
  have hS := add_nonneg hR hRc
  have hEG : E ≤ G := scalarW2_gap_nonneg hv hR hRc hRd
  have ha : scalarW2F v R = v-a^2 := by
    unfold a scalarW2F
    rw [w2A_sq hv.le hR]; ring
  have hb : b^2+c^2+E = v := by
    unfold b c E scalarW2E
    rw [w2B_sq hv.le hS,w2C_sq hv.le hRd]; ring
  have hGE : G-E = (b-a)^2+c^2 := by
    have hab : a*b = v * Real.sqrt ((1-(2:ℝ)^(-(2*R)))*(1-(2:ℝ)^(-(2*(R+Rc)))) ) := by
      unfold a b w2A w2B
      rw [← Real.sqrt_mul (mul_nonneg hv.le (sub_nonneg.mpr (rpow_neg_two_le_one hR))),
        mul_mul_mul_comm,← sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hv.le]
    have hg : G = v+a^2-2*a*b := by
      rw [mul_assoc 2 a b,hab]
      unfold G scalarW2G a
      rw [w2A_sq hv.le hR]; ring
    rw [hg]
    linarith
  let θ := if E < G then min 1 (Real.sqrt ((P-E)/(G-E))) else 1
  have hc := w2_single_letter_costs (F := scalarW2F v R) hEG hEP
  have hθ0 : 0 ≤ θ := hc.1.1
  have hθ1 : 0 ≤ 1-θ := sub_nonneg.mpr hc.1.2
  refine ⟨fun _ => R, fun _ => R+Rc, fun _ => Rd, fun _ => a,
    fun _ => (1-θ)*b+θ*a, fun _ => (1-θ)*c, fun _ => b, fun _ => c,
    fun _ => Real.sqrt E, fun _ => hR,fun _ => hS,fun _ => hRd,by simp,by simp,by simp,
    fun _ => Real.sqrt_nonneg _, fun _ => add_nonneg (mul_nonneg hθ1 (Real.sqrt_nonneg _))
      (mul_nonneg hθ0 (Real.sqrt_nonneg _)), fun _ => mul_nonneg hθ1 (Real.sqrt_nonneg _),
    fun _ => Real.sqrt_nonneg _, fun _ => Real.sqrt_nonneg _, fun _ => le_rfl,
    fun _ => le_rfl,fun _ => (Real.sq_sqrt hE).symm.le,fun _ => by rw [Real.sq_sqrt hE,hb],?_,?_⟩
  · simp only [Fin.sum_univ_one]
    refine le_trans ?_ (hc.2.1.le.trans hDP)
    change _ ≤ scalarW2F v R + (1-θ)^2*(G-E)
    rw [ha,hGE]; exact le_of_eq (by ring)
  · simp only [Fin.sum_univ_one, Real.sq_sqrt hE]
    refine le_trans ?_ hc.2.2
    change _ ≤ E + θ^2*(G-E)
    rw [hGE]; exact le_of_eq (by ring)

/-- An operational lower bound for the entire scalar W₂ curve, including
infeasibility below the floor. No external coding theorem is needed. -/
theorem operational_lower {v R Rc Rd P : ℝ}
    (hv : 0 < v) (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hRd : 0 ≤ Rd) :
    gaussW2Formula (fun _ : Fin 1 => v) R Rc Rd P ≤
      generalDStar (vecGaussMeasure (fun _ : Fin 1 => v)) sqEuclidDist
        (generalPerW2 (vecGaussMeasure (fun _ : Fin 1 => v))) R Rc (Rd : ℝ) P := by
  refine le_sInf ?_
  rintro x ⟨D, rfl, ⟨C,hD,hP⟩⟩
  let a := scalarW2E v R Rc Rd
  let b := fun p => scalarW2F v R +
    (max (Real.sqrt (scalarW2G v R Rc-a) - Real.sqrt (p-a)) 0)^2
  have h : ∀ᶠ ε in 𝓝[>] (0:ℝ), a ≤ P+ε ∧ b (P+ε) ≤ D+ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨n,hd,hp⟩ := ((eventually_le_of_limsup_le (show 0 < ε from hε) hD).and
      (eventually_le_of_limsup_le hε hP)).exists
    exact scalar_w2_all_rates (C n) (Nat.succ_pos n) hv hR hRc hRd hd hp
  have ht (q : ℝ) : Tendsto (fun ε => q + ε) (𝓝[>] (0:ℝ)) (𝓝 q) := by
    simpa using (tendsto_const_nhds (x := q)).add
      (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))
  have hep : a ≤ P := ge_of_tendsto (ht P) (h.mono fun _ t => t.1)
  have hb : Continuous b := by unfold b; fun_prop
  rw [gaussW2Formula_scalar_eq hv hR hRc hRd hep,EReal.coe_le_coe_iff]
  exact le_of_tendsto_of_tendsto (hb.continuousAt.tendsto.comp (ht P)) (ht D)
    (h.mono fun _ t => t.2)

/-- The strict finite decoder randomness penalty needs the unrestricted
decoder formula alone. It does not require finite-rate achievability. -/
theorem strict_penalty {v R Rc Rd P : ℝ}
    (hv : 0 < v) (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hRd : 0 ≤ Rd)
    (hEP : scalarW2E v R Rc Rd ≤ P) (hPG : P < scalarW2G v R Rc)
    (hQu : CitedQuEtAl2025 v R Rc P) :
    generalDStar (vecGaussMeasure (fun _ : Fin 1 => v)) sqEuclidDist
        (generalPerW2 (vecGaussMeasure (fun _ : Fin 1 => v))) R Rc ⊤ P <
      generalDStar (vecGaussMeasure (fun _ : Fin 1 => v)) sqEuclidDist
        (generalPerW2 (vecGaussMeasure (fun _ : Fin 1 => v))) R Rc (Rd : ℝ) P := by
  refine lt_of_lt_of_le ?_ (operational_lower hv hR hRc hRd)
  rw [hQu.eq_formula,gaussW2Formula_scalar_eq hv hR hRc hRd hEP,EReal.coe_lt_coe_iff]
  exact cor_scalar_w2_b hv hEP hPG

end InfoTheory.PaperProofs.RdpLimitedCommonRandomness.ScalarDual
