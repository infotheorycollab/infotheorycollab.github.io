import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.W2Synthesis

/-!
# Shannon rate-distortion and deterministic quantization

A finite-distortion code has finite reconstruction second moments.
Its message cells then give a rate allocation with within-cell energy
bounded by distortion. In the opposite direction, the private and
shared layers of the Gaussian construction can both be set to zero.
-/
open scoped BigOperators ENNReal NNReal
open InfoTheory InfoTheory.Bridge MeasureTheory ProbabilityTheory Filter Topology InformationTheory
namespace InfoTheory.PaperProofs.RdpLimitedCommonRandomness.GaussianList
open Classical TestChannel BalancedChannel

variable {d n : ℕ} {l : Vec d} {R Rc D : ℝ} {U : WithTop ℝ}

theorem squareInt_of_transport (hl : ∀ i,0 < l i) {Q : Measure (Word d n)}
    (h : generalPerW2 (vecGaussMeasure l) n Q < ⊤) :
    SquareInt Q := by
  unfold generalPerW2 at h
  obtain ⟨_,⟨π,⟨hπ,h1,h2⟩,rfl⟩,hfin⟩ := sInf_lt_iff.mp h
  have hne := (not_congr EReal.coe_ennreal_eq_top_iff).mp hfin.ne
  have hc : (∫⁻ z,∑ j,sqEuclidDist (z.1 j) (z.2 j) ∂π) ≠ ⊤ := by
    intro he
    rw [he,ENNReal.mul_top (ENNReal.inv_ne_zero.mpr (by simp))] at hne
    exact hne rfl
  have hM := squareInt_of_kl hl (show klDiv (law l n) (law l n) ≠ ⊤ by simp)
  intro t i
  let f := fun x : Word d n => (x t i)^2
  have hf : Measurable f := by unfold f Word;fun_prop
  have hX : Integrable f (π.map Prod.fst) := by rw [h1];exact hM t i
  let g := fun z : Word d n × Word d n => (z.1 t i-z.2 t i)^2
  have hg : Measurable g := by unfold g Word;fun_prop
  have hi : Integrable g π := by
    apply (lintegral_ofReal_ne_top_iff_integrable hg.aestronglyMeasurable
      (Eventually.of_forall fun _ => sq_nonneg _)).mp
    refine ne_top_of_le_ne_top hc (lintegral_mono fun z => ?_)
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun j => sqEuclidDist (z.1 j) (z.2 j)) (fun _ _ => bot_le) (Finset.mem_univ t))
    exact ENNReal.ofReal_le_ofReal (Finset.single_le_sum
      (f := fun k => (z.1 t k-z.2 t k)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  rw [← h2]
  apply (integrable_map_measure hf.aestronglyMeasurable measurable_snd.aemeasurable).mpr
  apply (((hX.comp_aemeasurable measurable_fst.aemeasurable).add hi).const_mul 2).mono'
    (hf.comp measurable_snd).aestronglyMeasurable
  refine Eventually.of_forall fun z => ?_
  change ‖(z.2 t i)^2‖ ≤ 2*((z.1 t i)^2+(z.1 t i-z.2 t i)^2)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  nlinarith only [sq_nonneg (2*z.1 t i-z.2 t i)]

theorem shannon_lower (hl : ∀ i,0 < l i) (hn : 0 < n)
    (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (C : GeneralCode (Vec d) n R Rc U)
    (hD : C.distortion (vecGaussMeasure l) sqEuclidDist ≤ (D:EReal)) :
    gaussDR l R ≤ D := by
  have hQi := squareInt_of_transport hl
    ((generalPerW2_le_distortion _ C hRc).trans_lt (hD.trans_lt (EReal.coe_lt_top _)))
  have hMi := squareInt_of_kl hl (show klDiv (law l n) (law l n) ≠ ⊤ by simp)
  obtain ⟨p,q,hp,hk,hq,_,hcost⟩ := extract_cells C hl hn hRc hQi hD
  let u := avgError p (fun a => center (p a))
  let w := avgError q (fun a => center (q a))
  have hx : ∀ i,l i = u i + between p i := by
    intro i
    have he := decomposition hMi p hp i
    rw [power_law hn hl] at he
    exact he
  have hw : ∀ i,0 ≤ w i := fun i => div_nonneg (Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have hb : (C.M : ℝ) ≤ 2^((n:ℝ)*R) := (Nat.cast_le.mpr C.hM_le).trans (floorPow2_le n hR)
  obtain ⟨hu,hr⟩ := seed_budget hn (floorPow2_pos n hRc) hl hb p hp hk (fun a => center (p a))
  change ∀ i, 0 < u i at hu
  let r := fun i => rate (l i) (u i)
  have hr0 : ∀ i,0 ≤ r i := fun i => rate_nonneg (hu i)
    ((le_add_of_nonneg_right (between_nonneg p i)).trans_eq (hx i).symm)
  have hbb : BddBelow { v : ℝ | ∃ a : Vec d, (∀ i, 0 ≤ a i) ∧ (∑ i, a i) ≤ R ∧ v = gaussDRObj l a } :=
    ⟨0, by rintro _ ⟨a,_,_,rfl⟩; exact Finset.sum_nonneg fun i _ => mul_nonneg (hl i).le (by positivity)⟩
  refine le_trans (csInf_le hbb ⟨r,hr0,hr,rfl⟩) (le_trans (Finset.sum_le_sum fun i _ => ?_) hcost)
  have : IsProbabilityMeasure (C.outputMeasure (vecGaussMeasure l)) := C.isProbabilityMeasure_outputMeasure _ hRc
  have hy := decomposition hQi q hq i
  unfold r
  rw [rate_identity (hl i) (hu i),hy]
  change u i ≤ l i+(w i+between q i)-_
  nlinarith only [hx i,hw i,Real.sq_sqrt (between_nonneg p i),Real.sq_sqrt (between_nonneg q i),
    sq_nonneg (Real.sqrt (between p i)-Real.sqrt (between q i))]

theorem quantizers (hl : ∀ i,0 < l i) (hR : 0 ≤ R) :
    ∃ C : ∀ n : ℕ, GeneralCode (Vec d) (n+1) R 0 (0 : ℝ),
      (∀ n x k, ∃ m, (C n).enc x k = pointDist m) ∧
      (∀ n a, ∃ y, (C n).dec a = Measure.dirac y) ∧
      limsup (fun n => (C n).distortion (vecGaussMeasure l) sqEuclidDist) atTop ≤
        (gaussDR l R : EReal) := by
  obtain ⟨r,hr,hr',he⟩ := gaussDR_attained hl hR
  obtain ⟨C,hD,_⟩ := affine_synthesis (s := 0) (t := 0) hl hR le_rfl le_rfl hr
    (fun _ => le_rfl) (fun _ => le_rfl) hr' (by simpa using hR) (by simp) (gain l r) 0
  have hDC : DC l r (gain l r) 0 = gaussDR l R := by
    rw [← he];simp [DC,gaussDRObj,noise]
  rw [hDC] at hD
  have ht := fun n => deterministic_requantization hR le_rfl le_rfl (vecGaussMeasure l) (C n)
  generalize hz : R+(0:ℝ)+0 = T at ht
  have hz' : T = R := by rw [← hz];simp
  clear hz
  subst T
  choose A hA henc hdec using ht
  refine ⟨A,henc,hdec,le_trans (limsup_le_limsup (Eventually.of_forall fun n =>
    (hA n).trans (generalPerW2_le_distortion _ (C n) le_rfl))) hD⟩

theorem shannon (hl : ∀ i,0 < l i) (hR : 0 ≤ R) : CitedShannonRDGauss l R := by
  constructor
  · obtain ⟨C,_,_,hD⟩ := quantizers hl hR
    exact ⟨C,hD⟩
  intro Rc hRc U C
  refine le_limsup_of_le (by isBoundedDefault) fun b hb => ?_
  obtain ⟨m,hm⟩ := hb.exists
  cases b with
  | top => exact le_top
  | bot =>
    have h0 : (0:EReal) ≤ (C m).distortion (vecGaussMeasure l) sqEuclidDist :=
      EReal.coe_ennreal_nonneg _
    exact False.elim ((show (⊥:EReal) < 0 from EReal.bot_lt_zero).not_ge (h0.trans hm))
  | coe b => exact EReal.coe_le_coe_iff.mpr (shannon_lower hl (Nat.succ_pos _) hR hRc (C m) hm)


theorem gaussian_tv (hl : ∀ i,0 < l i) {B : ℝ}
    (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hB : 0 ≤ B) :
    let t := min B 1
    generalDStar (vecGaussMeasure l) sqEuclidDist
      (generalPerTV (vecGaussMeasure l)) R Rc ⊤ B =
      (((1 - t) * gaussDPerf l R Rc + t * gaussDR l R : ℝ) : EReal) :=
  TestChannel.gaussian_tv hl hR hRc hB (fun _ h _ => shannon hl h)

end InfoTheory.PaperProofs.RdpLimitedCommonRandomness.GaussianList
