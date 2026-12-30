import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.TestChannel
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.Theorem3GaussianRKL

/-!
# Finite approximations of diagonal Gaussian sources
-/

open scoped BigOperators ENNReal NNReal
open InfoTheory InfoTheory.Bridge MeasureTheory ProbabilityTheory Filter Topology InformationTheory
namespace InfoTheory.PaperProofs.RdpLimitedCommonRandomness.TestChannel
open Classical CellLift

variable {d : ℕ} {v l : Vec d}

structure Grid (μ : Measure (Vec d)) where
  A : Type
  [fin : Fintype A]
  [space : MeasurableSpace A]
  [single : MeasurableSingletonClass A]
  q : Vec d → A
  hq : Measurable q
  pos : ∀ a,μ (q ⁻¹' {a}) ≠ 0
  r : A → Vec d

attribute [instance] Grid.fin Grid.space Grid.single

variable {μ : Measure (Vec d)} [IsProbabilityMeasure μ]

noncomputable def Grid.law (G : Grid μ) := quantized μ G.hq
noncomputable def Grid.cells (G : Grid μ) : Cells μ G.law := partition G.hq G.pos

lemma Grid.positive (G : Grid μ) (a : G.A) : 0 < G.law.pmf a := by
  exact ENNReal.toReal_pos (G.pos a) (measure_ne_top _ _)

lemma grid_of_simple (s : SimpleFunc (Vec d) (Vec d)) :
    ∃ G : Grid μ,∀ᵐ x ∂μ,G.r (G.q x) = s x := by
  let B := ↥s.range
  let g : Vec d → B := fun x => ⟨s x,s.mem_range_self x⟩
  have hg : Measurable g := s.measurable.subtype_mk
  let good := fun b : B => μ (g ⁻¹' {b}) ≠ 0
  have hgood : ∀ᵐ x ∂μ,good (g x) := by
    have hh : ∀ b : B,∀ᵐ x ∂μ,g x = b → good b := by
      intro b
      by_cases hb : good b
      · exact Eventually.of_forall fun _ _ => hb
      · have hu : μ (g ⁻¹' {b}) = 0 := not_ne_iff.mp hb
        exact (ae_iff.mpr (by simpa [Set.preimage] using hu) : ∀ᵐ x ∂μ,g x ≠ b).mono fun x hx h => False.elim (hx h)
    exact (ae_all_iff.mpr hh).mono fun x hx => hx (g x) rfl
  obtain ⟨x₀,h₀⟩ := hgood.exists
  let A := {b : B // good b}
  let u : B → A := fun b => if h : good b then ⟨b,h⟩ else ⟨g x₀,h₀⟩
  have hu : ∀ a : A,u a.val = a := by intro a;simp [u,a.property]
  have hp : ∀ a : A,μ ((u ∘ g) ⁻¹' {a}) ≠ 0 := by
    intro a
    exact fun H => a.property (measure_mono_null (show g ⁻¹' {a.val} ⊆ (u ∘ g) ⁻¹' {a} from
      fun x hx => show u (g x) = a by rw [show g x=a.val from hx,hu]) H)
  refine ⟨{A := A,q := u ∘ g,hq := (measurable_of_countable u).comp hg,pos := hp,r := fun a => a.val.val},?_⟩

  filter_upwards [hgood] with x hx
  change (u (g x)).val.val = s x
  simp only [u,dite_eq_left hx];rfl

lemma fine_grid (hv : ∀ i,0 < v i) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : Grid (vecGaussMeasure v),∀ i,
      (∫ x,(G.r (G.q x) i-x i)^2 ∂vecGaussMeasure v) ≤ ε := by
  let μ := vecGaussMeasure v
  let s := fun n => SimpleFunc.approxOn (id : Vec d → Vec d) measurable_id
    Set.univ 0 (Set.mem_univ _) n
  let F := fun i n (x : Vec d) => (s n x i-x i)^2
  let b := fun x : Vec d => ∑ i,(x i)^2
  have hi : Integrable b μ := integrable_finsetSum _ fun i _ => (moment hv i).1
  have ht : ∀ i,Tendsto (fun n => ∫ x,F i n x ∂μ) atTop (𝓝 0) := by
    intro i
    rw [← integral_zero (μ := μ) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence b (fun n => ?_) hi (fun n => ?_) ?_
    · apply Measurable.aestronglyMeasurable
      exact (((measurable_pi_apply i).comp (s n).measurable).sub (measurable_pi_apply i)).pow_const _
    · apply Eventually.of_forall; intro x
      have hh : ‖s n x - x‖ ≤ ‖x-(0:Vec d)‖ := SimpleFunc.nnNorm_approxOn_le
        (measurable_id (α := Vec d)) (Set.mem_univ _) x n
      rw [sub_zero] at hh
      have hb : 0 ≤ b x := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have he : ‖x‖ ≤ Real.sqrt (b x) := by
        apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
        intro j
        rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun k _ => sq_nonneg (x k)) (Finset.mem_univ j))
      have hj : |s n x i-x i| ≤ Real.sqrt (b x) :=
        (norm_le_pi_norm (s n x-x) i).trans (hh.trans he)
      unfold F
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      simpa only [sq_abs,Real.sq_sqrt hb] using pow_le_pow_left₀ (abs_nonneg _) hj 2
    · apply Eventually.of_forall; intro x
      have hh : Tendsto (fun n => s n x) atTop (𝓝 x) :=
        SimpleFunc.tendsto_approxOn measurable_id (Set.mem_univ _) (subset_closure (Set.mem_univ _))
      have ht' := ((tendsto_pi_nhds.mp hh i).sub (tendsto_const_nhds (x := x i))).pow 2
      simpa [F] using ht'
  have he : ∀ᶠ n in atTop,∀ i,(∫ x,F i n x ∂μ) < ε :=
    eventually_all.mpr fun i => (ht i).eventually (gt_mem_nhds hε)
  obtain ⟨n,hn⟩ := he.exists
  obtain ⟨G,hG⟩ := grid_of_simple (μ := μ) (s n)
  refine ⟨G,fun i => le_trans (le_of_eq (integral_congr_ae ?_)) (hn i).le⟩
  filter_upwards [hG] with x hx
  simp only [hx,F]

lemma Grid.integral (G : Grid μ) (f : G.A → Vec d → ℝ)
    (hi : Integrable (fun x => f (G.q x) x) μ) :
    (∫ x,f (G.q x) x ∂μ) = expectDist G.law (fun a => ∫ x,f a x ∂G.cells.J a) := by
  have hh : ∀ a,Integrable (fun x => f (G.q x) x)
      (ENNReal.ofReal (G.law.pmf a) • G.cells.J a) := by
    intro a
    apply hi.mono_measure
    exact le_trans (Finset.single_le_sum (f := fun b => ENNReal.ofReal (G.law.pmf b) • G.cells.J b)
      (fun _ _ => bot_le) (Finset.mem_univ a)) G.cells.mixture.le
  refine Eq.trans (congrArg (fun L : Measure (Vec d) => ∫ x,f (G.q x) x ∂L) G.cells.mixture.symm) ?_
  rw [mix,integral_finsetSum_measure (fun a _ => hh a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_smul_measure,ENNReal.toReal_ofReal (G.law.nonneg _),smul_eq_mul]
  congr 1
  exact integral_congr_ae ((G.cells.support a).mono fun x hx => congrArg (fun b => f b x) hx)

lemma Grid.transfer (G : Grid μ) {ν : Measure (Vec d)} [IsProbabilityMeasure ν]
    {K : ℝ} (hK : 0 ≤ K) (hle : ν ≤ ENNReal.ofReal K • μ)
    (f : G.A → ℝ) (hf : ∀ a,0 ≤ f a) :
    expectDist (quantized ν G.hq) f ≤ K * expectDist G.law f := by
  unfold expectDist
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hf a)
  have hh := ENNReal.toReal_mono (show (ENNReal.ofReal K • μ) (G.q ⁻¹' {a}) ≠ ⊤ from
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _))
    (hle (G.q ⁻¹' {a}))
  simpa only [smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hK] using! hh

lemma domination (hv : ∀ i,0 < v i) (hl : ∀ i,0 < l i) (h : ∀ i,v i ≤ l i) :
    ∃ K : ℝ,0 ≤ K ∧ vecGaussMeasure v ≤ ENNReal.ofReal K • vecGaussMeasure l := by
  let K := Real.exp (∑ i,Real.log (l i/v i)/2)
  refine ⟨K,(Real.exp_pos _).le,?_⟩
  have he : (vecGaussMeasure l).withDensity (fun x => ENNReal.ofReal (Real.exp (info l v 0 x)))
      = vecGaussMeasure v := shift_density hl hv 0
  rw [← he]
  apply Measure.le_iff.mpr
  intro S hS
  rw [withDensity_apply _ hS,smul_apply,smul_eq_mul]
  refine le_trans (lintegral_mono (g := fun _ => ENNReal.ofReal K) ?_) (by simp)
  intro x
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [GaussianList.score,Pi.zero_apply,sub_zero]
  exact add_le_of_nonpos_left (sub_nonpos.mpr
    (div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos two_pos (hv i))
      (mul_le_mul_of_nonneg_left (h i) two_pos.le)))

lemma clip (hl : ∀ i,0 < l i) {R Rc B : ℝ} {r s : Vec d}
    (h : gaussRklFeasible l R Rc B (r,s,v)) :
    gaussRklFeasible l R Rc B (r,s,fun i => min (v i) (l i)) ∧
      gaussRklObj l (r,s,fun i => min (v i) (l i)) ≤ gaussRklObj l (r,s,v) := by
  obtain ⟨hr,hs,hv,hR,hB⟩ := h
  simp only at hr hs hv hR hB
  constructor
  · refine ⟨hr,hs,fun i => lt_min (hv i) (hl i),hR,le_trans ?_ hB⟩
    refine add_le_add ?_ le_rfl
    refine Finset.sum_le_sum fun i _ => ?_
    dsimp only
    rcases le_total (v i) (l i) with hi|hi
    · rw [min_eq_left hi]
    rw [min_eq_right hi,div_self (hl i).ne',phi2_one]
    exact phi2_nonneg (div_pos (hv i) (hl i))
  refine Finset.sum_le_sum fun i _ => ?_
  dsimp only
  rcases le_total (v i) (l i) with hi|hi
  · rw [min_eq_left hi]
  rw [min_eq_right hi]
  let C := (1-(2:ℝ)^(-(2*r i)))*(1-(2:ℝ)^(-(2*s i)))
  have hc : 0 ≤ C := mul_nonneg (sub_nonneg.mpr (rpow_neg_two_le_one (hr i)))
    (sub_nonneg.mpr (rpow_neg_two_le_one (hs i)))
  have hc' : C ≤ 1 := by
    unfold C
    exact (mul_le_of_le_one_right (sub_nonneg.mpr (rpow_neg_two_le_one (hr i)))
      (by linarith [rpow_neg_two_pos (s i)])).trans (by linarith [rpow_neg_two_pos (r i)])
  have hb : Real.sqrt (l i*C) ≤ Real.sqrt (l i) :=
    Real.sqrt_le_sqrt (mul_le_of_le_one_right (hl i).le hc')
  have hy := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr (Real.sqrt_le_sqrt hi))
  have he : ∀ b : ℝ,Real.sqrt (l i*b*(1-2^(-(2*r i)))*(1-2^(-(2*s i)))) =
      Real.sqrt (l i*C)*Real.sqrt b := by
    intro b
    rw [← Real.sqrt_mul (mul_nonneg (hl i).le hc)]
    congr 1
    unfold C;ring
  rw [he,he]
  nlinarith [Real.sq_sqrt (hl i).le,Real.sq_sqrt (hv i).le,
    sq_nonneg (Real.sqrt (l i)-Real.sqrt (v i))]

variable {A B : Type} [Fintype A] [Fintype B]

lemma exp_map (P : ProbDist A) (q : A → B) (f : B → ℝ) :
    expectDist (P.map q) f = expectDist P (fun x => f (q x)) := by
  unfold expectDist ProbDist.map
  dsimp only
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

lemma exp_le (P : ProbDist A) {f g : A → ℝ} (h : ∀ x,f x ≤ g x) :
    expectDist P f ≤ expectDist P g := by
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (P.nonneg _)

lemma exp_add (P : ProbDist A) (f g : A → ℝ) :
    expectDist P (fun x => f x+g x) = expectDist P f + expectDist P g := by
  simp only [expectDist,mul_add,Finset.sum_add_distrib]

lemma exp_sub (P : ProbDist A) (f g : A → ℝ) :
    expectDist P (fun x => f x-g x) = expectDist P f - expectDist P g := by
  simp only [expectDist,mul_sub,Finset.sum_sub_distrib]

lemma exp_mul (P : ProbDist A) (a : ℝ) (f : A → ℝ) :
    expectDist P (fun x => a*f x) = a * expectDist P f := by
  simp only [expectDist,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma exp_sum (P : ProbDist A) (f : B → A → ℝ) :
    expectDist P (fun x => ∑ i,f i x) = ∑ i,expectDist P (f i) := by
  simp only [expectDist,Finset.mul_sum]
  exact Finset.sum_comm

lemma exp_cond (P : ProbDist (A × B)) (f : A → ℝ) (g h : B → ℝ) :
    expectDist P (fun x => g x.2*(f x.1-h x.2)) =
    expectDist P.snd (fun b => g b*(expectDist (condFst P b) f-h b)) := by
  unfold expectDist
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have eh : h b = (∑ x,(condFst P b).pmf x)*h b := by rw [ProbDist.sum_one,one_mul]
  dsimp only
  conv_rhs => rw [eh]
  rw [Finset.sum_mul,← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [joint_pmf_eq_snd_mul_condFst P]
  ring

variable [MeasurableSpace A] [MeasurableSingletonClass A]
  [MeasurableSpace B] [MeasurableSingletonClass B]
  {X : Type} [MeasurableSpace X] {M : Measure X} [IsProbabilityMeasure M]
  {q : X → A}

lemma exp_quantized (hq : Measurable q) (f : A → ℝ) :
    expectDist (quantized M hq) f = ∫ x,f (q x) ∂M := by
  rw [← integral_map hq.aemeasurable (measurable_of_countable f).aestronglyMeasurable,
    ← quantized_measure hq,integral_fintype Integrable.of_finite]
  simp only [expectDist,measureReal_def,toMeasure_singleton,ENNReal.toReal_ofReal
    (ProbDist.nonneg _ _),smul_eq_mul]

lemma bin_integrable (hq : Measurable q) (f : A → ℝ) :
    Integrable (fun x => f (q x)) M := by
  have : IsProbabilityMeasure (M.map q) := (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).mpr inferInstance
  exact (Integrable.of_finite (f := f) (μ := M.map q)).comp_measurable hq

omit [IsProbabilityMeasure M] in
lemma sq_diff {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hi : Integrable (fun x => (f x)^2) M) (hj : Integrable (fun x => (g x)^2) M) :
    Integrable (fun x => (f x-g x)^2) M := by
  exact ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hi |>.sub
    ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr hj)).integrable_sq

omit [IsProbabilityMeasure M] in
lemma test_eq {Y : Type} [MeasurableSpace Y] {N : Measure Y} [IsProbabilityMeasure N]
    {e : Y → A} (hq : Measurable q) (he : Measurable e) (f : A → ℝ)
    {g : X → ℝ} {h : Y → ℝ} (hg : Integrable g M) (hh : Integrable h N)
    {a : ℝ} (ht : ∀ k,(∫ x in q ⁻¹' {k},g x ∂M) = a * ∫ y in e ⁻¹' {k},h y ∂N) :
    Integrable (fun y => f (e y)*h y) N ∧
    Integrable (fun x => f (q x)*g x) M ∧
      (∫ x,f (q x)*g x ∂M) = a * ∫ y,f (e y)*h y ∂N := by
  have aux : ∀ {T : Type} [MeasurableSpace T] {L : Measure T} {u : T → A} {v : T → ℝ},
      Measurable u → Integrable v L → Integrable (fun x => f (u x)*v x) L ∧
      (∫ x,f (u x)*v x ∂L) = ∑ k,f k * ∫ x in u ⁻¹' {k},v x ∂L := by
    intro T _ L u v hu hv
    have heq : (fun x => f (u x)*v x) =
        fun x => ∑ k,f k*(u ⁻¹' {k}).indicator v x := by
      funext x;simp [Set.indicator]
    have hi : ∀ k,Integrable (fun x => f k*(u ⁻¹' {k}).indicator v x) L :=
      fun k => (hv.indicator (hu (measurableSet_singleton _))).const_mul _
    rw [heq,integral_finsetSum _ (fun k _ => hi k)]
    refine ⟨integrable_finsetSum _ (fun k _ => hi k),Finset.sum_congr rfl fun k _ => ?_⟩
    rw [integral_const_mul,integral_indicator (hu (measurableSet_singleton _))]
  rw [(aux hq hg).2,(aux he hh).2,Finset.mul_sum]
  refine ⟨(aux he hh).1,(aux hq hg).1,Finset.sum_congr rfl fun k _ => ?_⟩
  rw [ht,mul_left_comm]

lemma mean_test {r : Vec d} (hv : ∀ i,0 < v i) (hr : ∀ i,0 ≤ r i)
    {e : Vec d → B} (he : Measurable e) (f : B → ℝ) (i : Fin d) :
    Integrable (fun z => f (e z)*z i) (vecGaussMeasure (fun _ => 1)) ∧
    Integrable (fun b => f (e b.1)*b.2 i) (channel v r) ∧
    (∫ b,f (e b.1)*b.2 i ∂channel v r) =
      gain v r i * ∫ z,f (e z)*z i ∂vecGaussMeasure (fun _ => 1) := by
  have : IsProbabilityMeasure (joint v (noise v r) (gain v r)) := joint_probability hv (noise_pos hv r) _
  have hi : Integrable (fun b => b.2 i) (channel v r) :=
    ((memLp_two_iff_integrable_sq
      (by apply Measurable.aestronglyMeasurable;fun_prop)).mpr
      (joint_coordinate hv (noise_pos hv r) (gain_sq hv hr) i).1).integrable (by norm_num)
  have hj : Integrable (fun z => z i) (vecGaussMeasure (fun _ : Fin d => 1)) :=
    ((memLp_two_iff_integrable_sq
      (by apply Measurable.aestronglyMeasurable;fun_prop)).mpr
      (moment (fun _ : Fin d => zero_lt_one) i).1).integrable (by norm_num)
  exact test_eq (he.comp measurable_fst) he f hi hj
    (fun k => joint_mean hv (noise_pos hv r) (gain_sq hv hr) i (he (measurableSet_singleton k)))

end InfoTheory.PaperProofs.RdpLimitedCommonRandomness.TestChannel
