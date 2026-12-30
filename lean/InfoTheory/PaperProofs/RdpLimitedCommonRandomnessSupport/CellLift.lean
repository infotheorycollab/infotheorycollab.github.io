import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.Theorem2Achievability

/-!
# From finite-alphabet coding to a source with a finite measurable partition

Simulate the continuous reconstruction by drawing each letter from the
source conditional on the reported cell. The induced cell cost is exact.
Reverse KL and total variation can only decrease under this randomization.
-/

open scoped BigOperators ENNReal NNReal
open InfoTheory InfoTheory.Bridge MeasureTheory ProbabilityTheory Filter Topology InformationTheory
namespace InfoTheory.PaperProofs.RdpLimitedCommonRandomness.CellLift
open Classical

variable {X A B : Type*} [MeasurableSpace X] [Fintype A] [Fintype B]

noncomputable def mix (P : ProbDist A) (J : A → Measure X) :=
  ∑ a, ENNReal.ofReal (P.pmf a) • J a

lemma mix_apply (P : ProbDist A) (J : A → Measure X) (S : Set X) :
    mix P J S = ∑ a, ENNReal.ofReal (P.pmf a) * J a S := by
  simp only [mix,FunLike.coe_sum,Finset.sum_apply,smul_apply,smul_eq_mul]

lemma mix_prob (P : ProbDist A) (J : A → Measure X) [∀ a,IsProbabilityMeasure (J a)] :
    IsProbabilityMeasure (mix P J) := by
  constructor
  rw [mix_apply]
  simp only [measure_univ,mul_one,← ENNReal.ofReal_sum_of_nonneg (fun a _ => P.nonneg a),
    P.sum_one,ENNReal.ofReal_one]

lemma mix_map (P : ProbDist A) (J : B → Measure X) (f : A → B) :
    mix (P.map f) J = mix P (fun a => J (f a)) := by
  ext S hS
  rw [mix_apply,mix_apply]
  have he : ∀ b,(P.map f).pmf b = ∑ a,if f a = b then P.pmf a else 0 := fun _ => rfl
  have hh : ∀ b, ENNReal.ofReal ((P.map f).pmf b)*J b S =
      ∑ a, if f a = b then ENNReal.ofReal (P.pmf a)*J b S else 0 := by
    intro b
    rw [he,ENNReal.ofReal_sum_of_nonneg (fun a _ => by split <;> simp [P.nonneg a]),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    split <;> simp
  simp_rw [hh]
  rw [Finset.sum_comm]
  simp

lemma mix_kl (P Q : ProbDist A) (J : A → Measure X) [∀ a,IsProbabilityMeasure (J a)]
    (h : AbsCont P Q) :
    klDiv (mix P J) (mix Q J) ≤ ENNReal.ofReal (Real.log 2 * klDivergence P Q) := by
  let : MeasurableSpace A := ⊤
  have : DiscreteMeasurableSpace A := ⟨fun _ => trivial⟩
  let K : Kernel A X := Kernel.ofFunOfCountable J
  have : IsMarkovKernel K := ⟨fun a => by change IsProbabilityMeasure (J a);infer_instance⟩
  have he : ∀ R : ProbDist A, K ∘ₘ toMeasure R = mix R J := by
    intro R
    ext S hS
    rw [Measure.bind_apply hS (Kernel.aemeasurable _),lintegral_fintype,mix_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [toMeasure_singleton,mul_comm];rfl
  have hfin := klDiv_ne_top ((toMeasure_absCont_iff P Q).mpr h) (Integrable.of_finite)
  rw [← he,← he,klDivergence_eq_toReal_klDiv P Q h,ENNReal.ofReal_toReal hfin]
  exact klDiv_comp_right_le _ _ K

lemma mix_tv (P Q : ProbDist A) (J : A → Measure X) [∀ a,IsProbabilityMeasure (J a)] :
    tvMeasure (mix P J) (mix Q J) ≤ tvDistance P Q := by
  refine csSup_le ⟨_,∅,MeasurableSet.empty,rfl⟩ ?_
  rintro _ ⟨S,_,rfl⟩
  have he : ∀ R : ProbDist A,(mix R J S).toReal = ∑ a,R.pmf a*(J a S).toReal := by
    intro R
    rw [mix_apply,ENNReal.toReal_sum (fun _ _ => by finiteness)]
    exact Finset.sum_congr rfl fun a _ => by
      rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (R.nonneg a)]
  let f := fun a => (J a S).toReal
  have hz : ∑ a,(P.pmf a-Q.pmf a)*f a =
      ∑ a,(P.pmf a-Q.pmf a)*(f a-1/2) := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,P.sum_one,Q.sum_one]
    ring
  rw [he,he,← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  rw [hz]
  unfold tvDistance
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  have hu : f a ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := J a) (s := S))
  have hf : |f a-1/2| ≤ 1/2 :=
    abs_le.mpr ⟨by linarith [show 0 ≤ f a from ENNReal.toReal_nonneg],by linarith⟩
  rw [abs_mul,mul_comm (1/2:ℝ)]
  exact mul_le_mul_of_nonneg_left hf (abs_nonneg _)

structure Cells [MeasurableSpace A] (μ : Measure X) (P : ProbDist A) where
  q : X → A
  hq : Measurable q
  J : A → Measure X
  prob : ∀ a, IsProbabilityMeasure (J a)
  mixture : mix P J = μ
  support : ∀ a, ∀ᵐ x ∂J a,q x = a

namespace Cells

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : Measure X} {P : ProbDist A} (C : Cells μ P)

noncomputable def block {n : ℕ} (a : Fin n → A) :=
  Measure.pi (fun t => C.J (a t))

instance block_prob {n : ℕ} (a : Fin n → A) : IsProbabilityMeasure (C.block a) := by
  have := C.prob
  unfold block;infer_instance

omit [MeasurableSingletonClass A] in
lemma block_mix (n : ℕ) :
    mix (iidDist P n) C.block = GeneralCode.iidMeasure μ n := by
  have := C.prob
  have : IsProbabilityMeasure μ := C.mixture ▸ mix_prob P C.J
  symm
  apply Measure.pi_eq
  intro S hS
  rw [mix_apply]
  have he : ∀ t, μ (S t) = ∑ a, ENNReal.ofReal (P.pmf a) * C.J a (S t) :=
    fun t => by rw [← mix_apply,C.mixture]
  simp_rw [he]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold block
  rw [Measure.pi_pi,Finset.prod_mul_distrib]
  simp only [iidDist,ENNReal.ofReal_prod_of_nonneg (fun i _ => P.nonneg (a i))]

omit [MeasurableSingletonClass A] in
lemma block_support {n : ℕ} (a : Fin n → A) :
    ∀ᵐ x ∂C.block a, (fun t => C.q (x t)) = a := by
  have := C.prob
  have h : ∀ t, ∀ᵐ x ∂C.block a,C.q (x t) = a t :=
    fun t => (Measure.quasiMeasurePreserving_eval (fun j => C.J (a j)) t).ae (C.support (a t))
  filter_upwards [ae_all_iff.mpr h] with x hx
  exact funext hx

omit [MeasurableSingletonClass A] in
lemma integral_cells {n : ℕ} (f : (Fin n → A) → (Fin n → X) → ℝ≥0∞) :
    (∫⁻ x, f (fun t => C.q (x t)) x ∂GeneralCode.iidMeasure μ n) =
      ∑ a, ENNReal.ofReal ((iidDist P n).pmf a) * (∫⁻ x,f a x ∂C.block a) := by
  rw [← C.block_mix n]
  unfold mix
  rw [lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [lintegral_smul_measure,smul_eq_mul]
  congr 1
  exact lintegral_congr_ae ((C.block_support a).mono fun x hx => congrArg (fun b => f b x) hx)

variable {n : ℕ} {R Rc : ℝ} (L : DmsCode A n R Rc ⊤)

noncomputable def code : GeneralCode X n R Rc ⊤ where
  M := L.M
  hM_pos := L.hM_pos
  hM_le := L.hM_le
  enc x k := L.enc ((fun t => C.q (x t)),k)
  hEncMeas := by
    intro k m
    exact (measurable_of_countable (fun a : Fin n → A => (L.enc (a,k)).pmf m)).comp
      (Measurable.of_eval (fun t => C.hq.comp (measurable_pi_apply t)))
  dec a := mix (L.dec a) C.block
  hDecProb a := mix_prob _ _
  hRd := by
    intro r h
    simp at h

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
private lemma joint_sum (hRc : 0 ≤ Rc) (F : (Fin n → A) → (Fin n → A) → ℝ≥0∞) :
    ∑ t, ENNReal.ofReal ((L.jointLaw P hRc).pmf t)*F t.1 t.2.2 =
    ∑ m,∑ k, (floorPow2 n Rc:ℝ≥0∞)⁻¹ * ∑ x, ENNReal.ofReal ((iidDist P n).pmf x) *
      (ENNReal.ofReal ((L.enc (x,k)).pmf m) * ∑ y,ENNReal.ofReal ((L.dec (m,k)).pmf y)*F x y) := by
  have hK : 0 < (floorPow2 n Rc:ℝ) := by exact_mod_cast floorPow2_pos n hRc
  simp only [Fintype.sum_prod_type]
  conv_lhs =>
    rw [Finset.sum_comm]
    arg 2
    ext m
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hP := (iidDist P n).nonneg a
  have he := (L.enc (a,k)).nonneg m
  have hd := (L.dec (m,k)).nonneg b
  simp only [DmsCode.jointLaw]
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤
    (iidDist P n).pmf a * (1/(floorPow2 n Rc:ℝ)) * (L.enc (a,k)).pmf m),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (iidDist P n).pmf a * (1/(floorPow2 n Rc:ℝ))),
    ENNReal.ofReal_mul hP,one_div,ENNReal.ofReal_inv_of_pos hK, ENNReal.ofReal_natCast]
  ac_rfl

theorem output (hRc : 0 ≤ Rc) :
    (C.code L).outputMeasure μ = mix (L.outputDist P hRc) C.block := by
  have hm : ∀ m k,(C.code L).msgSeedProb μ m k =
      (floorPow2 n Rc:ℝ≥0∞)⁻¹ * ∑ a,ENNReal.ofReal ((iidDist P n).pmf a) *
        ENNReal.ofReal ((L.enc (a,k)).pmf m) := by
    intro m k
    unfold GeneralCode.msgSeedProb
    change (floorPow2 n Rc:ℝ≥0∞)⁻¹ * (∫⁻ x, ENNReal.ofReal
      ((L.enc ((fun t => C.q (x t)),k)).pmf m) ∂GeneralCode.iidMeasure μ n) = _
    rw [C.integral_cells (fun a _ => ENNReal.ofReal ((L.enc (a,k)).pmf m))]
    simp
  ext S hS
  unfold DmsCode.outputDist
  rw [mix_map,mix_apply,joint_sum L hRc (fun _ b => C.block b S)]
  unfold GeneralCode.outputMeasure
  simp only [FunLike.coe_sum,Finset.sum_apply,smul_apply,smul_eq_mul,hm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
  change _ * mix (L.dec (m,k)) C.block S = _
  rw [mix_apply,mul_assoc,Finset.sum_mul]
  simp only [mul_assoc]

omit [MeasurableSingletonClass A] in
private lemma block_cost (d : X → X → ℝ≥0∞) (hd : Measurable (Function.uncurry d))
    (a b : Fin n → A) :
    (∫⁻ x,∫⁻ y,∑ t,d (x t) (y t) ∂C.block b ∂C.block a) =
      ∑ t,∫⁻ x,∫⁻ y,d x y ∂C.J (b t) ∂C.J (a t) := by
  have := C.prob
  have he : ∀ (r : Fin n → A) (t : Fin n) (g : X → ℝ≥0∞), Measurable g →
      (∫⁻ x,g (x t) ∂C.block r) = ∫⁻ x,g x ∂C.J (r t) := by
    intro r t g hg
    have hp := measurePreserving_eval (fun j => C.J (r j)) t
    exact (lintegral_map hg hp.measurable).symm.trans (by unfold block;rw [hp.map_eq])
  have hi : ∀ x : Fin n → X, (∫⁻ y,∑ t,d (x t) (y t) ∂C.block b) =
      ∑ t, ∫⁻ y,d (x t) y ∂C.J (b t) := by
    intro x
    have hm : ∀ t,Measurable (fun y : Fin n → X => d (x t) (y t)) :=
      fun t => hd.comp (measurable_const.prodMk (measurable_pi_apply t))
    rw [lintegral_finsetSum _ (fun t _ => hm t)]
    exact Finset.sum_congr rfl fun t _ => he b t (d (x t)) (hd.comp measurable_prodMk_left)
  have hg := fun t => Measurable.lintegral_prod_right' (ν := C.J (b t)) hd
  simp_rw [hi]
  have hm : ∀ t,Measurable (fun x : Fin n → X => ∫⁻ y,d (x t) y ∂C.J (b t)) :=
    fun t => (hg t).comp (measurable_pi_apply t)
  rw [lintegral_finsetSum _ (fun t _ => hm t)]
  exact Finset.sum_congr rfl fun t _ => he a t _ (hg t)

theorem distortion (hn : 0 < n) (hRc : 0 ≤ Rc) (d : X → X → ℝ≥0∞) (hd : Measurable (Function.uncurry d))
    (D : A → A → ℝ) (hD : ∀ a b,0 ≤ D a b)
    (hc : ∀ a b,(∫⁻ x,∫⁻ y,d x y ∂C.J b ∂C.J a) = ENNReal.ofReal (D a b)) :
    (C.code L).distortion μ d = (L.distortion P D hRc : EReal) := by
  let F := fun (a b : Fin n → A) => ENNReal.ofReal (∑ t,D (a t) (b t))
  have hF : ∀ a b,(∫⁻ x,∫⁻ y,∑ t,d (x t) (y t) ∂C.block b ∂C.block a) = F a b := by
    intro a b
    rw [C.block_cost d hd a b]
    simp_rw [hc]
    exact (ENNReal.ofReal_sum_of_nonneg fun _ _ => hD _ _).symm
  let G := fun (m : Fin L.M) k (x : Fin n → X) =>
    ∫⁻ y,∑ t,d (x t) (y t) ∂mix (L.dec (m,k)) C.block
  have hg : ∀ m k a,(∫⁻ x,G m k x ∂C.block a) =
      ∑ b, ENNReal.ofReal ((L.dec (m,k)).pmf b)*F a b := by
    intro m k a
    let g := fun (b : Fin n → A) (x : Fin n → X) => ∫⁻ y,∑ t,d (x t) (y t) ∂C.block b
    have hmg : ∀ b, Measurable (g b) := by
      intro b
      refine Measurable.lintegral_prod_right' (f := fun z : (Fin n → X) × (Fin n → X) =>
        ∑ t,d (z.1 t) (z.2 t)) ?_
      exact Finset.measurable_fun_sum _ fun i _ =>
        hd.comp (f := fun z : (Fin n → X) × (Fin n → X) => (z.1 i,z.2 i)) (by fun_prop)
    unfold G mix
    simp only [lintegral_finsetSum_measure,lintegral_smul_measure,smul_eq_mul]
    have hm : ∀ b, Measurable (fun x => ENNReal.ofReal ((L.dec (m,k)).pmf b)*g b x) :=
      fun b => measurable_const.mul (hmg b)
    rw [lintegral_finsetSum _ (fun b _ => hm b)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact congrArg (fun r => ENNReal.ofReal ((L.dec (m,k)).pmf b)*r) (hF a b)
  have hi : ∀ (m : Fin L.M) k, (∫⁻ x, ENNReal.ofReal ((L.enc ((fun t => C.q (x t)),k)).pmf m) * G m k x
      ∂GeneralCode.iidMeasure μ n) = ∑ a, ENNReal.ofReal ((iidDist P n).pmf a) *
      (ENNReal.ofReal ((L.enc (a,k)).pmf m) *
        ∑ b,ENNReal.ofReal ((L.dec (m,k)).pmf b)*F a b) := by
    intro m k
    refine (C.integral_cells (fun a x => ENNReal.ofReal ((L.enc (a,k)).pmf m)*G m k x)).trans ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,hg m k a]
  let J := L.jointLaw P hRc
  have hnn : ∀ t : (Fin n → A) × (Fin L.M × Fin (floorPow2 n Rc)) × (Fin n → A),
      0 ≤ J.pmf t * ∑ i,D (t.1 i) (t.2.2 i) :=
    fun t => mul_nonneg (J.nonneg t) (Finset.sum_nonneg fun _ _ => hD _ _)
  have hdn : 0 ≤ L.distortion P D hRc := mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => hnn t)
  rw [show (L.distortion P D hRc:EReal) = (ENNReal.ofReal (L.distortion P D hRc)).toEReal by
    rw [EReal.coe_ennreal_ofReal,max_eq_left hdn]]
  unfold DmsCode.distortion expectDist
  rw [ENNReal.ofReal_mul (by positivity),one_div,ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_natCast,ENNReal.ofReal_sum_of_nonneg (fun t _ => hnn t)]
  simp_rw [ENNReal.ofReal_mul (J.nonneg _)]
  rw [joint_sum L hRc F]
  unfold GeneralCode.distortion
  exact congrArg ENNReal.toEReal (congrArg (fun r => (n:ℝ≥0∞)⁻¹*r) (Finset.sum_congr rfl
    fun m _ => Finset.sum_congr rfl fun k _ => congrArg
      (fun r => (floorPow2 n Rc:ℝ≥0∞)⁻¹*r) (hi m k)))

theorem rkl (hn : 0 < n) (hRc : 0 ≤ Rc) :
    generalPerRKL μ n ((C.code L).outputMeasure μ) ≤
      dmsPerRKL P n (L.outputDist P hRc) := by
  rw [C.output L hRc]
  unfold dmsPerRKL
  split
  · rename_i h
    have hkl := mix_kl _ _ C.block h
    rw [C.block_mix] at hkl
    have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hpos := klDivergence_nonneg _ _ h
    unfold generalPerRKL
    refine le_trans (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (mul_le_mul_right
      (ENNReal.div_le_div_right hkl _) _)) ?_
    rw [ENNReal.ofReal_mul hlog.le,mul_comm (ENNReal.ofReal (Real.log 2)),ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr hlog).ne' ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_natCast,← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_mul (by positivity),EReal.coe_ennreal_ofReal,one_div,max_eq_left (by positivity)]

  · exact le_top

theorem tv (hRc : 0 ≤ Rc) :
    generalPerTV μ n ((C.code L).outputMeasure μ) ≤
      dmsPerTV P n (L.outputDist P hRc) := by
  rw [C.output L hRc]
  unfold generalPerTV dmsPerTV
  rw [← C.block_mix n]
  exact EReal.coe_le_coe_iff.mpr (mix_tv _ _ _)

variable {Bper : ℝ} {d : X → X → ℝ≥0∞} {D : A → A → ℝ}

include C in
theorem achievable (hRc : 0 ≤ Rc) (hd : Measurable (Function.uncurry d))
    (hD : ∀ a b,0 ≤ D a b)
    (hc : ∀ a b,(∫⁻ x,∫⁻ y,d x y ∂C.J b ∂C.J a) = ENNReal.ofReal (D a b))
    (per : ∀ n : ℕ,Measure (Fin n → X) → EReal)
    (per' : ∀ n : ℕ,ProbDist (Fin n → A) → EReal)
    (ht : ∀ n, ∀ L : DmsCode A (n+1) R Rc ⊤,
      per (n+1) ((C.code L).outputMeasure μ) ≤ per' (n+1) (L.outputDist P hRc))
    {z : ℝ} (h : DmsAchievable P D per' R Rc ⊤ hRc z Bper) :
    GeneralAchievable μ d per R Rc ⊤ z Bper := by
  obtain ⟨L,h1,h2⟩ := h
  refine ⟨fun n => C.code (L n),?_,(limsup_le_limsup
    (Eventually.of_forall fun n => ht n (L n))).trans h2⟩
  exact (limsup_le_limsup (Eventually.of_forall fun n =>
    (C.distortion (L n) (Nat.succ_pos n) hRc d hd D hD hc).le)).trans h1

include C in
theorem rkl_cost (hRc : 0 ≤ Rc) (hd : Measurable (Function.uncurry d))
    (hD : ∀ a b,0 ≤ D a b)
    (hc : ∀ a b,(∫⁻ x,∫⁻ y,d x y ∂C.J b ∂C.J a) = ENNReal.ofReal (D a b)) :
    generalDStar μ d (generalPerRKL μ) R Rc ⊤ Bper ≤
    dmsDStar P D (dmsPerRKL P) R Rc ⊤ hRc Bper := by
  apply le_sInf
  rintro _ ⟨z,rfl,h⟩
  exact sInf_le ⟨z,rfl,C.achievable hRc hd hD hc _ _ (fun n L => C.rkl L (Nat.succ_pos n) hRc) h⟩

include C in
theorem tv_cost (hRc : 0 ≤ Rc) (hd : Measurable (Function.uncurry d))
    (hD : ∀ a b,0 ≤ D a b)
    (hc : ∀ a b,(∫⁻ x,∫⁻ y,d x y ∂C.J b ∂C.J a) = ENNReal.ofReal (D a b)) :
    generalDStar μ d (generalPerTV μ) R Rc ⊤ Bper ≤
    dmsDStar P D (dmsPerTV P) R Rc ⊤ hRc Bper := by
  apply le_sInf
  rintro _ ⟨z,rfl,h⟩
  exact sInf_le ⟨z,rfl,C.achievable hRc hd hD hc _ _ (fun n L => C.tv L hRc) h⟩

end Cells
end InfoTheory.PaperProofs.RdpLimitedCommonRandomness.CellLift

namespace InfoTheory.PaperProofs.RdpLimitedCommonRandomness.CellLift
open Classical

/-- In the asymptotic model, every finite upper bound on the operational
infimum is itself achievable, even at a perception boundary. -/
theorem attain {X : Type*} [MeasurableSpace X] {μ : Measure X} {d : X → X → ℝ≥0∞}
    {per : ∀ n : ℕ, Measure (Fin n → X) → EReal} {R Rc z P : ℝ} {Rd : WithTop ℝ}
    (h : generalDStar μ d per R Rc Rd P ≤ (z:EReal)) :
    GeneralAchievable μ d per R Rc Rd z P := by
  let A := fun n => GeneralCode X (n+1) R Rc Rd
  let D := fun (n : ℕ) (C : A n) => C.distortion μ d
  let p := fun (n : ℕ) (C : A n) => per (n+1) (C.outputMeasure μ)
  have hh : ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, b < z+ε ∧ GeneralAchievable μ d per R Rc Rd b P := by
    intro ε hε
    have hh := h.trans_lt (EReal.coe_lt_coe_iff.mpr (show z < z+ε by linarith))
    unfold generalDStar at hh
    obtain ⟨_,⟨b,rfl,hb⟩,hlt⟩ := sInf_lt_iff.mp hh
    exact ⟨b,EReal.coe_lt_coe_iff.mp hlt,hb⟩
  obtain ⟨_,_,C₀,_⟩ := hh 1 one_pos
  let e := fun k : ℕ => 1 / ((k+1:ℕ):ℝ)
  let good := fun n k => ∃ a : A n, D n a ≤ ((z+e k:ℝ):EReal) ∧ p n a ≤ ((P+e k:ℝ):EReal)
  have hg : ∀ k, ∀ᶠ n in atTop,good n k := by
    intro k
    have he : 0 < e k := by unfold e;positivity
    obtain ⟨b,hb,C,h1,h2⟩ := hh _ he
    filter_upwards [eventually_le_of_limsup_le (show 0 < z+e k-b by linarith) h1,
      eventually_le_of_limsup_le he h2] with n hn hn'
    exact ⟨C n, hn.trans (EReal.coe_le_coe_iff.mpr (by linarith)),hn'⟩
  let m := fun n => Nat.findGreatest (good n) n
  let a := fun n => if h : good n (m n) then h.choose else C₀ n
  have ha : ∀ k, ∀ᶠ n in atTop, D n (a n) ≤ ((z+e k:ℝ):EReal) ∧
      p n (a n) ≤ ((P+e k:ℝ):EReal) := by
    intro k
    filter_upwards [hg k,eventually_ge_atTop k] with n hn hn'
    have hm : good n (m n) := Nat.findGreatest_spec hn' hn
    have hk : k ≤ m n := Nat.le_findGreatest hn' hn
    have he : e (m n) ≤ e k :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)
    simp only [a,dite_eq_left hm]
    exact ⟨hm.choose_spec.1.trans (EReal.coe_le_coe_iff.mpr (add_le_add le_rfl he)),
      hm.choose_spec.2.trans (EReal.coe_le_coe_iff.mpr (add_le_add le_rfl he))⟩
  have ht : ∀ x : ℝ,Tendsto (fun k => ((x+e k : ℝ):EReal)) atTop (𝓝 (x:EReal)) := by
    intro x
    apply EReal.tendsto_coe.mpr
    simpa [e] using (tendsto_const_nhds (x := x)).add
      ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1))
  exact ⟨a,ge_of_tendsto (ht z) (Eventually.of_forall fun k =>
    limsup_le_of_eventually_le ((ha k).mono fun _ hn => hn.1)),
    ge_of_tendsto (ht P) (Eventually.of_forall fun k =>
    limsup_le_of_eventually_le ((ha k).mono fun _ hn => hn.2))⟩

variable {X A : Type*} [MeasurableSpace X] [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {μ : Measure X} {P : ProbDist A} {R Rc B : ℝ}
    {d : X → X → ℝ≥0∞} {D : A → A → ℝ}

/-- A finite Markov description with the right information budgets gives
a continuous-alphabet reverse KL code by conditional reconstruction. -/
theorem Cells.rkl_chain {U : Type*} [Fintype U] (C : Cells μ P)
    (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hB : 0 ≤ B)
    (hd : Measurable (Function.uncurry d)) (hD : ∀ a b,0 ≤ D a b)
    (hc : ∀ a b,(∫⁻ x,∫⁻ y,d x y ∂C.J b ∂C.J a) = ENNReal.ofReal (D a b))
    (J : ProbDist (A × U × A)) (hX : J.map (fun t => t.1) = P)
    (hMC : IsMarkovChain J) (hac : AbsCont (J.map (fun t => t.2.2)) P)
    (hIX : mutualInfo (J.map (fun t => (t.1, t.2.1))) ≤ R)
    (hP : klDivergence (J.map (fun t => t.2.2)) P +
      max (mutualInfo (J.map (fun t => (t.2.2, t.2.1))) - (R + Rc)) 0 ≤ B) :
    GeneralAchievable μ d (generalPerRKL μ) R Rc ⊤
      (expectDist J (fun t => D t.1 t.2.2)) B := by
  apply attain
  exact (C.rkl_cost hRc hd hD hc).trans
    (thm_dms_rkl_operational_achievability P D hR hRc hB J hX hMC hac hIX hP)

/-- The perfect-realism DMS input lifts to arbitrary finite partitions. -/
theorem Cells.tv_chain {U : Type} [Fintype U] (C : Cells μ P)
    (hRc : 0 ≤ Rc)
    (hd : Measurable (Function.uncurry d)) (hD : ∀ a b,0 ≤ D a b)
    (hc : ∀ a b,(∫⁻ x,∫⁻ y,d x y ∂C.J b ∂C.J a) = ENNReal.ofReal (D a b))
    (hCa : CitedCaratheodory A D) (hWa : CitedWagnerPerfDms A P D R Rc hRc)
    (J : ProbDist (A × U × A)) (hX : J.map (fun t => t.1) = P)
    (hY : J.map (fun t => t.2.2) = P) (hMC : IsMarkovChain J)
    (hIX : mutualInfo (J.map (fun t => (t.1, t.2.1))) ≤ R)
    (hIY : mutualInfo (J.map (fun t => (t.2.2, t.2.1))) ≤ R + Rc) :
    GeneralAchievable μ d (generalPerTV μ) R Rc ⊤
      (expectDist J (fun t => D t.1 t.2.2)) 0 := by
  apply attain
  refine le_trans (C.tv_cost hRc hd hD hc) (le_trans (sInf_le
    ⟨_,rfl,hWa.achievable⟩) (EReal.coe_le_coe_iff.mpr ?_))
  obtain ⟨J',hmc,hx,hy,hi,hj,he⟩ := hCa.reduce J hMC
  have hac : AbsCont P P := fun _ h => h
  have hz : klDivergence P P = 0 := (klDivergence_eq_zero_iff _ _ hac).mpr rfl
  have hf : DmsRklFeasible P R Rc 0 J' := by
    refine ⟨hx.trans hX,hmc,?_,hi.le.trans hIX,?_⟩
    · simpa only [hy,hY] using hac
    · rw [hy,hY,hj,hz,max_eq_right (by linarith)]
      norm_num
  refine csInf_le ⟨0,?_⟩ ⟨J',hf,he.symm⟩
  rintro _ ⟨K,_,rfl⟩
  exact Finset.sum_nonneg fun t _ => mul_nonneg (K.nonneg _) (hD _ _)
end InfoTheory.PaperProofs.RdpLimitedCommonRandomness.CellLift

namespace InfoTheory.PaperProofs.RdpLimitedCommonRandomness.CellLift
open Classical

variable {X A : Type*} [MeasurableSpace X] [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {μ : Measure X} [IsProbabilityMeasure μ]

/-- The actual probability vector of a measurable quantizer. -/
noncomputable def quantized (μ : Measure X) [IsProbabilityMeasure μ]
    {q : X → A} (hq : Measurable q) : ProbDist A where
  pmf a := μ.real (q ⁻¹' {a})
  nonneg a := measureReal_nonneg
  sum_one := by
    have h : ∑ a, μ (q ⁻¹' {a}) = 1 := by
      have hh : (∫⁻ _ : A,(1:ℝ≥0∞) ∂μ.map q) = 1 := by simp [Measure.map_apply hq]
      rw [lintegral_fintype] at hh
      simpa only [one_mul,Measure.map_apply hq (measurableSet_singleton _)] using hh
    simp only [measureReal_def,← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _),h,
      ENNReal.toReal_one]

lemma quantized_measure {q : X → A} (hq : Measurable q) :
    toMeasure (quantized μ hq) = μ.map q := by
  apply Measure.ext_of_singleton
  intro a
  rw [toMeasure_singleton,Measure.map_apply hq (measurableSet_singleton a)]
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

/-- Normalized restrictions supply a conditional reconstruction kernel
for every measurable finite partition with positive-mass cells. -/
noncomputable def partition {q : X → A} (hq : Measurable q)
    (hpos : ∀ a, μ (q ⁻¹' {a}) ≠ 0) : Cells μ (quantized μ hq) where
  q := q
  hq := hq
  J a := (μ (q ⁻¹' {a}))⁻¹ • μ.restrict (q ⁻¹' {a})
  prob := by
    intro a
    constructor
    rw [smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,
      ENNReal.inv_mul_cancel (hpos a) (measure_ne_top _ _)]
  mixture := by
    ext S hS
    rw [mix_apply]
    have he : ∀ a, ENNReal.ofReal ((quantized μ hq).pmf a) *
        (((μ (q ⁻¹' {a}))⁻¹ • μ.restrict (q ⁻¹' {a})) S) = μ (S ∩ q ⁻¹' {a}) := by
      intro a
      simp only [quantized,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),
        smul_apply,smul_eq_mul,← mul_assoc,ENNReal.mul_inv_cancel (hpos a) (measure_ne_top _ _),
        one_mul,Measure.restrict_apply hS]
    simp_rw [he]
    have hh : (∫⁻ _ : A,(1:ℝ≥0∞) ∂(μ.restrict S).map q) = μ S := by
      simp [Measure.map_apply hq]
    rw [lintegral_fintype] at hh
    simpa only [one_mul,Measure.map_apply hq (measurableSet_singleton _),
      Measure.restrict_apply (hq (measurableSet_singleton _)),Set.inter_comm] using hh
  support := by
    intro a
    exact Measure.ae_smul_measure (ae_restrict_mem (hq (measurableSet_singleton a))) _

lemma quantized_rkl {ν : Measure X} [IsProbabilityMeasure ν] {q : X → A} (hq : Measurable q)
    {P : ℝ} (hP : klDiv ν μ ≤ ENNReal.ofReal (P*Real.log 2)) (hp : 0 ≤ P) :
    AbsCont (quantized ν hq) (quantized μ hq) ∧
      klDivergence (quantized ν hq) (quantized μ hq) ≤ P := by
  have h := (klDiv_map_le ν μ hq).trans hP
  rw [← quantized_measure hq,← quantized_measure hq] at h
  have ha := (toMeasure_absCont_iff _ _).mp
    (klDiv_ne_top_iff.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)).1
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨ha,(mul_le_mul_iff_right₀ hlog).mp ?_⟩
  rw [klDivergence_eq_toReal_klDiv _ _ ha,mul_comm (Real.log 2)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hp hlog.le))

end InfoTheory.PaperProofs.RdpLimitedCommonRandomness.CellLift

namespace InfoTheory.PaperProofs.RdpLimitedCommonRandomness.CellLift

variable {X A : Type*} [MeasurableSpace X] [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {μ : Measure X} {P : ProbDist A}

omit [MeasurableSingletonClass A] in
theorem Cells.costs (C : Cells μ P) (hP : ∀ a,0 < P.pmf a)
    (d : X → X → ℝ≥0∞) (_hd : Measurable (Function.uncurry d))
    (hfin : (∫⁻ x,∫⁻ y,d x y ∂μ ∂μ) ≠ ⊤) :
    ∃ D : A → A → ℝ,(∀ a b,0 ≤ D a b) ∧
      ∀ a b,(∫⁻ x,∫⁻ y,d x y ∂C.J b ∂C.J a) = ENNReal.ofReal (D a b) := by
  let F := fun a b => ∫⁻ x,∫⁻ y,d x y ∂C.J b ∂C.J a
  refine ⟨fun a b => (F a b).toReal,fun _ _ => ENNReal.toReal_nonneg,?_⟩
  intro a b
  refine (ENNReal.ofReal_toReal ?_).symm
  have hle : ∀ a,ENNReal.ofReal (P.pmf a) • C.J a ≤ μ := by
    intro i
    refine le_trans ?_ C.mixture.le
    exact Finset.single_le_sum (f := fun j => ENNReal.ofReal (P.pmf j) • C.J j)
      (fun _ _ => bot_le) (Finset.mem_univ i)
  have h : (∫⁻ x,∫⁻ y,d x y ∂(ENNReal.ofReal (P.pmf b) • C.J b)
      ∂(ENNReal.ofReal (P.pmf a) • C.J a)) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (lintegral_mono' (hle a)
      (fun x => lintegral_mono' (hle b) le_rfl))
  simp only [lintegral_smul_measure,smul_eq_mul,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h
  intro he
  rw [he,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (hP a)).ne',
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr (hP b)).ne'] at h
  exact h rfl

end InfoTheory.PaperProofs.RdpLimitedCommonRandomness.CellLift
