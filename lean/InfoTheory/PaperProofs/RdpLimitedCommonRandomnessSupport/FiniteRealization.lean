import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.TwoBooks

/-!
# Realization of balanced codebooks with a finite private seed
-/

open scoped BigOperators ENNReal NNReal
open InfoTheory InfoTheory.Bridge MeasureTheory ProbabilityTheory Filter Topology InformationTheory
namespace InfoTheory.PaperProofs.RdpLimitedCommonRandomness.BalancedChannel
open Classical TestChannel CellLift

variable {A B C D I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype I]
  {n m k j : ℕ} {R Rc Rd : ℝ}

noncomputable def ee (P : ProbDist A) (f : A → ℝ≥0∞) :=
  ∑ a, ENNReal.ofReal (P.pmf a) * f a

lemma ee_real (P : ProbDist A) (f : A → ℝ) (hf : ∀ a,0 ≤ f a) :
    ee P (fun a => ENNReal.ofReal (f a)) = ENNReal.ofReal (expectDist P f) := by
  rw [expectDist,ENNReal.ofReal_sum_of_nonneg (fun a _ => mul_nonneg (P.nonneg _) (hf _))]
  exact Finset.sum_congr rfl fun a _ => (ENNReal.ofReal_mul (P.nonneg a)).symm

lemma ee_flat (hm : 0 < m) (f : Fin m → ℝ≥0∞) :
    ee (flat hm) f = (m:ℝ≥0∞)⁻¹ * ∑ i,f i := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  simp only [ee,flat,one_div,ENNReal.ofReal_inv_of_pos hp,ENNReal.ofReal_natCast,Finset.mul_sum]

lemma ee_prod (P : ProbDist A) (Q : ProbDist B) (f : A × B → ℝ≥0∞) :
    ee (P.prod Q) f = ee P (fun a => ee Q (fun b => f (a,b))) := by
  unfold ee
  rw [Fintype.sum_prod_type]
  simp only [ProbDist.prod,Finset.mul_sum,mul_assoc,ENNReal.ofReal_mul (P.nonneg _)]

lemma ee_split (hm : 0 < m) (hk : 0 < k) (f : Fin (m*k) → ℝ≥0∞) :
    ee (flat (Nat.mul_pos hm hk)) f =
      ∑ i : Fin m,∑ w : Fin k,(k:ℝ≥0∞)⁻¹*((m:ℝ≥0∞)⁻¹*f (finProdFinEquiv (i,w))) := by
  rw [ee_flat,Nat.cast_mul,ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp)),
    ← Equiv.sum_comp finProdFinEquiv f,Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ac_rfl

lemma ee_mul (P : ProbDist A) (f : A → ℝ≥0∞) (z : ℝ≥0∞) :
    z*ee P f = ee P (fun a => z*f a) := by
  unfold ee;rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable {X : Type} [MeasurableSpace X]

lemma mix_integral (P : ProbDist A) (W : A → Measure X) (f : X → ℝ≥0∞) :
    (∫⁻ x,f x ∂mix P W) = ee P (fun a => ∫⁻ x,f x ∂W a) := by
  simp only [mix,lintegral_finsetSum_measure,lintegral_smul_measure,smul_eq_mul,ee]

lemma mix_assoc (P : ProbDist A) (W : Channel A B) (T : B → Measure X) :
    mix P (fun a => mix (W a) T) = mix (outputMarginal P W) T := by
  ext S hS
  simp only [mix_apply,outputMarginal_pmf,ENNReal.ofReal_sum_of_nonneg
    (fun a _ => mul_nonneg (P.nonneg a) ((W a).nonneg _)),ENNReal.ofReal_mul (P.nonneg _),
    Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

noncomputable def pairLaw (P : ProbDist I) (M : I → Measure X) (y : I → X) :=
  mix P (fun i => (M i).map (fun x => (x,y i)))

lemma pairLaw_coupling (P : ProbDist I) (M : I → Measure X)
    [∀ i,IsProbabilityMeasure (M i)] (y : I → X) :
    IsCoupling (mix P M) (mix P (fun i => Measure.dirac (y i))) (pairLaw P M y) := by
  have hm : ∀ i, Measurable (fun x : X => (x,y i)) := fun _ => by fun_prop
  have hi : ∀ i,IsProbabilityMeasure ((M i).map (fun x => (x,y i))) :=
    fun i => (Measure.isProbabilityMeasure_map_iff (hm i).aemeasurable).mpr inferInstance
  refine ⟨mix_prob _ _,?_,?_⟩
  · ext S hS
    rw [Measure.map_apply measurable_fst hS,pairLaw,mix_apply,mix_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [Measure.map_apply (hm i) (measurable_fst hS)];rfl
  · ext S hS
    rw [Measure.map_apply measurable_snd hS,pairLaw,mix_apply,mix_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Measure.map_apply (hm i) (measurable_snd hS),Measure.dirac_apply' _ hS]
    by_cases h : y i ∈ S <;> simp [Set.preimage,Set.indicator,h]

variable [MeasurableSpace A] [MeasurableSingletonClass A]
  {μ : Measure X} {P : ProbDist A} (G : Cells μ P)

omit [Fintype B] [Fintype C] [MeasurableSingletonClass A] in
lemma pairLaw_cost (hn : 0 < n) (Q : ProbDist I) (W : Channel I (Fin n → A))
    (u : I → Fin n → B × C) (y : B × C → X)
    (d : X → X → ℝ≥0∞) (hd : Measurable (Function.uncurry d))
    (c : A → B × C → ℝ) (hc : ∀ a p,0 ≤ c a p)
    (he : ∀ a p,(∫⁻ x,d x (y p) ∂G.J a)=ENNReal.ofReal (c a p)) :
    (n:ℝ≥0∞)⁻¹ * (∫⁻ z,∑ t,d (z.1 t) (z.2 t)
      ∂pairLaw Q (fun i => mix (W i) G.block) (fun i t => y (u i t))) =
    ENNReal.ofReal (expectDist Q (fun i => expectDist (W i) (cost hn c (u i)))) := by
  have := G.prob
  let F := fun z : (Fin n → X) × (Fin n → X) => ∑ t,d (z.1 t) (z.2 t)
  have hF : Measurable F := Finset.measurable_fun_sum _ fun t _ =>
    hd.comp (f := fun z : (Fin n → X) × (Fin n → X) => (z.1 t,z.2 t)) (by fun_prop)
  have hnn : ∀ i a,0 ≤ cost hn c (u i) a := fun _ _ => exp_nn _ fun _ => hc _ _
  rw [pairLaw,mix_integral,ee_mul,← ee_real Q _ (fun i => exp_nn _ (hnn i))]
  congr 1
  funext i
  rw [lintegral_map hF (by fun_prop),mix_integral,ee_mul,← ee_real (W i) _ (hnn i)]
  congr 1
  funext a
  have hm : ∀ t,Measurable (fun x : Fin n → X => d (x t) (y (u i t))) :=
    fun t => hd.comp (f := fun x : Fin n → X => (x t,y (u i t))) ((measurable_pi_apply t).prodMk measurable_const)
  unfold F cost
  rw [lintegral_finsetSum _ (fun t _ => hm t),← ee_real (flat hn) _ (fun t => hc _ _),ee_flat]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  have hp := measurePreserving_eval (fun j => G.J (a j)) t
  have hg : Measurable (fun x => d x (y (u i t))) := hd.comp measurable_prodMk_right
  exact (lintegral_map hg hp.measurable).symm.trans (by unfold Cells.block;rw [hp.map_eq,he])

variable {hm : 0 < m} {hk : 0 < k} {hj : 0 < j}
  (S : Supply P B C n hm hk hj)

noncomputable def Supply.prior (w : Fin k) : ProbDist (Fin m × (Fin n → A)) :=
  jointOfChannel (flat hm) (fun i => S.src (finProdFinEquiv (i,w)))

noncomputable def Supply.posterior (w : Fin k) (x : Fin n → X) :=
  condFst (S.prior w) (fun t => G.q (x t))

noncomputable def Supply.word (p : Fin (m*k) × Fin j) :=
  zip (S.x p.1) (S.y p.2)

omit [MeasurableSingletonClass A] in
lemma Supply.bayes (w : Fin k) (i : Fin m) (f : (Fin n → X) → ℝ≥0∞) :
    (∫⁻ x, ENNReal.ofReal ((S.posterior G w x).pmf i)*f x ∂GeneralCode.iidMeasure μ n) =
    (m:ℝ≥0∞)⁻¹*(∫⁻ x,f x ∂mix (S.src (finProdFinEquiv (i,w))) G.block) := by
  have he : (S.prior w).snd = iidDist P n := S.hsrc w
  have hmass : ∀ a,(iidDist P n).pmf a*(condFst (S.prior w) a).pmf i =
      (1/(m:ℝ))*(S.src (finProdFinEquiv (i,w))).pmf a := by
    intro a
    rw [← he,← joint_pmf_eq_snd_mul_condFst]
    rfl
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [mix_integral,ee_mul]
  refine (G.integral_cells (fun a x => ENNReal.ofReal ((condFst (S.prior w) a).pmf i)*f x)).trans ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← mul_assoc,
    ← ENNReal.ofReal_mul ((iidDist P n).nonneg _),hmass,ENNReal.ofReal_mul (by positivity),
    one_div,ENNReal.ofReal_inv_of_pos hp,ENNReal.ofReal_natCast,mul_assoc]
  exact mul_left_comm _ _ _

variable {hR : 0 ≤ R} {hRc : 0 ≤ Rc} {hRd : 0 ≤ Rd}
  (L : Supply P B C n (floorPow2_pos n hR) (floorPow2_pos n hRc) (floorPow2_pos n hRd))
  (y : B × C → X)

noncomputable def Supply.code : GeneralCode X n R Rc (Rd : ℝ) where
  M := floorPow2 n R
  hM_pos := floorPow2_pos n hR
  hM_le := le_rfl
  enc x w := L.posterior G w x
  hEncMeas := by
    intro w i
    exact (measurable_of_countable (fun a : Fin n → A => (condFst (L.prior w) a).pmf i)).comp
      (Measurable.of_eval (fun t => G.hq.comp (measurable_pi_apply t)))
  dec p := mix (flat (floorPow2_pos n hRd)) (fun z =>
    Measure.dirac (fun t => y (L.word (finProdFinEquiv p,z) t)))
  hDecProb _ := mix_prob _ _
  hRd := by
    intro r he _
    have hr : Rd = r := WithTop.coe_injective he
    subst r
    refine ⟨fun p t => y (L.word (finProdFinEquiv (p.1,p.2.1),p.2.2) t),?_⟩
    intro i w
    have hp : 0 < (floorPow2 n Rd:ℝ) := by exact_mod_cast floorPow2_pos n hRd
    simp only [mix,flat,one_div,ENNReal.ofReal_inv_of_pos hp,ENNReal.ofReal_natCast,Finset.smul_sum]

lemma Supply.msg (w : Fin (floorPow2 n Rc)) (i : Fin (floorPow2 n R)) :
    (L.code (hR := hR) (hRc := hRc) (hRd := hRd) G y).msgSeedProb μ i w =
      (floorPow2 n Rc:ℝ≥0∞)⁻¹ * (floorPow2 n R:ℝ≥0∞)⁻¹ := by
  have : IsProbabilityMeasure (mix (L.src (finProdFinEquiv (i,w))) G.block) := mix_prob _ _
  have hh := L.bayes G w i (fun _ => 1)
  simp only [mul_one,lintegral_const,measure_univ] at hh
  exact congrArg (fun z => (floorPow2 n Rc:ℝ≥0∞)⁻¹*z) hh

lemma Supply.output :
    (L.code (hR := hR) (hRc := hRc) (hRd := hRd) G y).outputMeasure μ =
      mix ((flat (Nat.mul_pos (floorPow2_pos n hR) (floorPow2_pos n hRc))).prod
        (flat (floorPow2_pos n hRd))) (fun p => Measure.dirac (fun t => y (L.word p t))) := by
  ext E hE
  rw [show ∀ (Q : ProbDist (Fin (floorPow2 n R*floorPow2 n Rc) × Fin (floorPow2 n Rd))),
      mix Q (fun p => Measure.dirac (fun t => y (L.word p t))) E =
        ee Q (fun p => Measure.dirac (fun t => y (L.word p t)) E) from
    fun Q => mix_apply Q _ _,ee_prod,ee_split (floorPow2_pos n hR) (floorPow2_pos n hRc)]
  unfold GeneralCode.outputMeasure
  simp only [FunLike.coe_sum,Finset.sum_apply,smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => ?_
  erw [L.msg (hR := hR) (hRc := hRc) (hRd := hRd) G y w i,mul_assoc]
  exact congrArg (fun z => (floorPow2 n Rc:ℝ≥0∞)⁻¹*((floorPow2 n R:ℝ≥0∞)⁻¹*z))
    (mix_apply _ _ _)

lemma Supply.source_integral (d : X → X → ℝ≥0∞) (hd : Measurable (Function.uncurry d)) :
    (L.code (hR := hR) (hRc := hRc) (hRd := hRd) G y).distortion μ d =
      ((n:ℝ≥0∞)⁻¹ * (∫⁻ z,∑ t,d (z.1 t) (z.2 t)
        ∂pairLaw ((flat (Nat.mul_pos (floorPow2_pos n hR) (floorPow2_pos n hRc))).prod
          (flat (floorPow2_pos n hRd))) (fun p => mix (L.src p.1) G.block)
            (fun p t => y (L.word p t)))).toEReal := by
  let F := fun z : (Fin n → X) × (Fin n → X) => ∑ t,d (z.1 t) (z.2 t)
  have hF : Measurable F := Finset.measurable_fun_sum _ fun t _ =>
    hd.comp (f := fun z : (Fin n → X) × (Fin n → X) => (z.1 t,z.2 t)) (by fun_prop)
  rw [pairLaw,mix_integral,ee_prod,ee_split (floorPow2_pos n hR) (floorPow2_pos n hRc),GeneralCode.distortion]
  congr 2
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => ?_
  let p := finProdFinEquiv (i,w)
  let T := mix (L.src p) G.block
  let r := fun j t => y (L.word (p,j) t)
  let f := fun x => ∫⁻ z,F (x,z) ∂mix (flat (floorPow2_pos n hRd)) (fun j => Measure.dirac (r j))
  change (floorPow2 n Rc:ℝ≥0∞)⁻¹*(∫⁻ x,ENNReal.ofReal ((L.posterior G w x).pmf i)*f x
    ∂GeneralCode.iidMeasure μ n) = _
  erw [L.bayes G w i f]
  congr 2
  change (∫⁻ x,f x ∂T) =
    ee (flat (floorPow2_pos n hRd)) (fun j => ∫⁻ z,F z ∂T.map (fun x => (x,r j)))
  have hff : ∀ x,f x = ee (flat (floorPow2_pos n hRd)) (fun j => F (x,r j)) := by
    intro x;unfold f;rw [mix_integral]
    congr 1
    funext j
    exact lintegral_dirac' _ (hF.comp measurable_prodMk_left)
  simp_rw [hff]
  unfold ee
  have hm : ∀ j,Measurable (fun x => F (x,r j)) :=
    fun j => hF.comp measurable_prodMk_right
  dsimp only
  erw [lintegral_finsetSum _ (fun j _ => (measurable_const (a := ENNReal.ofReal ((flat (floorPow2_pos n hRd)).pmf j))).mul (hm j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  erw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_map hF (by fun_prop)]

variable {d : ℕ} {ν : Measure (Vec d)} (H : Cells ν P) (z : B × C → Vec d)

lemma Supply.bounds (hn : 0 < n)
    (c : A → B × C → ℝ) (hc : ∀ a p,0 ≤ c a p)
    (he : ∀ a p,(∫⁻ x,sqEuclidDist x (z p) ∂H.J a)=ENNReal.ofReal (c a p)) :
    (L.code (hR := hR) (hRc := hRc) (hRd := hRd) H z).distortion ν sqEuclidDist ≤ (Supply.dist hn _ _ _ L c : EReal) ∧
    generalPerW2 ν n ((L.code (hR := hR) (hRc := hRc) (hRd := hRd) H z).outputMeasure ν) ≤ (Supply.per hn _ _ _ L c : EReal) := by
  let Q := (flat (Nat.mul_pos (floorPow2_pos n hR) (floorPow2_pos n hRc))).prod
    (flat (floorPow2_pos n hRd))
  have hnn : ∀ p a,0 ≤ cost hn c (L.word p) a := fun _ _ => exp_nn _ fun _ => hc _ _
  constructor
  · rw [L.source_integral (hR := hR) (hRc := hRc) (hRd := hRd) H z sqEuclidDist sq_meas,
      pairLaw_cost H hn Q (fun p => L.src p.1) L.word z sqEuclidDist sq_meas c hc he,
      EReal.coe_ennreal_ofReal,max_eq_left (exp_nn Q fun p => exp_nn _ (hnn p))]
    exact le_rfl
  · rw [L.output (hR := hR) (hRc := hRc) (hRd := hRd) H z]
    let M := fun p => mix (L.tgt p) H.block
    have : ∀ p,IsProbabilityMeasure (M p) := fun p => mix_prob _ _
    have h := pairLaw_coupling Q M (fun p t => z (L.word p t))
    have hm : mix Q M = GeneralCode.iidMeasure ν n :=
      (mix_assoc Q L.tgt H.block).trans (by rw [L.htgt,H.block_mix])
    rw [hm] at h
    refine sInf_le ⟨_,h,?_⟩
    rw [pairLaw_cost H hn Q L.tgt L.word z sqEuclidDist sq_meas c hc he,
      EReal.coe_ennreal_ofReal,max_eq_left (exp_nn Q fun p => exp_nn _ (hnn p))]
    rfl

/-- Vanishing slack in both operational costs. -/
lemma close {z P : ℝ} {d : ℕ} {μ : Measure (Vec d)} {U : WithTop ℝ} (hR : 0 ≤ R)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,∃ C : GeneralCode (Vec d) (n+1) R Rc U,
      C.distortion μ sqEuclidDist ≤ ((z+ε : ℝ):EReal) ∧
      generalPerW2 μ (n+1) (C.outputMeasure μ) ≤ ((P+ε : ℝ):EReal)) :
    GeneralAchievable μ sqEuclidDist (generalPerW2 μ) R Rc U z P := by
  let A := fun n => GeneralCode (Vec d) (n+1) R Rc U
  let D := fun (n : ℕ) (C : A n) => C.distortion μ sqEuclidDist
  let p := fun (n : ℕ) (C : A n) => generalPerW2 μ (n+1) (C.outputMeasure μ)
  let C₀ : ∀ n,A n := fun n =>
    { M := 1
      hM_pos := one_pos
      hM_le := floorPow2_pos _ hR
      enc := fun _ _ => ProbDist.uniform
      hEncMeas := fun _ _ => measurable_const
      dec := fun _ => Measure.dirac 0
      hDecProb := fun _ => inferInstance
      hRd := by
        intro r _ hr
        refine ⟨fun _ => 0,fun _ _ => ?_⟩
        ext S hS
        have hm : (floorPow2 (n+1) r : ℝ≥0∞) ≠ 0 := by
          exact_mod_cast (floorPow2_pos (n+1) hr).ne'
        simp only [smul_apply,smul_eq_mul,Finset.sum_const,
          Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
          ENNReal.inv_mul_cancel hm (by simp),one_mul] }
  let e := fun k : ℕ => 1 / ((k+1:ℕ):ℝ)
  let good := fun n k => ∃ a : A n, D n a ≤ ((z+e k:ℝ):EReal) ∧ p n a ≤ ((P+e k:ℝ):EReal)
  have hg : ∀ k, ∀ᶠ n in atTop,good n k := fun k => h (e k) (by unfold e;positivity)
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

lemma Layers.general (F : Layers A B C D P) (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hRd : 0 ≤ Rd)
    (hu : ∀ b,0 < F.u.pmf b) (hv : ∀ c,0 < F.v.pmf c)
    (hx : Slack F.u F.X R) (hy : Slack F.u F.Y (R+Rc)) (hw : Slack F.v F.W Rd)
    (c : A → B × C → ℝ) (hc : ∀ a p,0 ≤ c a p)
    (he : ∀ a p,(∫⁻ x,sqEuclidDist x (z p) ∂H.J a)=ENNReal.ofReal (c a p)) :
    GeneralAchievable ν sqEuclidDist (generalPerW2 ν) R Rc (Rd : ℝ) (F.dist c) (F.per c) := by
  apply close hR
  intro ε hε
  filter_upwards [F.eventual hR hRc hRd hu hv hx hy hw c hc hε] with n h
  obtain ⟨S,hS,hT⟩ := h
  obtain ⟨h1,h2⟩ := S.bounds (hR := hR) (hRc := hRc) (hRd := hRd) H z (Nat.succ_pos n) c hc he
  exact ⟨_,h1.trans (EReal.coe_le_coe_iff.mpr hS),h2.trans (EReal.coe_le_coe_iff.mpr hT)⟩

end InfoTheory.PaperProofs.RdpLimitedCommonRandomness.BalancedChannel
