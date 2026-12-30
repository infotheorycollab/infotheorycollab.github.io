import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.Proposition2Collapse
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.GaussianOverlap
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.GaussianDistortion

/-!
# Operational achievability for diagonal Gaussian reverse KL and block TV

The finite alphabet likelihood encoder gives both reverse KL and, via
Pinsker at zero unnormalized divergence, perfect realism.
-/

open scoped BigOperators ENNReal NNReal
open InfoTheory InfoTheory.Bridge MeasureTheory ProbabilityTheory Filter Topology InformationTheory
namespace InfoTheory.PaperProofs.RdpLimitedCommonRandomness.TestChannel
open Classical CellLift

variable {A : Type*} {B : Type} [Fintype A] [Fintype B]
  {R Rc D : ℝ} {P : ProbDist A} {c : A → A → ℝ}

lemma ereal_le_coe_of_forall_pos_add {x : EReal} {a : ℝ}
    (h : ∀ ε > 0, x ≤ ((a + ε : ℝ) : EReal)) : x ≤ (a : EReal) := by
  cases x with
  | bot => exact bot_le
  | top => exact absurd (h 1 zero_lt_one) (EReal.coe_lt_top _).not_ge
  | coe r =>
    exact EReal.coe_le_coe_iff.mpr (le_of_forall_pos_le_add fun ε hε => EReal.coe_le_coe_iff.mp (h ε hε))

lemma tv_of_urkl {hRc : 0 ≤ Rc}
    (h : DmsAchievable P c (dmsPerURKL P) R Rc ⊤ hRc D 0) :
    DmsAchievable P c (dmsPerTV P) R Rc ⊤ hRc D 0 := by
  obtain ⟨C,hD,hP⟩ := h
  refine ⟨C,hD,ereal_le_coe_of_forall_pos_add fun ε hε => ?_⟩
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have he : 0 < ε^2/Real.log 2 := by positivity
  apply limsup_le_of_eventually_le
  filter_upwards [eventually_le_of_limsup_le he hP] with n hn
  dsimp only [dmsPerURKL] at hn
  split_ifs at hn with h
  · rw [dmsPerTV,EReal.coe_le_coe_iff,tvDistance_comm]
    rw [EReal.coe_le_coe_iff,zero_add] at hn
    have hb := (pinsker_inequality _ _ h).trans (mul_le_mul_of_nonneg_left hn h2.le)
    rw [mul_div_cancel₀ _ h2.ne'] at hb
    nlinarith
  · exact False.elim ((EReal.coe_lt_top _).not_ge hn)

lemma finite_tv (hR : 0 ≤ R) (hRc : 0 ≤ Rc)
    (J : ProbDist (A × B × A)) (hX : J.map (fun t => t.1) = P)
    (hY : J.map (fun t => t.2.2) = P) (hMC : IsMarkovChain J)
    (hIX : mutualInfo (J.map (fun t => (t.1, t.2.1))) ≤ R)
    (hIY : mutualInfo (J.map (fun t => (t.2.2, t.2.1))) ≤ R + Rc) :
    dmsDStar P c (dmsPerTV P) R Rc ⊤ hRc 0 ≤
      (expectDist J (fun t => c t.1 t.2.2) : EReal) := by
  have hac : AbsCont (J.map (fun t => t.2.2)) P := by rw [hY];exact fun _ h => h
  have hKL : klDivergence (J.map (fun t => t.2.2)) P = 0 :=
    (klDivergence_eq_zero_iff _ _ hac).mpr hY
  rcases eq_or_lt_of_le hR with rfl | hR
  · refine sInf_le ⟨_,rfl,tv_of_urkl (dms_urkl_achievability_R0 P c hRc J hX hMC hac hIX ?_)⟩
    rw [hKL,max_eq_right (sub_nonpos.mpr hIY)];norm_num
  refine ereal_le_coe_of_forall_pos_add fun ε hε => ?_
  let a := expectDist ((J.map (fun t => t.1)).prod (J.map (fun t => t.2.2))) (fun p => c p.1 p.2)
  let b := expectDist J (fun t => c t.1 t.2.2)
  let η := min (1/2) (ε/(|a-b|+1))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη' : η ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let L := etaMixDist J hη.le hη'
  have hx : L.map (fun t => t.1) = P := (etaMixDist_map_X J hη.le hη').trans hX
  have hy : L.map (fun t => t.2.2) = P := (etaMixDist_map_Y J hη.le hη').trans hY
  have hm : IsMarkovChain L := etaMixDist_isMarkovChain J hMC hη.le hη'
  have ha : AbsCont (L.map (fun t => t.2.2)) P := by rw [hy];exact fun _ h => h
  have hk := (klDivergence_eq_zero_iff _ _ ha).mpr hy
  have hi : mutualInfo (L.map (fun t => (t.1,t.2.1))) < R := by
    rw [etaMixDist_mutualInfo_X J hη.le hη']
    nlinarith
  have hj : mutualInfo (L.map (fun t => (t.2.2,t.2.1))) < R+Rc := by
    rw [etaMixDist_mutualInfo_Y J hη.le hη']
    nlinarith
  have hach := tv_of_urkl ((dms_rkl_achievability_strict P c hR hRc L hx hm ha hi).2 hk hj)
  refine le_trans (sInf_le ⟨_,rfl,hach⟩) (EReal.coe_le_coe_iff.mpr ?_)
  rw [etaMixDist_expectDist J c hη.le hη']
  have hbound : η*(a-b) ≤ ε :=
    calc η*(a-b) ≤ η*|a-b| := mul_le_mul_of_nonneg_left (le_abs_self _) hη.le
      _ ≤ ε/(|a-b|+1)*(|a-b|+1) :=
        mul_le_mul (min_le_right _ _) (by linarith) (abs_nonneg _) (by positivity)
      _ = ε := div_mul_cancel₀ _ (by positivity)
  change (1-η)*b+η*a ≤ b+ε
  linarith

/-- The distortion infimum is closed under a diagonal choice of books. -/
theorem dms_attain {X : Type*} [Fintype X] {μ : ProbDist X} {d : X → X → ℝ}
    {per : ∀ n : ℕ, ProbDist (Fin n → X) → EReal} {R Rc z P : ℝ} {Rd : WithTop ℝ}
    {hRc : 0 ≤ Rc} (h : dmsDStar μ d per R Rc Rd hRc P ≤ (z:EReal)) :
    DmsAchievable μ d per R Rc Rd hRc z P := by
  let Book := fun n => DmsCode X (n+1) R Rc Rd
  let D := fun (n : ℕ) (C : Book n) => (C.distortion μ d hRc : EReal)
  let p := fun (n : ℕ) (C : Book n) => per (n+1) (C.outputDist μ hRc)
  have hh : ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, b < z+ε ∧ DmsAchievable μ d per R Rc Rd hRc b P := by
    intro ε hε
    have hh := h.trans_lt (EReal.coe_lt_coe_iff.mpr (show z < z+ε by linarith))
    unfold dmsDStar at hh
    obtain ⟨_,⟨b,rfl,hb⟩,hlt⟩ := sInf_lt_iff.mp hh
    exact ⟨b,EReal.coe_lt_coe_iff.mp hlt,hb⟩
  obtain ⟨_,_,C₀,_⟩ := hh 1 one_pos
  let e := fun k : ℕ => 1 / ((k+1:ℕ):ℝ)
  let good := fun n k => ∃ a : Book n, D n a ≤ ((z+e k:ℝ):EReal) ∧ p n a ≤ ((P+e k:ℝ):EReal)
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

/-- Exact fixed-rate version of perfect realism. Strict covering is
used before passing to the diagonal sequence, including rate boundaries. -/
theorem wagner (P : ProbDist A) (c : A → A → ℝ) (hR : 0 ≤ R) (hRc : 0 ≤ Rc) :
    CitedWagnerPerfDms A P c R Rc hRc := by
  constructor
  apply dms_attain
  obtain ⟨J,⟨hx,hm,hac,hi,hb⟩,he⟩ := dmsRklOpt_attained P c hR hRc le_rfl
  have hk := klDivergence_nonneg _ _ hac
  have hj := le_max_right (mutualInfo (J.map (fun t => (t.2.2,t.2.1))) - (R+Rc)) 0
  have hy : J.map (fun t => t.2.2) = P :=
    (klDivergence_eq_zero_iff _ _ hac).mp (by linarith)
  unfold dmsDPerf
  rw [← he]
  exact finite_tv hR hRc J hx hy hm hi
    (by linarith [le_max_left (mutualInfo (J.map (fun t => (t.2.2,t.2.1))) - (R+Rc)) 0])

variable {d : ℕ} {v l r s : Vec d}

set_option maxHeartbeats 800000 in
lemma model (hl : ∀ i,0 < l i) (hv : ∀ i,0 < v i) (hvl : ∀ i,v i ≤ l i)
    (hr : ∀ i,0 ≤ r i) (hs : ∀ i,0 ≤ s i) {ε : ℝ} (hε : 0 < ε) :
    ∃ (G : Grid (vecGaussMeasure l)) (W : Grid (vecGaussMeasure (fun _ : Fin d => 1)))
      (J : ProbDist (G.A × W.A × G.A)) (D : G.A → G.A → ℝ),
      IsMarkovChain J ∧ J.map (fun x => x.1) = G.law ∧
      J.map (fun x => x.2.2) = quantized (vecGaussMeasure v) G.hq ∧
      mutualInfo (J.map (fun x => (x.1,x.2.1))) ≤ ∑ i,r i ∧
      mutualInfo (J.map (fun x => (x.2.2,x.2.1))) ≤ ∑ i,s i ∧
      (∀ a b,0 ≤ D a b) ∧
      (∀ a b,(∫⁻ x,∫⁻ y,sqEuclidDist x y ∂G.cells.J b ∂G.cells.J a) = ENNReal.ofReal (D a b)) ∧
      expectDist J (fun x => D x.1 x.2.2) ≤ gaussRklObj l (r,s,v)+ε := by
  obtain ⟨K₀,hK₀,hdom⟩ := domination hv hl hvl
  let K := 1+K₀
  have hK : 0 ≤ K := by unfold K;positivity
  have hle : vecGaussMeasure v ≤ ENNReal.ofReal K • vecGaussMeasure l :=
    hdom.trans (Measure.le_iff.mpr fun _ _ => mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (by unfold K;linarith : K₀ ≤ K)) _)
  have htend := (approx_limit (K := K) hl hv hr hs).eventually
    (gt_mem_nhds (lt_add_of_pos_right (gaussRklObj l (r,s,v)) hε))
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨t,ht,ht',htop⟩ := (hpos.and (hsmall.and htend)).exists
  obtain ⟨G,hG⟩ := fine_grid hl (pow_pos ht 2)
  obtain ⟨W,hW⟩ := fine_grid (fun _ : Fin d => zero_lt_one) (pow_pos ht 2)
  obtain ⟨D,hD,hc⟩ := G.cells.costs G.positive sqEuclidDist sq_meas
    (by rw [lintegral_sqEuclidDist_vecGauss_indep hl];exact ENNReal.ofReal_ne_top)
  have : IsProbabilityMeasure (channel l r) := joint_probability hl (noise_pos hl r) _
  have : IsProbabilityMeasure (channel v s) := joint_probability hv (noise_pos hv s) _
  let P := quantized (channel l r) (pair_m G.hq W.hq)
  let Q := quantized (channel v s) (pair_m G.hq W.hq)
  have hPX : (channel l r).map Prod.snd = vecGaussMeasure l :=
    joint_snd hl (noise_pos hl r) (gain_sq hl hr)
  have hPZ : (channel l r).map Prod.fst = vecGaussMeasure (fun _ => 1) :=
    joint_fst hl (noise_pos hl r) _
  have hQY : (channel v s).map Prod.snd = vecGaussMeasure v :=
    joint_snd hv (noise_pos hv s) (gain_sq hv hs)
  have hQZ : (channel v s).map Prod.fst = vecGaussMeasure (fun _ => 1) :=
    joint_fst hv (noise_pos hv s) _
  have hx : P.fst = G.law := (bins G.hq W.hq hPX hPZ).1
  have hy : Q.fst = quantized (vecGaussMeasure v) G.hq := (bins G.hq W.hq hQY hQZ).1
  have hz : P.snd = W.law := (bins G.hq W.hq hPX hPZ).2
  have h : P.snd = Q.snd := hz.trans (bins G.hq W.hq hQY hQZ).2.symm
  refine ⟨G,W,combine P Q,D,combine_mc h,?_,?_,?_,?_,hD,hc,?_⟩
  · refine Eq.trans ?_ hx
    conv_rhs => rw [fst_map,← combine_left P Q,map_comp_eq]
    rfl
  · refine Eq.trans ?_ hy
    conv_rhs => rw [fst_map,← combine_right h,map_comp_eq]
    rfl
  · rw [combine_left]
    exact bins_rate G.hq W.hq hPX hPZ (Finset.sum_nonneg fun i _ => hr i) (channel_kl hl hr).le
  · rw [combine_right h]
    exact bins_rate G.hq W.hq hQY hQZ (Finset.sum_nonneg fun i _ => hs i) (channel_kl hv hs).le
  refine le_trans ?_ htop.le
  let F := fun i (x : G.A × W.A × G.A) =>
    (1+t)*(G.r x.1 i-G.r x.2.2 i)^2 + 2*(1+1/t)*(G.err i x.1+G.err i x.2.2)
  refine le_trans (exp_le (combine P Q) (g := fun x => ∑ i,F i x)
    (fun x => G.cost_upper hl hD hc ht x.1 x.2.2)) ?_
  rw [exp_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have he : (∫ x,(G.r (G.q x) i-x i)^2 ∂vecGaussMeasure l) ≤ K*t^2 :=
    (hG i).trans (le_mul_of_one_le_left (sq_nonneg _) (by unfold K;linarith))
  have he' := (transfer_error hl hv G hK hle i).trans (mul_le_mul_of_nonneg_left (hG i) hK)
  have hw : expectDist G.law (G.err i) ≤ t^2 := by
    rw [show expectDist G.law (G.err i) = (∫ x,(G.r (G.q x) i-x i)^2 ∂vecGaussMeasure l)
      from (G.integral (fun a x => (G.r a i-x i)^2)
        (sq_diff ((measurable_of_countable (fun a => G.r a i)).comp G.hq)
          (measurable_pi_apply i) (bin_integrable G.hq (fun a => (G.r a i)^2))
            (moment hl i).1)).symm]
    exact hG i
  let f := fun x => G.r x i
  let g := fun z => W.r z i
  refine basic_cost h f g (G.err i) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    ht ht'.le hK (moments hl hr G.hq W.hq f g i ht ht'.le hK he (hW i))
    (moments hv hs G.hq W.hq f g i ht ht'.le hK he' (hW i)) ?_ ?_ ?_ ?_
  · rw [hz]
    obtain ⟨hi,hi'⟩ := moment (fun _ : Fin d => zero_lt_one) i
    exact power_lower (measurable_pi_apply i) hi hi' W.hq g ht ht'.le (hW i)
  · rw [hz]
    obtain ⟨hi,hi'⟩ := moment (fun _ : Fin d => zero_lt_one) i
    refine le_trans (power_upper (measurable_pi_apply i) hi W.hq g ht ht'.le zero_le_one
      (by simpa [g] using hW i)) ?_
    rw [hi']
    linarith
  · rw [hx]
    exact hw.trans (le_mul_of_one_le_left (sq_nonneg _) (by unfold K;linarith))
  · rw [hy]
    exact (G.transfer hK hle (G.err i) (fun a => integral_nonneg (fun x => sq_nonneg _))).trans
      (mul_le_mul_of_nonneg_left hw hK)

theorem rkl_synthesis (hl : ∀ i,0 < l i) {B : ℝ}
    (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hB : 0 ≤ B) :
    GaussRklCodebookAchievability l R Rc B := by
  constructor
  rintro ⟨r,s,v⟩ h
  obtain ⟨hf,ho⟩ := clip hl h
  let w := fun i => min (v i) (l i)
  obtain ⟨hr,hs,hw,hR',hB'⟩ := hf
  apply attain
  refine le_trans ?_ (EReal.coe_le_coe_iff.mpr ho)
  refine ereal_le_coe_of_forall_pos_add fun ε hε => ?_
  obtain ⟨G,W,J,D,hm,hx,hy,hi,hj,hD,hc,he⟩ :=
    model (v := w) hl hw (fun i => min_le_right _ _) hr hs hε
  obtain ⟨ha,hk⟩ := quantized_rkl G.hq (marginal_kl (v := w) hw hl).le
    (Finset.sum_nonneg fun i _ => phi2_nonneg (div_pos (hw i) (hl i)))
  refine le_trans (G.cells.rkl_cost hRc sq_meas hD hc) (le_trans
    (thm_dms_rkl_operational_achievability G.law D hR hRc hB J hx hm ?_ (hi.trans hR') ?_)
    (EReal.coe_le_coe_iff.mpr he))
  · rw [hy];exact ha
  · rw [hy]
    exact le_trans (add_le_add hk (max_le_max (sub_le_sub hj le_rfl) le_rfl)) hB'

theorem tv_synthesis (hl : ∀ i,0 < l i)
    (hR : 0 ≤ R) (hRc : 0 ≤ Rc) : GaussPerfRealismCode l R Rc := by
  constructor
  obtain ⟨⟨r,s⟩,hr,hs,hr',hs',he⟩ := gaussDPerf_attained hl hR hRc
  have ho : gaussRklObj l (r,s,l) = gaussDPerf l R Rc := by
    rw [← he]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [mul_assoc (l i*l i),Real.sqrt_mul (mul_nonneg (hl i).le (hl i).le),
      Real.sqrt_mul_self (hl i).le]
    ring
  apply attain
  rw [← ho]
  refine ereal_le_coe_of_forall_pos_add fun ε hε => ?_
  obtain ⟨G,W,J,D,hm,hx,hy,hi,hj,hD,hc,hcost⟩ :=
    model hl hl (fun i => le_rfl) hr hs hε
  refine le_trans (G.cells.tv_cost hRc sq_meas hD hc) (le_trans
    (finite_tv hR hRc J hx hy hm (hi.trans hr') (hj.trans hs'))
    (EReal.coe_le_coe_iff.mpr hcost))

theorem gaussian_rkl (hl : ∀ i,0 < l i) {B : ℝ}
    (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hB : 0 ≤ B) :
    generalDStar (vecGaussMeasure l) sqEuclidDist (generalPerRKL (vecGaussMeasure l)) R Rc ⊤ B =
      (gaussRklFormula l R Rc B : EReal) := by
  exact thm_gauss_rkl_full l hl hR hRc hB (GaussianList.reverseKL_bridge hl hR hRc)
    (rkl_synthesis hl hR hRc hB)

theorem gaussian_tv (hl : ∀ i,0 < l i) {B : ℝ}
    (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hB : 0 ≤ B)
    (hRD : ∀ R', 0 ≤ R' → R' ≤ R → CitedShannonRDGauss l R') :
    let t := min B 1
    generalDStar (vecGaussMeasure l) sqEuclidDist
      (generalPerTV (vecGaussMeasure l)) R Rc ⊤ B =
      (((1 - t) * gaussDPerf l R Rc + t * gaussDR l R : ℝ) : EReal) := by
  exact thm_tv_gauss_full l hl hR hRc hB (GaussianList.tv_bridge hl hR hRc)
    (fun _ h _ => tv_synthesis hl h hRc) hRD

end InfoTheory.PaperProofs.RdpLimitedCommonRandomness.TestChannel
