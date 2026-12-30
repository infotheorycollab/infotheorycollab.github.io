import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.VectorTransport
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.LayerBounds

/-!
# Finite-private-rate Gaussian synthesis at all rate and perception boundaries

For fixed synthesis coefficients the two costs are continuous in the
information allocations. Shrink all rates first, construct arbitrarily
long codes at those fixed allocations, and then send the shrinkage and
quantization loss to zero. The last step projects onto the perception
ball by a scalar interpolation between the two conditional centers.
-/

open scoped BigOperators ENNReal NNReal
open InfoTheory InfoTheory.Bridge MeasureTheory ProbabilityTheory Filter Topology InformationTheory
namespace InfoTheory.PaperProofs.RdpLimitedCommonRandomness.BalancedChannel
open Classical TestChannel CellLift

variable {d : ℕ} {l r s t : Vec d} {R Rc Rd P : ℝ}

noncomputable def scale (r : Vec d) (δ : ℝ) : Vec d := fun i => (1-δ)*r i
noncomputable def DC (l r a b : Vec d) :=
  ∑ i, (noise l r i+(gain l r i-a i)^2+(b i)^2)
noncomputable def PC (l s t a b : Vec d) :=
  ∑ i,(noise (noise l s) t i+(gain (noise l s) t i-b i)^2+(a i-gain l s i)^2)

lemma limit_D (l r a b : Vec d) :
    Tendsto (fun δ => ∑ i,sourceBound l (scale r δ) a b δ i) (𝓝[>] 0) (𝓝 (DC l r a b)) := by
  let f := fun δ => ∑ i,sourceBound l (scale r δ) a b δ i
  have hc : Continuous f := by
    unfold f sourceBound pairBound indepBound scale gain noise
    fun_prop
  have he : f 0 = DC l r a b := by
    simp [f,sourceBound,indepBound,pairBound,DC,show scale r 0=r by ext;simp [scale]]
  rw [← he]
  exact (hc.tendsto _).mono_left nhdsWithin_le_nhds

lemma limit_P (l s t a b : Vec d) :
    Tendsto (fun δ => ∑ i,targetBound l (scale s δ) (scale t δ) a b δ i) (𝓝[>] 0)
      (𝓝 (PC l s t a b)) := by
  let f := fun δ => ∑ i,targetBound l (scale s δ) (scale t δ) a b δ i
  have hc : Continuous f := by
    unfold f targetBound pairBound indepBound scale gain noise
    fun_prop
  have he : f 0 = PC l s t a b := by
    simp [f,targetBound,indepBound,pairBound,PC,show scale s 0=s by ext;simp [scale],
      show scale t 0=t by ext;simp [scale]]
  rw [← he]
  exact (hc.tendsto _).mono_left nhdsWithin_le_nhds

lemma shrink {δ : ℝ} (hr : ∀ i,0 ≤ r i) (hr' : ∑ i,r i ≤ R)
    (hδ : 0 < δ) (hδ' : δ < 1) :
    (∀ i,0 ≤ scale r δ i) ∧ ((∑ i,scale r δ i) < R ∨ (∑ i,scale r δ i) ≤ 0) := by
  have hp : 0 ≤ 1-δ := sub_nonneg.mpr hδ'.le
  refine ⟨fun i => mul_nonneg hp (hr i),?_⟩
  unfold scale
  rw [← Finset.mul_sum]
  rcases lt_or_ge 0 (∑ i,r i) with h|h
  · exact Or.inl (lt_of_lt_of_le (mul_lt_of_lt_one_left h (by linarith)) hr')
  exact Or.inr (mul_nonpos_of_nonneg_of_nonpos hp h)

theorem affine_synthesis (hl : ∀ i,0 < l i)
    (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hRd : 0 ≤ Rd)
    (hr : ∀ i,0 ≤ r i) (hs : ∀ i,0 ≤ s i) (ht : ∀ i,0 ≤ t i)
    (hr' : ∑ i,r i ≤ R) (hs' : ∑ i,s i ≤ R+Rc) (ht' : ∑ i,t i ≤ Rd)
    (a b : Vec d) :
    GeneralAchievable (vecGaussMeasure l) sqEuclidDist (generalPerW2 (vecGaussMeasure l))
      R Rc (Rd : ℝ) (DC l r a b) (PC l s t a b) := by
  apply close hR
  intro ε hε
  have hε' : 0 < ε/2 := by positivity
  have hb := (limit_D l r a b).eventually (gt_mem_nhds (lt_add_of_pos_right _ hε'))
  have hp := (limit_P l s t a b).eventually (gt_mem_nhds (lt_add_of_pos_right _ hε'))
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0,δ < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨δ,hδ,hδ',hb',hp'⟩ := (hpos.and (hsmall.and (hb.and hp))).exists
  obtain ⟨hr1,hr2⟩ := shrink hr hr' hδ hδ'
  obtain ⟨hs1,hs2⟩ := shrink hs hs' hδ hδ'
  obtain ⟨ht1,ht2⟩ := shrink ht ht' hδ hδ'
  obtain ⟨D,B,hD,hB,C,h1,h2⟩ := approximate hl hR hRc hRd hr1 hs1 ht1 hr2 hs2 ht2 a b hδ
  have hd := hD.trans hb'.le
  have hc := hB.trans hp'.le
  filter_upwards [eventually_le_of_limsup_le hε' h1,eventually_le_of_limsup_le hε' h2]
    with n hn hn'
  exact ⟨C n,hn.trans (EReal.coe_le_coe_iff.mpr (by linarith only [hd])),
    hn'.trans (EReal.coe_le_coe_iff.mpr (by linarith only [hc]))⟩

lemma product_noise (l s t : Vec d) (i : Fin d) :
    noise (noise l s) t i = l i*2^(-(2*(s i+t i))) := by
  unfold noise
  rw [show -(2*(s i+t i))= -(2*s i)+ -(2*t i) by ring,Real.rpow_add (by norm_num : (0:ℝ)<2),
    mul_assoc]

lemma direction (hl : ∀ i,0 < l i)
    (hs : ∀ i,0 ≤ s i) (ht : ∀ i,0 ≤ t i) (r : Vec d) :
    w2G l r s - w2E l s t =
      ∑ i,((gain l s i-gain l r i)^2+(gain (noise l s) t i)^2) := by
  rw [w2_gap_eq (fun i => (hl i).le) hs ht]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [w2C_sq (hl i).le (ht i)]
  have H := gain_sq (noise_pos hl s) ht i
  rw [product_noise] at H
  unfold noise at H ⊢
  linarith only [H]

lemma projection (hl : ∀ i,0 < l i)
    (hr : ∀ i,0 ≤ r i) (hs : ∀ i,0 ≤ s i) (ht : ∀ i,0 ≤ t i) (hP : w2E l s t ≤ P) :
    ∃ a b : Vec d,DC l r a b = w2Obj l r s t P ∧ PC l s t a b ≤ P := by
  have hEG : w2E l s t ≤ w2G l r s :=
    sub_nonneg.mp (w2_gap_nonneg (fun i => (hl i).le) hs ht)
  let θ := if w2E l s t < w2G l r s then
    min 1 (Real.sqrt ((P-w2E l s t)/(w2G l r s-w2E l s t))) else 1
  have h := w2_single_letter_costs (F := w2F l r) hEG hP
  let a := fun i => θ*gain l r i+(1-θ)*gain l s i
  let b := fun i => (1-θ)*gain (noise l s) t i
  refine ⟨a,b,?_,?_⟩
  · refine Eq.trans ?_ h.2.1
    change DC l r a b = w2F l r+(1-θ)^2*(w2G l r s-w2E l s t)
    rw [direction hl hs ht,DC,w2F,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change noise l r i+(gain l r i-a i)^2+(b i)^2 =
      l i-(gain l r i)^2+(1-θ)^2*((gain l s i-gain l r i)^2+(gain (noise l s) t i)^2)
    unfold a b
    linarith only [gain_sq hl hr i]
  · refine le_trans (le_of_eq ?_) h.2.2
    change PC l s t a b = w2E l s t+θ^2*(w2G l r s-w2E l s t)
    rw [direction hl hs ht,PC,w2E,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [product_noise]
    unfold a b
    ring

theorem w2_synthesis (hl : ∀ i,0 < l i)
    (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hRd : 0 ≤ Rd) (P : ℝ) :
    GaussW2CodebookAchievability l R Rc Rd P := by
  constructor
  rintro r s t ⟨hr,hs,ht,hr',hs',ht',hP⟩
  obtain ⟨a,b,ha,hb⟩ := projection hl hr hs ht hP
  obtain ⟨C,hD,hB⟩ := affine_synthesis hl hR hRc hRd hr hs ht hr' hs' ht' a b
  rw [← ha]
  exact ⟨C,hD,hB.trans (EReal.coe_le_coe_iff.mpr hb)⟩

/-- Operational vector Gaussian W₂ formula and feasibility criterion,
including boundary budgets and vanishing seed rates. -/
theorem gaussian_w2 (hl : ∀ i,0 < l i)
    (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hRd : 0 ≤ Rd) (P : ℝ) :
    generalDStar (vecGaussMeasure l) sqEuclidDist
      (generalPerW2 (vecGaussMeasure l)) R Rc (Rd : ℝ) P =
      gaussW2Formula l R Rc Rd P ∧
    (generalDStar (vecGaussMeasure l) sqEuclidDist
      (generalPerW2 (vecGaussMeasure l)) R Rc (Rd : ℝ) P ≠ ⊤ ↔
      gaussDR l (R + Rc + Rd) ≤ P) :=
  GaussianList.gaussian_w2_given_synthesis l hl hR hRc hRd (w2_synthesis hl hR hRc hRd P)

/-- Send a finite private seed rate to infinity while allowing an extra
perception budget equal to its feasibility floor. In particular this is
valid at budget zero, where no finite seed rate would suffice. -/
theorem unrestricted_upper {σ2 : ℝ} (hσ : 0 < σ2) (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hP : 0 ≤ P) :
    generalDStar (vecGaussMeasure (fun _ : Fin 1 => σ2)) sqEuclidDist
      (generalPerW2 (vecGaussMeasure (fun _ : Fin 1 => σ2))) R Rc ⊤ P ≤
    ((scalarW2F σ2 R +
      (max (Real.sqrt (scalarW2G σ2 R Rc) - Real.sqrt P) 0) ^ 2 : ℝ) : EReal) := by
  let v := fun _ : Fin 1 => σ2
  let G := scalarW2G σ2 R Rc
  let F := scalarW2F σ2 R
  let D := F + (max (Real.sqrt G - Real.sqrt P) 0)^2
  refine sInf_le ⟨D,rfl,close hR ?_⟩
  intro ε hε
  have hε' : 0 < ε/2 := by positivity
  have ht : Tendsto (fun x : ℝ => -(2*(R+Rc+x))) atTop atBot := by
    refine tendsto_atBot.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop (-b/2-R-Rc)] with x hx
    linarith
  have he : Tendsto (scalarW2E σ2 R Rc) atTop (𝓝 0) := by
    change Tendsto (fun x : ℝ => σ2 * 2^(-(2*(R+Rc+x)))) atTop (𝓝 0)
    simpa only [mul_zero,Function.comp_def] using
      (((tendsto_rpow_atBot_of_base_gt_one (2:ℝ) (by norm_num)).comp ht).const_mul σ2)
  obtain ⟨u,hu,hεu⟩ := ((eventually_ge_atTop (0:ℝ)).and (he.eventually (gt_mem_nhds hε'))).exists
  let E := scalarW2E σ2 R Rc u
  have hE : 0 ≤ E := by unfold E scalarW2E;positivity
  have hεE : E < ε/2 := hεu
  have hB := (gaussian_w2 (l := v) (fun _ => hσ) hR hRc hu (P+E)).1
  rw [gaussW2Formula_scalar_eq hσ hR hRc hu (le_add_of_nonneg_left hP),add_sub_cancel_right] at hB
  have hle : generalDStar (vecGaussMeasure v) sqEuclidDist
      (generalPerW2 (vecGaussMeasure v)) R Rc (u : ℝ) (P+E) ≤ (D:EReal) := by
    rw [hB,EReal.coe_le_coe_iff]
    exact add_le_add le_rfl (pow_le_pow_left₀ (le_max_right _ _)
      (max_le_max (sub_le_sub (Real.sqrt_le_sqrt (sub_le_self G hE)) le_rfl) le_rfl) _)
  obtain ⟨C,h1,h2⟩ := CellLift.attain hle
  filter_upwards [eventually_le_of_limsup_le hε h1,eventually_le_of_limsup_le hε' h2] with n hn hn'
  let C' : GeneralCode (Vec 1) (n+1) R Rc ⊤ :=
    { M := (C n).M
      hM_pos := (C n).hM_pos
      hM_le := (C n).hM_le
      enc := (C n).enc
      hEncMeas := (C n).hEncMeas
      dec := (C n).dec
      hDecProb := (C n).hDecProb
      hRd := fun _ h => absurd h (by simp) }
  exact ⟨C',hn,hn'.trans (EReal.coe_le_coe_iff.mpr (by linarith only [hεE]))⟩

theorem scalar_w2 {σ2 R Rc Rd P : ℝ} (hσ : 0 < σ2)
    (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hRd : 0 ≤ Rd)
    :
    let Dstar := generalDStar (vecGaussMeasure (fun _ : Fin 1 => σ2)) sqEuclidDist
      (generalPerW2 (vecGaussMeasure (fun _ : Fin 1 => σ2))) R Rc (Rd : ℝ) P
    (Dstar ≠ ⊤ ↔ scalarW2E σ2 R Rc Rd ≤ P) ∧
    (scalarW2E σ2 R Rc Rd ≤ P →
      Dstar = ((scalarW2F σ2 R + (max (Real.sqrt (scalarW2G σ2 R Rc - scalarW2E σ2 R Rc Rd) -
        Real.sqrt (P - scalarW2E σ2 R Rc Rd)) 0) ^ 2 : ℝ) : EReal)) ∧
    (scalarW2E σ2 R Rc Rd ≤ P →
      (Dstar = (scalarW2F σ2 R : EReal) ↔ scalarW2G σ2 R Rc ≤ P)) ∧
    (scalarW2E σ2 R Rc Rd ≤ P → P < scalarW2G σ2 R Rc →
      generalDStar (vecGaussMeasure (fun _ : Fin 1 => σ2)) sqEuclidDist
        (generalPerW2 (vecGaussMeasure (fun _ : Fin 1 => σ2))) R Rc ⊤ P < Dstar) := by
  intro Dstar
  have hthm := gaussian_w2 (l := fun _ : Fin 1 => σ2) (fun _ => hσ) hR hRc hRd P
  have hDR_eq : gaussDR (fun _ : Fin 1 => σ2) (R + Rc + Rd) = scalarW2E σ2 R Rc Rd := by
    rw [gaussDR_scalar_eq hσ (by linarith)]; rfl
  refine ⟨by dsimp only [Dstar]; rw [← hDR_eq]; exact hthm.2, fun hEP => ?_, fun hEP => ?_, fun hEP hPG => ?_⟩
  · dsimp only [Dstar]; rw [hthm.1, gaussW2Formula_scalar_eq hσ hR hRc hRd hEP]
  · dsimp only [Dstar]; rw [hthm.1, gaussW2Formula_scalar_eq hσ hR hRc hRd hEP, EReal.coe_eq_coe_iff]
    exact cor_scalar_w2_a hσ hR hRc hRd hEP
  · dsimp only [Dstar]; refine lt_of_le_of_lt (unrestricted_upper hσ hR hRc (le_trans (by unfold scalarW2E; positivity) hEP)) ?_
    rw [hthm.1, gaussW2Formula_scalar_eq hσ hR hRc hRd hEP, EReal.coe_lt_coe_iff]
    exact cor_scalar_w2_b hσ hEP hPG

end InfoTheory.PaperProofs.RdpLimitedCommonRandomness.BalancedChannel
