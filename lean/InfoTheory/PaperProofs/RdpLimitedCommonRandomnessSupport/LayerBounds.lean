import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.GaussianRefinement

/-!
# Distortion and transport estimates for two quantized Gaussian layers
-/

open scoped BigOperators ENNReal NNReal
open InfoTheory InfoTheory.Bridge MeasureTheory ProbabilityTheory Filter Topology InformationTheory
namespace InfoTheory.PaperProofs.RdpLimitedCommonRandomness.BalancedChannel
open Classical TestChannel CellLift

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    {d : ℕ} {l r s t : Vec d}

structure Diagram (A B C D : Type) [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (P : ProbDist A) where
  X : ProbDist (A × B)
  Y : ProbDist (A × B)
  W : ProbDist (D × C)
  J : ProbDist (A × B × D)
  hx : X.fst = P
  hy : Y.fst = P
  hu : X.snd = Y.snd
  hj : J.map (fun p => (p.1,p.2.1)) = Y
  hw : J.snd = X.snd.prod W.fst

variable {P : ProbDist A} (F : Diagram A B C D P)

noncomputable def Diagram.T (b : B) (d : D) := condFst F.J (b,d)

lemma Diagram.target :
    jointOfChannel F.X.snd (fun b => outputMarginal F.W.fst (F.T b)) =
      F.Y.map Prod.swap := by
  apply exp_ext;intro f
  rw [exp_map,← F.hj,exp_map,exp_condFst F.J,F.hw,exp_prod]
  have he : ∀ (Q : ProbDist B) (W : Channel B A), expectDist (jointOfChannel Q W) f =
      expectDist Q (fun b => expectDist (W b) (fun a => f (b,a))) := by
    intro Q W
    unfold expectDist
    rw [Fintype.sum_prod_type]
    simp only [jointOfChannel,mul_assoc,Finset.mul_sum]
  rw [he]
  simp_rw [exp_out]
  rfl

noncomputable def Diagram.layers : Layers A B C D P where
  u := F.X.snd
  v := F.W.snd
  X := condFst F.X
  W := condFst F.W
  T := F.T
  input := by rw [out_condFst,F.hx]
  target := by
    rw [out_condFst]
    change (jointOfChannel F.X.snd (fun b => outputMarginal F.W.fst (F.T b))).snd = P
    rw [F.target,snd_map_swap,F.hy]

lemma Diagram.rates :
    mutualInfo (jointOfChannel F.layers.u F.layers.X) = mutualInfo F.X ∧
    mutualInfo (jointOfChannel F.layers.u F.layers.Y) = mutualInfo F.Y ∧
    mutualInfo (jointOfChannel F.layers.v F.layers.W) = mutualInfo F.W := by
  unfold Layers.Y
  simp only [layers,out_condFst,joint_condFst,F.target,mutualInfo_swap,and_self]

lemma Diagram.dist (c : A → B × C → ℝ) :
    F.layers.dist c =
      expectDist F.X (fun p => expectDist F.W.snd (fun v => c p.1 (p.2,v))) := by
  rw [exp_condFst F.X]
  unfold Layers.dist
  rw [exp_prod]
  congr 1
  funext b
  exact exp_comm F.W.snd (condFst F.X b) (fun v a => c a (b,v))

lemma Diagram.per (c : A → B × C → ℝ) :
    F.layers.per c =
      expectDist F.W (fun p => expectDist F.X.snd
        (fun u => expectDist (F.T u p.1) (fun a => c a (u,p.2)))) := by
  rw [exp_condFst F.W]
  unfold Layers.per
  rw [exp_prod]
  unfold charge Layers.Z
  simp_rw [exp_out]
  change expectDist F.X.snd (fun b => expectDist F.W.snd (fun v => expectDist (condFst F.W v)
      (fun d => expectDist (F.T b d) (fun a => c a (b,v))))) = _
  rw [exp_comm F.X.snd F.W.snd]
  congr 1
  funext v
  exact exp_comm F.X.snd (condFst F.W v)
    (fun b d => expectDist (F.T b d) (fun a => c a (b,v)))

lemma Diagram.projection (f : A → B → D → ℝ) :
    expectDist F.W (fun p => expectDist F.X.snd
        (fun u => expectDist (F.T u p.1) (fun a => f a u p.1))) =
      expectDist F.J (fun p => f p.1 p.2.1 p.2.2) := by
  rw [exp_condFst F.J,F.hw,exp_prod]
  have he : ∀ g : D → ℝ,expectDist F.W (fun p => g p.1) = expectDist F.W.fst g := by
    intro g;rw [fst_map,exp_map]
  rw [he (fun d => expectDist F.X.snd (fun u => expectDist (F.T u d) (fun a => f a u d)))]
  exact exp_comm F.W.fst F.X.snd (fun d u => expectDist (F.T u d) (fun a => f a u d))

lemma Diagram.marginal (f : A → ℝ) :
    expectDist F.X (fun p => f p.1) = expectDist P f ∧
    expectDist F.J (fun p => f p.1) = expectDist P f := by
  have hx := F.hx
  have hj : F.J.fst = P := by
    refine Eq.trans ?_ F.hy
    rw [← F.hj,fst_map,fst_map,map_comp_eq];rfl
  constructor
  · conv_rhs => rw [← hx,fst_map,exp_map]
  · conv_rhs => rw [← hj,fst_map,exp_map]

lemma Diagram.sum (c : Fin d → A → B × C → ℝ) :
    F.layers.dist (fun a p => ∑ i,c i a p) = ∑ i,F.layers.dist (c i) ∧
    F.layers.per (fun a p => ∑ i,c i a p) = ∑ i,F.layers.per (c i) := by
  unfold Layers.dist Layers.per charge
  simp_rw [exp_sum]
  exact ⟨trivial,trivial⟩

lemma Diagram.reduce (f : A → B × C → ℝ) (q : B → C → D → ℝ)
    (g : A → B → D → ℝ) {a b : ℝ}
    (h : ∀ x u v d,f x (u,v) ≤ a*q u v d+b*g x u d) :
    F.layers.per f ≤
      a * expectDist F.W (fun p => expectDist F.X.snd (fun u => q u p.2 p.1)) +
      b * expectDist F.J (fun p => g p.1 p.2.1 p.2.2) := by
  rw [F.per,← F.projection g,← exp_mul,← exp_mul,← exp_add]
  refine exp_le _ fun p => ?_
  rw [← exp_mul,← exp_mul,← exp_add]
  refine exp_le _ fun u => ?_
  rw [← exp_mul]
  conv_rhs => lhs;rw [← exp_const (F.T u p.1) (a*q u p.2 p.1)]
  rw [← exp_add]
  exact exp_le _ fun x => h x u p.2 p.1

lemma Diagram.estimate {c f : A → B × C → ℝ} {e : A → ℝ} {a b : ℝ}
    (h : ∀ x p,c x p ≤ a*f x p+b*e x) :
    F.layers.dist c ≤ a*F.layers.dist f+b*expectDist P e ∧
    F.layers.per c ≤ a*F.layers.per f+b*expectDist P e := by
  constructor
  · rw [F.dist,F.dist,← (F.marginal e).1,← exp_mul,← exp_mul,← exp_add]
    refine exp_le _ fun p => ?_
    rw [← exp_mul]
    conv_rhs => rhs;rw [← exp_const F.W.snd (b*e p.1)]
    rw [← exp_add]
    exact exp_le _ fun x => h _ _
  rw [F.per,F.per,← (F.marginal e).2,← F.projection (fun x _ _ => e x)]
  rw [← exp_mul,← exp_mul,← exp_add]
  refine exp_le _ fun p => ?_
  rw [← exp_mul,← exp_mul,← exp_add]
  refine exp_le _ fun u => ?_
  rw [← exp_mul,← exp_mul,← exp_add]
  exact exp_le _ fun x => h _ _

variable (G : Grid (vecGaussMeasure l)) (E : Grid (std d))

noncomputable def diagram (r s t : Vec d)
    (H : Grid (vecGaussMeasure (noise l s)))
    (hl : ∀ i,0 < l i) (hr : ∀ i,0 ≤ r i) (hs : ∀ i,0 ≤ s i) (ht : ∀ i,0 ≤ t i) :
    Diagram G.A E.A E.A H.A G.law where
  X := coarse G E r
  Y := coarse G E s
  W := coarse H E t
  J := triple G E s H
  hx := (coarse_facts G E r hl hr).1
  hy := (coarse_facts G E s hl hs).1
  hu := (coarse_facts G E r hl hr).2.1.trans (coarse_facts G E s hl hs).2.1.symm
  hj := (triple_facts G E s H).1
  hw := by
    rw [(triple_facts G E s H).2,(coarse_facts G E r hl hr).2.1,
      (coarse_facts H E t (noise_pos hl s) ht).1]

lemma independent_estimate (Q : ProbDist A) (f : A → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hE : Fine E δ) (i : Fin d) (b K : ℝ)
    (h : expectDist Q (fun a => (f a)^2) ≤ K) :
    expectDist Q (fun a => expectDist E.law (fun v => (f a-b*E.r v i)^2)) ≤
      indepBound δ b K := by
  refine (exp_le Q (fun a => standard_bound E hδ hE i (f a) b)).trans ?_
  unfold indepBound
  rw [exp_add,exp_mul,exp_add,exp_const,exp_const]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add h le_rfl) (by positivity)) le_rfl

noncomputable def repr (i : Fin d) (a b : ℝ) (x : G.A) (p : E.A × E.A) :=
  (G.r x i-a*E.r p.1 i-b*E.r p.2 i)^2

noncomputable def reconstruction (a b : Vec d) (p : E.A × E.A) : Vec d :=
  fun i => a i*E.r p.1 i+b i*E.r p.2 i

noncomputable def letter (i : Fin d) (a b : ℝ) (x : G.A) (p : E.A × E.A) :=
  ∫ z,(z i-(a*E.r p.1 i+b*E.r p.2 i))^2 ∂G.cells.J x

lemma Grid_integrable (hl : ∀ i,0 < l i) (x : G.A) (i : Fin d) (y : ℝ) :
    Integrable (fun z => (z i-y)^2) (G.cells.J x) := by
  have hi : Integrable (fun z => (z i-y)^2) (vecGaussMeasure l) :=
    sq_diff (measurable_pi_apply i) measurable_const (moment hl i).1 (integrable_const _)
  exact hi.restrict.smul_measure (ENNReal.inv_ne_top.mpr (G.pos x))

lemma letter_cost (hl : ∀ i,0 < l i) (a b : Vec d) (x : G.A) (p : E.A × E.A) :
    (∫⁻ z,sqEuclidDist z (reconstruction E a b p) ∂G.cells.J x) =
      ENNReal.ofReal (∑ i,letter G E i (a i) (b i) x p) := by
  let f := fun i (z : Vec d) => (z i-reconstruction E a b p i)^2
  have hi : ∀ i,Integrable (f i) (G.cells.J x) := fun i => Grid_integrable G hl x i _
  change (∫⁻ z,ENNReal.ofReal (∑ i,f i z) ∂G.cells.J x) =
    ENNReal.ofReal (∑ i,∫ z,f i z ∂G.cells.J x)
  rw [← integral_finsetSum _ (fun i _ => hi i),ofReal_integral_eq_lintegral_ofReal
    (integrable_finsetSum _ (fun i _ => hi i))
    (Eventually.of_forall fun z => Finset.sum_nonneg (fun i _ => sq_nonneg _))]

lemma letter_bound (hl : ∀ i,0 < l i) {δ : ℝ} (hδ : 0 < δ) (i : Fin d)
    (a b : ℝ) (x : G.A) (p : E.A × E.A) :
    letter G E i a b x p ≤ (1+δ)*repr G E i a b x p+(1+1/δ)*G.err i x := by
  have : IsProbabilityMeasure (G.cells.J x) := G.cells.prob x
  have hh := G.err_integrable hl i x
  unfold letter Grid.err
  refine le_trans (integral_mono (Grid_integrable G hl x _ _)
    ((integrable_const ((1+δ)*repr G E i a b x p)).add (hh.const_mul (1+1/δ))) ?_) ?_
  · intro z
    let y := a*E.r p.1 i+b*E.r p.2 i
    have H := weighted_square hδ (G.r x i-y) (z i-G.r x i)
    rw [show G.r x i-y+(z i-G.r x i)=z i-y by ring,sub_sq_comm (z i) (G.r x i)] at H
    change (z i-y)^2 ≤ (1+δ)*(G.r x i-a*E.r p.1 i-b*E.r p.2 i)^2+(1+1/δ)*(G.r x i-z i)^2
    rw [show G.r x i-a*E.r p.1 i-b*E.r p.2 i=G.r x i-y by unfold y;ring]
    exact H
  erw [integral_add (integrable_const _) (hh.const_mul _),integral_const,
    probReal_univ,one_smul,integral_const_mul]

noncomputable def sourceBound (l r a b : Vec d) (δ : ℝ) (i : Fin d) :=
  (1+δ)*indepBound δ (b i) (pairBound δ (noise l r i) (gain l r i) (a i)) + δ*(1+δ)

noncomputable def targetBound (l s t a b : Vec d) (δ : ℝ) (i : Fin d) :=
  (1+δ)*((1+δ)*indepBound δ (a i-gain l s i)
    (pairBound δ (noise (noise l s) t i) (gain (noise l s) t i) (b i)) +
    δ*(1+δ)*(3*(2+(gain l s i)^2)))+δ*(1+δ)

variable (H : Grid (vecGaussMeasure (noise l s)))
  (hl : ∀ i,0 < l i) (hr : ∀ i,0 ≤ r i) (hs : ∀ i,0 ≤ s i) (ht : ∀ i,0 ≤ t i)

lemma per_repr {δ : ℝ} (hδ : 0 < δ)
    (hG : Fine G δ) (hE : Fine E δ) (hH : Fine H δ) (a b : ℝ) (i : Fin d) :
    (diagram G E r s t H hl hr hs ht).layers.per (repr G E i a b) ≤
      (1+δ)*indepBound δ (a-gain l s i)
        (pairBound δ (noise (noise l s) t i) (gain (noise l s) t i) b) +
      δ*(1+δ)*(3*(2+(gain l s i)^2)) := by
  let F := diagram G E r s t H hl hr hs ht
  let k := gain l s i
  let q := fun u v w => (H.r w i-b*E.r v i-(a-k)*E.r u i)^2
  let g := fun x u w => (G.r x i-k*E.r u i-H.r w i)^2
  have hu : F.X.snd = E.law := (coarse_facts G E r hl hr).2.1
  have h₁ := F.reduce (repr G E i a b) q g (a := 1+δ) (b := 1+1/δ) (by
    intro x u v w
    have he : G.r x i-a*E.r u i-b*E.r v i =
        (H.r w i-b*E.r v i-(a-k)*E.r u i)+(G.r x i-k*E.r u i-H.r w i) := by ring
    unfold repr
    dsimp only
    rw [he]
    exact weighted_square hδ _ _)
  rw [hu] at h₁
  have h₂ := independent_estimate E (coarse H E t) (fun p => H.r p.1 i-b*E.r p.2 i)
    hδ hE i (a-k) _ (pair_bound H E t (noise_pos hl s) ht hδ hH hE i b)
  have h₃ := residual_bound G E s hl hs H hG hE hH i
  refine h₁.trans (add_le_add (mul_le_mul_of_nonneg_left h₂ (by positivity)) ?_)
  refine (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 1+1/δ)).trans_eq ?_
  field_simp
  ring

lemma both_costs {δ : ℝ} (hδ : 0 < δ)
    (hG : Fine G δ) (hE : Fine E δ) (hH : Fine H δ) (a b : Vec d) (i : Fin d) :
    let F := diagram G E r s t H hl hr hs ht
    F.layers.dist (letter G E i (a i) (b i)) ≤ sourceBound l r a b δ i ∧
    F.layers.per (letter G E i (a i) (b i)) ≤ targetBound l s t a b δ i := by
  intro F
  obtain ⟨h1,h2⟩ := F.estimate (letter_bound G E hl hδ i (a i) (b i))
  have he : expectDist G.law (G.err i) ≤ δ^2 := by
    have hi := grid_sq G i (moment hl i).1
    exact (G.integral (fun a x => (G.r a i-x i)^2) hi).symm.le.trans (hG i)
  have hle : (1+1/δ)*expectDist G.law (G.err i) ≤ δ*(1+δ) := by
    refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1+1/δ)).trans_eq ?_
    field_simp;ring
  constructor
  · refine h1.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ 1+δ)) hle)
    rw [F.dist,show F.W.snd=E.law from (coarse_facts H E t (noise_pos hl s) ht).2.1]
    exact independent_estimate E (coarse G E r) (fun p => G.r p.1 i-a i*E.r p.2 i)
      hδ hE i (b i) _ (pair_bound G E r hl hr hδ hG hE i (a i))
  · exact h2.trans (add_le_add (mul_le_mul_of_nonneg_left
      (per_repr G E H hl hr hs ht hδ hG hE hH (a i) (b i) i) (by positivity)) hle)


variable {R Rc Rd : ℝ}

lemma of_budget {A B : Type} [Fintype A] [Fintype B]
    {Q : ProbDist A} {W : Channel A B}
    (h : mutualInfo (jointOfChannel Q W) ≤ ∑ i,r i)
    (hb : (∑ i,r i) < R ∨ (∑ i,r i) ≤ 0) : Slack Q W R := by
  exact hb.imp (fun h' => lt_of_le_of_lt h h') fun h' =>
    le_antisymm (h.trans h') (mutualInfo_nonneg _)

theorem approximate (hl : ∀ i,0 < l i)
    (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hRd : 0 ≤ Rd)
    (hr : ∀ i,0 ≤ r i) (hs : ∀ i,0 ≤ s i) (ht : ∀ i,0 ≤ t i)
    (hr' : (∑ i,r i) < R ∨ (∑ i,r i) ≤ 0)
    (hs' : (∑ i,s i) < R+Rc ∨ (∑ i,s i) ≤ 0)
    (ht' : (∑ i,t i) < Rd ∨ (∑ i,t i) ≤ 0)
    (a b : Vec d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ D P : ℝ, D ≤ ∑ i,sourceBound l r a b δ i ∧ P ≤ ∑ i,targetBound l s t a b δ i ∧
      GeneralAchievable (vecGaussMeasure l) sqEuclidDist (generalPerW2 (vecGaussMeasure l))
        R Rc (Rd : ℝ) D P := by
  obtain ⟨G,hG⟩ := fine_grid hl (pow_pos hδ 2)
  obtain ⟨E,hE⟩ := fine_grid (fun _ : Fin d => zero_lt_one) (pow_pos hδ 2)
  obtain ⟨H,hH⟩ := fine_grid (noise_pos hl s) (pow_pos hδ 2)
  let F := diagram G E r s t H hl hr hs ht
  let c := fun x p => ∑ i,letter G E i (a i) (b i) x p
  have hnn : ∀ x p,0 ≤ c x p := fun x p =>
    Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _
  have hu : ∀ u,0 < F.layers.u.pmf u := by
    rw [show F.layers.u = E.law from (coarse_facts G E r hl hr).2.1]
    exact E.positive
  have hv : ∀ v,0 < F.layers.v.pmf v := by
    rw [show F.layers.v = E.law from (coarse_facts H E t (noise_pos hl s) ht).2.1]
    exact E.positive
  obtain ⟨hx,hy,hw⟩ := F.rates
  have h₁ := of_budget (hx.le.trans (coarse_facts G E r hl hr).2.2) hr'
  have h₂ := of_budget (hy.le.trans (coarse_facts G E s hl hs).2.2) hs'
  have h₃ := of_budget (hw.le.trans (coarse_facts H E t (noise_pos hl s) ht).2.2) ht'
  refine ⟨F.layers.dist c,F.layers.per c,?_,?_,
    F.layers.general G.cells (reconstruction E a b) hR hRc hRd hu hv h₁ h₂ h₃ c hnn
      (letter_cost G E hl a b)⟩
  · refine (F.sum (fun i => letter G E i (a i) (b i))).1.le.trans (Finset.sum_le_sum fun i _ => ?_)
    exact (both_costs G E H hl hr hs ht hδ hG hE hH a b i).1
  · refine (F.sum (fun i => letter G E i (a i) (b i))).2.le.trans (Finset.sum_le_sum fun i _ => ?_)
    exact (both_costs G E H hl hr hs ht hδ hG hE hH a b i).2

end InfoTheory.PaperProofs.RdpLimitedCommonRandomness.BalancedChannel
