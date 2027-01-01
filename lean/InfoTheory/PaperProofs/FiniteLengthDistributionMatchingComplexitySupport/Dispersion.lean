module

public import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Clusters
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
open Real Finset

variable {k n : ℕ} {α β : Type*}

variable [Fintype α]

def tv (Q P : α → ℝ) := (∑ x, |Q x-P x|)/2

/-- A deterministic inverse recovers a uniform k-bit string. -/
def Decodes (Q : α → ℝ) (k : ℕ) :=
  ∃ g : α → Bits k, ∀ u, (∑ x, if g x = u then Q x else 0) = 1/(2:ℝ)^k

theorem Decodes.cap {Q : α → ℝ} (h : Decodes Q k) (hQ : ∀ x, 0 ≤ Q x) (x) :
    Q x ≤ 1/(2:ℝ)^k := by
  obtain ⟨g,hg⟩ := h
  have h := single_le_sum (f := fun i => if g i = g x then Q i else 0)
    (fun i _ => by split;exact hQ i;exact le_rfl) (mem_univ x)
  simpa [hg] using h

theorem tv_event {Q P : α → ℝ} (hs : ∑ x, P x = 1) (hq : ∑ x, Q x = 1) (A : Finset α) :
    (∑ x ∈ A, P x) ≤ tv Q P + ∑ x ∈ A, Q x := by
  have h (i) : P i - Q i ≤ (|Q i-P i| + P i - Q i)/2 :=
    by linarith [neg_le_abs (Q i-P i)]
  have hh := sum_le_sum (s := A) fun i _ => h i
  have hh' := sum_le_sum_of_subset_of_nonneg (f := fun i => (|Q i-P i| + P i - Q i)/2)
    (subset_univ A) (fun i _ _ => by linarith [le_abs_self (Q i-P i)])
  have hb := hh.trans hh'
  rw [sum_sub_distrib,← sum_div,sum_sub_distrib,sum_add_distrib,hs,hq] at hb
  unfold tv
  linarith

theorem kl_trial {P Q : α → ℝ} (hp : ∀ x, 0 < P x) (hq : ∀ x, 0 ≤ Q x)
    (hs : ∑ x, Q x = 1) (G : α → ℝ) :
    (∑ x, Q x * G x) + 1 ≤ log 2 * kl Q P + ∑ x, P x * exp (G x) := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have h (i) : Q i * G i + Q i ≤ log 2 * (Q i * logb 2 (Q i/P i)) + P i*exp (G i) := by
    have hi := hp i
    rcases (hq i).eq_or_lt with he|he
    · rw [← he,zero_mul,zero_mul,mul_zero,zero_add,zero_add];positivity
    have h := add_one_le_exp (G i - log (Q i/P i))
    rw [exp_sub,exp_log (by positivity),div_div_eq_mul_div,le_div_iff₀ he] at h
    rw [logb]
    field_simp
    linarith
  have hh := sum_le_sum (s := univ) fun i _ => h i
  rwa [sum_add_distrib,sum_add_distrib,hs,← mul_sum] at hh

theorem kl_event {P Q : α → ℝ} (hp : ∀ x, 0 < P x) (hq : ∀ x, 0 ≤ Q x)
    (hs : ∑ x, Q x = 1) (hs' : ∑ x, P x = 1) (A : Finset α)
    {ε : ℝ} (hε : 0 ≤ ε) (hk : kl Q P ≤ ε) {N : ℝ} (hn : 1 ≤ N) :
    (∑ x ∈ A, P x) ≤ 1-(2:ℝ)^(-ε)+log N*(∑ x ∈ A, Q x)+1/N := by
  classical
  let G := fun x => log 2 * ε - if x ∈ A then log N else 0
  have hn' : 0 < N := by linarith
  have h₀ := kl_trial hp hq hs G
  have h₁ : ∑ x, Q x * G x = log 2*ε - log N*∑ x ∈ A,Q x := by
    unfold G
    simp_rw [mul_sub,mul_ite,mul_zero,sum_sub_distrib,← sum_filter,← sum_mul,hs,
      one_mul,filter_mem_eq_inter,univ_inter]
    ring
  have h₂ : ∑ x, P x*exp (G x) =
      (2:ℝ)^ε * (1-(∑ x ∈ A,P x) + (∑ x ∈ A,P x)/N) := by
    have he (x) : P x*exp (G x) =
        (2:ℝ)^ε * (P x - (if x ∈ A then P x else 0) + (if x ∈ A then P x else 0)/N) := by
      unfold G
      rw [exp_sub,← rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
      by_cases hx : x ∈ A
      · simp only [hx,ite_true,exp_log hn'];ring
      simp only [hx,ite_false,exp_zero];ring
    simp_rw [he,← mul_sum,sum_add_distrib,sum_sub_distrib,← sum_div,← sum_filter,
      filter_mem_eq_inter,univ_inter,hs']
  have h₃ : ∑ x ∈ A, P x ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun i _ _ => (hp i).le)).trans_eq hs'
  have h₄ : 0 ≤ log N*∑ x ∈ A, Q x := mul_nonneg (log_nonneg hn)
    (sum_nonneg fun i _ => hq i)
  rw [h₁,h₂] at h₀
  have ht := log_pos (by norm_num : (1:ℝ)<2)
  have ha : 1 - log N*(∑ x ∈ A, Q x) ≤ (2:ℝ)^ε * (1-(∑ x ∈ A,P x) + 1/N) := by
    linarith only [h₀,mul_le_mul_of_nonneg_left hk ht.le,
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h₃ hn'.le)
        (by positivity : 0 ≤ (2:ℝ)^ε)]
  rw [rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  have hpow : 1 ≤ (2:ℝ)^ε := one_le_rpow (by norm_num) hε
  have hb := le_mul_of_one_le_left h₄ hpow
  have hmul := mul_inv_cancel₀ (by positivity : (2:ℝ)^ε ≠ 0)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^ε)
  linarith only [ha,hb,hmul]

def highMass (P : α → ℝ) (n k : ℕ) :=
  univ.filter fun x => total (info P) n x < (k:ℝ)

theorem highMass_bound {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (hv : 0 < dispersion P) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n k : ℕ}, 0 < n → ∀ Q : (Fin n → α) → ℝ,
      (∀ x, 0 ≤ Q x) → Decodes Q k → ∑ x ∈ highMass P n k, Q x ≤ C / √(n:ℝ) := by
  obtain ⟨C,hC,h⟩ := deficit_block hp hs hv
  refine ⟨2*C,by positivity,fun {n k} hn Q hQ hd => ?_⟩
  let g := fun x => max (k+1-total (info P) n x) 0
  have h₀ : (∑ x ∈ highMass P n k,Q x)*(2:ℝ)^k ≤ ∑ x,g x := by
    rw [sum_mul]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (highMass P n k)) (fun i _ _ => le_max_right _ _))
    refine sum_le_sum fun x hx => ?_
    have hx' := (mem_filter.mp hx).2
    exact ((le_div_iff₀ (by positivity)).mp (hd.cap hQ x)).trans
      (le_max_of_le_left (by linarith))
  have h₁ := h n hn (k+1)
  rw [rpow_add (by norm_num : (0:ℝ)<2),rpow_natCast,rpow_one] at h₁
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^k)
  refine (h₀.trans h₁).trans_eq ?_
  ring

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
end

noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
open Real Finset

variable {k n : ℕ} {α β : Type*}

open ProbabilityTheory MeasureTheory Filter Topology

def gaussian (x : ℝ) := (gaussianReal 0 1).real (Set.Iio x)
def Phi (x : ℝ) := (gaussianReal 0 1).real (Set.Iic x)

theorem reflection (x : ℝ) : gaussian (-x) = 1-Phi x := by
  have h := gaussianReal_map_neg (μ := 0) (v := 1)
  rw [neg_zero] at h
  unfold gaussian Phi
  conv_lhs => rw [← h,measureReal_def,Measure.map_apply (by fun_prop) measurableSet_Iio]
  have he : (fun x : ℝ => -x) ⁻¹' Set.Iio (-x) = (Set.Iic x)ᶜ := by ext; simp
  rw [he]
  exact probReal_compl_eq_one_sub measurableSet_Iic

theorem gaussian_step (x : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ≥ x, gaussian x + c*min (y-x) 1 ≤ gaussian y := by
  let f := gaussianPDFReal 0 1
  have hc : Continuous f := by unfold f gaussianPDFReal;fun_prop
  obtain ⟨a,ha,hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (show x ≤ x+1 by linarith)) hc.continuousOn
  refine ⟨f a,gaussianPDFReal_pos _ _ _ one_ne_zero,fun y hy => ?_⟩
  let z := min y (x+1)
  have hz : x ≤ z := le_min hy (by linarith)
  have hs : Set.Iio x ∪ Set.Ico x z ⊆ Set.Iio y := by
    intro u hu
    exact hu.elim (fun h => h.trans_le hy) (fun h => h.2.trans_le (min_le_left _ _))
  let μ := gaussianReal 0 1
  have hu := measureReal_mono (μ := μ) hs
  have hd : Disjoint (Set.Iio x) (Set.Ico x z) :=
    Set.disjoint_left.mpr fun _ h h' => h.not_ge h'.1
  rw [measureReal_union hd measurableSet_Ico] at hu
  refine le_trans (add_le_add le_rfl ?_) hu
  unfold μ
  rw [measureReal_def,gaussianReal_apply_eq_integral _ one_ne_zero,ENNReal.toReal_ofReal
    (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  have h₁ : (∫ _ in Set.Ico x z, f a) ≤ ∫ u in Set.Ico x z, f u := by
    refine setIntegral_mono_on (integrableOn_const (measure_Ico_lt_top.ne))
      (integrable_gaussianPDFReal _ _).integrableOn measurableSet_Ico ?_
    intro u hu
    exact hmin (show u ∈ Set.Icc x (x+1) from ⟨hu.1,hu.2.le.trans (min_le_right _ _)⟩)
  rw [setIntegral_const,Real.volume_real_Ico_of_le hz,smul_eq_mul] at h₁
  have he : z-x = min (y-x) 1 := by unfold z;rw [← min_sub_sub_right,add_sub_cancel_left]
  rw [he,mul_comm] at h₁
  exact h₁

theorem gaussian_pos (x : ℝ) : 0 < gaussian x := by
  obtain ⟨c,hc,h⟩ := gaussian_step (x-1)
  have h' := h x (by linarith)
  have he : x - (x-1) = 1 := by ring
  rw [he,min_self,mul_one] at h'
  exact lt_of_lt_of_le (add_pos_of_nonneg_of_pos measureReal_nonneg hc) h'

theorem invert (a : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ x r : ℝ, 0 ≤ r → r < d → gaussian x ≤ gaussian a+r →
      x ≤ a + r/d := by
  obtain ⟨d,hd,h⟩ := gaussian_step a
  refine ⟨d,hd,fun x r hr hu he => ?_⟩
  rw [← sub_le_iff_le_add',le_div_iff₀ hd]
  rcases le_total x a with hx|hx
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hd.le).trans hr
  have h' := (h x hx).trans he
  rcases le_total (x-a) 1 with h₁|h₁
  · rw [min_eq_left h₁] at h';linarith
  rw [min_eq_right h₁] at h';linarith

theorem log_sqrt_small : Tendsto (fun n : ℕ => log n/√n) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero
  simpa only [Function.comp_def,Real.sqrt_eq_rpow] using
    h.comp (tendsto_natCast_atTop_atTop (R := ℝ))


variable [Fintype α]

def zscore (P : α → ℝ) (n k : ℕ) := ((k:ℝ)-n*entropy P)/√(n*dispersion P)

def GaussianControl (P : α → ℝ) :=
  ∃ B : ℝ, 0 < B ∧ ∀ n k : ℕ, 0 < n →
    gaussian (zscore P n k) ≤ ∑ x ∈ highMass P n k, joint P n x + B/√(n:ℝ)

def tailKL (P : α → ℝ) (C : ℝ) (n : ℕ) :=
  ∀ k : ℕ, ∀ Q : (Fin n → α) → ℝ, (∀ x, 0 ≤ Q x) → ∑ x, Q x = 1 → Decodes Q k →
    ∀ ε : ℝ, 0 ≤ ε → kl Q (joint P n) ≤ ε →
    gaussian (zscore P n k) ≤ 1-(2:ℝ)^(-ε)+ C*(log n/√n)

def tailTV (P : α → ℝ) (C : ℝ) (n : ℕ) :=
  ∀ k : ℕ, ∀ Q : (Fin n → α) → ℝ, (∀ x, 0 ≤ Q x) → ∑ x, Q x = 1 → Decodes Q k →
    gaussian (zscore P n k) ≤ tv Q (joint P n)+ C*(1/√(n:ℝ))

theorem tail_control {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (hv : 0 < dispersion P) (h : GaussianControl P) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, tailKL P C n ∧ tailTV P C n := by
  obtain ⟨B,hB,hb⟩ := h
  obtain ⟨A,hA,ha⟩ := highMass_bound hp hs hv
  refine ⟨A+B+1,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,(tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop 1)] with n hn hx
  change 1 ≤ log n at hx
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : √(n:ℝ) ≤ n := by
    rw [sqrt_le_iff]
    exact ⟨by positivity,by nlinarith⟩
  have hu := one_div_le_one_div_of_le (by positivity : 0 < √(n:ℝ)) h₁
  constructor
  · intro k Q hQ hQ' hd ε hε hk
    have ht := kl_event (joint_pos hp n) hQ hQ' (joint_sum hs n) (highMass P n k) hε hk hn'
    have h₂ := mul_le_mul_of_nonneg_left (ha hn Q hQ hd) (by linarith : 0 ≤ log n)
    have h₃ := le_mul_of_one_le_left (by positivity : 0 ≤ (B+1)/√(n:ℝ)) hx
    apply le_trans (hb n k hn)
    simp only [div_eq_mul_inv] at h₂ h₃ hu ht ⊢
    linarith
  intro k Q hQ hQ' hd
  have ht := tv_event (joint_sum hs n) hQ' (highMass P n k)
  apply le_trans (hb n k hn)
  have h₂ := ha hn Q hQ hd
  have h₃ : 0 < 1/√(n:ℝ) := by positivity
  simp only [div_eq_mul_inv] at h₂ h₃ ⊢
  linarith

theorem sqrt_inv_small : Tendsto (fun n : ℕ => 1/√(n:ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))

def LossBound (P : α → ℝ) (n k : ℕ) (β r : ℝ) :=
  √(dispersion P/n)*β - r/n ≤ entropy P - k/(n:ℝ)

theorem slope_to_loss {P : α → ℝ} (hv : 0 < dispersion P) {n k : ℕ} (hn : 0 < n)
    {β A d W : ℝ} (hd : 0 < d)
    (h : zscore P n k ≤ -β + A*(W/√(n:ℝ))/d) :
    LossBound P n k β ((A*√(dispersion P)/d)*W) := by
  unfold LossBound
  rw [sqrt_div hv.le]
  rw [zscore,sqrt_mul (by positivity),div_le_iff₀ (by positivity)] at h
  have he : (-β + A*(W/√(n:ℝ))/d) * (√(n:ℝ)*√(dispersion P)) =
      -β*(√(n:ℝ)*√(dispersion P))+(A*√(dispersion P)/d)*W := by field_simp
  rw [he] at h
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (n:ℝ))
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ (by positivity),div_mul_cancel₀ _ (by positivity)]
  rw [show √(dispersion P)/√(n:ℝ)*β*n = β*(√(n:ℝ)*√(dispersion P)) by
    field_simp;rw [sq_sqrt (by positivity),mul_comm β]]
  linarith

theorem second_order {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (hv : 0 < dispersion P) (h : GaussianControl P) (β : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, ∀ Q : (Fin n → α) → ℝ,
      (∀ x, 0 ≤ Q x) → ∑ x, Q x = 1 → Decodes Q k →
      (∀ ε : ℝ, 0 ≤ ε → Phi β = (2:ℝ)^(-ε) → kl Q (joint P n) ≤ ε →
        LossBound P n k β (C*log n)) ∧
      (∀ δ : ℝ, Phi β = 1-δ → tv Q (joint P n) ≤ δ → LossBound P n k β C) := by
  obtain ⟨A,hA,ha⟩ := tail_control hp hs hv h
  obtain ⟨d,hd,hi⟩ := invert (-β)
  refine ⟨A*√(dispersion P)/d,by positivity,?_⟩
  have h₁ := (log_sqrt_small.const_mul A).eventually (gt_mem_nhds
    (show A*0 < d by simpa))
  have h₂ := (sqrt_inv_small.const_mul A).eventually (gt_mem_nhds
    (show A*0 < d by simpa))
  filter_upwards [ha,h₁,h₂,eventually_gt_atTop 0] with n hn h₁ h₂ hn'
  intro k Q hQ hQ' hD
  constructor
  · intro ε hε he hk
    have h₀ : 0 ≤ log n := log_nonneg (by exact_mod_cast hn')
    apply slope_to_loss hv hn' hd
    apply hi _ _ (by positivity) h₁
    rw [reflection,he]
    exact hn.1 k Q hQ hQ' hD ε hε hk
  intro δ he hk
  have h₃ := hn.2 k Q hQ hQ' hD
  rw [← mul_one (A*√(dispersion P)/d)]
  apply slope_to_loss hv hn' hd
  apply hi _ _ (by positivity) h₂
  rw [reflection,he]
  linarith


theorem vanishing {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (hv : 0 < dispersion P) (h : GaussianControl P) (k : ℕ → ℕ)
    (Q : ∀ n, (Fin n → α) → ℝ)
    (hq : ∀ᶠ n in atTop, (∀ x, 0 ≤ Q n x) ∧ ∑ x, Q n x = 1 ∧ Decodes (Q n) (k n))
    (hz : Tendsto (fun n => kl (Q n) (joint P n)) atTop (𝓝 0) ∨
      Tendsto (fun n => tv (Q n) (joint P n)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => √(n:ℝ)*(entropy P - k n/(n:ℝ))) atTop atTop := by
  obtain ⟨A,hA,ha⟩ := tail_control hp hs hv h
  have hb : Tendsto (fun n => gaussian (zscore P n (k n))) atTop (𝓝 0) := by
    rcases hz with hkl|htv
    · let ε := fun n => max 0 (kl (Q n) (joint P n))
      have he : Tendsto ε atTop (𝓝 0) := by simpa using
        (tendsto_const_nhds (x := (0:ℝ))).max hkl
      have hp : Tendsto (fun n => (2:ℝ)^(-ε n)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (2:ℝ))).rpow he.neg (Or.inl (by norm_num))
      have hu : Tendsto (fun n => 1-(2:ℝ)^(-ε n)+A*(log n/√n)) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub hp).add (log_sqrt_small.const_mul A)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
        (.of_forall fun n => (gaussian_pos _).le) ?_
      filter_upwards [ha,hq] with n hn hq'
      exact hn.1 _ _ hq'.1 hq'.2.1 hq'.2.2 _ (le_max_left _ _) (le_max_right _ _)
    have hu : Tendsto (fun n => tv (Q n) (joint P n)+A*(1/√n)) atTop (𝓝 0) := by
      simpa using htv.add (sqrt_inv_small.const_mul A)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (.of_forall fun n => (gaussian_pos _).le) ?_
    filter_upwards [ha,hq] with n hn hq'
    exact hn.2 _ _ hq'.1 hq'.2.1 hq'.2.2
  apply tendsto_atTop.2
  intro R
  filter_upwards [hb.eventually (gt_mem_nhds (gaussian_pos (-R/√(dispersion P)))),
    eventually_gt_atTop 0] with n hn hn'
  have he : zscore P n (k n) < -R/√(dispersion P) := by
    by_contra! h'
    exact hn.not_ge (measureReal_mono (Set.Iio_subset_Iio h'))
  rw [zscore,sqrt_mul (by positivity)] at he
  field_simp at he ⊢
  have hh := mul_le_mul_of_nonneg_left he.le (sqrt_nonneg (n:ℝ))
  rw [mul_neg,← mul_assoc,← sq,sq_sqrt (by positivity)] at hh
  linarith only [hh]

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
end
