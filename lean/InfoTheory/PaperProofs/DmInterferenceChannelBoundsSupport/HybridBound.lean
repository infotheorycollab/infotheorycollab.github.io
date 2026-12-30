import InfoTheory.PaperProofs.DmInterferenceChannelBoundsSupport.RotatingZChannel
import InfoTheory.Solutions.DmInterferenceChannelCapacitySupport.HybridReplacement

/-!
# Hybrid-Replacement Divergence Lower Bound (Lemma 2, `lem:hybrid`)

Instantiates `HybridReplacement.hybridReplacement_moment_gap` on the `k`-fold product
of the rotating Z-interference channel `W^{(K)}`, proves `0 < f_{-i}(o) ≤ (1 + 2d)^{k-1}`,
telescopes across all `k` sites, and sums the resulting tensor-moment energies to obtain
eq. (8) of the paper:
  `D_B(P) - D_t(P) ≥ (θ² / (2 (1 + 2d)^{k-1})) ∑_{J ≠ ∅} |J| w_J ρ^{2(|J| - 1)}` (in nats).
-/

open InfoTheory InfoTheory.Solutions InfoTheory.Solutions.DmInterferenceChannelCapacitySupport
open scoped BigOperators

namespace InfoTheory.PaperProofs.DmInterferenceChannelBounds

/-- Coordinate selector on `ℝ × ℝ` (`false ↦ v.1`, `true ↦ v.2`). -/
def coord2 : Bool → ℝ × ℝ → ℝ
  | false, v => v.1
  | true, v => v.2

theorem dot2_eq_sum_coord2 (u v : ℝ × ℝ) :
    dot2 u v = ∑ a : Bool, coord2 a u * coord2 a v := by
  simp [dot2, coord2, Fintype.sum_bool]
  ring

theorem normSq2_eq_sum_coord2 (v : ℝ × ℝ) :
    normSq2 v = ∑ a : Bool, coord2 a v ^ 2 := by
  simp [normSq2, coord2, Fintype.sum_bool]
  ring

/-! ### 1. Tensor moments and energies -/

/-- Squared Frobenius norm `‖M_J‖₂²` of the order-`|J|` input tensor moment
    `M_J = E_P[⨂_{i ∈ J} S_i]` (eq. (7)). -/
def tensorMomentSq {k : ℕ} (P : ProbDist (Fin k → AxisSym)) (J : Finset (Fin k)) : ℝ :=
  ∑ α : J → Bool, (∑ s : Fin k → AxisSym, P.pmf s * ∏ i : J, coord2 (α i) (vecE (s i.1))) ^ 2

/-- Moment energy `w_J = (d² / 2)^{|J|} ‖M_J‖₂²`. -/
noncomputable def momentEnergy (K : ℕ) {k : ℕ} (P : ProbDist (Fin k → AxisSym))
    (J : Finset (Fin k)) : ℝ :=
  ((paramD K) ^ 2 / 2) ^ J.card * tensorMomentSq P J

theorem tensorMomentSq_nonneg {k : ℕ} (P : ProbDist (Fin k → AxisSym)) (J : Finset (Fin k)) :
    0 ≤ tensorMomentSq P J :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem momentEnergy_nonneg (K : ℕ) {k : ℕ} (P : ProbDist (Fin k → AxisSym))
    (J : Finset (Fin k)) : 0 ≤ momentEnergy K P J :=
  mul_nonneg (pow_nonneg (by positivity) _) (tensorMomentSq_nonneg P J)

/-- Full multi-index moment `E_P[∏_{j : Fin k} withConstant (coord · (vecE (S j))) (c j)]`. -/
def fullMoment {k : ℕ} (P : ProbDist (Fin k → AxisSym)) (c : Fin k → Option Bool) : ℝ :=
  ∑ s : Fin k → AxisSym, P.pmf s *
    ∏ j : Fin k, (c j).elim 1 (fun b => coord2 b (vecE (s j)))

/-- Relating `∑_{c : support c = J} fullMoment P c ^ 2` to `tensorMomentSq P J`. -/
theorem sum_fullMoment_sq_eq_tensorMomentSq {k : ℕ} (P : ProbDist (Fin k → AxisSym))
    (J : Finset (Fin k)) :
    (∑ c ∈ Finset.univ.filter (fun c : Fin k → Option Bool =>
        Finset.univ.filter (fun j => (c j).isSome) = J),
      fullMoment P c ^ 2) = tensorMomentSq P J := by
  let S := Finset.univ.filter (fun c : Fin k → Option Bool =>
    Finset.univ.filter (fun j => (c j).isSome) = J)
  refine Finset.sum_bij
    (fun (c : Fin k → Option Bool) (hc : c ∈ S) => fun (i : J) =>
      (c i.1).get (by
        have hmem : i.1 ∈ Finset.univ.filter (fun j => (c j).isSome) := by
          rw [(Finset.mem_filter.mp hc).2]; exact i.2
        exact (Finset.mem_filter.mp hmem).2))
    (fun _ _ => Finset.mem_univ _)
    ?_ ?_ ?_
  · intro c₁ hc₁ c₂ hc₂ heq
    funext j
    by_cases hj : j ∈ J
    · have h1 : (c₁ j).isSome := by
        have : j ∈ Finset.univ.filter (fun i => (c₁ i).isSome) := by
          rw [(Finset.mem_filter.mp hc₁).2]; exact hj
        exact (Finset.mem_filter.mp this).2
      have h2 : (c₂ j).isSome := by
        have : j ∈ Finset.univ.filter (fun i => (c₂ i).isSome) := by
          rw [(Finset.mem_filter.mp hc₂).2]; exact hj
        exact (Finset.mem_filter.mp this).2
      have hget : (c₁ j).get h1 = (c₂ j).get h2 := congr_fun heq ⟨j, hj⟩
      cases h1' : c₁ j with
      | none => simp [h1'] at h1
      | some b₁ =>
        cases h2' : c₂ j with
        | none => simp [h2'] at h2
        | some b₂ =>
          simp only [h1', h2', Option.get_some] at hget
          rw [hget]
    · have h1 : ¬ (c₁ j).isSome := by
        intro hs
        have : j ∈ J := by
          rw [← (Finset.mem_filter.mp hc₁).2]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hs⟩
        exact hj this
      have h2 : ¬ (c₂ j).isSome := by
        intro hs
        have : j ∈ J := by
          rw [← (Finset.mem_filter.mp hc₂).2]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hs⟩
        exact hj this
      cases h1' : c₁ j <;> cases h2' : c₂ j <;> simp [h1', h2'] at h1 h2 ⊢
  · intro α _
    let c : Fin k → Option Bool := fun j => if h : j ∈ J then some (α ⟨j, h⟩) else none
    refine ⟨c, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      ext j; simp [c]
    · funext ⟨j, hj⟩
      simp only [c, dite_eq_left hj, Option.get_some]
  · intro c hc
    congr 1
    unfold fullMoment
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => (c j).isSome)]
    have hnone : ∏ j ∈ Finset.univ.filter (fun j => ¬ (c j).isSome),
        (c j).elim 1 (fun b => coord2 b (vecE (s j))) = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      have hn : ¬ (c j).isSome := (Finset.mem_filter.mp hj).2
      cases h : c j with
      | none => rfl
      | some b => simp [h] at hn
    rw [hnone, mul_one]
    have hfilt : Finset.univ.filter (fun j => (c j).isSome) = J := (Finset.mem_filter.mp hc).2
    have hcongr1 : ∏ j ∈ Finset.univ.filter (fun j => (c j).isSome),
        (c j).elim 1 (fun b => coord2 b (vecE (s j))) =
        ∏ j ∈ J, (c j).elim 1 (fun b => coord2 b (vecE (s j))) := by rw [hfilt]
    rw [hcongr1, ← Finset.prod_attach J]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi : (c i.1).isSome := by
      have : i.1 ∈ Finset.univ.filter (fun j => (c j).isSome) := by rw [hfilt]; exact i.2
      exact (Finset.mem_filter.mp this).2
    cases h : c i.1 with
    | none => simp [h] at hi
    | some b => simp [h]

/-! ### 2. Likelihood-ratio score vectors and isotropic covariances (eq. (7)) -/

/-- Score vector `h_A(y) = d ρ R_{-tθ} y` for channel `A_t` relative to `u`. -/
noncomputable def scoreA (K : ℕ) (t : Bool) (a : Bool) (y : AxisSym) : ℝ :=
  paramD K * paramRho K * coord2 a (rot2 (-rotAngle K t) (vecE y))

/-- Score vector `h_B(z) = 2d z` on `E` and `0` on `*` for channel `B` relative to `v`. -/
noncomputable def scoreB (K : ℕ) (a : Bool) : Option AxisSym → ℝ
  | none => 0
  | some z => 2 * paramD K * coord2 a (vecE z)

theorem scoreA_mean (K : ℕ) (t : Bool) (a : Bool) :
    ∑ y : AxisSym, unifE.pmf y * scoreA K t a y = 0 := by
  simp only [unifE_pmf, scoreA, Fintype.sum_prod_type, Fintype.sum_bool, vecE, rot2]
  cases a <;> simp [coord2] <;> ring

theorem scoreB_mean (K : ℕ) (a : Bool) :
    ∑ z : Option AxisSym, refV.pmf z * scoreB K a z = 0 := by
  rw [Fintype.sum_option]
  simp only [refV_pmf_none, refV_pmf_some, scoreB, Fintype.sum_prod_type, Fintype.sum_bool, vecE]
  cases a <;> simp [coord2] <;> ring

theorem scoreA_cov (K : ℕ) (t : Bool) (a b : Bool) :
    ∑ y : AxisSym, unifE.pmf y * (scoreA K t a y * scoreA K t b y) =
      if a = b then (paramD K) ^ 2 * (paramRho K) ^ 2 / 2 else 0 := by
  simp only [unifE_pmf, scoreA, Fintype.sum_prod_type, Fintype.sum_bool, vecE, rot2]
  have hsc := Real.sin_sq_add_cos_sq (rotAngle K t)
  cases a <;> cases b <;> simp [coord2] <;> nlinarith [sq_nonneg (paramD K * paramRho K)]

theorem scoreB_cov (K : ℕ) (a b : Bool) :
    ∑ z : Option AxisSym, refV.pmf z * (scoreB K a z * scoreB K b z) =
      if a = b then (paramD K) ^ 2 / 2 else 0 := by
  rw [Fintype.sum_option]
  simp only [refV_pmf_none, refV_pmf_some, scoreB, Fintype.sum_prod_type, Fintype.sum_bool, vecE]
  cases a <;> cases b <;> simp [coord2] <;> ring

theorem channelA_eq_unifE_mul_score {K : ℕ} (hK : 2 ≤ K) (t : Bool) (s y : AxisSym) :
    (channelA K hK t s).pmf y =
      unifE.pmf y * (1 + ∑ a : Bool, coord2 a (vecE s) * scoreA K t a y) := by
  rw [channelA_pmf, unifE_pmf, dot2_rot2_adj, dot2_eq_sum_coord2]
  simp only [scoreA, Fintype.sum_bool]
  ring

theorem channelB_eq_refV_mul_score {K : ℕ} (hK : 2 ≤ K) (s : AxisSym) (z : Option AxisSym) :
    (channelB K hK s).pmf z =
      refV.pmf z * (1 + ∑ a : Bool, coord2 a (vecE s) * scoreB K a z) := by
  cases z with
  | none => simp [channelB_pmf_none, refV_pmf_none, scoreB]
  | some z =>
    rw [channelB_pmf_some, refV_pmf_some, dot2_eq_sum_coord2]
    simp only [scoreB, Fintype.sum_bool]
    ring

theorem one_add_scoreA_bounds {K : ℕ} (hK : 2 ≤ K) (t : Bool) (s y : AxisSym) :
    0 < 1 + ∑ a : Bool, coord2 a (vecE s) * scoreA K t a y ∧
    1 + ∑ a : Bool, coord2 a (vecE s) * scoreA K t a y ≤ 1 + 2 * paramD K := by
  have h1 : (channelA K hK t s).pmf y =
      (1 / 4 : ℝ) * (1 + ∑ a : Bool, coord2 a (vecE s) * scoreA K t a y) := by
    rw [channelA_eq_unifE_mul_score, unifE_pmf]
  have hpos : 0 < (channelA K hK t s).pmf y := channelA_pos hK t s y
  have hdot : ∑ a : Bool, coord2 a (vecE s) * scoreA K t a y =
      paramD K * paramRho K * dot2 (vecE y) (rot2 (rotAngle K t) (vecE s)) := by
    rw [dot2_rot2_adj, dot2_eq_sum_coord2]
    simp only [scoreA, Fintype.sum_bool]; ring
  have hle : |dot2 (vecE y) (rot2 (rotAngle K t) (vecE s))| ≤ 1 := by
    apply dot2_vecE_le_norm
    rw [rot2_normSq, vecE_normSq]
  have hdp := paramD_pos hK
  have hrp := paramRho_pos hK
  have hr1 := paramRho_le_one hK
  constructor
  · linarith
  · rw [hdot]
    have hdot_le : dot2 (vecE y) (rot2 (rotAngle K t) (vecE s)) ≤ 1 := (abs_le.mp hle).2
    have h1' : paramD K * paramRho K ≤ paramD K := by nlinarith
    have h2' : paramD K * paramRho K * dot2 (vecE y) (rot2 (rotAngle K t) (vecE s)) ≤
        paramD K * paramRho K := by nlinarith [mul_pos hdp hrp]
    linarith

theorem one_add_scoreB_bounds {K : ℕ} (hK : 2 ≤ K) (s : AxisSym) (z : Option AxisSym) :
    0 < 1 + ∑ a : Bool, coord2 a (vecE s) * scoreB K a z ∧
    1 + ∑ a : Bool, coord2 a (vecE s) * scoreB K a z ≤ 1 + 2 * paramD K := by
  have hdp := paramD_pos hK
  cases z with
  | none =>
    simp only [scoreB, mul_zero, Finset.sum_const_zero, add_zero]
    exact ⟨one_pos, by linarith⟩
  | some z =>
    have h1 : (channelB K hK s).pmf (some z) =
        (1 / 16 : ℝ) * (1 + ∑ a : Bool, coord2 a (vecE s) * scoreB K a (some z)) := by
      rw [channelB_eq_refV_mul_score, refV_pmf_some]
    have hpos : 0 < (channelB K hK s).pmf (some z) := erasedAxisLaw_pos _ _ (some z)
    have hdot : ∑ a : Bool, coord2 a (vecE s) * scoreB K a (some z) =
        2 * paramD K * dot2 (vecE z) (vecE s) := by
      rw [dot2_eq_sum_coord2]
      simp only [scoreB, Fintype.sum_bool]; ring
    have hle : |dot2 (vecE z) (vecE s)| ≤ 1 := dot2_vecE_le_norm z (vecE s) (vecE_normSq s).le
    constructor
    · linarith
    · rw [hdot]
      nlinarith [(abs_le.mp hle).2]

/-! ### 3. Hybrid product channels `V^{(r)}` and KL invariance under bijections -/

/-- KL divergence is invariant under bijections of the sample space. -/
theorem klDivergence_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (P Q : ProbDist α) (P' Q' : ProbDist β)
    (hP : ∀ a, P'.pmf (e a) = P.pmf a) (hQ : ∀ a, Q'.pmf (e a) = Q.pmf a) :
    klDivergence P' Q' = klDivergence P Q := by
  unfold klDivergence
  exact (Fintype.sum_equiv e _ _ fun a => by rw [hP a, hQ a]).symm

/-- Bool-indexed site output alphabet (`true ↦ E` for `A_t`, `false ↦ Option E` for `B`). -/
def SiteY : Bool → Type
  | true => AxisSym
  | false => Option AxisSym

instance instFintypeSiteY (b : Bool) : Fintype (SiteY b) := by
  cases b <;> unfold SiteY <;> infer_instance

/-- Output alphabet at site `j` for the `r`-th hybrid channel `V^{(r)}`. -/
abbrev HybridY (k r : ℕ) (j : Fin k) : Type := SiteY (decide (j.1 < r))

/-- Reference distribution at site `b : Bool`. -/
noncomputable def siteRef : (b : Bool) → ProbDist (SiteY b)
  | true => unifE
  | false => refV

/-- Channel transition at site `b : Bool`. -/
noncomputable def siteChan (K : ℕ) (hK : 2 ≤ K) (t : Bool) :
    (b : Bool) → AxisSym → ProbDist (SiteY b)
  | true, s => channelA K hK t s
  | false, s => channelB K hK s

/-- Score vector at site `b : Bool`. -/
noncomputable def siteScore (K : ℕ) (t : Bool) (a : Bool) : (b : Bool) → SiteY b → ℝ
  | true => scoreA K t a
  | false => scoreB K a

/-- Variance scale at site `b : Bool`. -/
noncomputable def siteSigma (K : ℕ) : Bool → ℝ
  | true => (paramD K) ^ 2 * (paramRho K) ^ 2 / 2
  | false => (paramD K) ^ 2 / 2

/-- Reference distribution at site `j` for `V^{(r)}`. -/
noncomputable abbrev hybridSiteRef (k r : ℕ) (j : Fin k) : ProbDist (HybridY k r j) :=
  siteRef (decide (j.1 < r))

/-- Channel transition at site `j` for `V^{(r)}`. -/
noncomputable abbrev hybridSiteChan (K : ℕ) (hK : 2 ≤ K) (k r : ℕ) (t : Fin k → Bool)
    (j : Fin k) (s : AxisSym) : ProbDist (HybridY k r j) :=
  siteChan K hK (t j) (decide (j.1 < r)) s

/-- Score vector at site `j` for `V^{(r)}`. -/
noncomputable abbrev hybridSiteScore (K : ℕ) (k r : ℕ) (t : Fin k → Bool)
    (j : Fin k) (a : Bool) : HybridY k r j → ℝ :=
  siteScore K (t j) a (decide (j.1 < r))

/-- Variance scale `σ_j` at site `j` for `V^{(r)}`. -/
noncomputable abbrev hybridSiteSigma (K : ℕ) (k r : ℕ) (j : Fin k) : ℝ :=
  siteSigma K (decide (j.1 < r))

theorem siteChan_eq_ref_mul_score {K : ℕ} (hK : 2 ≤ K) (t : Bool) (b : Bool)
    (s : AxisSym) (y : SiteY b) :
    (siteChan K hK t b s).pmf y =
      (siteRef b).pmf y * (1 + ∑ a : Bool, coord2 a (vecE s) * siteScore K t a b y) := by
  cases b
  · exact channelB_eq_refV_mul_score hK s y
  · exact channelA_eq_unifE_mul_score hK t s y

theorem hybridSiteChan_eq_ref_mul_score {K : ℕ} (hK : 2 ≤ K) (k r : ℕ) (t : Fin k → Bool)
    (j : Fin k) (s : AxisSym) (y : HybridY k r j) :
    (hybridSiteChan K hK k r t j s).pmf y =
      (hybridSiteRef k r j).pmf y *
        (1 + ∑ a : Bool, coord2 a (vecE s) * hybridSiteScore K k r t j a y) :=
  siteChan_eq_ref_mul_score hK (t j) (decide (j.1 < r)) s y

theorem siteScore_mean (K : ℕ) (t : Bool) (a : Bool) (b : Bool) :
    ∑ y : SiteY b, (siteRef b).pmf y * siteScore K t a b y = 0 := by
  cases b
  · exact scoreB_mean K a
  · exact scoreA_mean K t a

theorem hybridSiteScore_mean (K : ℕ) (k r : ℕ) (t : Fin k → Bool) (j : Fin k) (a : Bool) :
    ∑ y : HybridY k r j, (hybridSiteRef k r j).pmf y * hybridSiteScore K k r t j a y = 0 :=
  siteScore_mean K (t j) a (decide (j.1 < r))

theorem siteScore_cov (K : ℕ) (t : Bool) (a₁ a₂ : Bool) (b : Bool) :
    ∑ y : SiteY b, (siteRef b).pmf y * (siteScore K t a₁ b y * siteScore K t a₂ b y) =
      if a₁ = a₂ then siteSigma K b else 0 := by
  cases b
  · exact scoreB_cov K a₁ a₂
  · exact scoreA_cov K t a₁ a₂

theorem hybridSiteScore_cov (K : ℕ) (k r : ℕ) (t : Fin k → Bool) (j : Fin k) (a b : Bool) :
    ∑ y : HybridY k r j, (hybridSiteRef k r j).pmf y *
        (hybridSiteScore K k r t j a y * hybridSiteScore K k r t j b y) =
      if a = b then hybridSiteSigma K k r j else 0 :=
  siteScore_cov K (t j) a b (decide (j.1 < r))

theorem site_one_add_bounds {K : ℕ} (hK : 2 ≤ K) (t : Bool) (b : Bool)
    (s : AxisSym) (y : SiteY b) :
    0 < 1 + ∑ a : Bool, coord2 a (vecE s) * siteScore K t a b y ∧
    1 + ∑ a : Bool, coord2 a (vecE s) * siteScore K t a b y ≤ 1 + 2 * paramD K := by
  cases b
  · exact one_add_scoreB_bounds hK s y
  · exact one_add_scoreA_bounds hK t s y

theorem hybridSite_one_add_bounds {K : ℕ} (hK : 2 ≤ K) (k r : ℕ) (t : Fin k → Bool)
    (j : Fin k) (s : AxisSym) (y : HybridY k r j) :
    0 < 1 + ∑ a : Bool, coord2 a (vecE s) * hybridSiteScore K k r t j a y ∧
    1 + ∑ a : Bool, coord2 a (vecE s) * hybridSiteScore K k r t j a y ≤ 1 + 2 * paramD K :=
  site_one_add_bounds hK (t j) (decide (j.1 < r)) s y

/-- Product reference law `ν^{(r)}` for `V^{(r)}`. -/
noncomputable def hybridRef (k r : ℕ) : ProbDist (∀ j : Fin k, HybridY k r j) where
  pmf := fun y => ∏ j : Fin k, (hybridSiteRef k r j).pmf (y j)
  nonneg := fun y => Finset.prod_nonneg fun j _ => (hybridSiteRef k r j).nonneg (y j)
  sum_one := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun j _ => (hybridSiteRef k r j).sum_one

/-- Output law `P V^{(r)}` for `V^{(r)}`. -/
noncomputable def hybridOut (K : ℕ) (hK : 2 ≤ K) (k r : ℕ) (t : Fin k → Bool)
    (P : ProbDist (Fin k → AxisSym)) : ProbDist (∀ j : Fin k, HybridY k r j) where
  pmf := fun y => ∑ s : Fin k → AxisSym, P.pmf s *
    ∏ j : Fin k, (hybridSiteChan K hK k r t j (s j)).pmf (y j)
  nonneg := fun y => Finset.sum_nonneg fun s _ =>
    mul_nonneg (P.nonneg s) (Finset.prod_nonneg fun j _ =>
      (hybridSiteChan K hK k r t j (s j)).nonneg (y j))
  sum_one := by
    rw [Finset.sum_comm]
    have hinner (s : Fin k → AxisSym) :
        ∑ y : (∀ j : Fin k, HybridY k r j),
          P.pmf s * ∏ j : Fin k, (hybridSiteChan K hK k r t j (s j)).pmf (y j) = P.pmf s := by
      rw [← Finset.mul_sum, ← Fintype.prod_sum,
        Finset.prod_eq_one fun j _ => (hybridSiteChan K hK k r t j (s j)).sum_one, mul_one]
    simp_rw [hinner, P.sum_one]

private theorem cast_cast_eq {α β : Type} (h₁ : α = β) (h₂ : β = α) (x : α) :
    cast h₂ (cast h₁ x) = x := by subst h₁; rfl

private theorem siteRef_pmf_cast {b₁ b₂ : Bool} (h : b₁ = b₂) (y : SiteY b₁) :
    (siteRef b₂).pmf (cast (congrArg SiteY h) y) = (siteRef b₁).pmf y := by
  subst h; rfl

private theorem siteChan_pmf_cast {K : ℕ} (hK : 2 ≤ K) (t : Bool) {b₁ b₂ : Bool}
    (h : b₁ = b₂) (s : AxisSym) (y : SiteY b₁) :
    (siteChan K hK t b₂ s).pmf (cast (congrArg SiteY h) y) = (siteChan K hK t b₁ s).pmf y := by
  subst h; rfl

theorem kl_hybrid_zero {K : ℕ} (hK : 2 ≤ K) (k : ℕ) (t : Fin k → Bool)
    (P : ProbDist (Fin k → AxisSym)) :
    klDivergence (hybridOut K hK k 0 t P) (hybridRef k 0) =
      klDivergence (pushBPow K hK k P) (refVPow k) := by
  have hdec (j : Fin k) : false = decide (j.1 < 0) := by simp
  let e : (Fin k → Option AxisSym) ≃ (∀ j : Fin k, HybridY k 0 j) :=
    Equiv.piCongrRight fun j => Equiv.cast (congrArg SiteY (hdec j))
  refine klDivergence_equiv e (pushBPow K hK k P) (refVPow k) _ _ ?_ ?_
  · intro z
    simp only [hybridOut, pushBPow, DMC.joint, ProbDist.snd, channelBPow]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
  · intro z
    simp only [hybridRef, refVPow]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact siteRef_pmf_cast (hdec j) (z j)

theorem kl_hybrid_full {K : ℕ} (hK : 2 ≤ K) (k : ℕ) (t : Fin k → Bool)
    (P : ProbDist (Fin k → AxisSym)) :
    klDivergence (hybridOut K hK k k t P) (hybridRef k k) =
      klDivergence (pushAPow K hK k t P) (unifEPow k) := by
  have hdec (j : Fin k) : true = decide (j.1 < k) := (decide_eq_true j.isLt).symm
  let e : (Fin k → AxisSym) ≃ (∀ j : Fin k, HybridY k k j) :=
    Equiv.piCongrRight fun j => Equiv.cast (congrArg SiteY (hdec j))
  refine klDivergence_equiv e (pushAPow K hK k t P) (unifEPow k) _ _ ?_ ?_
  · intro y
    simp only [hybridOut, pushAPow, DMC.joint, ProbDist.snd, channelAPow]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1; refine Finset.prod_congr rfl fun j _ => ?_
    exact siteChan_pmf_cast hK (t j) (hdec j) (s j) (y j)
  · intro y
    simp only [hybridRef, unifEPow]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact siteRef_pmf_cast (hdec j) (y j)

/-! ### 4. Single-site step via `hybridReplacement_moment_gap` and Lemma 2 -/

/-- Single-site hybrid replacement step `i : Fin k`:
    `(D(P V^{(i)} ‖ ν^{(i)}) - D(P V^{(i+1)} ‖ ν^{(i+1)})) * ln 2 ≥
      (θ² / (2 (1 + 2d)^{k-1})) ∑_{J ∋ i} w_J ρ^{2(|J| - 1)}`. -/
theorem hybrid_step_lower_bound {K : ℕ} (hK : 2 ≤ K) {k : ℕ} (t : Fin k → Bool)
    (P : ProbDist (Fin k → AxisSym)) (i : Fin k) :
    (paramD K) ^ 2 / (2 * (1 + 2 * paramD K) ^ (k - 1)) *
      ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin k) => i ∈ J),
        momentEnergy K P J * ((paramRho K) ^ 2) ^ (J.card - 1) ≤
      (klDivergence (hybridOut K hK k i.1 t P) (hybridRef k i.1) -
       klDivergence (hybridOut K hK k (i.1 + 1) t P) (hybridRef k (i.1 + 1))) * Real.log 2 := by
  -- Set up the observed sites ι = { j : Fin k // j ≠ i }.
  let ι := { j : Fin k // j ≠ i }
  let Y : ι → Type := fun j => HybridY k i.1 j.1
  let sFeat : ι → Bool → (Fin k → AxisSym) → ℝ := fun j a x => coord2 a (vecE (x j.1))
  let qSite : ∀ j : ι, Y j → ℝ := fun j y => (hybridSiteRef k i.1 j.1).pmf y
  let hSite : ∀ j : ι, Bool → Y j → ℝ := fun j a y => hybridSiteScore K k i.1 t j.1 a y
  let σSite : ι → ℝ := fun j => hybridSiteSigma K k i.1 j.1
  let Q_obs : ProbDist (∀ j : ι, Y j) :=
    { pmf := fun o => ∏ j : ι, qSite j (o j)
      nonneg := fun o => Finset.prod_nonneg fun j _ => (hybridSiteRef k i.1 j.1).nonneg (o j)
      sum_one := by
        rw [← Fintype.prod_sum]
        exact Finset.prod_eq_one fun j _ => (hybridSiteRef k i.1 j.1).sum_one }
  let f := productDensity P.pmf sFeat hSite
  have hf_bounds : ∀ o : (∀ j : ι, Y j), 0 < f o ∧ f o ≤ (1 + 2 * paramD K) ^ (k - 1) := by
    intro o
    have hcard_ι : Fintype.card ι = k - 1 := by
      simp [ι, Fintype.card_subtype_compl]
    have hprod_bounds (x : Fin k → AxisSym) :
        0 < ∏ j : ι, (1 + ∑ a : Bool, sFeat j a x * hSite j a (o j)) ∧
        ∏ j : ι, (1 + ∑ a : Bool, sFeat j a x * hSite j a (o j)) ≤ (1 + 2 * paramD K) ^ (k - 1) := by
      constructor
      · exact Finset.prod_pos fun j _ => (hybridSite_one_add_bounds hK k i.1 t j.1 (x j.1) (o j)).1
      · calc ∏ j : ι, (1 + ∑ a : Bool, sFeat j a x * hSite j a (o j))
            ≤ ∏ _j : ι, (1 + 2 * paramD K) := by
              refine Finset.prod_le_prod₀ ?_ ?_
              · exact fun j _ => (hybridSite_one_add_bounds hK k i.1 t j.1 (x j.1) (o j)).1.le
              · exact fun j _ => (hybridSite_one_add_bounds hK k i.1 t j.1 (x j.1) (o j)).2
          _ = (1 + 2 * paramD K) ^ (k - 1) := by
              rw [Finset.prod_const, Finset.card_univ, hcard_ι]
    unfold f productDensity
    constructor
    · have hex : ∃ x, 0 < P.pmf x := by
        by_contra hall
        push Not at hall
        have : ∑ x, P.pmf x ≤ 0 := Finset.sum_nonpos fun x _ => hall x
        linarith [P.sum_one]
      obtain ⟨x₀, hx₀⟩ := hex
      calc 0 < P.pmf x₀ * ∏ j : ι, (1 + ∑ a : Bool, sFeat j a x₀ * hSite j a (o j)) :=
            mul_pos hx₀ (hprod_bounds x₀).1
        _ ≤ ∑ x, P.pmf x * ∏ j : ι, (1 + ∑ a : Bool, sFeat j a x * hSite j a (o j)) :=
            Finset.single_le_sum
              (fun x _ => mul_nonneg (P.nonneg x) (hprod_bounds x).1.le) (Finset.mem_univ x₀)
    · calc ∑ x, P.pmf x * ∏ j : ι, (1 + ∑ a : Bool, sFeat j a x * hSite j a (o j))
          ≤ ∑ x, P.pmf x * (1 + 2 * paramD K) ^ (k - 1) :=
            Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left (hprod_bounds x).2 (P.nonneg x)
        _ = (1 + 2 * paramD K) ^ (k - 1) := by rw [← Finset.sum_mul, P.sum_one, one_mul]
  let P_obs : ProbDist (∀ j : ι, Y j) :=
    { pmf := fun o => Q_obs.pmf o * f o
      nonneg := fun o => mul_nonneg (Q_obs.nonneg o) (hf_bounds o).1.le
      sum_one := by
        have hpmf (o : ∀ j : ι, Y j) :
            Q_obs.pmf o * f o = ∑ x : Fin k → AxisSym, P.pmf x *
              ∏ j : ι, (hybridSiteChan K hK k i.1 t j.1 (x j.1)).pmf (o j) := by
          simp only [Q_obs, f, productDensity, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [mul_left_comm, ← Finset.prod_mul_distrib]
          congr 1; refine Finset.prod_congr rfl fun j _ => ?_
          exact (hybridSiteChan_eq_ref_mul_score hK k i.1 t j.1 (x j.1) (o j)).symm
        simp_rw [hpmf]
        rw [Finset.sum_comm]
        have hinner (x : Fin k → AxisSym) :
            ∑ o : (∀ j : ι, Y j), P.pmf x *
              ∏ j : ι, (hybridSiteChan K hK k i.1 t j.1 (x j.1)).pmf (o j) = P.pmf x := by
          rw [← Finset.mul_sum, ← Fintype.prod_sum,
            Finset.prod_eq_one fun j _ => (hybridSiteChan K hK k i.1 t j.1 (x j.1)).sum_one, mul_one]
        simp_rw [hinner, P.sum_one] }
  -- Posterior mean at site i given observation o.
  let g₁ : (Fin k → AxisSym) → ℝ := fun x => (vecE (x i)).1
  let g₂ : (Fin k → AxisSym) → ℝ := fun x => (vecE (x i)).2
  let m₁ (o : ∀ j : ι, Y j) : ℝ := productDensity (fun x => P.pmf x * g₁ x) sFeat hSite o / f o
  let m₂ (o : ∀ j : ι, Y j) : ℝ := productDensity (fun x => P.pmf x * g₂ x) sFeat hSite o / f o
  have hm_l1 (o : ∀ j : ι, Y j) : |m₁ o| + |m₂ o| ≤ 1 := by
    have hfo := (hf_bounds o).1
    have hpos_w (x : Fin k → AxisSym) :
        0 ≤ P.pmf x * ∏ j : ι, (1 + ∑ a : Bool, sFeat j a x * hSite j a (o j)) :=
      mul_nonneg (P.nonneg x)
        (Finset.prod_nonneg fun j _ => (hybridSite_one_add_bounds hK k i.1 t j.1 (x j.1) (o j)).1.le)
    have hnum1 : |productDensity (fun x => P.pmf x * g₁ x) sFeat hSite o| ≤
        ∑ x, (P.pmf x * ∏ j : ι, (1 + ∑ a : Bool, sFeat j a x * hSite j a (o j))) * |g₁ x| := by
      unfold productDensity
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [show P.pmf x * g₁ x * ∏ j : ι, (1 + ∑ a : Bool, sFeat j a x * hSite j a (o j)) =
          (P.pmf x * ∏ j : ι, (1 + ∑ a : Bool, sFeat j a x * hSite j a (o j))) * g₁ x by ring,
          abs_mul, abs_of_nonneg (hpos_w x)]
    have hnum2 : |productDensity (fun x => P.pmf x * g₂ x) sFeat hSite o| ≤
        ∑ x, (P.pmf x * ∏ j : ι, (1 + ∑ a : Bool, sFeat j a x * hSite j a (o j))) * |g₂ x| := by
      unfold productDensity
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [show P.pmf x * g₂ x * ∏ j : ι, (1 + ∑ a : Bool, sFeat j a x * hSite j a (o j)) =
          (P.pmf x * ∏ j : ι, (1 + ∑ a : Bool, sFeat j a x * hSite j a (o j))) * g₂ x by ring,
          abs_mul, abs_of_nonneg (hpos_w x)]
    have hsum_le : |productDensity (fun x => P.pmf x * g₁ x) sFeat hSite o| +
        |productDensity (fun x => P.pmf x * g₂ x) sFeat hSite o| ≤ f o := by
      calc _ ≤ ∑ x, (P.pmf x * ∏ j : ι, (1 + ∑ a : Bool, sFeat j a x * hSite j a (o j))) *
              (|g₁ x| + |g₂ x|) := by
            have := add_le_add hnum1 hnum2
            refine this.trans (le_of_eq ?_)
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun x _ => by ring
        _ = f o := by
            unfold f productDensity
            refine Finset.sum_congr rfl fun x _ => by
              have hl1 : |g₁ x| + |g₂ x| = 1 := vecE_l1 (x i)
              rw [hl1, mul_one]
    dsimp only [m₁, m₂]
    rw [abs_div, abs_div, abs_of_pos hfo, ← add_div, div_le_one hfo]
    exact hsum_le
  have hm_norm (o : ∀ j : ι, Y j) : normSq2 (m₁ o, m₂ o) ≤ 1 := by
    have h := hm_l1 o
    unfold normSq2
    nlinarith [sq_abs (m₁ o), sq_abs (m₂ o), abs_nonneg (m₁ o), abs_nonneg (m₂ o)]
  let uOff (o : ∀ j : ι, Y j) : ℝ := paramD K * paramRho K * (rot2 (rotAngle K (t i)) (m₁ o, m₂ o)).1
  let vOff (o : ∀ j : ι, Y j) : ℝ := paramD K * paramRho K * (rot2 (rotAngle K (t i)) (m₁ o, m₂ o)).2
  have hrot_norm (o : ∀ j : ι, Y j) : normSq2 (rot2 (rotAngle K (t i)) (m₁ o, m₂ o)) ≤ 1 := by
    rw [rot2_normSq]; exact hm_norm o
  have hu : ∀ o, |uOff o| < 1 := fun o =>
    abs_d_rho_mul_lt_one hK (abs_fst_le_one_of_normSq2_le_one (hrot_norm o))
  have hv : ∀ o, |vOff o| < 1 := fun o =>
    abs_d_rho_mul_lt_one hK (abs_snd_le_one_of_normSq2_le_one (hrot_norm o))
  have hu2 : ∀ o, uOff o ^ 2 ≤ 1 / 2 := fun o => by
    have hd2 := paramD_sq_le_half hK
    have hr2 : (paramRho K) ^ 2 ≤ 1 := by rw [paramRho_sq hK]; linarith [sq_nonneg (paramD K)]
    have hc2 : (rot2 (rotAngle K (t i)) (m₁ o, m₂ o)).1 ^ 2 ≤ 1 := by
      have h := hrot_norm o; unfold normSq2 at h; linarith [sq_nonneg (rot2 (rotAngle K (t i)) (m₁ o, m₂ o)).2]
    have h1 : (paramD K * paramRho K) ^ 2 ≤ 1 / 2 := by
      have : (paramD K * paramRho K) ^ 2 = (paramD K) ^ 2 * (paramRho K) ^ 2 := by ring
      nlinarith [sq_nonneg (paramD K), sq_nonneg (paramRho K)]
    have h2 : uOff o ^ 2 = (paramD K * paramRho K) ^ 2 * (rot2 (rotAngle K (t i)) (m₁ o, m₂ o)).1 ^ 2 := by
      dsimp [uOff]; ring
    nlinarith [sq_nonneg (paramD K * paramRho K), sq_nonneg (rot2 (rotAngle K (t i)) (m₁ o, m₂ o)).1]
  have hv2 : ∀ o, vOff o ^ 2 ≤ 1 / 2 := fun o => by
    have hd2 := paramD_sq_le_half hK
    have hr2 : (paramRho K) ^ 2 ≤ 1 := by rw [paramRho_sq hK]; linarith [sq_nonneg (paramD K)]
    have hc2 : (rot2 (rotAngle K (t i)) (m₁ o, m₂ o)).2 ^ 2 ≤ 1 := by
      have h := hrot_norm o; unfold normSq2 at h; linarith [sq_nonneg (rot2 (rotAngle K (t i)) (m₁ o, m₂ o)).1]
    have h1 : (paramD K * paramRho K) ^ 2 ≤ 1 / 2 := by
      have : (paramD K * paramRho K) ^ 2 = (paramD K) ^ 2 * (paramRho K) ^ 2 := by ring
      nlinarith [sq_nonneg (paramD K), sq_nonneg (paramRho K)]
    have h2 : vOff o ^ 2 = (paramD K * paramRho K) ^ 2 * (rot2 (rotAngle K (t i)) (m₁ o, m₂ o)).2 ^ 2 := by
      dsimp [vOff]; ring
    nlinarith [sq_nonneg (paramD K * paramRho K), sq_nonneg (rot2 (rotAngle K (t i)) (m₁ o, m₂ o)).2]
  have hρ : (paramRho K) ^ 2 ≤ 1 := by rw [paramRho_sq hK]; linarith [sq_nonneg (paramD K)]
  have hx_off : ∀ o, |2 * paramD K * productDensity (fun x => P.pmf x * g₁ x) sFeat hSite o / f o| < 1 := fun o => by
    rw [mul_div_assoc]
    exact abs_two_d_mul_lt_one hK (by linarith [hm_l1 o, abs_nonneg (m₂ o)])
  have hy_off : ∀ o, |2 * paramD K * productDensity (fun x => P.pmf x * g₂ x) sFeat hSite o / f o| < 1 := fun o => by
    rw [mul_div_assoc]
    exact abs_two_d_mul_lt_one hK (by linarith [hm_l1 o, abs_nonneg (m₁ o)])
  have hrot_eq : ∀ o, uOff o ^ 2 + vOff o ^ 2 = (paramRho K) ^ 2 *
      ((2 * paramD K * productDensity (fun x => P.pmf x * g₁ x) sFeat hSite o / f o) ^ 2 +
       (2 * paramD K * productDensity (fun x => P.pmf x * g₂ x) sFeat hSite o / f o) ^ 2) / 4 := fun o => by
    have hns : (rot2 (rotAngle K (t i)) (m₁ o, m₂ o)).1 ^ 2 +
        (rot2 (rotAngle K (t i)) (m₁ o, m₂ o)).2 ^ 2 = m₁ o ^ 2 + m₂ o ^ 2 :=
      rot2_normSq (rotAngle K (t i)) (m₁ o, m₂ o)
    dsimp only [uOff, vOff]
    have h1 : 2 * paramD K * productDensity (fun x => P.pmf x * g₁ x) sFeat hSite o / f o =
        2 * paramD K * m₁ o := by dsimp [m₁]; ring
    have h2 : 2 * paramD K * productDensity (fun x => P.pmf x * g₂ x) sFeat hSite o / f o =
        2 * paramD K * m₂ o := by dsimp [m₂]; ring
    rw [h1, h2]
    have hlhs : (paramD K * paramRho K * (rot2 (rotAngle K (t i)) (m₁ o, m₂ o)).1) ^ 2 +
        (paramD K * paramRho K * (rot2 (rotAngle K (t i)) (m₁ o, m₂ o)).2) ^ 2 =
        (paramD K) ^ 2 * (paramRho K) ^ 2 *
          ((rot2 (rotAngle K (t i)) (m₁ o, m₂ o)).1 ^ 2 + (rot2 (rotAngle K (t i)) (m₁ o, m₂ o)).2 ^ 2) := by ring
    rw [hlhs, hns]; ring
  -- Apply hybridReplacement_moment_gap!
  have hgap := hybridReplacement_moment_gap P.pmf sFeat P_obs Q_obs qSite hSite σSite
    (fun j => (hybridSiteRef k i.1 j.1).sum_one)
    (fun j a => hybridSiteScore_mean K k i.1 t j.1 a)
    (fun j a b => hybridSiteScore_cov K k i.1 t j.1 a b)
    (fun j y => (hybridSiteRef k i.1 j.1).nonneg y)
    (fun o => rfl)
    g₁ g₂ uOff vOff ((1 + 2 * paramD K) ^ (k - 1)) (paramD K) (paramRho K)
    hu hv hu2 hv2 hρ
    (fun o => rfl)
    (fun o => (hf_bounds o).1)
    (fun o => (hf_bounds o).2)
    hx_off hy_off hrot_eq
  -- Identify the two KL divergences with hybridOut/hybridRef at r = i.1 and r = i.1 + 1.
  have hkl_B : klDivergence
      (FSC.jointLaw P_obs (fun o => erasedAxisLaw
        (2 * paramD K * productDensity (fun x => P.pmf x * g₁ x) sFeat hSite o / f o)
        (2 * paramD K * productDensity (fun x => P.pmf x * g₂ x) sFeat hSite o / f o)
        (hx_off o) (hy_off o)))
      (FSC.jointLaw Q_obs (fun _ => erasedAxisLaw 0 0 (by norm_num) (by norm_num))) =
      klDivergence (hybridOut K hK k i.1 t P) (hybridRef k i.1) := by
    have hdec_i : false = decide (i.1 < i.1) := by simp
    let e : ((∀ j : ι, Y j) × Option AxisSym) ≃ (∀ j : Fin k, HybridY k i.1 j) :=
      { toFun := fun p j =>
          if h : j = i then
            cast (by subst h; exact congrArg SiteY hdec_i) p.2
          else p.1 ⟨j, h⟩
        invFun := fun y =>
          (fun j => y j.1, cast (congrArg SiteY hdec_i.symm) (y i))
        left_inv := fun ⟨o, z⟩ => by
          apply Prod.ext
          · funext ⟨j, hj⟩; simp [hj]
          · dsimp only; rw [dite_eq_left rfl]; exact cast_cast_eq _ _ _
        right_inv := fun y => by
          funext j
          by_cases h : j = i
          · subst h; dsimp only; rw [dite_eq_left rfl]; exact cast_cast_eq _ _ _
          · simp [h] }
    symm
    refine klDivergence_equiv e _ _ (hybridOut K hK k i.1 t P) (hybridRef k i.1) ?_ ?_
    · intro ⟨o, z⟩
      simp only [FSC.jointLaw, hybridOut]
      have hprod_split (x : Fin k → AxisSym) :
          (∏ j : Fin k, (hybridSiteChan K hK k i.1 t j (x j)).pmf (e (o, z) j)) =
          (channelB K hK (x i)).pmf z *
            ∏ j : ι, (hybridSiteChan K hK k i.1 t j.1 (x j.1)).pmf (o j) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        congr 1
        · simp only [e, Equiv.coe_fn_mk, ↓reduceDIte]
          exact siteChan_pmf_cast hK (t i) hdec_i (x i) z
        · refine Finset.prod_bij (fun j hj => (⟨j, Finset.ne_of_mem_erase hj⟩ : ι))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congr_arg Subtype.val h)
            (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
            (fun j hj => by simp [e, Finset.ne_of_mem_erase hj])
      simp_rw [hprod_split]
      have hobs_prod (x : Fin k → AxisSym) :
          ∏ j : ι, (hybridSiteChan K hK k i.1 t j.1 (x j.1)).pmf (o j) =
          Q_obs.pmf o * ∏ j : ι, (1 + ∑ a : Bool, sFeat j a x * hSite j a (o j)) := by
        simp only [Q_obs, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ =>
          hybridSiteChan_eq_ref_mul_score hK k i.1 t j.1 (x j.1) (o j)
      simp_rw [hobs_prod]
      cases z with
      | none =>
        simp only [channelB_pmf_none, erasedAxisLaw, P_obs, f, productDensity,
          Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => by ring
      | some z =>
        change ∑ x, P.pmf x * ((channelB K hK (x i)).pmf (some z) *
            (Q_obs.pmf o * ∏ j : ι, (1 + ∑ a : Bool, sFeat j a x * hSite j a (o j)))) =
          Q_obs.pmf o * f o * ((axisLaw _ _ _ _).pmf z / 4)
        have h1 : 2 * paramD K * productDensity (fun x => P.pmf x * g₁ x) sFeat hSite o / f o =
            2 * paramD K * m₁ o := by dsimp [m₁]; ring
        have h2 : 2 * paramD K * productDensity (fun x => P.pmf x * g₂ x) sFeat hSite o / f o =
            2 * paramD K * m₂ o := by dsimp [m₂]; ring
        have hax : (axisLaw
            (2 * paramD K * productDensity (fun x => P.pmf x * g₁ x) sFeat hSite o / f o)
            (2 * paramD K * productDensity (fun x => P.pmf x * g₂ x) sFeat hSite o / f o)
            (hx_off o) (hy_off o)).pmf z =
            (1 + 2 * paramD K * dot2 (vecE z) (m₁ o, m₂ o)) / 4 := by
          simpa only [h1, h2] using axisLaw_pmf_eq_dot (a := 2 * paramD K) (m := (m₁ o, m₂ o))
            (by rw [← h1]; exact hx_off o) (by rw [← h2]; exact hy_off o) z
        rw [hax]
        simp_rw [channelB_pmf_some]
        have hfo_ne : f o ≠ 0 := (hf_bounds o).1.ne'
        have hdot_expand : f o * (1 + 2 * paramD K * dot2 (vecE z) (m₁ o, m₂ o)) =
            ∑ x, P.pmf x * (1 + 2 * paramD K * dot2 (vecE z) (vecE (x i))) *
              ∏ j : ι, (1 + ∑ a : Bool, sFeat j a x * hSite j a (o j)) := by
          dsimp only [m₁, m₂, dot2]
          calc f o * (1 + 2 * paramD K * ((vecE z).1 * (productDensity (fun x => P.pmf x * g₁ x) sFeat hSite o / f o) +
                  (vecE z).2 * (productDensity (fun x => P.pmf x * g₂ x) sFeat hSite o / f o)))
              = f o + 2 * paramD K * ((vecE z).1 * productDensity (fun x => P.pmf x * g₁ x) sFeat hSite o +
                  (vecE z).2 * productDensity (fun x => P.pmf x * g₂ x) sFeat hSite o) := by
                field_simp
            _ = _ := by
                unfold f productDensity
                simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun x _ => by dsimp [g₁, g₂]; ring
        calc ∑ x, P.pmf x * ((1 + 2 * paramD K * dot2 (vecE z) (vecE (x i))) / 16 *
                (Q_obs.pmf o * ∏ j : ι, (1 + ∑ a : Bool, sFeat j a x * hSite j a (o j))))
            = Q_obs.pmf o * (∑ x, P.pmf x * (1 + 2 * paramD K * dot2 (vecE z) (vecE (x i))) *
                ∏ j : ι, (1 + ∑ a : Bool, sFeat j a x * hSite j a (o j))) / 16 := by
              rw [Finset.mul_sum, Finset.sum_div]
              refine Finset.sum_congr rfl fun x _ => by ring
          _ = Q_obs.pmf o * (f o * (1 + 2 * paramD K * dot2 (vecE z) (m₁ o, m₂ o))) / 16 := by
              rw [← hdot_expand]
          _ = Q_obs.pmf o * f o * ((1 + 2 * paramD K * dot2 (vecE z) (m₁ o, m₂ o)) / 4 / 4) := by ring
    · intro ⟨o, z⟩
      simp only [FSC.jointLaw, hybridRef]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have h1 : (hybridSiteRef k i.1 i).pmf (e (o, z) i) =
          (erasedAxisLaw 0 0 (by norm_num) (by norm_num)).pmf z := by
        simp only [e, Equiv.coe_fn_mk, ↓reduceDIte]
        exact siteRef_pmf_cast hdec_i z
      have h2 : (∏ j ∈ Finset.univ.erase i, (hybridSiteRef k i.1 j).pmf (e (o, z) j)) = Q_obs.pmf o := by
        refine Finset.prod_bij (fun j hj => (⟨j, Finset.ne_of_mem_erase hj⟩ : ι))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congr_arg Subtype.val h)
          (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
          (fun j hj => by simp [e, Finset.ne_of_mem_erase hj, qSite])
      rw [h1, h2, mul_comm]
  have hkl_A : klDivergence
      (FSC.jointLaw P_obs (fun o => axisLaw (uOff o) (vOff o) (hu o) (hv o)))
      (FSC.jointLaw Q_obs (fun _ => axisLaw 0 0 (by norm_num) (by norm_num))) =
      klDivergence (hybridOut K hK k (i.1 + 1) t P) (hybridRef k (i.1 + 1)) := by
    have hdec_i : true = decide (i.1 < i.1 + 1) := by simp
    have hdec_ne : ∀ j : ι, decide (j.1.1 < i.1) = decide (j.1.1 < i.1 + 1) := fun j => by
      have hne : j.1.1 ≠ i.1 := fun h => j.2 (Fin.ext h)
      simp only [decide_eq_decide]; omega
    let e : ((∀ j : ι, Y j) × AxisSym) ≃ (∀ j : Fin k, HybridY k (i.1 + 1) j) :=
      { toFun := fun p j =>
          if h : j = i then
            cast (by subst h; exact congrArg SiteY hdec_i) p.2
          else cast (congrArg SiteY (hdec_ne ⟨j, h⟩)) (p.1 ⟨j, h⟩)
        invFun := fun y =>
          (fun j => cast (congrArg SiteY (hdec_ne j).symm) (y j.1),
           cast (congrArg SiteY hdec_i.symm) (y i))
        left_inv := fun ⟨o, y⟩ => by
          apply Prod.ext
          · funext ⟨j, hj⟩; dsimp only; rw [dite_eq_right hj]; exact cast_cast_eq _ _ _
          · dsimp only; rw [dite_eq_left rfl]; exact cast_cast_eq _ _ _
        right_inv := fun y => by
          funext j
          by_cases h : j = i
          · subst h; dsimp only; rw [dite_eq_left rfl]; exact cast_cast_eq _ _ _
          · dsimp only; rw [dite_eq_right h]; exact cast_cast_eq _ _ _ }
    symm
    refine klDivergence_equiv e _ _ (hybridOut K hK k (i.1 + 1) t P) (hybridRef k (i.1 + 1)) ?_ ?_
    · intro ⟨o, y⟩
      simp only [FSC.jointLaw, hybridOut]
      have hprod_split (x : Fin k → AxisSym) :
          (∏ j : Fin k, (hybridSiteChan K hK k (i.1 + 1) t j (x j)).pmf (e (o, y) j)) =
          (channelA K hK (t i) (x i)).pmf y *
            ∏ j : ι, (hybridSiteChan K hK k i.1 t j.1 (x j.1)).pmf (o j) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        congr 1
        · simp only [e, Equiv.coe_fn_mk, ↓reduceDIte]
          exact siteChan_pmf_cast hK (t i) hdec_i (x i) y
        · refine Finset.prod_bij (fun j hj => (⟨j, Finset.ne_of_mem_erase hj⟩ : ι))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congr_arg Subtype.val h)
            (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
            (fun j hj => by
              have hne : j ≠ i := Finset.ne_of_mem_erase hj
              simp only [e, Equiv.coe_fn_mk, dite_eq_right hne]
              exact siteChan_pmf_cast hK (t j) (hdec_ne ⟨j, hne⟩) (x j) (o ⟨j, hne⟩))
      simp_rw [hprod_split]
      have hobs_prod (x : Fin k → AxisSym) :
          ∏ j : ι, (hybridSiteChan K hK k i.1 t j.1 (x j.1)).pmf (o j) =
          Q_obs.pmf o * ∏ j : ι, (1 + ∑ a : Bool, sFeat j a x * hSite j a (o j)) := by
        simp only [Q_obs, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ =>
          hybridSiteChan_eq_ref_mul_score hK k i.1 t j.1 (x j.1) (o j)
      simp_rw [hobs_prod, channelA_pmf]
      have hax : (axisLaw (uOff o) (vOff o) (hu o) (hv o)).pmf y =
          (1 + paramD K * paramRho K * dot2 (vecE y) (rot2 (rotAngle K (t i)) (m₁ o, m₂ o))) / 4 :=
        axisLaw_pmf_eq_dot (a := paramD K * paramRho K)
          (m := rot2 (rotAngle K (t i)) (m₁ o, m₂ o)) (hu o) (hv o) y
      rw [hax]
      have hfo_ne : f o ≠ 0 := (hf_bounds o).1.ne'
      have hdot_expand : f o * (1 + paramD K * paramRho K *
            dot2 (vecE y) (rot2 (rotAngle K (t i)) (m₁ o, m₂ o))) =
          ∑ x, P.pmf x * (1 + paramD K * paramRho K *
            dot2 (vecE y) (rot2 (rotAngle K (t i)) (vecE (x i)))) *
            ∏ j : ι, (1 + ∑ a : Bool, sFeat j a x * hSite j a (o j)) := by
        rw [dot2_rot2_adj]
        simp_rw [dot2_rot2_adj (rotAngle K (t i)) (vecE y)]
        dsimp only [m₁, m₂, dot2]
        let r := rot2 (-rotAngle K (t i)) (vecE y)
        calc f o * (1 + paramD K * paramRho K *
                (r.1 * (productDensity (fun x => P.pmf x * g₁ x) sFeat hSite o / f o) +
                 r.2 * (productDensity (fun x => P.pmf x * g₂ x) sFeat hSite o / f o)))
            = f o + paramD K * paramRho K *
                (r.1 * productDensity (fun x => P.pmf x * g₁ x) sFeat hSite o +
                 r.2 * productDensity (fun x => P.pmf x * g₂ x) sFeat hSite o) := by
              field_simp
          _ = _ := by
              unfold f productDensity
              simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x _ => by dsimp [g₁, g₂]; ring
      change ∑ x, P.pmf x * ((1 + paramD K * paramRho K *
            dot2 (vecE y) (rot2 (rotAngle K (t i)) (vecE (x i)))) / 4 *
            (Q_obs.pmf o * ∏ j : ι, (1 + ∑ a : Bool, sFeat j a x * hSite j a (o j)))) =
          Q_obs.pmf o * f o * ((1 + paramD K * paramRho K *
            dot2 (vecE y) (rot2 (rotAngle K (t i)) (m₁ o, m₂ o))) / 4)
      calc _ = Q_obs.pmf o * (∑ x, P.pmf x * (1 + paramD K * paramRho K *
              dot2 (vecE y) (rot2 (rotAngle K (t i)) (vecE (x i)))) *
              ∏ j : ι, (1 + ∑ a : Bool, sFeat j a x * hSite j a (o j))) / 4 := by
            rw [Finset.mul_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun x _ => by ring
        _ = Q_obs.pmf o * (f o * (1 + paramD K * paramRho K *
              dot2 (vecE y) (rot2 (rotAngle K (t i)) (m₁ o, m₂ o)))) / 4 := by
            rw [← hdot_expand]
        _ = _ := by ring
    · intro ⟨o, y⟩
      simp only [FSC.jointLaw, hybridRef]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have h1 : (hybridSiteRef k (i.1 + 1) i).pmf (e (o, y) i) =
          (axisLaw 0 0 (by norm_num) (by norm_num)).pmf y := by
        simp only [e, Equiv.coe_fn_mk, ↓reduceDIte]
        exact siteRef_pmf_cast hdec_i y
      have h2 : (∏ j ∈ Finset.univ.erase i, (hybridSiteRef k (i.1 + 1) j).pmf (e (o, y) j)) =
          Q_obs.pmf o := by
        refine Finset.prod_bij (fun j hj => (⟨j, Finset.ne_of_mem_erase hj⟩ : ι))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congr_arg Subtype.val h)
          (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
          (fun j hj => by
            have hne : j ≠ i := Finset.ne_of_mem_erase hj
            simp only [e, Equiv.coe_fn_mk, dite_eq_right hne]
            exact siteRef_pmf_cast (hdec_ne ⟨j, hne⟩) (o ⟨j, hne⟩))
      rw [h1, h2, mul_comm]
  rw [hkl_B, hkl_A] at hgap
  -- Now lower bound the LHS of hgap by the momentEnergy sum!
  refine le_trans ?_ hgap
  have h1mρ : 1 - (paramRho K) ^ 2 = (paramD K) ^ 2 := by rw [paramRho_sq hK]; ring
  rw [h1mρ]
  have hCpos : 0 < (1 + 2 * paramD K) ^ (k - 1) := pow_pos (by linarith [paramD_pos hK]) _
  -- Rewrite energy g₁ + energy g₂ as a sum over c : Fin k → Option Bool with (c i).isSome.
  let extOpt (b : Bool) (a : ι → Option Bool) : Fin k → Option Bool :=
    fun j => if h : j = i then some b else a ⟨j, h⟩
  have hmom_eq (b : Bool) (a : ι → Option Bool) :
      productMoment (fun x => P.pmf x * coord2 b (vecE (x i))) sFeat a =
        fullMoment P (extOpt b a) := by
    unfold productMoment fullMoment
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_assoc]
    congr 1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp [extOpt]
    · refine Finset.prod_bij (fun j _ => j.1)
        (fun j _ => Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun j hj => ⟨⟨j, Finset.ne_of_mem_erase hj⟩, Finset.mem_univ _, rfl⟩)
        (fun j _ => by
          simp only [extOpt, dite_eq_right j.2]
          cases a j <;> rfl)
  have henergy_ge :
      (2 / (paramD K) ^ 2) *
        ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin k) => i ∈ J),
          momentEnergy K P J * ((paramRho K) ^ 2) ^ (J.card - 1) ≤
      (∑ a : ι → Option Bool, productMoment (fun x => P.pmf x * g₁ x) sFeat a ^ 2 *
          ∏ j : ι, (a j).elim 1 (fun _ => σSite j)) +
      (∑ a : ι → Option Bool, productMoment (fun x => P.pmf x * g₂ x) sFeat a ^ 2 *
          ∏ j : ι, (a j).elim 1 (fun _ => σSite j)) := by
    have hsum_pair :
        (∑ a : ι → Option Bool, productMoment (fun x => P.pmf x * g₁ x) sFeat a ^ 2 *
            ∏ j : ι, (a j).elim 1 (fun _ => σSite j)) +
        (∑ a : ι → Option Bool, productMoment (fun x => P.pmf x * g₂ x) sFeat a ^ 2 *
            ∏ j : ι, (a j).elim 1 (fun _ => σSite j)) =
        ∑ c ∈ Finset.univ.filter (fun c : Fin k → Option Bool => (c i).isSome),
          fullMoment P c ^ 2 *
            ∏ j ∈ (Finset.univ.filter (fun j => (c j).isSome)).erase i, hybridSiteSigma K k i.1 j := by
      have hbool :
          (∑ a : ι → Option Bool, productMoment (fun x => P.pmf x * g₁ x) sFeat a ^ 2 *
              ∏ j : ι, (a j).elim 1 (fun _ => σSite j)) +
          (∑ a : ι → Option Bool, productMoment (fun x => P.pmf x * g₂ x) sFeat a ^ 2 *
              ∏ j : ι, (a j).elim 1 (fun _ => σSite j)) =
          ∑ p : Bool × (ι → Option Bool),
            productMoment (fun x => P.pmf x * coord2 p.1 (vecE (x i))) sFeat p.2 ^ 2 *
              ∏ j : ι, (p.2 j).elim 1 (fun _ => σSite j) := by
        rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
        rfl
      rw [hbool]
      refine Finset.sum_bij (fun p _ => extOpt p.1 p.2)
        (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [extOpt]⟩)
        ?_ ?_ ?_
      · intro ⟨b₁, a₁⟩ _ ⟨b₂, a₂⟩ _ heq
        have hb : b₁ = b₂ := by
          have := congr_fun heq i
          simpa [extOpt] using this
        subst hb
        congr 1
        funext j
        have := congr_fun heq j.1
        simpa [extOpt, j.2] using this
      · intro c hc
        have his : (c i).isSome := (Finset.mem_filter.mp hc).2
        cases hci : c i with
        | none => simp [hci] at his
        | some b =>
          refine ⟨(b, fun j => c j.1), Finset.mem_univ _, ?_⟩
          funext j
          by_cases h : j = i
          · subst h; simp [extOpt, hci]
          · simp [extOpt, h]
      · intro ⟨b, a⟩ _
        rw [hmom_eq b a]
        congr 1
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : ι => (a j).isSome)]
        have hnone : ∏ j ∈ Finset.univ.filter (fun j : ι => ¬ (a j).isSome),
            (a j).elim 1 (fun _ => σSite j) = 1 := by
          refine Finset.prod_eq_one fun j hj => ?_
          have hn : ¬ (a j).isSome := (Finset.mem_filter.mp hj).2
          cases h : a j with
          | none => rfl
          | some _ => simp [h] at hn
        rw [hnone, mul_one]
        refine Finset.prod_bij (fun j _ => j.1)
          (fun j hj => by
            have hs : (a j).isSome := (Finset.mem_filter.mp hj).2
            exact Finset.mem_erase.mpr ⟨j.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simp [extOpt, j.2, hs]⟩⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun j hj => by
            have hne : j ≠ i := Finset.ne_of_mem_erase hj
            have hs : (extOpt b a j).isSome := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
            simp only [extOpt, dite_eq_right hne] at hs
            exact ⟨⟨j, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩)
          (fun j hj => by
            have hs : (a j).isSome := (Finset.mem_filter.mp hj).2
            cases h : a j with
            | none => simp [h] at hs
            | some _ => dsimp only; rw [h]; rfl)
    rw [hsum_pair]
    -- Group by support J = { j | (c j).isSome } containing i.
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun c : Fin k → Option Bool => Finset.univ.filter (fun j => (c j).isSome))
      (t := Finset.univ.filter (fun J : Finset (Fin k) => i ∈ J))
      (fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hc).2⟩⟩)]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun J hJ => ?_
    have hiJ : i ∈ J := (Finset.mem_filter.mp hJ).2
    have hfilt_eq :
        (Finset.univ.filter (fun c : Fin k → Option Bool => (c i).isSome)).filter
          (fun c => Finset.univ.filter (fun j => (c j).isSome) = J) =
        Finset.univ.filter (fun c : Fin k → Option Bool =>
          Finset.univ.filter (fun j => (c j).isSome) = J) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hsup
      have : i ∈ Finset.univ.filter (fun j => (c j).isSome) := by rw [hsup]; exact hiJ
      exact (Finset.mem_filter.mp this).2
    have hterm_eq :
        ∑ c ∈ (Finset.univ.filter (fun c : Fin k → Option Bool => (c i).isSome)).filter
            (fun c => Finset.univ.filter (fun j => (c j).isSome) = J),
          fullMoment P c ^ 2 *
            ∏ j ∈ (Finset.univ.filter (fun j => (c j).isSome)).erase i, hybridSiteSigma K k i.1 j =
        tensorMomentSq P J * ∏ j ∈ J.erase i, hybridSiteSigma K k i.1 j := by
      trans ∑ c ∈ (Finset.univ.filter (fun c : Fin k → Option Bool => (c i).isSome)).filter
            (fun c => Finset.univ.filter (fun j => (c j).isSome) = J),
          fullMoment P c ^ 2 * ∏ j ∈ J.erase i, hybridSiteSigma K k i.1 j
      · refine Finset.sum_congr rfl fun c hc => ?_
        rw [(Finset.mem_filter.mp hc).2]
      · rw [← Finset.sum_mul, hfilt_eq, sum_fullMoment_sq_eq_tensorMomentSq P J]
    rw [hterm_eq]
    -- Lower bound ∏_{j ∈ J.erase i} hybridSiteSigma K k i.1 j ≥ (d²/2)^{|J|-1} * (ρ²)^{|J|-1}.
    have hprod_ge : ((paramD K) ^ 2 / 2) ^ (J.card - 1) * ((paramRho K) ^ 2) ^ (J.card - 1) ≤
        ∏ j ∈ J.erase i, hybridSiteSigma K k i.1 j := by
      have hcard_erase : (J.erase i).card = J.card - 1 := Finset.card_erase_of_mem hiJ
      rw [← mul_pow, ← hcard_erase]
      calc (((paramD K) ^ 2 / 2) * (paramRho K) ^ 2) ^ (J.erase i).card
          = ∏ _j ∈ J.erase i, ((paramD K) ^ 2 / 2 * (paramRho K) ^ 2) := by
            rw [Finset.prod_const]
        _ ≤ ∏ j ∈ J.erase i, hybridSiteSigma K k i.1 j := by
            refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_
            unfold hybridSiteSigma
            cases decide (j.1 < i.1)
            · dsimp only [siteSigma]; nlinarith [hρ, sq_nonneg (paramD K)]
            · dsimp only [siteSigma]; ring_nf; exact le_rfl
    have hcard_pos : 1 ≤ J.card := Finset.card_pos.mpr ⟨i, hiJ⟩
    have hpow_split : (2 / (paramD K) ^ 2) * momentEnergy K P J =
        ((paramD K) ^ 2 / 2) ^ (J.card - 1) * tensorMomentSq P J := by
      unfold momentEnergy
      have hd_ne : paramD K ≠ 0 := (paramD_pos hK).ne'
      have hpow : ((paramD K) ^ 2 / 2) ^ J.card =
          ((paramD K) ^ 2 / 2) * ((paramD K) ^ 2 / 2) ^ (J.card - 1) := by
        conv_lhs => rw [← Nat.succ_pred_eq_of_pos hcard_pos, pow_succ']
        rfl
      rw [hpow]
      field_simp [hd_ne]
    calc (2 / (paramD K) ^ 2) * (momentEnergy K P J * ((paramRho K) ^ 2) ^ (J.card - 1))
        = tensorMomentSq P J * (((paramD K) ^ 2 / 2) ^ (J.card - 1) * ((paramRho K) ^ 2) ^ (J.card - 1)) := by
          rw [← mul_assoc, hpow_split]; ring
      _ ≤ tensorMomentSq P J * ∏ j ∈ J.erase i, hybridSiteSigma K k i.1 j :=
          mul_le_mul_of_nonneg_left hprod_ge (tensorMomentSq_nonneg P J)
  -- Combine henergy_ge with the prefactor.
  have hd_ne : (paramD K) ^ 2 ≠ 0 := pow_ne_zero 2 (paramD_pos hK).ne'
  calc (paramD K) ^ 2 / (2 * (1 + 2 * paramD K) ^ (k - 1)) *
        ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin k) => i ∈ J),
          momentEnergy K P J * ((paramRho K) ^ 2) ^ (J.card - 1)
      = (paramD K) ^ 2 * (paramD K) ^ 2 / 4 *
          (((2 / (paramD K) ^ 2) *
            ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin k) => i ∈ J),
              momentEnergy K P J * ((paramRho K) ^ 2) ^ (J.card - 1)) /
            (1 + 2 * paramD K) ^ (k - 1)) := by
        field_simp [hd_ne, hCpos.ne']; ring
    _ ≤ (paramD K) ^ 2 * (paramD K) ^ 2 / 4 *
          (((∑ a : ι → Option Bool, productMoment (fun x => P.pmf x * g₁ x) sFeat a ^ 2 *
              ∏ j : ι, (a j).elim 1 (fun _ => σSite j)) +
            (∑ a : ι → Option Bool, productMoment (fun x => P.pmf x * g₂ x) sFeat a ^ 2 *
              ∏ j : ι, (a j).elim 1 (fun _ => σSite j))) /
            (1 + 2 * paramD K) ^ (k - 1)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact div_le_div_of_nonneg_right henergy_ge hCpos.le
    _ = _ := by rw [add_div]

private theorem sub_eq_sum_range_sub (F : ℕ → ℝ) (k : ℕ) :
    F 0 - F k = ∑ r ∈ Finset.range k, (F r - F (r + 1)) := by
  induction k with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ← ih]; ring

/-- **Lemma 2 (`lem:hybrid`)**: Hybrid-replacement divergence lower bound (eq. (8)).
    For every `K ≥ 2`, `k ≥ 1`, prior `P` on `E^k`, and word `t ∈ {0, 1}^k`,
      `(D_B(P) - D_t(P)) * ln 2 ≥ (θ² / (2 (1 + 2d)^{k-1})) ∑_{J ≠ ∅} |J| w_J ρ^{2(|J| - 1)}`. -/
theorem lem_hybrid {K : ℕ} (hK : 2 ≤ K) {k : ℕ} (t : Fin k → Bool)
    (P : ProbDist (Fin k → AxisSym)) :
    (paramD K) ^ 2 / (2 * (1 + 2 * paramD K) ^ (k - 1)) *
      ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin k) => J.Nonempty),
        (J.card : ℝ) * momentEnergy K P J * ((paramRho K) ^ 2) ^ (J.card - 1) ≤
      (klDivergence (pushBPow K hK k P) (refVPow k) -
       klDivergence (pushAPow K hK k t P) (unifEPow k)) * Real.log 2 := by
  have htele :
      klDivergence (pushBPow K hK k P) (refVPow k) -
      klDivergence (pushAPow K hK k t P) (unifEPow k) =
      ∑ i : Fin k,
        (klDivergence (hybridOut K hK k i.1 t P) (hybridRef k i.1) -
         klDivergence (hybridOut K hK k (i.1 + 1) t P) (hybridRef k (i.1 + 1))) := by
    rw [← kl_hybrid_zero hK k t P, ← kl_hybrid_full hK k t P]
    let F : ℕ → ℝ := fun r => klDivergence (hybridOut K hK k r t P) (hybridRef k r)
    change F 0 - F k = ∑ i : Fin k, (F i.1 - F (i.1 + 1))
    rw [Fin.sum_univ_eq_sum_range (fun r => F r - F (r + 1)) k]
    exact sub_eq_sum_range_sub F k
  rw [htele, Finset.sum_mul]
  have hdouble :
      ∑ i : Fin k, ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin k) => i ∈ J),
        momentEnergy K P J * ((paramRho K) ^ 2) ^ (J.card - 1) =
      ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin k) => J.Nonempty),
        (J.card : ℝ) * momentEnergy K P J * ((paramRho K) ^ 2) ^ (J.card - 1) := by
    have h1 :
        ∑ i : Fin k, ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin k) => i ∈ J),
          momentEnergy K P J * ((paramRho K) ^ 2) ^ (J.card - 1) =
        ∑ J : Finset (Fin k),
          (J.card : ℝ) * momentEnergy K P J * ((paramRho K) ^ 2) ^ (J.card - 1) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun i : Fin k => i ∈ J) = J := by ext i; simp
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    rw [h1]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro J _ hJ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_nonempty_iff_eq_empty] at hJ
    subst hJ
    simp
  rw [← hdouble, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact hybrid_step_lower_bound hK t P i

end InfoTheory.PaperProofs.DmInterferenceChannelBounds
