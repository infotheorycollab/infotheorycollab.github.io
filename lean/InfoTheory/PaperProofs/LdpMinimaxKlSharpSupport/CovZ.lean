import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.ConverseMain

/-!
# Continuity and finiteness of `C(Q)`; efficient linear statistics
-/

open scoped BigOperators ENNReal NNReal Matrix
open MeasureTheory Set Filter Topology ProbabilityTheory Matrix WithLp

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {k : ℕ} {α : Type*} [Fintype α] {ℓ : α → Fin k → ℝ} {a : α → ℝ} {Q : DMC (Fin k) α}

lemma infoM_pat (hℓ : ∀ y x, 0 < ℓ y x) (hQ : PatChan ℓ a Q) (p : ProbDist (Fin k)) (i i' : Fin k) :
    infoM Q p.pmf i i' = ∑ y, a y * (ℓ y i * ℓ y i' / lp ℓ p.pmf y) := by
  refine Finset.sum_congr rfl fun y _ => ?_
  have hp := (lp_pos hℓ p y).ne'
  rw [hQ.eq, hQ.eq, hQ.marg]
  rcases eq_or_ne (a y) 0 with h | h
  · simp [h]
  · field_simp

lemma continuous_lp (y : α) : Continuous fun b : Fin k → ℝ => lp ℓ b y := by unfold lp; fun_prop

lemma tendsto_infoM (hℓ : ∀ y x, 0 < ℓ y x) {ι : Type*} {F : Filter ι} {as : ι → α → ℝ}
    {Qs : ι → DMC (Fin k) α} (hQs : ∀ j, PatChan ℓ (as j) (Qs j)) (hQ : PatChan ℓ a Q)
    (has : ∀ y, Tendsto (fun j => as j y) F (𝓝 (a y)))
    {p : ι → ProbDist (Fin k)} {p₀ : ProbDist (Fin k)}
    (hp : Tendsto (fun j => (p j).pmf) F (𝓝 p₀.pmf)) :
    Tendsto (fun j => infoM (Qs j) (p j).pmf) F (𝓝 (infoM Q p₀.pmf)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun i' => ?_
  simp only [infoM_pat hℓ (hQs _), infoM_pat hℓ hQ]
  refine tendsto_finsetSum _ fun y _ => (has y).mul ?_
  exact tendsto_const_nhds.div (((continuous_lp y).tendsto _).comp hp) (lp_pos hℓ p₀ y).ne'

lemma covZ_posDef (hℓ : ∀ y x, 0 < ℓ y x) (hQ : PatChan ℓ a Q) (hid : Identifying Q)
    (p : ProbDist (Fin k)) (Z : Finset (Fin k)) : (covZ Q p.pmf Z).PosDef :=
  (infoM_posDef hℓ hQ hid p).inv.submatrix Subtype.val_injective

lemma tendsto_covZ (hℓ : ∀ y x, 0 < ℓ y x) {ι : Type*} {F : Filter ι} {as : ι → α → ℝ}
    {Qs : ι → DMC (Fin k) α} (hQs : ∀ j, PatChan ℓ (as j) (Qs j)) (hQ : PatChan ℓ a Q)
    (hids : ∀ j, Identifying (Qs j)) (hid : Identifying Q)
    (has : ∀ y, Tendsto (fun j => as j y) F (𝓝 (a y)))
    {p : ι → ProbDist (Fin k)} {p₀ : ProbDist (Fin k)}
    (hp : Tendsto (fun j => (p j).pmf) F (𝓝 p₀.pmf)) (Z : Finset (Fin k)) :
    Tendsto (fun j => covZ (Qs j) (p j).pmf Z) F (𝓝 (covZ Q p₀.pmf Z)) := by
  have h1 := tendsto_infoM hℓ hQs hQ has hp
  have h2 : Tendsto (fun j => infoM (Qs j) (p j).pmf) F (𝓝[{A | A.PosDef}] (infoM Q p₀.pmf)) :=
    tendsto_nhdsWithin_iff.mpr ⟨h1, Eventually.of_forall fun j => infoM_posDef hℓ (hQs j) (hids j) _⟩
  have h3 := (continuousOn_inv_posDef _ (infoM_posDef hℓ hQ hid p₀)).tendsto.comp h2
  have hc : Continuous fun A : Matrix (Fin k) (Fin k) ℝ =>
      A.submatrix (fun i : Z => (i : Fin k)) fun i : Z => (i : Fin k) := by fun_prop
  exact (hc.tendsto _).comp h3

lemma tendsto_gaussV_covZ (hℓ : ∀ y x, 0 < ℓ y x) {ι : Type*} {F : Filter ι} {as : ι → α → ℝ}
    {Qs : ι → DMC (Fin k) α} (hQs : ∀ j, PatChan ℓ (as j) (Qs j)) (hQ : PatChan ℓ a Q)
    (hids : ∀ j, Identifying (Qs j)) (hid : Identifying Q)
    (has : ∀ y, Tendsto (fun j => as j y) F (𝓝 (a y)))
    {p : ι → ProbDist (Fin k)} {p₀ : ProbDist (Fin k)}
    (hp : Tendsto (fun j => (p j).pmf) F (𝓝 p₀.pmf)) (Z : Finset (Fin k)) :
    Tendsto (fun j => gaussV (covZ (Qs j) (p j).pmf Z)) F (𝓝 (gaussV (covZ Q p₀.pmf Z))) := by
  have hpd := covZ_posDef hℓ hQ hid p₀ Z
  have h1 : Tendsto (fun j => covZ (Qs j) (p j).pmf Z) F (𝓝[{A | A.PosDef}] (covZ Q p₀.pmf Z)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_covZ hℓ hQs hQ hids hid has hp Z,
      Eventually.of_forall fun j => covZ_posDef hℓ (hQs j) (hids j) _ Z⟩
  have h2 := ENNReal.tendsto_ofReal ((VR_continuousOn _ hpd).tendsto.comp h1)
  rw [ofReal_VR hpd] at h2
  exact h2.congr fun j => ofReal_VR (covZ_posDef hℓ (hQs j) (hids j) _ Z)

lemma gaussV_le_Cgauss (hid : Identifying Q) (p : ProbDist (Fin k)) {Z : Finset (Fin k)}
    (hZ : Z = zeroSet p.pmf) (hne : Z.Nonempty) : gaussV (covZ Q p.pmf Z) ≤ Cgauss Q := by
  subst hZ
  rw [Cgauss, if_pos hid]
  exact le_iSup₂ (f := fun (p₀ : ProbDist (Fin k)) (_ : (zeroSet p₀.pmf).Nonempty) =>
    gaussV (covZ Q p₀.pmf (zeroSet p₀.pmf))) p hne

/-- Principal subsets of the zero set are also controlled by `C(Q)`: approximate `p₀` by
boundary points whose zero set is exactly `Z`. -/
theorem gaussV_covZ_le (hℓ : ∀ y x, 0 < ℓ y x) (hQ : PatChan ℓ a Q) (hid : Identifying Q)
    (p₀ : ProbDist (Fin k)) {Z : Finset (Fin k)} (hZ : Z ⊆ zeroSet p₀.pmf) (hne : Z.Nonempty) :
    gaussV (covZ Q p₀.pmf Z) ≤ Cgauss Q := by
  obtain ⟨j₀, hj₀⟩ := exists_not_mem_zeroSet p₀
  have hjZ : j₀ ∈ Finset.univ \ Z := by
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]; exact fun h => hj₀ (hZ h)
  let c : ℝ := ((Finset.univ \ Z).card : ℝ)
  have hc : 0 < c := by
    have : 0 < (Finset.univ \ Z).card := Finset.card_pos.mpr ⟨_, hjZ⟩
    exact Nat.cast_pos.mpr this
  let s : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 2)
  have hs0 : ∀ j, 0 < s j := fun j => by positivity
  have hs1 : ∀ j, s j < 1 := fun j => by
    simp only [s]; rw [div_lt_one (by positivity)]
    have : (0:ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  let u : Fin k → ℝ := fun i => if i ∈ Z then 0 else 1 / c
  have hu0 : ∀ i, 0 ≤ u i := fun i => by simp only [u]; split_ifs <;> positivity
  have hu1 : ∑ i, u i = 1 := by
    simp only [u]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
    have : (Finset.univ.filter fun i => i ∉ Z) = Finset.univ \ Z := by ext i; simp
    rw [this]; exact mul_one_div_cancel hc.ne'
  let p : ℕ → ProbDist (Fin k) := fun j => ⟨fun i => (1 - s j) * p₀.pmf i + s j * u i,
    fun i => add_nonneg (mul_nonneg (by linarith [hs1 j]) (p₀.nonneg i)) (mul_nonneg (hs0 j).le (hu0 i)),
    by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hu1, p₀.sum_one]; ring⟩
  have hzero : ∀ j, Z = zeroSet (p j).pmf := by
    intro j; ext i
    rw [mem_zeroSet]
    constructor
    · intro hi
      simp only [p, u, if_pos hi, mem_zeroSet.mp (hZ hi)]; ring
    · intro hi
      by_contra hno
      have h1 : 0 < s j * u i := by
        simp only [u, if_neg hno]; have := hs0 j; positivity
      have h2 : 0 ≤ (1 - s j) * p₀.pmf i := mul_nonneg (by linarith [hs1 j]) (p₀.nonneg i)
      simp only [p] at hi; linarith
  have hslim : Tendsto s atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ => (j : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact (tendsto_inv_atTop_zero.comp h1).congr fun j => by simp [s]
  have hp : Tendsto (fun j => (p j).pmf) atTop (𝓝 p₀.pmf) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    have := (((tendsto_const_nhds (x := (1:ℝ))).sub hslim).mul_const (p₀.pmf i)).add
      (hslim.mul_const (u i))
    simpa using this
  have hlim := tendsto_gaussV_covZ hℓ (fun _ => hQ) hQ (fun _ => hid) hid
    (fun y => tendsto_const_nhds) hp Z
  exact le_of_tendsto hlim (Eventually.of_forall fun j => gaussV_le_Cgauss hid (p j) (hzero j) hne)

/-- `C(Q)` is finite for identifying channels. -/
theorem Cgauss_ne_top (hk : 0 < k) (hℓ : ∀ y x, 0 < ℓ y x) (hQ : PatChan ℓ a Q)
    (hid : Identifying Q) : Cgauss Q ≠ ⊤ := by
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  let u : ProbDist (Fin k) := ⟨fun _ => 1 / k, fun _ => by positivity, by simp [hkr.ne']⟩
  have hMu := infoM_posDef hℓ hQ hid u
  have hle : ∀ p : ProbDist (Fin k), ∀ y, lp ℓ p.pmf y ≤ k * lp ℓ u.pmf y := by
    intro p y
    simp only [lp, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : p.pmf i ≤ 1 := by
      rw [← p.sum_one]; exact Finset.single_le_sum (fun i _ => p.nonneg i) (Finset.mem_univ i)
    have h2 : (k:ℝ) * (1 / k * ℓ y i) = ℓ y i := by field_simp
    simp only [u]
    rw [h2]
    calc p.pmf i * ℓ y i ≤ 1 * ℓ y i := by gcongr; exact (hℓ y i).le
      _ = _ := one_mul _
  have hdom : ∀ p : ProbDist (Fin k), ∀ i, (infoM Q p.pmf)⁻¹ i i ≤ k * (infoM Q u.pmf)⁻¹ i i := by
    intro p i
    have hMp := infoM_posDef hℓ hQ hid p
    have h1 : ((k:ℝ)⁻¹ • infoM Q u.pmf).PosDef := hMu.smul (inv_pos.mpr hkr)
    have h2 : (infoM Q p.pmf - (k:ℝ)⁻¹ • infoM Q u.pmf).PosSemidef := by
      refine PosSemidef.of_dotProduct_mulVec_nonneg (hMp.isHermitian.sub h1.isHermitian) fun b => ?_
      rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
        infoM_quad hℓ hQ, infoM_quad hℓ hQ, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_nonneg fun y _ => ?_
      have hp := lp_pos hℓ p y
      have hup := lp_pos hℓ u y
      rw [hQ.marg, hQ.marg, score, score]
      have e1 : a y * lp ℓ p.pmf y * (lp ℓ b y / lp ℓ p.pmf y) ^ 2 = a y * lp ℓ b y ^ 2 / lp ℓ p.pmf y := by
        field_simp
      have e2 : (k:ℝ)⁻¹ * (a y * lp ℓ u.pmf y * (lp ℓ b y / lp ℓ u.pmf y) ^ 2) =
          a y * lp ℓ b y ^ 2 / (k * lp ℓ u.pmf y) := by field_simp
      rw [e1, e2, sub_nonneg]
      exact div_le_div_of_nonneg_left (mul_nonneg (hQ.nonneg y) (sq_nonneg _)) hp (hle p y)
    have h3 := (inv_sub_inv_posSemidef h1 hMp h2).diag_nonneg (i := i)
    rw [inv_smul_pos hMu (inv_pos.mpr hkr), inv_inv] at h3
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h3
    linarith
  let D : ℝ≥0∞ := ∑ i : Fin k, ENNReal.ofReal (Real.sqrt (k * (infoM Q u.pmf)⁻¹ i i)) * V1e
  have hD : D ≠ ⊤ := ENNReal.sum_ne_top.mpr fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top V1e_ne_top
  rw [Cgauss, if_pos hid]
  refine ne_top_of_le_ne_top hD (iSup_le fun p => iSup_le fun _ => ?_)
  have hC := covZ_posDef hℓ hQ hid p (zeroSet p.pmf)
  refine (gaussV_le_sum hC.posSemidef).trans ?_
  calc ∑ i : zeroSet p.pmf, scalarV (covZ Q p.pmf (zeroSet p.pmf) i i)
      ≤ ∑ i : zeroSet p.pmf, ENNReal.ofReal (Real.sqrt (k * (infoM Q u.pmf)⁻¹ i i)) * V1e := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [scalarV_eq hC.diag_pos]
        gcongr
        exact hdom p i
    _ = ∑ i ∈ zeroSet p.pmf, ENNReal.ofReal (Real.sqrt (k * (infoM Q u.pmf)⁻¹ i i)) * V1e :=
        Finset.sum_coe_sort (zeroSet p.pmf)
          fun i => ENNReal.ofReal (Real.sqrt (k * (infoM Q u.pmf)⁻¹ i i)) * V1e
    _ ≤ D := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-! ### The efficient linear statistic -/

/-- `W_p(i,y) = ∑_{i'} (M(p)⁻¹)_{ii'} ℓ_y(i') / (ℓ_y·p)`. -/
noncomputable def effW (Q : DMC (Fin k) α) (ℓ : α → Fin k → ℝ) (p : Fin k → ℝ) (i : Fin k) (y : α) : ℝ :=
  ∑ i', (infoM Q p)⁻¹ i i' * (ℓ y i' / lp ℓ p y)

/-- `W_p` is a left inverse of `Q`: the statistic is unbiased. -/
lemma effW_unbiased (hℓ : ∀ y x, 0 < ℓ y x) (hQ : PatChan ℓ a Q) (hid : Identifying Q)
    (p : ProbDist (Fin k)) (b : Fin k → ℝ) (i : Fin k) :
    ∑ y, outputMarginal Q b y * effW Q ℓ p.pmf i y = b i := by
  have hu : IsUnit (infoM Q p.pmf).det := isUnit_iff_ne_zero.mpr (infoM_posDef hℓ hQ hid p).det_pos.ne'
  have h1 : (infoM Q p.pmf)⁻¹ *ᵥ (infoM Q p.pmf *ᵥ b) = b := by
    rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
  have h2 : ∀ i', (infoM Q p.pmf *ᵥ b) i' = ∑ y, outputMarginal Q b y * (ℓ y i' / lp ℓ p.pmf y) := by
    intro i'
    simp only [mulVec, dotProduct, infoM_pat hℓ hQ, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hQ.marg]
    generalize lp ℓ p.pmf y = D
    rw [lp, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by ring
  calc _ = ∑ i', (infoM Q p.pmf)⁻¹ i i' * (infoM Q p.pmf *ᵥ b) i' := by
        simp only [h2, effW, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun y _ => by ring
    _ = b i := congrFun h1 i

/-- Second moments of the efficient statistic at the design point. -/
lemma effW_cov (hℓ : ∀ y x, 0 < ℓ y x) (hQ : PatChan ℓ a Q) (hid : Identifying Q)
    (p : ProbDist (Fin k)) (i i' : Fin k) :
    ∑ y, outputMarginal Q p.pmf y * (effW Q ℓ p.pmf i y * effW Q ℓ p.pmf i' y) =
      (infoM Q p.pmf)⁻¹ i i' := by
  have h1 : ∀ y, outputMarginal Q p.pmf y * (effW Q ℓ p.pmf i y * effW Q ℓ p.pmf i' y) =
      ∑ x, (infoM Q p.pmf)⁻¹ i x * (Q.trans x y * effW Q ℓ p.pmf i' y) := by
    intro y
    have hp := (lp_pos hℓ p y).ne'
    rw [hQ.marg]
    conv_lhs => rw [effW]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hQ.eq]; field_simp
  rw [Finset.sum_congr rfl fun y _ => h1 y, Finset.sum_comm]
  have h2 : ∀ x, ∑ y, Q.trans x y * effW Q ℓ p.pmf i' y = if i' = x then 1 else 0 := by
    intro x
    have h := effW_unbiased hℓ hQ hid p (fun j => if j = x then 1 else 0) i'
    rw [← h]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [outputMarginal]
  simp only [← Finset.mul_sum, h2]
  simp

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
