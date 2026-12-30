import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.IidCompare
import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.EntropyCertificates

/-! The cited mutual-information formula for diverging average degree, and its consequence for
balanced graphs of large bounded degree. -/

open Finset BigOperators Filter Topology

namespace InfoTheory.PaperProofs.HypergraphSbmSubksThreshold

variable {n q : ℕ}

/-- Edge probability inside a community in the parametrization of Reeves, Mayya and Volfovsky
with average degree `D` and signal matrix `√ρ • I`. -/
noncomputable def rmvIn (q : ℕ) (ρ D : ℝ) (n : ℕ) : ℝ :=
  D / n + Real.sqrt (D * (1 - D / n)) / n * (Real.sqrt ρ * (q - 1))

/-- Edge probability between communities in the same parametrization. -/
noncomputable def rmvOut (q : ℕ) (ρ D : ℝ) (n : ℕ) : ℝ :=
  D / n - Real.sqrt (D * (1 - D / n)) / n * Real.sqrt ρ

/-- The potential of Reeves, Mayya and Volfovsky at `Δ = t • I` for `q` equally likely labels and
signal matrix `√ρ • I`. The first term is the mutual information of a uniform label observed in
the Gaussian channel with signal-to-noise matrix `t • I`: with whitened label vectors `m_r`, the
statistics `⟨m_r, √t Y⟩` have, up to a common shift, means `q t` for the true label and `0`
otherwise and independent noise of variance `q t`, so the posterior is the softmax law in
`gaussianEntropy q (q t)`. -/
noncomputable def rmvPotential (q : ℕ) (ρ t : ℝ) : ℝ :=
  (Real.log q - gaussianEntropy q (q * t)) + (q - 1) * (ρ - t) ^ 2 / (4 * ρ)

/-- **Cited theorem (mutual information of the block model at diverging degree).**
G. Reeves, V. Mayya and A. Volfovsky, "The geometry of community detection via the MMSE matrix",
Proc. IEEE ISIT 2019, pp. 400-404; Theorem 1 of the full version arXiv:1907.02496v1. For i.i.d.
labels with law `p` and edge probabilities `Q_ab = d/n + (√(d (1 - d/n)) / n) m_aᵀ R m_b`, with
`m_a` the whitened label vectors, `R` fixed and definite, and `d` and `n - d` tending to infinity,
`n⁻¹ I(X; G)` converges to the minimum over positive semidefinite `Δ` of
`I_X(Δ) + tr ((R - R⁻¹ Δ)²) / 4`.

The statement below is the special case of `q` equally likely labels and `R = √ρ • I`
(where `m_aᵀ m_b` is `q - 1` if `a = b` and `-1` otherwise), restricted to degrees with
`d / n → 0`, and it only keeps the upper bound that the minimum gives at each `Δ = t • I`. -/
def DivergingDegreeFormula (q : ℕ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∀ D : ℕ → ℝ, Tendsto D atTop atTop →
    Tendsto (fun n => D n / n) atTop (𝓝 0) → ∀ t : ℝ, 0 ≤ t → ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      sbmInfo 2 (iidPrior n q) (rmvIn q ρ (D n) n) (rmvOut q ρ (D n) n) / n ≤
        rmvPotential q ρ t + ε

/-- **Diagonal step.** The formula for diverging degree gives a bound that is uniform over large
degrees `D` and `n ≥ M D`. -/
theorem DivergingDegreeFormula.uniform (h : DivergingDegreeFormula q) {ρ t ε : ℝ} (hρ : 0 < ρ)
    (ht : 0 ≤ t) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ (n : ℕ) (D : ℝ), (M : ℝ) ≤ D → D * M ≤ n →
      sbmInfo 2 (iidPrior n q) (rmvIn q ρ D n) (rmvOut q ρ D n) / n ≤ rmvPotential q ρ t + ε := by
  by_contra hcon
  push Not at hcon
  let p : ℕ → ℕ → Prop := fun j n => ∃ D : ℝ, (j : ℝ) ≤ D ∧ D * j ≤ n ∧ rmvPotential q ρ t + ε <
    sbmInfo 2 (iidPrior n q) (rmvIn q ρ D n) (rmvOut q ρ D n) / n
  have hp : ∀ j, ∃ᶠ n in atTop, p j n := by
    intro j
    rw [frequently_atTop]
    intro a
    obtain ⟨n, D, h1, h2, h3⟩ := hcon (max j a + 1)
    have hj : (j : ℝ) ≤ (max j a + 1 : ℕ) := by exact_mod_cast (le_max_left j a).trans (Nat.le_succ _)
    have ha : (a : ℝ) ≤ (max j a + 1 : ℕ) := by exact_mod_cast (le_max_right j a).trans (Nat.le_succ _)
    have h1' : (1 : ℝ) ≤ (max j a + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    have hD0 : 0 ≤ D := by linarith
    refine ⟨n, ?_, D, hj.trans h1, (mul_le_mul_of_nonneg_left hj hD0).trans h2, h3⟩
    have : (a : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  obtain ⟨φ, hφ, hpφ⟩ := extraction_forall_of_frequently hp
  choose E hE1 hE2 hE3 using hpφ
  classical
  let D : ℕ → ℝ := fun n => if h : ∃ j, φ j = n then E h.choose else Real.sqrt n
  have hDφ (j : ℕ) : D (φ j) = E j := by
    have hex : ∃ j', φ j' = φ j := ⟨j, rfl⟩
    simp only [D, dif_pos hex]
    rw [hφ.injective hex.choose_spec]
  have hcases (n : ℕ) : (∃ j, φ j = n ∧ D n = E j) ∨ D n = Real.sqrt n := by
    by_cases hn : ∃ j, φ j = n
    · obtain ⟨j, rfl⟩ := hn
      exact Or.inl ⟨j, rfl, hDφ j⟩
    · exact Or.inr (by simp only [D, dif_neg hn])
  have hDtop : Tendsto D atTop atTop := by
    rw [tendsto_atTop]
    intro b
    have hs : ∀ᶠ n : ℕ in atTop, b ≤ Real.sqrt n :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop b
    filter_upwards [hs, eventually_ge_atTop (φ ⌈b⌉₊)] with n h1 h2
    rcases hcases n with ⟨j, rfl, hj⟩ | hj
    · rw [hj]
      have h3 : ⌈b⌉₊ ≤ j := hφ.le_iff_le.mp h2
      exact (Nat.le_ceil b).trans ((by exact_mod_cast h3 : ((⌈b⌉₊ : ℕ) : ℝ) ≤ j).trans (hE1 j))
    · rwa [hj]
  have hD0 : Tendsto (fun n => D n / n) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨J, hJ⟩ := exists_nat_gt (1 / δ)
    have hJ0 : (0 : ℝ) < J := (by positivity : (0 : ℝ) < 1 / δ).trans hJ
    obtain ⟨L, hL⟩ := eventually_atTop.mp
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (1 / δ))
    refine ⟨max (max L (φ J)) 1, fun n hn => ?_⟩
    have hn1 : L ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
    have hn2 : φ J ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
    have hn3 : (0 : ℝ) < n := by exact_mod_cast (le_max_right _ _).trans hn
    rw [Real.dist_eq, sub_zero]
    rcases hcases n with ⟨j, rfl, hj⟩ | hj
    · rw [hj]
      have h3 : (J : ℝ) ≤ j := by exact_mod_cast hφ.le_iff_le.mp hn2
      have hj0 : (0 : ℝ) < j := hJ0.trans_le h3
      have hE0 : 0 ≤ E j := (Nat.cast_nonneg j).trans (hE1 j)
      rw [abs_of_nonneg (by positivity), div_lt_iff₀ hn3]
      have h4 : 1 < δ * j := by
        have := hJ.trans_le h3
        rwa [div_lt_iff₀ hδ, mul_comm] at this
      have h5 := hE2 j
      have h6 : 0 < E j := hj0.trans_le (hE1 j)
      nlinarith [mul_lt_mul_of_pos_left h4 h6]
    · rw [hj]
      have h4 : 1 / δ < Real.sqrt n := hL n hn1
      have h5 : 0 < Real.sqrt n := (by positivity : (0 : ℝ) < 1 / δ).trans h4
      rw [Real.sqrt_div_self, abs_of_nonneg (by positivity), inv_lt_comm₀ h5 hδ, ← one_div]
      exact h4
  have hev := h ρ hρ D hDtop hD0 t ht ε hε
  obtain ⟨L, hL⟩ := eventually_atTop.mp hev
  have h1 := hL (φ L) (hφ.id_le L)
  rw [hDφ] at h1
  exact absurd h1 (not_le.mpr (hE3 L))

/-- Monotonicity in the signal at a fixed average edge probability `z`. -/
theorem sbmInfo_mono_signal {d : ℕ} {u : (Fin n → Fin q) → ℝ} (hu : ∀ σ, 0 ≤ u σ)
    {z δ δ' w : ℝ} (hδ : 0 ≤ δ) (hδδ : δ < δ') (hw : 0 ≤ w)
    (h0 : 0 ≤ z - δ') (h1 : z + δ' * w ≤ 1) :
    sbmInfo d u (z + δ * w) (z - δ) ≤ sbmInfo d u (z + δ' * w) (z - δ') := by
  have hδ' : 0 < δ' := hδ.trans_lt hδδ
  set η := δ / δ' with hη
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 := (div_le_one hδ').mpr hδδ.le
  have hz0 : 0 ≤ z := by linarith
  have hz1 : z ≤ 1 := by nlinarith [mul_nonneg hδ'.le hw]
  have hmul : η * δ' = δ := by rw [hη]; field_simp
  have h := sbmInfo_degrade (d := d) hu (x := z + δ' * w) (y := z - δ')
    (α₁ := η + (1 - η) * z) (α₀ := (1 - η) * z) (by positivity) h1 h0
    (by linarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
  have e1 : (z + δ' * w) * (η + (1 - η) * z) + (1 - (z + δ' * w)) * ((1 - η) * z) = z + δ * w := by
    rw [← hmul]; ring
  have e2 : (z - δ') * (η + (1 - η) * z) + (1 - (z - δ')) * ((1 - η) * z) = z - δ := by
    rw [← hmul]; ring
  rwa [e1, e2] at h

/-! ### A balanced copy exists with high probability -/

theorem noCopyProb_le (hq : 0 < q) (N : ℕ) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    noCopyProb n N q ≤ q * ((θ⁻¹) ^ (N / q + 1) * ((q - 1 + θ) / q) ^ n) := by
  classical
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  set m := N / q + 1 with hm
  have hsub : (univ.filter fun σ : Fin n → Fin q => balancedCopies N σ = 0) ⊆
      univ.biUnion fun r => univ.filter fun σ : Fin n → Fin q => classSize σ r < m := by
    intro σ hσ
    rw [Finset.mem_biUnion]
    by_contra hc
    push Not at hc
    have h1 : ∀ r, m ≤ classSize σ r := fun r => by
      have := hc r (mem_univ r)
      simpa using this
    exact (balancedCopies_pos hq h1).ne' (Finset.mem_filter.mp hσ).2
  have hone (r : Fin q) : ((univ.filter fun σ : Fin n → Fin q => classSize σ r < m).card : ℝ) ≤
      (θ⁻¹) ^ m * (q - 1 + θ) ^ n := by
    have h1 : ∑ σ : Fin n → Fin q, θ ^ classSize σ r = (q - 1 + θ) ^ n := by
      have h2 : ∑ j : Fin q, (if j = r then θ else 1) = q - 1 + θ := by
        rw [← Finset.add_sum_erase _ _ (mem_univ r), if_pos rfl,
          Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) fun j hj => if_neg (Finset.ne_of_mem_erase hj)]
        rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ r), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hq]
        push_cast; ring
      rw [← h2, Fintype.sum_pow]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      rfl
    have h2 : ((univ.filter fun σ : Fin n → Fin q => classSize σ r < m).card : ℝ) * θ ^ m ≤
        (q - 1 + θ) ^ n := by
      rw [← h1, ← nsmul_eq_mul, ← Finset.sum_const]
      calc _ ≤ ∑ σ ∈ univ.filter (fun σ : Fin n → Fin q => classSize σ r < m), θ ^ classSize σ r :=
            Finset.sum_le_sum fun σ hσ =>
              pow_le_pow_of_le_one hθ.le hθ1 (Finset.mem_filter.mp hσ).2.le
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun σ _ _ => by positivity
    rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact h2
  unfold noCopyProb
  rw [div_pow, ← mul_div_assoc, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc ((univ.filter fun σ : Fin n → Fin q => balancedCopies N σ = 0).card : ℝ)
      ≤ ((univ.biUnion fun r => univ.filter fun σ : Fin n → Fin q => classSize σ r < m).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ r : Fin q, ((univ.filter fun σ : Fin n → Fin q => classSize σ r < m).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _r : Fin q, (θ⁻¹) ^ m * (q - 1 + θ) ^ n := Finset.sum_le_sum fun r _ => hone r
    _ = _ := by simp

/-- With a fraction `η` of additional vertices, a balanced copy exists with probability tending
to one. -/
theorem noCopyProb_tendsto (hq : 0 < q) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N : ℕ => noCopyProb (N + ⌊η * N⌋₊) N q) atTop (𝓝 0) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  set δ := η / (2 * (1 + η)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by rw [hδ, div_lt_one (by positivity)]; linarith
  have hgap : 1 / (1 - δ) < 1 + η := by
    rw [div_lt_iff₀ (by linarith), hδ]
    have : (1 + η) * (1 - η / (2 * (1 + η))) = 1 + η / 2 := by field_simp; ring
    rw [this]; linarith
  set κ := δ / q * (1 + η - 1 / (1 - δ)) with hκ
  have hκ0 : 0 < κ := mul_pos (by positivity) (by linarith)
  set C := δ / (1 - δ) + δ / q with hC
  have hlim : Tendsto (fun N : ℕ => (q : ℝ) * Real.exp (C - κ * N)) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = q * 0 by ring]
    refine Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp ?_)
    exact tendsto_atBot_add_const_left _ C
      (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hκ0))
  refine squeeze_zero (fun N => by unfold noCopyProb; positivity) (fun N => ?_) hlim
  refine (noCopyProb_le hq N (θ := 1 - δ) (by linarith) (by linarith)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hqR.le
  have h1 : ((1 - δ)⁻¹) ^ (N / q + 1) ≤ Real.exp ((N / q + 1) * (δ / (1 - δ))) := by
    have h2 : (1 - δ)⁻¹ ≤ Real.exp (δ / (1 - δ)) := by
      have := Real.add_one_le_exp (δ / (1 - δ))
      have e : (1 - δ)⁻¹ = δ / (1 - δ) + 1 := by
        have : (1 - δ) ≠ 0 := by linarith
        field_simp; ring
      rwa [e]
    calc _ ≤ Real.exp (δ / (1 - δ)) ^ (N / q + 1) :=
          pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) h2 _
      _ = Real.exp (((N / q + 1 : ℕ) : ℝ) * (δ / (1 - δ))) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := by
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ ?_)
        · push_cast; exact add_le_add Nat.cast_div_le le_rfl
        · exact div_nonneg hδ0.le (by linarith)
  have h2 : ((q - 1 + (1 - δ)) / q) ^ (N + ⌊η * N⌋₊) ≤
      Real.exp (-(δ / q) * ((1 + η) * N - 1)) := by
    have h3 : ((q : ℝ) - 1 + (1 - δ)) / q ≤ Real.exp (-(δ / q)) := by
      have := Real.add_one_le_exp (-(δ / q))
      have e : ((q : ℝ) - 1 + (1 - δ)) / q = -(δ / q) + 1 := by field_simp; ring
      rwa [e]
    have h0 : 0 ≤ ((q : ℝ) - 1 + (1 - δ)) / q := by
      have : (1 : ℝ) ≤ q := by exact_mod_cast hq
      exact div_nonneg (by linarith) hqR.le
    calc _ ≤ Real.exp (-(δ / q)) ^ (N + ⌊η * N⌋₊) := pow_le_pow_left₀ h0 h3 _
      _ = Real.exp (((N + ⌊η * N⌋₊ : ℕ) : ℝ) * (-(δ / q))) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := by
        refine Real.exp_le_exp.mpr ?_
        have h4 := (Nat.lt_floor_add_one (η * N)).le
        have h5 : (0 : ℝ) < δ / q := by positivity
        push_cast
        nlinarith
  calc _ ≤ Real.exp ((N / q + 1) * (δ / (1 - δ))) * Real.exp (-(δ / q) * ((1 + η) * N - 1)) :=
        mul_le_mul h1 h2 (by
          have : (1 : ℝ) ≤ q := by exact_mod_cast hq
          exact pow_nonneg (div_nonneg (by linarith) hqR.le) _) (Real.exp_pos _).le
    _ = Real.exp (C - κ * N) := by
        rw [← Real.exp_add]
        congr 1
        rw [hC, hκ]
        have : (1 - δ) ≠ 0 := by linarith
        field_simp
        ring

end InfoTheory.PaperProofs.HypergraphSbmSubksThreshold
