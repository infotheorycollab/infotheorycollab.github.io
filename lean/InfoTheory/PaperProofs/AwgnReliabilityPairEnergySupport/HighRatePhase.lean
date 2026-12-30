import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.ConePairEnergy
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianSphereKernel

/-!
# Proposition 1 and Theorem 2: Subcode Averaging, Schoenberg PD Kernel Converse, and High-Rate Phase Boundary

Proves:
- **Proposition 1(1)** (`proposition1_subcode_averaging`, `proposition1_G_slope`):
  Exact subcode averaging on `Finset.powersetCard`:
  `S_min(n, M₁, P) / (M₁ - 1) ≤ S_min(n, M₂, P) / (M₂ - 1)` for `2 ≤ M₁ ≤ M₂`,
  hence `G±(R₂, P) + R₂ ≤ G±(R₁, P) + R₁` for `0 < R₁ ≤ R₂`.
- **Proposition 1(2)** (`proposition1_pd_kernel`):
  Schoenberg positive-definite kernel lower bound:
  `S(C) ≥ M · E[e^{-(nP/4)(1 - T)}] - 1` for every spherical code `C ⊂ S^{n-1}(√(nP))`.
- **Theorem 2(1)** (`theorem2_R0_fourway`):
  Four-way algebraic identity for Gallager's cutoff rate `R_0(P)`:
  `R_0(P) = E_ex(R_x(P), P) + R_x(P) = E_sp(R_crit(P), P) + R_crit(P) = ½ ln((1+S)/2) + P/4 - (S-1)/2`.
- **Laplace asymptotic** (`tendsto_sphereExpTilt`, `Gminus_ge_R0_sub`):
  `lim_{n→∞} -(1/n) ln E[e^{-(nP/4)(1 - T)}] = R_0(P)`, hence `G⁻(R, P) ≥ R_0(P) - R`.
- **Theorem 2(2)** (`theorem2_high_rate_phase`):
  Exact high-rate pair-energy exponent `G⁻(R, P) = G⁺(R, P) = R_0(P) - R` for all `R ≥ R_crit(P)`,
  equality at `R_crit(P)`, strict phase separation `G±(R, P) < E_sp(R, P) = F±(R, P)` on
  `(R_crit(P), C(P))`, zero crossing at `R_0(P)`, and negativity for `R > R_0(P)`.
- **Theorem 2(3)** (`theorem2_slope_bound`):
  Slope `≤ -1` in the pair-energy regime: whenever `0 < R₁ < R₂` and `G±(R₂, P) = F±(R₂, P)`,
  `F±(R₁, P) - F±(R₂, P) ≥ R₂ - R₁`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology InfoTheory InfoTheory.Problems.AwgnReliabilityLowRate
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

/-! ### Proposition 1(1): Exact Subcode Averaging -/

/-- Helper: `M₂ * (M₂ - 1) * C(M₂ - 2, M₁ - 2) = M₁ * (M₁ - 1) * C(M₂, M₁)` for `2 ≤ M₁ ≤ M₂`. -/
lemma mul_mul_choose_sub_two {M₁ M₂ : ℕ} (hM₁ : 2 ≤ M₁) (hM₁₂ : M₁ ≤ M₂) :
    M₂ * (M₂ - 1) * Nat.choose (M₂ - 2) (M₁ - 2) = M₁ * (M₁ - 1) * Nat.choose M₂ M₁ := by
  have h1 := mul_choose_pred (d := M₂) (r := M₁) (by omega) hM₁₂
  have h2 := mul_choose_pred (d := M₂ - 1) (r := M₁ - 1) (by omega) (by omega)
  have hsub2 : M₂ - 1 - 1 = M₂ - 2 := by omega
  have hsub1 : M₁ - 1 - 1 = M₁ - 2 := by omega
  rw [hsub2, hsub1] at h2
  calc M₂ * (M₂ - 1) * Nat.choose (M₂ - 2) (M₁ - 2)
      = M₂ * ((M₂ - 1) * Nat.choose (M₂ - 2) (M₁ - 2)) := by ring
    _ = M₂ * ((M₁ - 1) * Nat.choose (M₂ - 1) (M₁ - 1)) := by rw [h2]
    _ = (M₁ - 1) * (M₂ * Nat.choose (M₂ - 1) (M₁ - 1)) := by ring
    _ = (M₁ - 1) * (M₁ * Nat.choose M₂ M₁) := by rw [h1]
    _ = M₁ * (M₁ - 1) * Nat.choose M₂ M₁ := by ring

/-- **Proposition 1(1) (Finite-block subcode averaging):**
    For `n ≥ 1`, `P > 0`, and `2 ≤ M₁ ≤ M₂`,
    `S_min(n, M₁, P) / (M₁ - 1) ≤ S_min(n, M₂, P) / (M₂ - 1)`. -/
theorem proposition1_subcode_averaging {n M₁ M₂ : ℕ} {P : ℝ}
    (hn : 1 ≤ n) (hP : 0 < P) (hM₁ : 2 ≤ M₁) (hM₁₂ : M₁ ≤ M₂) :
    Smin n M₁ P / ((M₁ : ℝ) - 1) ≤ Smin n M₂ P / ((M₂ : ℝ) - 1) := by
  have hM₁_pos : (0 : ℝ) < M₁ := by exact_mod_cast (by omega : 0 < M₁)
  have hM₂_pos : (0 : ℝ) < M₂ := by exact_mod_cast (by omega : 0 < M₂)
  have hM₁_sub : (0 : ℝ) < (M₁ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ M₁ := by exact_mod_cast hM₁
    linarith
  have hM₂_sub : (0 : ℝ) < (M₂ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ M₂ := by exact_mod_cast (le_trans hM₁ hM₁₂)
    linarith
  -- Nonemptiness of the Smin(n, M₂, P) defining set
  have hne2 : { s : ℝ | ∃ x : Fin M₂ → Fin n → ℝ, IsSphericalCode n M₂ P x ∧ s = pairEnergy x }.Nonempty := by
    refine ⟨_, fun _ i => if i.1 = 0 then Real.sqrt ((n : ℝ) * P) else 0, ?_, rfl⟩
    intro m; unfold sqNorm
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp only [↓reduceIte, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) * P)]
    · intro b _ hb; have : b.1 ≠ 0 := fun h => hb (Fin.ext h); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hbdd1 : BddBelow { s : ℝ | ∃ x : Fin M₁ → Fin n → ℝ, IsSphericalCode n M₁ P x ∧ s = pairEnergy x } :=
    ⟨0, by rintro s ⟨y, _, rfl⟩; unfold pairEnergy
           exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ =>
             Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)))⟩
  rw [div_le_iff₀ hM₁_sub]
  -- Show for every spherical code x of size M₂, Smin(n, M₁, P) ≤ ((M₁ - 1)/(M₂ - 1)) * pairEnergy x
  have hfor_all : ∀ x : Fin M₂ → Fin n → ℝ, IsSphericalCode n M₂ P x →
      Smin n M₁ P ≤ ((M₁ : ℝ) - 1) / ((M₂ : ℝ) - 1) * pairEnergy x := by
    intro x hx
    let subsets := (Finset.univ : Finset (Fin M₂)).powersetCard M₁
    have hcard_pos : 0 < subsets.card := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact Nat.choose_pos hM₁₂
    -- For each I ∈ subsets, define the subcode energy E_sub I
    let w : Fin M₂ → Fin M₂ → ℝ := fun i j => Real.exp (-sqDist (x i) (x j) / 8)
    let Esub : Finset (Fin M₂) → ℝ := fun I =>
      (1 / (M₁ : ℝ)) * ∑ i ∈ I, ∑ j ∈ I.erase i, w i j
    -- Every I ∈ subsets gives a spherical code of size M₁ with pairEnergy = Esub I
    have hSmin_le_I : ∀ I ∈ subsets, Smin n M₁ P ≤ Esub I := by
      intro I hI
      have hIcard : I.card = M₁ := (Finset.mem_powersetCard.mp hI).2
      let eI : Fin M₁ ≃ I := (I.equivFin.trans (finCongr hIcard)).symm
      let y : Fin M₁ → Fin n → ℝ := fun k => x (eI k).1
      have hy : IsSphericalCode n M₁ P y := fun k => hx (eI k).1
      have hpe : pairEnergy y = Esub I := by
        unfold pairEnergy Esub w y
        congr 1
        rw [← Finset.sum_coe_sort I (fun i => ∑ j ∈ I.erase i, Real.exp (-sqDist (x i) (x j) / 8))]
        rw [← Equiv.sum_comp eI]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        have hbij : ∑ j ∈ Finset.univ.erase k, Real.exp (-sqDist (x (eI k).1) (x (eI j).1) / 8) =
            ∑ b ∈ I.erase (eI k).1, Real.exp (-sqDist (x (eI k).1) (x b) / 8) := by
          refine Finset.sum_bij (fun j _ => (eI j).1) ?_ ?_ ?_ ?_
          · intro j hj
            exact Finset.mem_erase.mpr ⟨fun heq => (Finset.ne_of_mem_erase hj) (eI.injective (Subtype.ext heq)), (eI j).2⟩
          · intro j₁ _ j₂ _ heq; exact eI.injective (Subtype.ext heq)
          · intro b hb
            refine ⟨eI.symm ⟨b, Finset.mem_of_mem_erase hb⟩, ?_, by simp⟩
            exact Finset.mem_erase.mpr ⟨fun heq => (Finset.ne_of_mem_erase hb) (by
              have := congr_arg (fun t => (eI t).1) heq; simpa using this), Finset.mem_univ _⟩
          · intro j _; rfl
        exact hbij
      rw [← hpe]
      exact csInf_le hbdd1 ⟨y, hy, rfl⟩
    -- Exact double counting: ∑_{I ∈ subsets} Esub I = subsets.card * ((M₁ - 1)/(M₂ - 1)) * pairEnergy x
    have hsum_Esub : ∑ I ∈ subsets, Esub I =
        (subsets.card : ℝ) * (((M₁ : ℝ) - 1) / ((M₂ : ℝ) - 1) * pairEnergy x) := by
      unfold Esub
      rw [← Finset.mul_sum]
      have hdouble : ∑ I ∈ subsets, ∑ i ∈ I, ∑ j ∈ I.erase i, w i j =
          (Nat.choose (M₂ - 2) (M₁ - 2) : ℝ) * ∑ i : Fin M₂, ∑ j ∈ Finset.univ.erase i, w i j := by
        have h1 : ∀ I ∈ subsets, ∑ i ∈ I, ∑ j ∈ I.erase i, w i j =
            ∑ i : Fin M₂, ∑ j ∈ Finset.univ.erase i, if i ∈ I ∧ j ∈ I then w i j else 0 := by
          intro I _
          have hinner : ∀ i : Fin M₂, (if i ∈ I then ∑ j ∈ I.erase i, w i j else 0) =
              ∑ j ∈ Finset.univ.erase i, if i ∈ I ∧ j ∈ I then w i j else 0 := by
            intro i
            by_cases hi : i ∈ I
            · simp only [hi, true_and, ite_true]
              rw [Finset.sum_ite_mem]
              congr 1; ext j; simp [Finset.mem_erase]
            · simp [hi]
          calc ∑ i ∈ I, ∑ j ∈ I.erase i, w i j
              = ∑ i : Fin M₂, if i ∈ I then ∑ j ∈ I.erase i, w i j else 0 := by
                rw [Finset.sum_ite_mem, Finset.univ_inter]
            _ = ∑ i : Fin M₂, ∑ j ∈ Finset.univ.erase i, if i ∈ I ∧ j ∈ I then w i j else 0 :=
                Finset.sum_congr rfl (fun i _ => hinner i)
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        have hswap : ∀ i : Fin M₂,
            ∑ I ∈ subsets, ∑ j ∈ Finset.univ.erase i, (if i ∈ I ∧ j ∈ I then w i j else 0) =
            (Nat.choose (M₂ - 2) (M₁ - 2) : ℝ) * ∑ j ∈ Finset.univ.erase i, w i j := by
          intro i
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j hj => ?_)
          have hij : j ≠ i := Finset.ne_of_mem_erase hj
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          congr 1
          have hcnt : (subsets.filter (fun I => i ∈ I ∧ j ∈ I)).card = Nat.choose (M₂ - 2) (M₁ - 2) := by
            have hbij : (subsets.filter (fun I => i ∈ I ∧ j ∈ I)).card =
                (((Finset.univ.erase i).erase j).powersetCard (M₁ - 2)).card := by
              refine Finset.card_bij (fun I _ => (I.erase i).erase j) ?_ ?_ ?_
              · intro I hI
                simp only [Finset.mem_filter, subsets, Finset.mem_powersetCard] at hI
                simp only [Finset.mem_powersetCard]
                refine ⟨fun a ha => ?_, ?_⟩
                · simp only [Finset.mem_erase] at ha ⊢
                  exact ⟨ha.1, ha.2.1, Finset.mem_univ a⟩
                · have hj_in : j ∈ I.erase i := Finset.mem_erase.mpr ⟨hij, hI.2.2⟩
                  rw [Finset.card_erase_of_mem hj_in, Finset.card_erase_of_mem hI.2.1, hI.1.2]
                  omega
              · intro I₁ hI₁ I₂ hI₂ heq
                have h1 := (Finset.mem_filter.mp hI₁).2
                have h2 := (Finset.mem_filter.mp hI₂).2
                have hj1 : j ∈ I₁.erase i := Finset.mem_erase.mpr ⟨hij, h1.2⟩
                have hj2 : j ∈ I₂.erase i := Finset.mem_erase.mpr ⟨hij, h2.2⟩
                have hstep : I₁.erase i = I₂.erase i := by
                  rw [← Finset.insert_erase hj1, ← Finset.insert_erase hj2, heq]
                rw [← Finset.insert_erase h1.1, ← Finset.insert_erase h2.1, hstep]
              · intro T hT
                simp only [Finset.mem_powersetCard] at hT
                have hjT : j ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
                have hiT : i ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hT.1 h))).1 rfl
                have hi_ins : i ∉ insert j T := by simp [hij.symm, hiT]
                refine ⟨insert i (insert j T), ?_, ?_⟩
                · simp only [Finset.mem_filter, subsets, Finset.mem_powersetCard, Finset.mem_insert,
                    true_or, or_true, and_true]
                  refine ⟨Finset.subset_univ _, ?_⟩
                  rw [Finset.card_insert_of_notMem hi_ins, Finset.card_insert_of_notMem hjT, hT.2]
                  omega
                · rw [Finset.erase_insert hi_ins, Finset.erase_insert hjT]
            rw [hbij, Finset.card_powersetCard,
              Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩),
              Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
            rfl
          exact_mod_cast hcnt
        simp_rw [hswap, ← Finset.mul_sum]
      rw [hdouble]
      unfold pairEnergy w
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      have hbinomR : (M₂ : ℝ) * ((M₂ : ℝ) - 1) * (Nat.choose (M₂ - 2) (M₁ - 2) : ℝ) =
          (M₁ : ℝ) * ((M₁ : ℝ) - 1) * (Nat.choose M₂ M₁ : ℝ) := by
        have hnat := mul_mul_choose_sub_two hM₁ hM₁₂
        have hcast : ((M₂ * (M₂ - 1) * Nat.choose (M₂ - 2) (M₁ - 2) : ℕ) : ℝ) =
            ((M₁ * (M₁ - 1) * Nat.choose M₂ M₁ : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast [Nat.cast_sub (by omega : 1 ≤ M₂), Nat.cast_sub (by omega : 1 ≤ M₁)] at hcast
        exact hcast
      have hcoeff : (1 / (M₁ : ℝ)) * (Nat.choose (M₂ - 2) (M₁ - 2) : ℝ) =
          (Nat.choose M₂ M₁ : ℝ) * (((M₁ : ℝ) - 1) / ((M₂ : ℝ) - 1) * (1 / (M₂ : ℝ))) := by
        field_simp [hM₁_pos.ne', hM₂_pos.ne', hM₂_sub.ne']
        linarith
      calc (1 / (M₁ : ℝ)) * ((Nat.choose (M₂ - 2) (M₁ - 2) : ℝ) *
              ∑ i : Fin M₂, ∑ j ∈ Finset.univ.erase i, Real.exp (-sqDist (x i) (x j) / 8))
          = ((1 / (M₁ : ℝ)) * (Nat.choose (M₂ - 2) (M₁ - 2) : ℝ)) *
              ∑ i : Fin M₂, ∑ j ∈ Finset.univ.erase i, Real.exp (-sqDist (x i) (x j) / 8) := by ring
        _ = (Nat.choose M₂ M₁ : ℝ) * (((M₁ : ℝ) - 1) / ((M₂ : ℝ) - 1) * (1 / (M₂ : ℝ))) *
              ∑ i : Fin M₂, ∑ j ∈ Finset.univ.erase i, Real.exp (-sqDist (x i) (x j) / 8) := by rw [hcoeff]
        _ = (Nat.choose M₂ M₁ : ℝ) * (((M₁ : ℝ) - 1) / ((M₂ : ℝ) - 1) *
              (1 / (M₂ : ℝ) * ∑ i : Fin M₂, ∑ j ∈ Finset.univ.erase i,
                Real.exp (-sqDist (x i) (x j) / 8))) := by ring
    -- Since Smin(n, M₁, P) ≤ Esub I for every I ∈ subsets, average gives Smin ≤ ((M₁-1)/(M₂-1)) * S(x)
    have hsum_le : (subsets.card : ℝ) * Smin n M₁ P ≤ ∑ I ∈ subsets, Esub I := by
      calc (subsets.card : ℝ) * Smin n M₁ P
          = ∑ _I ∈ subsets, Smin n M₁ P := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ I ∈ subsets, Esub I := Finset.sum_le_sum hSmin_le_I
    rw [hsum_Esub] at hsum_le
    have hc_pos : (0 : ℝ) < subsets.card := by exact_mod_cast hcard_pos
    exact le_of_mul_le_mul_left hsum_le hc_pos
  -- Take sInf over x
  have hle_sInf : Smin n M₁ P / (((M₁ : ℝ) - 1) / ((M₂ : ℝ) - 1)) ≤ Smin n M₂ P := by
    refine le_csInf hne2 ?_
    rintro s ⟨x, hx, rfl⟩
    rw [div_le_iff₀ (div_pos hM₁_sub hM₂_sub)]
    linarith [hfor_all x hx]
  have hmul := (div_le_iff₀ (div_pos hM₁_sub hM₂_sub)).mp hle_sInf
  have hrew : Smin n M₂ P * (((M₁ : ℝ) - 1) / ((M₂ : ℝ) - 1)) =
      Smin n M₂ P / ((M₂ : ℝ) - 1) * ((M₁ : ℝ) - 1) := by ring
  linarith

/-- **Proposition 1(1) (Asymptotic monotonicity of `G±(R, P) + R`):**
    For `0 < R₁ ≤ R₂` and `P > 0`, `G⁻(R₂, P) + R₂ ≤ G⁻(R₁, P) + R₁` and
    `G⁺(R₂, P) + R₂ ≤ G⁺(R₁, P) + R₁`. -/
theorem proposition1_G_slope
    {P R₁ R₂ : ℝ} (hP : 0 < P) (hR₁ : 0 < R₁) (hR₁₂ : R₁ ≤ R₂) :
    Gminus R₂ P + R₂ ≤ Gminus R₁ P + R₁ ∧ Gplus R₂ P + R₂ ≤ Gplus R₁ P + R₁ := by
  have hR₂ : 0 < R₂ := lt_of_lt_of_le hR₁ hR₁₂
  -- Finite-block inequality: Gn n R₂ P + (1/n) log (Mn n R₂ - 1) ≤ Gn n R₁ P + (1/n) log (Mn n R₁ - 1)
  have hfin : ∀ n : ℕ, 1 ≤ n →
      Gn n R₂ P + (1 / (n : ℝ)) * Real.log ((Mn n R₂ : ℝ) - 1) ≤
      Gn n R₁ P + (1 / (n : ℝ)) * Real.log ((Mn n R₁ : ℝ) - 1) := by
    intro n hn
    have hM₁ : 2 ≤ Mn n R₁ := InfoTheory.PaperProofs.AwgnReliabilityFinite.two_le_ceil_exp hn hR₁
    have hM₁₂ : Mn n R₁ ≤ Mn n R₂ :=
      Nat.ceil_mono (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hR₁₂ (Nat.cast_nonneg n)))
    have havg := proposition1_subcode_averaging hn hP hM₁ hM₁₂
    have hM₁_sub : (0 : ℝ) < (Mn n R₁ : ℝ) - 1 := by
      have : (2 : ℝ) ≤ Mn n R₁ := by exact_mod_cast hM₁
      linarith
    have hM₂_sub : (0 : ℝ) < (Mn n R₂ : ℝ) - 1 := by
      have : (2 : ℝ) ≤ Mn n R₂ := by exact_mod_cast (le_trans hM₁ hM₁₂)
      linarith
    -- Positivity of Smin n (Mn n R₁) P
    have hS1_pos : 0 < Smin n (Mn n R₁) P := by
      have hlb : Real.exp (-(n : ℝ) * P / 2) ≤ Smin n (Mn n R₁) P := by
        refine le_csInf ?_ ?_
        · refine ⟨_, fun _ i => if i.1 = 0 then Real.sqrt ((n : ℝ) * P) else 0, ?_, rfl⟩
          intro m; unfold sqNorm
          rw [Finset.sum_eq_single ⟨0, hn⟩]
          · simp only [↓reduceIte, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) * P)]
          · intro b _ hb; have : b.1 ≠ 0 := fun h => hb (Fin.ext h); simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rintro s ⟨x, hx, rfl⟩
          unfold pairEnergy
          have hMpos : (0 : ℝ) < Mn n R₁ := by exact_mod_cast (by omega : 0 < Mn n R₁)
          have hsum1 : ∀ i : Fin (Mn n R₁),
              Real.exp (-(n : ℝ) * P / 2) ≤
              ∑ j ∈ Finset.univ.erase i, Real.exp (-sqDist (x i) (x j) / 8) := by
            intro i
            have hcard : 1 ≤ (Finset.univ.erase i).card := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
              omega
            calc Real.exp (-(n : ℝ) * P / 2)
                ≤ ((Finset.univ.erase i).card : ℝ) * Real.exp (-(n : ℝ) * P / 2) := by
                  have : (1 : ℝ) ≤ (Finset.univ.erase i).card := by exact_mod_cast hcard
                  nlinarith [Real.exp_pos (-(n : ℝ) * P / 2)]
              _ = ∑ _j ∈ Finset.univ.erase i, Real.exp (-(n : ℝ) * P / 2) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ _ := Finset.sum_le_sum (fun j _ => Real.exp_le_exp.mpr (by
                  have h4 := InfoTheory.PaperProofs.AwgnReliabilityFinite.sqDist_le (x i) (x j)
                    (hx i).le (hx j).le
                  unfold sqDist; linarith))
          have hsum2 : (Mn n R₁ : ℝ) * Real.exp (-(n : ℝ) * P / 2) ≤
              ∑ i : Fin (Mn n R₁), ∑ j ∈ Finset.univ.erase i, Real.exp (-sqDist (x i) (x j) / 8) := by
            calc (Mn n R₁ : ℝ) * Real.exp (-(n : ℝ) * P / 2)
                = ∑ _i : Fin (Mn n R₁), Real.exp (-(n : ℝ) * P / 2) := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              _ ≤ _ := Finset.sum_le_sum (fun i _ => hsum1 i)
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hMpos]; linarith
      exact lt_of_lt_of_le (Real.exp_pos _) hlb
    have hS2_pos : 0 < Smin n (Mn n R₂) P := by
      have h1 : 0 < Smin n (Mn n R₁) P / ((Mn n R₁ : ℝ) - 1) := div_pos hS1_pos hM₁_sub
      have h2 := lt_of_lt_of_le h1 havg
      exact (div_pos_iff_of_pos_right hM₂_sub).mp h2
    have hlog := Real.log_le_log (div_pos hS1_pos hM₁_sub) havg
    rw [Real.log_div hS1_pos.ne' hM₁_sub.ne', Real.log_div hS2_pos.ne' hM₂_sub.ne'] at hlog
    unfold Gn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hmul : -(1 / (n : ℝ)) * (Real.log (Smin n (Mn n R₂) P) - Real.log ((Mn n R₂ : ℝ) - 1)) ≤
        -(1 / (n : ℝ)) * (Real.log (Smin n (Mn n R₁) P) - Real.log ((Mn n R₁ : ℝ) - 1)) :=
      mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (by positivity))
    linarith
  -- (1/n) log (Mn n R - 1) → R as n → ∞
  have hlogM_tendsto : ∀ R : ℝ, 0 < R →
      Tendsto (fun n : ℕ => (1 / (n : ℝ)) * Real.log ((Mn n R : ℝ) - 1)) atTop (𝓝 R) := by
    intro R hR
    have h_ub : ∀ᶠ n : ℕ in atTop, (1 / (n : ℝ)) * Real.log ((Mn n R : ℝ) - 1) ≤ R := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hM2 := InfoTheory.PaperProofs.AwgnReliabilityFinite.two_le_ceil_exp hn hR
      have hpos : (0 : ℝ) < (Mn n R : ℝ) - 1 := by
        have : (2 : ℝ) ≤ Mn n R := by exact_mod_cast hM2
        linarith
      have hlt : (Mn n R : ℝ) - 1 < Real.exp ((n : ℝ) * R) := by
        have := Nat.ceil_lt_add_one (Real.exp_pos ((n : ℝ) * R)).le
        unfold Mn; linarith
      have hlog : Real.log ((Mn n R : ℝ) - 1) ≤ (n : ℝ) * R := by
        calc Real.log ((Mn n R : ℝ) - 1) ≤ Real.log (Real.exp ((n : ℝ) * R)) :=
              Real.log_le_log hpos hlt.le
          _ = (n : ℝ) * R := Real.log_exp _
      have h1 := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 1 / (n : ℝ))
      have h2 : (1 / (n : ℝ)) * ((n : ℝ) * R) = R := by field_simp
      linarith
    have h_lb : ∀ᶠ n : ℕ in atTop, R - Real.log 2 / (n : ℝ) ≤
        (1 / (n : ℝ)) * Real.log ((Mn n R : ℝ) - 1) := by
      obtain ⟨N, hN⟩ := exists_nat_gt (Real.log 2 / R)
      filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
      have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
      have hnN : N ≤ n := le_trans (le_max_left _ _) hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
      have hexp2 : 2 ≤ Real.exp ((n : ℝ) * R) := by
        have h1 : Real.log 2 < (n : ℝ) * R := by
          have hN' : (N : ℝ) ≤ n := by exact_mod_cast hnN
          have := (div_lt_iff₀ hR).mp (lt_of_lt_of_le hN hN')
          linarith
        calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
          _ ≤ Real.exp ((n : ℝ) * R) := Real.exp_le_exp.mpr h1.le
      have hM_ge : Real.exp ((n : ℝ) * R) / 2 ≤ (Mn n R : ℝ) - 1 := by
        have hceil : Real.exp ((n : ℝ) * R) ≤ (Mn n R : ℝ) := Nat.le_ceil _
        linarith
      have hlog := Real.log_le_log (by positivity) hM_ge
      rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at hlog
      have h1 := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 1 / (n : ℝ))
      have h2 : (1 / (n : ℝ)) * ((n : ℝ) * R - Real.log 2) = R - Real.log 2 / (n : ℝ) := by
        field_simp
      linarith
    have hlow_t : Tendsto (fun n : ℕ => R - Real.log 2 / (n : ℝ)) atTop (𝓝 R) := by
      have h0 : Tendsto (fun n : ℕ => Real.log 2 / (n : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (Real.log 2)
      simpa using tendsto_const_nhds.sub h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_t tendsto_const_nhds h_lb h_ub
  -- Helper: liminf/limsup shift by constant
  have hliminf_add : ∀ (f : ℕ → ℝ) (c : ℝ),
      IsBoundedUnder (· ≤ ·) atTop f → IsBoundedUnder (· ≥ ·) atTop f →
      liminf (fun n => f n + c) atTop = liminf f atTop + c := by
    intro f c hf_ub hf_lb
    have hbdd_ub : IsBoundedUnder (· ≤ ·) atTop (fun n => f n + c) := by
      obtain ⟨B, hB⟩ := hf_ub; rw [Filter.eventually_map] at hB
      exact ⟨B + c, Filter.eventually_map.mpr (hB.mono fun _ h => by linarith)⟩
    have hbdd_lb : IsBoundedUnder (· ≥ ·) atTop (fun n => f n + c) := by
      obtain ⟨B, hB⟩ := hf_lb; rw [Filter.eventually_map] at hB
      exact ⟨B + c, Filter.eventually_map.mpr (hB.mono fun _ h => by linarith)⟩
    apply le_antisymm
    · by_contra hlt; push Not at hlt
      set δ := (liminf (fun n => f n + c) atTop - (liminf f atTop + c)) / 2 with hδ_def
      have hδ : 0 < δ := by linarith
      have hev := Filter.eventually_lt_of_lt_liminf (by linarith : liminf f atTop + c + δ < liminf (fun n => f n + c) atTop) hbdd_lb
      have hle : liminf f atTop + δ ≤ liminf f atTop :=
        le_liminf_of_le hf_ub.isCoboundedUnder_ge (hev.mono fun n hn => by linarith)
      linarith
    · by_contra hlt; push Not at hlt
      set δ := (liminf f atTop + c - liminf (fun n => f n + c) atTop) / 2 with hδ_def
      have hδ : 0 < δ := by linarith
      have hev := Filter.eventually_lt_of_lt_liminf (by linarith : liminf f atTop - δ < liminf f atTop) hf_lb
      have hle : liminf f atTop - δ + c ≤ liminf (fun n => f n + c) atTop :=
        le_liminf_of_le hbdd_ub.isCoboundedUnder_ge (hev.mono fun n hn => by linarith)
      linarith
  have hlimsup_add : ∀ (f : ℕ → ℝ) (c : ℝ),
      IsBoundedUnder (· ≤ ·) atTop f → IsBoundedUnder (· ≥ ·) atTop f →
      limsup (fun n => f n + c) atTop = limsup f atTop + c := by
    intro f c hf_ub hf_lb
    have hbdd_ub : IsBoundedUnder (· ≤ ·) atTop (fun n => f n + c) := by
      obtain ⟨B, hB⟩ := hf_ub; rw [Filter.eventually_map] at hB
      exact ⟨B + c, Filter.eventually_map.mpr (hB.mono fun _ h => by linarith)⟩
    have hbdd_lb : IsBoundedUnder (· ≥ ·) atTop (fun n => f n + c) := by
      obtain ⟨B, hB⟩ := hf_lb; rw [Filter.eventually_map] at hB
      exact ⟨B + c, Filter.eventually_map.mpr (hB.mono fun _ h => by linarith)⟩
    apply le_antisymm
    · by_contra hlt; push Not at hlt
      set δ := (limsup (fun n => f n + c) atTop - (limsup f atTop + c)) / 2 with hδ_def
      have hδ : 0 < δ := by linarith
      have hfreq := Filter.frequently_lt_of_lt_limsup hbdd_lb.isCoboundedUnder_le
        (by linarith : limsup f atTop + c + δ < limsup (fun n => f n + c) atTop)
      have hle : limsup f atTop + δ ≤ limsup f atTop :=
        Filter.le_limsup_of_frequently_le (hfreq.mono fun n hn => by linarith) hf_ub
      linarith
    · by_contra hlt; push Not at hlt
      set δ := (limsup f atTop + c - limsup (fun n => f n + c) atTop) / 2 with hδ_def
      have hδ : 0 < δ := by linarith
      have hfreq := Filter.frequently_lt_of_lt_limsup hf_lb.isCoboundedUnder_le
        (by linarith : limsup f atTop - δ < limsup f atTop)
      have hle : limsup f atTop - δ + c ≤ limsup (fun n => f n + c) atTop :=
        Filter.le_limsup_of_frequently_le (hfreq.mono fun n hn => by linarith) hbdd_ub
      linarith
  -- Pass to liminf and limsup
  have hlim_add : ∀ R : ℝ, 0 < R →
      liminf (fun n => Gn n R P + (1 / (n : ℝ)) * Real.log ((Mn n R : ℝ) - 1)) atTop =
        Gminus R P + R ∧
      limsup (fun n => Gn n R P + (1 / (n : ℝ)) * Real.log ((Mn n R : ℝ) - 1)) atTop =
        Gplus R P + R := by
    intro R hR
    have ht := hlogM_tendsto R hR
    have hbdd := isBoundedUnder_Gn hR hP
    have hbdd_sum_ub : IsBoundedUnder (· ≤ ·) atTop
        (fun n => Gn n R P + (1 / (n : ℝ)) * Real.log ((Mn n R : ℝ) - 1)) := by
      obtain ⟨B, hB⟩ := hbdd.1; rw [Filter.eventually_map] at hB
      refine ⟨B + (R + 1), Filter.eventually_map.mpr ?_⟩
      filter_upwards [hB, ht.eventually (Iio_mem_nhds (by linarith : R < R + 1))] with n hn1 hn2
      linarith
    have hbdd_sum_lb : IsBoundedUnder (· ≥ ·) atTop
        (fun n => Gn n R P + (1 / (n : ℝ)) * Real.log ((Mn n R : ℝ) - 1)) := by
      obtain ⟨B, hB⟩ := hbdd.2; rw [Filter.eventually_map] at hB
      refine ⟨B + (R - 1), Filter.eventually_map.mpr ?_⟩
      filter_upwards [hB, ht.eventually (Ioi_mem_nhds (by linarith : R - 1 < R))] with n hn1 hn2
      linarith
    have hbdd_const_ub : ∀ c : ℝ, IsBoundedUnder (· ≤ ·) atTop (fun n => Gn n R P + c) := by
      intro c; obtain ⟨B, hB⟩ := hbdd.1; rw [Filter.eventually_map] at hB
      exact ⟨B + c, Filter.eventually_map.mpr (hB.mono fun _ hn => by linarith)⟩
    have hbdd_const_lb : ∀ c : ℝ, IsBoundedUnder (· ≥ ·) atTop (fun n => Gn n R P + c) := by
      intro c; obtain ⟨B, hB⟩ := hbdd.2; rw [Filter.eventually_map] at hB
      exact ⟨B + c, Filter.eventually_map.mpr (hB.mono fun _ hn => by linarith)⟩
    constructor
    · apply le_antisymm
      · by_contra hlt; push Not at hlt
        set δ := (liminf (fun n => Gn n R P + (1 / (n : ℝ)) * Real.log ((Mn n R : ℝ) - 1)) atTop -
          (Gminus R P + R)) / 2 with hδ_def
        have hδ : 0 < δ := by linarith
        have hev_g := ht.eventually (Iio_mem_nhds (by linarith : R < R + δ))
        have hle : liminf (fun n => Gn n R P + (1 / (n : ℝ)) * Real.log ((Mn n R : ℝ) - 1)) atTop ≤
            liminf (fun n => Gn n R P + (R + δ)) atTop :=
          liminf_le_liminf (hev_g.mono (fun n hn => by linarith))
            hbdd_sum_lb (hbdd_const_ub (R + δ)).isCoboundedUnder_ge
        have hconst : liminf (fun n => Gn n R P + (R + δ)) atTop = Gminus R P + (R + δ) :=
          hliminf_add (fun n => Gn n R P) (R + δ) hbdd.1 hbdd.2
        linarith
      · by_contra hlt; push Not at hlt
        set δ := ((Gminus R P + R) -
          liminf (fun n => Gn n R P + (1 / (n : ℝ)) * Real.log ((Mn n R : ℝ) - 1)) atTop) / 2 with hδ_def
        have hδ : 0 < δ := by linarith
        have hev_g := ht.eventually (Ioi_mem_nhds (by linarith : R - δ < R))
        have hle : liminf (fun n => Gn n R P + (R - δ)) atTop ≤
            liminf (fun n => Gn n R P + (1 / (n : ℝ)) * Real.log ((Mn n R : ℝ) - 1)) atTop :=
          liminf_le_liminf (hev_g.mono (fun n hn => by linarith))
            (hbdd_const_lb (R - δ)) hbdd_sum_ub.isCoboundedUnder_ge
        have hconst : liminf (fun n => Gn n R P + (R - δ)) atTop = Gminus R P + (R - δ) :=
          hliminf_add (fun n => Gn n R P) (R - δ) hbdd.1 hbdd.2
        linarith
    · apply le_antisymm
      · by_contra hlt; push Not at hlt
        set δ := (limsup (fun n => Gn n R P + (1 / (n : ℝ)) * Real.log ((Mn n R : ℝ) - 1)) atTop -
          (Gplus R P + R)) / 2 with hδ_def
        have hδ : 0 < δ := by linarith
        have hev_g := ht.eventually (Iio_mem_nhds (by linarith : R < R + δ))
        have hle : limsup (fun n => Gn n R P + (1 / (n : ℝ)) * Real.log ((Mn n R : ℝ) - 1)) atTop ≤
            limsup (fun n => Gn n R P + (R + δ)) atTop :=
          limsup_le_limsup (hev_g.mono (fun n hn => by linarith))
            hbdd_sum_lb.isCoboundedUnder_le (hbdd_const_ub (R + δ))
        have hconst : limsup (fun n => Gn n R P + (R + δ)) atTop = Gplus R P + (R + δ) :=
          hlimsup_add (fun n => Gn n R P) (R + δ) hbdd.1 hbdd.2
        linarith
      · by_contra hlt; push Not at hlt
        set δ := ((Gplus R P + R) -
          limsup (fun n => Gn n R P + (1 / (n : ℝ)) * Real.log ((Mn n R : ℝ) - 1)) atTop) / 2 with hδ_def
        have hδ : 0 < δ := by linarith
        have hev_g := ht.eventually (Ioi_mem_nhds (by linarith : R - δ < R))
        have hle : limsup (fun n => Gn n R P + (R - δ)) atTop ≤
            limsup (fun n => Gn n R P + (1 / (n : ℝ)) * Real.log ((Mn n R : ℝ) - 1)) atTop :=
          limsup_le_limsup (hev_g.mono (fun n hn => by linarith))
            (hbdd_const_lb (R - δ)).isCoboundedUnder_le hbdd_sum_ub
        have hconst : limsup (fun n => Gn n R P + (R - δ)) atTop = Gplus R P + (R - δ) :=
          hlimsup_add (fun n => Gn n R P) (R - δ) hbdd.1 hbdd.2
        linarith
  have h1 := hlim_add R₁ hR₁
  have h2 := hlim_add R₂ hR₂
  have hbdd1_up : IsBoundedUnder (· ≤ ·) atTop
      (fun n => Gn n R₁ P + (1 / (n : ℝ)) * Real.log ((Mn n R₁ : ℝ) - 1)) := by
    obtain ⟨B, hB⟩ := (isBoundedUnder_Gn hR₁ hP).1; rw [Filter.eventually_map] at hB
    refine ⟨B + (R₁ + 1), Filter.eventually_map.mpr ?_⟩
    filter_upwards [hB, (hlogM_tendsto R₁ hR₁).eventually (Iio_mem_nhds (by linarith : R₁ < R₁ + 1))] with n h1 h2
    linarith
  have hbdd2_lo : IsBoundedUnder (· ≥ ·) atTop
      (fun n => Gn n R₂ P + (1 / (n : ℝ)) * Real.log ((Mn n R₂ : ℝ) - 1)) := by
    obtain ⟨B, hB⟩ := (isBoundedUnder_Gn hR₂ hP).2; rw [Filter.eventually_map] at hB
    refine ⟨B + (R₂ - 1), Filter.eventually_map.mpr ?_⟩
    filter_upwards [hB, (hlogM_tendsto R₂ hR₂).eventually (Ioi_mem_nhds (by linarith : R₂ - 1 < R₂))] with n h1 h2
    linarith
  constructor
  · rw [← h2.1, ← h1.1]
    exact liminf_le_liminf (Filter.eventually_atTop.mpr ⟨1, hfin⟩) hbdd2_lo hbdd1_up.isCoboundedUnder_ge
  · rw [← h2.2, ← h1.2]
    exact limsup_le_limsup (Filter.eventually_atTop.mpr ⟨1, hfin⟩) hbdd2_lo.isCoboundedUnder_le hbdd1_up

/-! ### Proposition 1(2): Schoenberg Positive-Definite Kernel Lower Bound -/

set_option maxHeartbeats 600000 in
/-- **Proposition 1(2) (Positive-definite kernel converse):**
    For every dimension at least two and each code of size at least two, the
    pair energy is bounded below by the classical spherical moment times the
    code size, minus the diagonal contribution. -/
theorem proposition1_pd_kernel
    {n M : ℕ} {P : ℝ} (hn : 2 ≤ n) (hM : 2 ≤ M) (hP : 0 < P)
    (marginal : UniformSphereMarginal n)
    (x : Fin M → Fin n → ℝ) (hx : IsSphericalCode n M P x) :
    (M : ℝ) * sphereExpTilt n ((n : ℝ) * P / 4) - 1 ≤ pairEnergy x := by
  have hnP_pos : 0 < (n : ℝ) * P := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  set rad := Real.sqrt ((n : ℝ) * P) with hrad
  have hrad_pos : 0 < rad := Real.sqrt_pos.mpr hnP_pos
  let v : Fin M → Fin n → ℝ := fun m i => x m i / rad
  have hv : ∀ m, OnUnitSphere (v m) := by
    intro m; unfold OnUnitSphere sqNorm v
    simp_rw [div_pow, ← Finset.sum_div, hrad, Real.sq_sqrt hnP_pos.le]
    exact (div_eq_one_iff_eq hnP_pos.ne').mpr (hx m)
  set c := (n : ℝ) * P / 4 with hc
  have hc_pos : 0 < c := by positivity
  -- Key identity: (1/M) + (1/M) * pairEnergy x = (1/M²) ∑_{i,j} exp(-c(1 - ⟨v_i, v_j⟩))
  have hsum_id : (1 / (M : ℝ)) + (1 / (M : ℝ)) * pairEnergy x =
      (1 / ((M : ℝ) ^ 2)) * ∑ i : Fin M, ∑ j : Fin M, Real.exp (-c * (1 - innerProd (v i) (v j))) := by
    have hdist_eq : ∀ i j : Fin M, -sqDist (x i) (x j) / 8 = -c * (1 - innerProd (v i) (v j)) := by
      intro i j
      rw [sqDist_eq_expand, hx i, hx j]
      have hip : innerProd (x i) (x j) = (n : ℝ) * P * innerProd (v i) (v j) := by
        unfold innerProd v
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        have hsq : rad ^ 2 = (n : ℝ) * P := Real.sq_sqrt hnP_pos.le
        rw [div_mul_div_comm, ← sq, hsq]
        field_simp [hnP_pos.ne']
      rw [hip, hc]; ring
    have hdiag : ∀ i : Fin M, ∑ j : Fin M, Real.exp (-c * (1 - innerProd (v i) (v j))) =
        1 + ∑ j ∈ Finset.univ.erase i, Real.exp (-sqDist (x i) (x j) / 8) := by
      intro i
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have h1 : innerProd (v i) (v i) = 1 := by rw [innerProd_self]; exact hv i
      rw [h1, sub_self, mul_zero, Real.exp_zero]
      congr 1
      exact Finset.sum_congr rfl (fun j _ => by rw [hdist_eq i j])
    simp_rw [hdiag, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    unfold pairEnergy
    set S_off := ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, Real.exp (-sqDist (x i) (x j) / 8)
    field_simp [hM_pos.ne']
  have hkernel : sphereExpTilt n c ≤
      (1 / ((M : ℝ) ^ 2)) * ∑ i : Fin M, ∑ j : Fin M,
        Real.exp (-c * (1 - innerProd (v i) (v j))) := by
    simpa only [one_div, inv_pow] using sphere_kernel_le_empirical
      (by omega : 1 ≤ M) hc_pos.le v hv marginal
  rw [← hsum_id] at hkernel
  have hmul := mul_le_mul_of_nonneg_left hkernel hM_pos.le
  have hlhs_eq : (M : ℝ) * (1 / (M : ℝ) + 1 / (M : ℝ) * pairEnergy x) = 1 + pairEnergy x := by
    field_simp [hM_pos.ne']
  linarith

/-! ### Theorem 2(1): Four-Way Algebraic Identity for `R_0(P)` -/

set_option maxHeartbeats 600000 in
/-- **Theorem 2(1) (Four-way closed-form identity for Gallager's cutoff rate `R_0(P)`):**
    For every `P > 0`, with `S = √(1 + P²/4)`:
    `R_0(P) = E_ex(R_x(P), P) + R_x(P) = E_sp(R_crit(P), P) + R_crit(P) = ½ ln((1+S)/2) + P/4 - (S-1)/2`. -/
theorem theorem2_R0_fourway {P : ℝ} (hP : 0 < P) :
    let S := Real.sqrt (1 + P ^ 2 / 4)
    R0_var P = Eex (Rx P) P + Rx P ∧
    Eex (Rx P) P + Rx P = Esp (Rcrit P) P + Rcrit P ∧
    Esp (Rcrit P) P + Rcrit P = (1 / 2 : ℝ) * Real.log ((1 + S) / 2) + P / 4 - (S - 1) / 2 := by
  intro S
  have hSsq : S ^ 2 = 1 + P ^ 2 / 4 := Real.sq_sqrt (by positivity)
  have hS1 : 1 < S := by rw [show S = Real.sqrt (1 + P ^ 2 / 4) from rfl, Real.lt_sqrt zero_le_one]; nlinarith
  set tstar := (S - 1) / (P / 2) with htstar
  have ht0 : 0 < tstar := div_pos (by linarith) (by linarith)
  have ht1 : tstar < 1 := by
    rw [htstar, div_lt_one (by linarith)]
    have : S < 1 + P / 2 := by
      rw [show S = Real.sqrt (1 + P ^ 2 / 4) from rfl, Real.sqrt_lt' (by linarith)]; nlinarith
    linarith
  have h1t2 : 1 - tstar ^ 2 = 2 / (S + 1) := by
    rw [htstar]
    field_simp [hP.ne', (show S + 1 ≠ 0 by linarith)]
    nlinarith [hSsq]
  -- Part A: Eex (Rx P) P + Rx P = (1/2) log ((1 + S)/2) + P/4 - (S - 1)/2
  have hExRx : Eex (Rx P) P + Rx P = (1 / 2 : ℝ) * Real.log ((1 + S) / 2) + P / 4 - (S - 1) / 2 := by
    have hRx : Rx P = (1 / 2 : ℝ) * Real.log ((1 + S) / 2) := by
      unfold Rx awgnExpurgatedRateLimit; congr 2; ring
    have hexp : Real.exp (-2 * Rx P) = 2 / (1 + S) := by
      rw [hRx, show -2 * ((1 / 2 : ℝ) * Real.log ((1 + S) / 2)) = -Real.log ((1 + S) / 2) by ring,
        Real.exp_neg, Real.exp_log (by linarith)]
      field_simp [(show 1 + S ≠ 0 by linarith)]
    have hEex : Eex (Rx P) P = P / 4 - (S - 1) / 2 := by
      unfold Eex awgnExpurgatedExponent
      rw [hexp]
      have h1m' : 1 - 2 / (1 + S) = tstar ^ 2 := by
        have := h1t2; rw [show S + 1 = 1 + S by ring] at this; linarith
      rw [h1m', Real.sqrt_sq ht0.le, htstar]
      field_simp [hP.ne']; ring
    linarith
  -- Part B: R0_var P = Eex (Rx P) P + Rx P via unique minimizer tstar of g(t) = (P/4)(1-t) - ½ ln(1-t²)
  have hR0_eq : R0_var P = (1 / 2 : ℝ) * Real.log ((1 + S) / 2) + P / 4 - (S - 1) / 2 := by
    let g : ℝ → ℝ := fun t => (P / 4) * (1 - t) - (1 / 2 : ℝ) * Real.log (1 - t ^ 2)
    have hgtstar : g tstar = (1 / 2 : ℝ) * Real.log ((1 + S) / 2) + P / 4 - (S - 1) / 2 := by
      simp only [g, h1t2]
      rw [show (2 : ℝ) / (S + 1) = ((1 + S) / 2)⁻¹ by field_simp [(show 1 + S ≠ 0 by linarith)]; ring,
        Real.log_inv, htstar]
      field_simp [hP.ne']; ring
    -- Show g(tstar) ≤ g(t) for all t ∈ (-1, 1) using g'(t) = -P/4 + t/(1-t²)
    have hmin : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, g tstar ≤ g t := by
      intro t ht
      -- g(t) - g(tstar) = (P/4)(tstar - t) - ½ ln((1-t²)/(1-tstar²))
      -- Use ln(u) ≤ u - 1 for u = (1-t²)/(1-tstar²) > 0:
      -- -½ ln((1-t²)/(1-tstar²)) ≥ ½(1 - (1-t²)/(1-tstar²)) = (t² - tstar²) / (2(1 - tstar²))
      -- And P/4 = tstar / (1 - tstar²)!
      -- So (P/4)(tstar - t) + (t² - tstar²)/(2(1-tstar²)) = (t - tstar)² / (2(1-tstar²)) ≥ 0!!
      -- WHOA! Pure 4-line algebraic proof of global optimality without even needing calculus!
      have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have h1ts : 0 < 1 - tstar ^ 2 := by nlinarith
      have hlog : Real.log ((1 - t ^ 2) / (1 - tstar ^ 2)) ≤ (1 - t ^ 2) / (1 - tstar ^ 2) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos h1t h1ts)
      rw [Real.log_div h1t.ne' h1ts.ne'] at hlog
      have hP4 : P / 4 = tstar / (1 - tstar ^ 2) := by
        rw [h1t2, htstar]
        field_simp [hP.ne', (show S + 1 ≠ 0 by linarith)]
        nlinarith [hSsq]
      have hid : (P / 4) * (tstar - t) - (1 / 2 : ℝ) * ((1 - t ^ 2) / (1 - tstar ^ 2) - 1) =
          (t - tstar) ^ 2 / (2 * (1 - tstar ^ 2)) := by
        rw [hP4]; field_simp [h1ts.ne']; ring
      have hnn : 0 ≤ (t - tstar) ^ 2 / (2 * (1 - tstar ^ 2)) := by positivity
      simp only [g]
      linarith
    apply le_antisymm
    · rw [← hgtstar]
      refine csInf_le ⟨g tstar, ?_⟩ ⟨tstar, ⟨by linarith, ht1⟩, rfl⟩
      rintro v ⟨t, ht, rfl⟩; exact hmin t ht
    · rw [← hgtstar]
      refine le_csInf ⟨g tstar, tstar, ⟨by linarith, ht1⟩, rfl⟩ ?_
      rintro v ⟨t, ht, rfl⟩; exact hmin t ht
  -- Part C: Esp (Rcrit P) P + Rcrit P = (1/2) log ((1 + S)/2) + P/4 - (S - 1)/2
  have hEspRc : Esp (Rcrit P) P + Rcrit P = (1 / 2 : ℝ) * Real.log ((1 + S) / 2) + P / 4 - (S - 1) / 2 := by
    set A := 1 + P / 2 + S with hA
    have hA_pos : 0 < A := by positivity
    have hRc_eq : Rcrit P = (1 / 2 : ℝ) * Real.log (A / 2) := by
      unfold Rcrit; congr 2; rw [hA]; ring
    set θ := Real.arcsin (Real.exp (-Rcrit P)) with hθ
    have hsin_eq : Real.sin θ = Real.exp (-Rcrit P) := by
      rw [hθ, Real.sin_arcsin (by linarith [Real.exp_pos (-Rcrit P)])
        (Real.exp_le_one_iff.mpr (by
          have : 0 < Rcrit P := by
            rw [hRc_eq]; have : 1 < A / 2 := by linarith
            exact mul_pos (by norm_num) (Real.log_pos this)
          linarith))]
    have hsin_sq : (Real.sin θ) ^ 2 = 2 / A := by
      rw [hsin_eq, ← Real.exp_nat_mul, Nat.cast_ofNat, hRc_eq,
        show 2 * -((1 / 2 : ℝ) * Real.log (A / 2)) = -Real.log (A / 2) by ring,
        Real.exp_neg, Real.exp_log (by positivity)]
      field_simp [hA_pos.ne']
    have hcos_nn : 0 ≤ Real.cos θ := Real.cos_arcsin_nonneg _
    have hcos_sq : (Real.cos θ) ^ 2 = (P / 2 + S - 1) / A := by
      have hpyth := Real.sin_sq_add_cos_sq θ
      rw [hsin_sq] at hpyth
      field_simp [hA_pos.ne'] at hpyth ⊢
      linarith
    have hPcos_sq : P * (Real.cos θ) ^ 2 = 2 * (S - 1) := by
      rw [hcos_sq, mul_div_assoc', div_eq_iff hA_pos.ne']
      rw [hA]; nlinarith [hSsq]
    have hPcos_p4 : P * (Real.cos θ) ^ 2 + 4 = 2 * (S + 1) := by linarith
    have hsqrtP_cos : Real.sqrt P * Real.cos θ = Real.sqrt (2 * (S - 1)) := by
      have h1 : (Real.sqrt P * Real.cos θ) ^ 2 = 2 * (S - 1) := by
        rw [mul_pow, Real.sq_sqrt hP.le, hPcos_sq]
      rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg P) hcos_nn), h1]
    have hG_eq : G_theta P θ = (Real.sqrt (2 * (S - 1)) + Real.sqrt (2 * (S + 1))) / 2 := by
      unfold G_theta; rw [hsqrtP_cos, hPcos_p4]; ring
    have hprod_sqrt : Real.sqrt (2 * (S - 1)) * Real.sqrt (2 * (S + 1)) = P := by
      rw [← Real.sqrt_mul (by linarith)]
      have h1 : 2 * (S - 1) * (2 * (S + 1)) = P ^ 2 := by nlinarith [hSsq]
      rw [h1, Real.sqrt_sq hP.le]
    have hG_sq : (G_theta P θ) ^ 2 = S + P / 2 := by
      rw [hG_eq]
      have h1 : (Real.sqrt (2 * (S - 1))) ^ 2 = 2 * (S - 1) := Real.sq_sqrt (by linarith)
      have h2 : (Real.sqrt (2 * (S + 1))) ^ 2 = 2 * (S + 1) := Real.sq_sqrt (by linarith)
      have hsq : ((Real.sqrt (2 * (S - 1)) + Real.sqrt (2 * (S + 1))) / 2) ^ 2 =
          ((Real.sqrt (2 * (S - 1))) ^ 2 + 2 * (Real.sqrt (2 * (S - 1)) * Real.sqrt (2 * (S + 1))) +
            (Real.sqrt (2 * (S + 1))) ^ 2) / 4 := by ring
      rw [hsq, h1, h2, hprod_sqrt]; ring
    have hG_pos : 0 < G_theta P θ := by
      rw [hG_eq]; positivity
    have hmid : (1 / 2 : ℝ) * Real.sqrt P * G_theta P θ * Real.cos θ = (S - 1 + P / 2) / 2 := by
      rw [show (1 / 2 : ℝ) * Real.sqrt P * G_theta P θ * Real.cos θ =
          (1 / 2 : ℝ) * ((Real.sqrt P * Real.cos θ) * G_theta P θ) by ring,
        hsqrtP_cos, hG_eq]
      have hsq1 : (Real.sqrt (2 * (S - 1))) ^ 2 = 2 * (S - 1) := Real.sq_sqrt (by linarith)
      have hid : (1 / 2 : ℝ) * (Real.sqrt (2 * (S - 1)) *
          ((Real.sqrt (2 * (S - 1)) + Real.sqrt (2 * (S + 1))) / 2)) =
          ((Real.sqrt (2 * (S - 1))) ^ 2 + Real.sqrt (2 * (S - 1)) * Real.sqrt (2 * (S + 1))) / 4 := by ring
      rw [hid, hsq1, hprod_sqrt]; ring
    have hlogG : Real.log (G_theta P θ * Real.sin θ) =
        (1 / 2 : ℝ) * Real.log (S + P / 2) - Rcrit P := by
      have hsin_pos : 0 < Real.sin θ := by rw [hsin_eq]; exact Real.exp_pos _
      rw [Real.log_mul hG_pos.ne' hsin_pos.ne', hsin_eq, Real.log_exp]
      have h1 : Real.log (G_theta P θ) = (1 / 2 : ℝ) * Real.log (S + P / 2) := by
        have h2 : 2 * Real.log (G_theta P θ) = Real.log (S + P / 2) := by
          rw [← hG_sq, Real.log_pow]; ring
        linarith
      linarith
    have hA_sq : A ^ 2 = 2 * (S + 1) * (S + P / 2) := by
      rw [hA]
      have hid : (1 + P / 2 + S) ^ 2 - 2 * (S + 1) * (S + P / 2) = 1 + P ^ 2 / 4 - S ^ 2 := by ring
      linarith only [hid, hSsq]
    have hlog_comb : Real.log (A / 2) - (1 / 2 : ℝ) * Real.log (S + P / 2) =
        (1 / 2 : ℝ) * Real.log ((1 + S) / 2) := by
      have h1 : (A / 2) ^ 2 = ((1 + S) / 2) * (S + P / 2) := by
        calc (A / 2) ^ 2 = A ^ 2 / 4 := by ring
          _ = (2 * (S + 1) * (S + P / 2)) / 4 := by rw [hA_sq]
          _ = ((1 + S) / 2) * (S + P / 2) := by ring
      have h2 : 2 * Real.log (A / 2) = Real.log ((1 + S) / 2) + Real.log (S + P / 2) := by
        rw [← Real.log_mul (by linarith only [hS1]) (by positivity), ← h1, Real.log_pow]; ring
      linarith only [h2]
    unfold Esp
    change P / 2 - (1 / 2 : ℝ) * Real.sqrt P * G_theta P θ * Real.cos θ -
        Real.log (G_theta P θ * Real.sin θ) + Rcrit P = _
    rw [hmid, hlogG]
    linarith only [hRc_eq, hlog_comb]
  exact ⟨by linarith, by linarith, hEspRc⟩

/-! ### Laplace Asymptotic for `sphereExpTilt` and `G⁻(R, P) ≥ R_0(P) - R` -/

private lemma tendsto_sphereExpTilt_ub {P ε : ℝ} (hP : 0 < P) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      -(1 / (n : ℝ)) * Real.log (sphereExpTilt n ((n : ℝ) * P / 4)) < R0_var P + ε := by
  set S := Real.sqrt (1 + P ^ 2 / 4) with hS
  have hSsq : S ^ 2 = 1 + P ^ 2 / 4 := Real.sq_sqrt (by positivity)
  have hS1 : 1 < S := by rw [hS, Real.lt_sqrt zero_le_one]; nlinarith
  set tstar := (S - 1) / (P / 2) with htstar
  have ht0 : 0 < tstar := div_pos (by linarith) (by linarith)
  have ht1 : tstar < 1 := by
    rw [htstar, div_lt_one (by linarith)]
    have : S < 1 + P / 2 := by rw [hS, Real.sqrt_lt' (by linarith)]; nlinarith
    linarith
  let h : ℝ → ℝ := fun t => (P / 4) * (1 - t) - (1 / 2 : ℝ) * Real.log (1 - t ^ 2)
  have hR0_val : R0_var P = h tstar := by
    have h4 := theorem2_R0_fourway hP
    have h1t2 : 1 - tstar ^ 2 = 2 / (S + 1) := by
      rw [htstar]; field_simp [hP.ne', (show S + 1 ≠ 0 by linarith)]; nlinarith [hSsq]
    have hgt : h tstar = (1 / 2 : ℝ) * Real.log ((1 + S) / 2) + P / 4 - (S - 1) / 2 := by
      simp only [h, h1t2]
      rw [show (2 : ℝ) / (S + 1) = ((1 + S) / 2)⁻¹ by field_simp [(show 1 + S ≠ 0 by linarith)]; ring,
        Real.log_inv, htstar]
      field_simp [hP.ne']; ring
    linarith [h4.1, h4.2.1, h4.2.2]
  have hcont_h : ContinuousAt h tstar := by
    unfold h
    have h1t : 1 - tstar ^ 2 ≠ 0 := by nlinarith
    fun_prop (disch := assumption)
  obtain ⟨δ₀, hδ₀pos, hball⟩ := Metric.continuousAt_iff.mp hcont_h (ε / 2) (by linarith)
  set δ := min (δ₀ / 2) (min (tstar / 2) ((1 - tstar) / 2))
  have hδpos : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have htend : Tendsto (fun n : ℕ =>
      (Real.log (2 / (2 * δ)) + (3 / 2 : ℝ) * Real.log (1 / (1 - (tstar + δ) ^ 2))) / (n : ℝ))
      atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul _
  filter_upwards [Filter.eventually_ge_atTop 6, htend.eventually (gt_mem_nhds (by linarith : 0 < ε / 2))] with n hn hsmall
  have hnR : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hB := beta_integral_bounds (by omega : 3 ≤ n)
  have hsub : Set.Icc (tstar - δ) (tstar + δ) ⊆ Set.Icc (-1 : ℝ) 1 := by
    intro t ht
    have h1 : δ ≤ tstar / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : δ ≤ (1 - tstar) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hexp_nn : 0 ≤ ((n : ℝ) - 3) / 2 := by linarith
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-((n : ℝ) * P / 4) * (1 - t)) *
      (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)) (Set.Icc (-1 : ℝ) 1) volume := by
    refine ContinuousOn.integrableOn_Icc ?_
    exact (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.mul
      (ContinuousOn.rpow_const (continuous_const.sub (continuous_pow 2)).continuousOn
        (fun _ _ => Or.inr hexp_nn))
  have hmono : ∫ t in Set.Icc (tstar - δ) (tstar + δ),
      Real.exp (-((n : ℝ) * P / 4) * (1 - t)) * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) ≤
      ∫ t in Set.Icc (-1 : ℝ) 1,
      Real.exp (-((n : ℝ) * P / 4) * (1 - t)) * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) := by
    refine setIntegral_mono_set hint ?_ (ae_of_all _ hsub)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _)
  have htmax : tstar + δ < 1 := by
    have : δ ≤ (1 - tstar) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have h1max : 0 < 1 - (tstar + δ) ^ 2 := by
    have : 0 < tstar + δ := by linarith
    nlinarith
  have hpt : ∀ t ∈ Set.Icc (tstar - δ) (tstar + δ),
      (1 - (tstar + δ) ^ 2) ^ (3 / 2 : ℝ) * Real.exp (-(n : ℝ) * (R0_var P + ε / 2)) ≤
      Real.exp (-((n : ℝ) * P / 4) * (1 - t)) * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) := by
    intro t ht
    have hdist : dist t tstar < δ₀ := by
      rw [Real.dist_eq, abs_lt]
      have : δ ≤ δ₀ / 2 := min_le_left _ _
      constructor <;> linarith [ht.1, ht.2]
    have hht : h t < R0_var P + ε / 2 := by
      rw [hR0_val]; linarith [(abs_lt.mp (hball hdist)).2]
    have ht_ge0 : 0 < t := by
      have : δ ≤ tstar / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith [ht.1]
    have ht_lt1 : t < 1 := lt_of_le_of_lt ht.2 htmax
    have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht_ge0, ht_lt1]
    have hrpow_ge : Real.exp ((n : ℝ) / 2 * Real.log (1 - t ^ 2)) ≤ (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) := by
      rw [Real.rpow_def_of_pos h1t]
      apply Real.exp_le_exp.mpr
      have hlog_le : Real.log (1 - t ^ 2) ≤ 0 := Real.log_nonpos h1t.le (by nlinarith [sq_nonneg t])
      have hdiff : ((n : ℝ) - 3) / 2 = (n : ℝ) / 2 - 3 / 2 := by ring
      rw [hdiff, mul_sub]
      have hcomm : (n : ℝ) / 2 * Real.log (1 - t ^ 2) = Real.log (1 - t ^ 2) * ((n : ℝ) / 2) := mul_comm _ _
      have : 0 ≤ -(Real.log (1 - t ^ 2) * (3 / 2 : ℝ)) := by nlinarith [hlog_le]
      linarith
    have hcomb : Real.exp (-(n : ℝ) * h t) =
        Real.exp (-((n : ℝ) * P / 4) * (1 - t)) * Real.exp ((n : ℝ) / 2 * Real.log (1 - t ^ 2)) := by
      rw [← Real.exp_add]; congr 1; simp only [h]; ring
    have h1_le : (1 - (tstar + δ) ^ 2) ^ (3 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one h1max.le (by linarith only [sq_nonneg (tstar + δ)]) (by norm_num)
    calc (1 - (tstar + δ) ^ 2) ^ (3 / 2 : ℝ) * Real.exp (-(n : ℝ) * (R0_var P + ε / 2))
        ≤ 1 * Real.exp (-(n : ℝ) * (R0_var P + ε / 2)) :=
          mul_le_mul_of_nonneg_right h1_le (Real.exp_pos _).le
      _ = Real.exp (-(n : ℝ) * (R0_var P + ε / 2)) := one_mul _
      _ ≤ Real.exp (-(n : ℝ) * h t) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hht.le (by linarith only [hnR]))
      _ = Real.exp (-((n : ℝ) * P / 4) * (1 - t)) * Real.exp ((n : ℝ) / 2 * Real.log (1 - t ^ 2)) := hcomb
      _ ≤ Real.exp (-((n : ℝ) * P / 4) * (1 - t)) * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) :=
          mul_le_mul_of_nonneg_left hrpow_ge (Real.exp_pos _).le
  have hint_lb : 2 * δ * ((1 - (tstar + δ) ^ 2) ^ (3 / 2 : ℝ) * Real.exp (-(n : ℝ) * (R0_var P + ε / 2))) ≤
      ∫ t in Set.Icc (-1 : ℝ) 1,
        Real.exp (-((n : ℝ) * P / 4) * (1 - t)) * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) := by
    have hc : ∫ _t in Set.Icc (tstar - δ) (tstar + δ),
        (1 - (tstar + δ) ^ 2) ^ (3 / 2 : ℝ) * Real.exp (-(n : ℝ) * (R0_var P + ε / 2)) =
        2 * δ * ((1 - (tstar + δ) ^ 2) ^ (3 / 2 : ℝ) * Real.exp (-(n : ℝ) * (R0_var P + ε / 2))) := by
      rw [setIntegral_const, measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; ring
    rw [← hc]
    exact (setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (hint.mono_set hsub) measurableSet_Icc hpt).trans hmono
  have htil_lb : (2 * δ / 2) * (1 - (tstar + δ) ^ 2) ^ (3 / 2 : ℝ) *
      Real.exp (-(n : ℝ) * (R0_var P + ε / 2)) ≤ sphereExpTilt n ((n : ℝ) * P / 4) := by
    unfold sphereExpTilt
    rw [le_div_iff₀ hB.1]
    calc (2 * δ / 2) * (1 - (tstar + δ) ^ 2) ^ (3 / 2 : ℝ) * Real.exp (-(n : ℝ) * (R0_var P + ε / 2)) *
          ∫ t in Set.Icc (-1 : ℝ) 1, (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)
        ≤ (2 * δ / 2) * (1 - (tstar + δ) ^ 2) ^ (3 / 2 : ℝ) * Real.exp (-(n : ℝ) * (R0_var P + ε / 2)) * 2 :=
          mul_le_mul_of_nonneg_left hB.2 (by positivity)
      _ = 2 * δ * ((1 - (tstar + δ) ^ 2) ^ (3 / 2 : ℝ) * Real.exp (-(n : ℝ) * (R0_var P + ε / 2))) := by ring
      _ ≤ _ := hint_lb
  have hlog := Real.log_le_log (by positivity) htil_lb
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (by positivity), Real.log_exp,
    Real.log_rpow h1max] at hlog
  have hinv1 : Real.log (2 * δ / 2) = -Real.log (2 / (2 * δ)) := by
    rw [show (2 : ℝ) / (2 * δ) = (2 * δ / 2)⁻¹ by field_simp, Real.log_inv, neg_neg]
  have hinv2 : Real.log (1 - (tstar + δ) ^ 2) = -Real.log (1 / (1 - (tstar + δ) ^ 2)) := by
    rw [one_div, Real.log_inv, neg_neg]
  rw [hinv1, hinv2] at hlog
  have hmul : -(1 / (n : ℝ)) * Real.log (sphereExpTilt n ((n : ℝ) * P / 4)) ≤
      -(1 / (n : ℝ)) * (-Real.log (2 / (2 * δ)) + 3 / 2 * -Real.log (1 / (1 - (tstar + δ) ^ 2)) +
        -(n : ℝ) * (R0_var P + ε / 2)) :=
    mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (by positivity))
  have hrew : -(1 / (n : ℝ)) * (-Real.log (2 / (2 * δ)) + 3 / 2 * -Real.log (1 / (1 - (tstar + δ) ^ 2)) +
      -(n : ℝ) * (R0_var P + ε / 2)) =
      R0_var P + ε / 2 + (Real.log (2 / (2 * δ)) + 3 / 2 * Real.log (1 / (1 - (tstar + δ) ^ 2))) / (n : ℝ) := by
    field_simp; ring
  linarith

private lemma tendsto_sphereExpTilt_lb {P ε : ℝ} (hP : 0 < P) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      R0_var P - ε < -(1 / (n : ℝ)) * Real.log (sphereExpTilt n ((n : ℝ) * P / 4)) := by
  let h : ℝ → ℝ := fun t => (P / 4) * (1 - t) - (1 / 2 : ℝ) * Real.log (1 - t ^ 2)
  have hmin : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, R0_var P ≤ h t := by
    intro t ht
    refine csInf_le ⟨0, ?_⟩ ⟨t, ht, rfl⟩
    rintro v ⟨u, hu, rfl⟩
    have h1u : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hlog : Real.log (1 - u ^ 2) ≤ 0 := Real.log_nonpos h1u.le (by nlinarith [sq_nonneg u])
    nlinarith [hu.2]
  set η := min (1 / 4 : ℝ) (Real.exp (-2 * (R0_var P + 1)) / 2)
  have hηpos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le : η ≤ 1 / 4 := min_le_left _ _
  have h2η_le : 2 * η ≤ Real.exp (-2 * (R0_var P + 1)) := by
    have : η ≤ Real.exp (-2 * (R0_var P + 1)) / 2 := min_le_right _ _
    linarith
  have hC_ub_pos : 0 < 2 * (1 - (1 - η) ^ 2) ^ (-(3 / 2 : ℝ)) + 2 * (2 * η) ^ (-(3 / 2 : ℝ)) := by
    have : 0 < 1 - (1 - η) ^ 2 := by nlinarith
    positivity
  set C_ub := 2 * (1 - (1 - η) ^ 2) ^ (-(3 / 2 : ℝ)) + 2 * (2 * η) ^ (-(3 / 2 : ℝ))
  have htend : Tendsto (fun n : ℕ =>
      (Real.log ((n : ℝ) * C_ub)) / (n : ℝ)) atTop (𝓝 0) := by
    have h1 : ∀ᶠ n : ℕ in atTop,
        Real.log ((n : ℝ) * C_ub) / (n : ℝ) = Real.log (n : ℝ) / (n : ℝ) + Real.log C_ub / (n : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      rw [Real.log_mul hn0.ne' hC_ub_pos.ne', add_div]
    rw [Filter.tendsto_congr' h1]
    have ha : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      (by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero :
        Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0)).comp tendsto_natCast_atTop_atTop
    have hb : Tendsto (fun n : ℕ => Real.log C_ub / (n : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (Real.log C_ub)
    simpa using ha.add hb
  filter_upwards [Filter.eventually_ge_atTop 6, htend.eventually (gt_mem_nhds hε)] with n hn hsmall
  have hnR : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hB := beta_integral_bounds (by omega : 3 ≤ n)
  have hBmul := beta_integral_mul_ge_one hn
  have hexp_nn : 0 ≤ ((n : ℝ) - 3) / 2 := by linarith
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-((n : ℝ) * P / 4) * (1 - t)) *
      (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)) (Set.Icc (-1 : ℝ) 1) volume := by
    refine ContinuousOn.integrableOn_Icc ?_
    exact (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.mul
      (ContinuousOn.rpow_const (continuous_const.sub (continuous_pow 2)).continuousOn
        (fun _ _ => Or.inr hexp_nn))
  have hpt_ub : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      Real.exp (-((n : ℝ) * P / 4) * (1 - t)) * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) ≤
      ((1 - (1 - η) ^ 2) ^ (-(3 / 2 : ℝ)) + (2 * η) ^ (-(3 / 2 : ℝ))) *
        Real.exp (-(n : ℝ) * R0_var P) := by
    intro t ht
    by_cases hmid : |t| ≤ 1 - η
    · have ht_Ioo : t ∈ Set.Ioo (-1 : ℝ) 1 := by
        have := abs_le.mp hmid; exact ⟨by linarith, by linarith⟩
      have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht_Ioo.1, ht_Ioo.2]
      have h1t_ge : 1 - (1 - η) ^ 2 ≤ 1 - t ^ 2 := by
        have := abs_le.mp hmid; nlinarith
      have hrpow_split : (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) =
          (1 - t ^ 2) ^ (-(3 / 2 : ℝ)) * Real.exp ((n : ℝ) / 2 * Real.log (1 - t ^ 2)) := by
        rw [Real.rpow_def_of_pos h1t, Real.rpow_def_of_pos h1t, ← Real.exp_add]
        congr 1; ring
      have hneg_le : (1 - t ^ 2) ^ (-(3 / 2 : ℝ)) ≤ (1 - (1 - η) ^ 2) ^ (-(3 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by nlinarith) h1t_ge (by norm_num)
      have hcomb : Real.exp (-((n : ℝ) * P / 4) * (1 - t)) *
          Real.exp ((n : ℝ) / 2 * Real.log (1 - t ^ 2)) = Real.exp (-(n : ℝ) * h t) := by
        rw [← Real.exp_add]; congr 1; simp only [h]; ring
      have hle_R0 : Real.exp (-(n : ℝ) * h t) ≤ Real.exp (-(n : ℝ) * R0_var P) :=
        Real.exp_le_exp.mpr (by nlinarith [hmin t ht_Ioo])
      rw [hrpow_split, ← mul_assoc, mul_comm (Real.exp _), mul_assoc, hcomb]
      have hpos_add : 0 ≤ (2 * η) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
      calc (1 - t ^ 2) ^ (-(3 / 2 : ℝ)) * Real.exp (-(n : ℝ) * h t)
          ≤ (1 - (1 - η) ^ 2) ^ (-(3 / 2 : ℝ)) * Real.exp (-(n : ℝ) * R0_var P) :=
            mul_le_mul hneg_le hle_R0 (Real.exp_pos _).le (Real.rpow_nonneg (by nlinarith) _)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    · push Not at hmid
      have h1t_le : 1 - t ^ 2 ≤ 2 * η := by
        rcases lt_or_ge 0 t with ht0 | ht0
        · rw [abs_of_pos ht0] at hmid; nlinarith [ht.2]
        · rw [abs_of_nonpos ht0] at hmid; nlinarith [ht.1]
      have hexp_le1 : Real.exp (-((n : ℝ) * P / 4) * (1 - t)) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        have h1 : 0 ≤ (n : ℝ) * P / 4 := by positivity
        have h2 : 0 ≤ 1 - t := by linarith [ht.2]
        nlinarith
      have hrpow_le : (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) ≤ (2 * η) ^ (((n : ℝ) - 3) / 2) :=
        Real.rpow_le_rpow (by nlinarith [ht.1, ht.2]) h1t_le hexp_nn
      have hrpow_split : (2 * η) ^ (((n : ℝ) - 3) / 2) =
          (2 * η) ^ (-(3 / 2 : ℝ)) * (2 * η) ^ ((n : ℝ) / 2) := by
        rw [← Real.rpow_add (by positivity)]; congr 1; ring
      have h2η_pow : (2 * η) ^ ((n : ℝ) / 2) ≤ Real.exp (-(n : ℝ) * R0_var P) := by
        calc (2 * η) ^ ((n : ℝ) / 2)
            ≤ (Real.exp (-2 * (R0_var P + 1))) ^ ((n : ℝ) / 2) :=
              Real.rpow_le_rpow (by positivity) h2η_le (by positivity)
          _ = Real.exp (-(n : ℝ) * (R0_var P + 1)) := by
              rw [← Real.exp_mul]; congr 1; ring
          _ ≤ Real.exp (-(n : ℝ) * R0_var P) := Real.exp_le_exp.mpr (by nlinarith)
      have hpos_add : 0 ≤ (1 - (1 - η) ^ 2) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by nlinarith) _
      calc Real.exp (-((n : ℝ) * P / 4) * (1 - t)) * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)
          ≤ 1 * (2 * η) ^ (((n : ℝ) - 3) / 2) :=
            mul_le_mul hexp_le1 hrpow_le (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _) zero_le_one
        _ = (2 * η) ^ (-(3 / 2 : ℝ)) * (2 * η) ^ ((n : ℝ) / 2) := by rw [one_mul, hrpow_split]
        _ ≤ (2 * η) ^ (-(3 / 2 : ℝ)) * Real.exp (-(n : ℝ) * R0_var P) :=
            mul_le_mul_of_nonneg_left h2η_pow (Real.rpow_nonneg (by positivity) _)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hint_ub : ∫ t in Set.Icc (-1 : ℝ) 1,
      Real.exp (-((n : ℝ) * P / 4) * (1 - t)) * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) ≤
      C_ub * Real.exp (-(n : ℝ) * R0_var P) := by
    have hc : ∫ _t in Set.Icc (-1 : ℝ) 1,
        ((1 - (1 - η) ^ 2) ^ (-(3 / 2 : ℝ)) + (2 * η) ^ (-(3 / 2 : ℝ))) *
          Real.exp (-(n : ℝ) * R0_var P) = C_ub * Real.exp (-(n : ℝ) * R0_var P) := by
      rw [setIntegral_const, measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
      simp only [C_ub]; ring
    rw [← hc]
    exact setIntegral_mono_on hint (integrableOn_const (hs := measure_Icc_lt_top.ne))
      measurableSet_Icc hpt_ub
  have htil_ub : sphereExpTilt n ((n : ℝ) * P / 4) ≤
      ((n : ℝ) * C_ub) * Real.exp (-(n : ℝ) * R0_var P) := by
    unfold sphereExpTilt
    rw [div_le_iff₀ hB.1]
    have h1 : 1 ≤ (n : ℝ) * ∫ t in Set.Icc (-1 : ℝ) 1, (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) := by
      nlinarith [hB.1]
    calc ∫ t in Set.Icc (-1 : ℝ) 1,
            Real.exp (-((n : ℝ) * P / 4) * (1 - t)) * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)
        ≤ C_ub * Real.exp (-(n : ℝ) * R0_var P) * 1 := by linarith
      _ ≤ C_ub * Real.exp (-(n : ℝ) * R0_var P) *
            ((n : ℝ) * ∫ t in Set.Icc (-1 : ℝ) 1, (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (n : ℝ) * C_ub * Real.exp (-(n : ℝ) * R0_var P) *
            ∫ t in Set.Icc (-1 : ℝ) 1, (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) := by ring
  have htil_pos : 0 < sphereExpTilt n ((n : ℝ) * P / 4) := by
    unfold sphereExpTilt
    refine div_pos ?_ hB.1
    have h1 : Real.exp (-(n : ℝ) * P / 2) * ∫ t in Set.Icc (-1 : ℝ) 1, (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) ≤
        ∫ t in Set.Icc (-1 : ℝ) 1,
          Real.exp (-((n : ℝ) * P / 4) * (1 - t)) * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) := by
      rw [← MeasureTheory.integral_const_mul]
      have hbase_int : IntegrableOn (fun t : ℝ => Real.exp (-(n : ℝ) * P / 2) *
          (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)) (Set.Icc (-1 : ℝ) 1) volume :=
        ContinuousOn.integrableOn_Icc (continuousOn_const.mul
          (ContinuousOn.rpow_const (continuous_const.sub (continuous_pow 2)).continuousOn
            (fun _ _ => Or.inr hexp_nn)))
      refine setIntegral_mono_on hbase_int hint measurableSet_Icc (fun t ht => ?_)
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _)
      exact Real.exp_le_exp.mpr (by
        have h1 : 0 ≤ (n : ℝ) * P / 4 := by positivity
        have h2 : 1 - t ≤ 2 := by linarith [ht.1]
        nlinarith)
    exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) hB.1) h1
  have hlog := Real.log_le_log htil_pos htil_ub
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hmul : -(1 / (n : ℝ)) * (Real.log ((n : ℝ) * C_ub) + -(n : ℝ) * R0_var P) ≤
      -(1 / (n : ℝ)) * Real.log (sphereExpTilt n ((n : ℝ) * P / 4)) :=
    mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (by positivity))
  have hrew : -(1 / (n : ℝ)) * (Real.log ((n : ℝ) * C_ub) + -(n : ℝ) * R0_var P) =
      R0_var P - Real.log ((n : ℝ) * C_ub) / (n : ℝ) := by field_simp; ring
  linarith

/-- Laplace lower bound: `liminf_{n→∞} -(1/n) ln E[e^{-(nP/4)(1 - T)}] ≥ R_0(P)`,
    and upper bound `limsup ≤ R_0(P)`, giving exact convergence to `R_0(P)`. -/
theorem tendsto_sphereExpTilt {P : ℝ} (hP : 0 < P) :
    Tendsto (fun n : ℕ => -(1 / (n : ℝ)) * Real.log (sphereExpTilt n ((n : ℝ) * P / 4)))
      atTop (𝓝 (R0_var P)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (tendsto_sphereExpTilt_ub hP hε)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (tendsto_sphereExpTilt_lb hP hε)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hN₂ n (le_trans (le_max_right _ _) hn)],
         by linarith [hN₁ n (le_trans (le_max_left _ _) hn)]⟩

/-- Random spherical coding lower bound: `G⁻(R, P) ≥ R_0(P) - R` for all `R > 0`, `P > 0`. -/
lemma Gminus_ge_R0_sub (hSphere : ∀ n : ℕ, 3 ≤ n → UniformSphereMarginal n) {R P : ℝ} (hR : 0 < R) (hP : 0 < P) :
    R0_var P - R ≤ Gminus R P := by
  have hfin : ∀ n : ℕ, 3 ≤ n →
      -(1 / (n : ℝ)) * Real.log (sphereExpTilt n ((n : ℝ) * P / 4)) - R ≤ Gn n R P := by
    intro n hn
    have hM2 : 2 ≤ Mn n R := InfoTheory.PaperProofs.AwgnReliabilityFinite.two_le_ceil_exp (by omega : 1 ≤ n) hR
    let sph := hSphere n hn
    letI := sph.probability
    have hrand := random_code_pair_energy_le_of_marginal hP.le hM2 sph.law sph.unit
      (fun u hu => sph.moment u hu ((n : ℝ) * P / 4))
    have hM_lt : (Mn n R : ℝ) - 1 < Real.exp ((n : ℝ) * R) := by
      have := Nat.ceil_lt_add_one (Real.exp_pos ((n : ℝ) * R)).le
      unfold Mn; linarith
    have hSmin_pos : 0 < Smin n (Mn n R) P := by
      have hlb : Real.exp (-(n : ℝ) * P / 2) ≤ Smin n (Mn n R) P := by
        refine le_csInf ?_ ?_
        · refine ⟨_, fun _ i => if i.1 = 0 then Real.sqrt ((n : ℝ) * P) else 0, ?_, rfl⟩
          intro m; unfold sqNorm
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · simp only [↓reduceIte, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) * P)]
          · intro b _ hb; have : b.1 ≠ 0 := fun h => hb (Fin.ext h); simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rintro s ⟨x, hx, rfl⟩
          unfold pairEnergy
          have hMpos : (0 : ℝ) < Mn n R := by exact_mod_cast (by omega : 0 < Mn n R)
          have hsum1 : ∀ i : Fin (Mn n R),
              Real.exp (-(n : ℝ) * P / 2) ≤
              ∑ j ∈ Finset.univ.erase i, Real.exp (-sqDist (x i) (x j) / 8) := by
            intro i
            have hcard : 1 ≤ (Finset.univ.erase i).card := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
              omega
            calc Real.exp (-(n : ℝ) * P / 2)
                ≤ ((Finset.univ.erase i).card : ℝ) * Real.exp (-(n : ℝ) * P / 2) := by
                  have : (1 : ℝ) ≤ (Finset.univ.erase i).card := by exact_mod_cast hcard
                  nlinarith [Real.exp_pos (-(n : ℝ) * P / 2)]
              _ = ∑ _j ∈ Finset.univ.erase i, Real.exp (-(n : ℝ) * P / 2) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ _ := Finset.sum_le_sum (fun j _ => Real.exp_le_exp.mpr (by
                  have h4 := InfoTheory.PaperProofs.AwgnReliabilityFinite.sqDist_le (x i) (x j)
                    (hx i).le (hx j).le
                  unfold sqDist; linarith))
          have hsum2 : (Mn n R : ℝ) * Real.exp (-(n : ℝ) * P / 2) ≤
              ∑ i : Fin (Mn n R), ∑ j ∈ Finset.univ.erase i, Real.exp (-sqDist (x i) (x j) / 8) := by
            calc (Mn n R : ℝ) * Real.exp (-(n : ℝ) * P / 2)
                = ∑ _i : Fin (Mn n R), Real.exp (-(n : ℝ) * P / 2) := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              _ ≤ _ := Finset.sum_le_sum (fun i _ => hsum1 i)
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hMpos]; linarith
      exact lt_of_lt_of_le (Real.exp_pos _) hlb
    have htil_pos : 0 < sphereExpTilt n ((n : ℝ) * P / 4) := by
      have hM_sub : (0 : ℝ) < (Mn n R : ℝ) - 1 := by
        have : (2 : ℝ) ≤ Mn n R := by exact_mod_cast hM2
        linarith
      exact pos_of_mul_pos_right (lt_of_lt_of_le hSmin_pos hrand) hM_sub.le
    have hle : Smin n (Mn n R) P ≤ Real.exp ((n : ℝ) * R) * sphereExpTilt n ((n : ℝ) * P / 4) :=
      hrand.trans (mul_le_mul_of_nonneg_right hM_lt.le htil_pos.le)
    have hlog := Real.log_le_log hSmin_pos hle
    rw [Real.log_mul (Real.exp_pos _).ne' htil_pos.ne', Real.log_exp] at hlog
    unfold Gn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hmul : -(1 / (n : ℝ)) * ((n : ℝ) * R + Real.log (sphereExpTilt n ((n : ℝ) * P / 4))) ≤
        -(1 / (n : ℝ)) * Real.log (Smin n (Mn n R) P) :=
      mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (by positivity))
    have hrew : -(1 / (n : ℝ)) * ((n : ℝ) * R + Real.log (sphereExpTilt n ((n : ℝ) * P / 4))) =
        -(1 / (n : ℝ)) * Real.log (sphereExpTilt n ((n : ℝ) * P / 4)) - R := by
      field_simp; ring
    linarith
  have ht := (tendsto_sphereExpTilt hP).sub_const R
  rw [← ht.liminf_eq]
  refine liminf_le_liminf (Filter.eventually_atTop.mpr ⟨3, hfin⟩) ht.isBoundedUnder_ge
    (isBoundedUnder_Gn hR hP).1.isCoboundedUnder_ge

/-! ### Theorem 2(2) and 2(3): High-Rate Phase Boundary and Slope Bound -/

lemma Rcrit_pos {P : ℝ} (hP : 0 < P) : 0 < Rcrit P := by
  unfold Rcrit
  have hs : 1 < Real.sqrt (1 + P ^ 2 / 4) := by rw [Real.lt_sqrt zero_le_one]; nlinarith
  have hlog : 0 < Real.log (1 / 2 + P / 4 + 1 / 2 * Real.sqrt (1 + P ^ 2 / 4)) :=
    Real.log_pos (by linarith)
  linarith

lemma Rcrit_lt_C {P : ℝ} (hP : 0 < P) : Rcrit P < C_awgn P := by
  unfold Rcrit C_awgn
  have hs : Real.sqrt (1 + P ^ 2 / 4) < 1 + P / 2 := by
    rw [Real.sqrt_lt' (by linarith)]; nlinarith
  have h1 : 1 / 2 + P / 4 + 1 / 2 * Real.sqrt (1 + P ^ 2 / 4) < 1 + P := by linarith
  have hlog := Real.log_lt_log (by positivity) h1
  linarith

lemma Rcrit_le_R0 {P : ℝ} (hP : 0 < P) : Rcrit P ≤ R0_var P := by
  -- R0_var P - Rcrit P = Esp (Rcrit P) P ≥ 0; prove directly from closed form!
  have h4 := theorem2_R0_fourway hP
  set S := Real.sqrt (1 + P ^ 2 / 4) with hS
  have hSsq : S ^ 2 = 1 + P ^ 2 / 4 := Real.sq_sqrt (by positivity)
  have hS1 : 1 < S := by rw [hS, Real.lt_sqrt zero_le_one]; nlinarith
  -- R0 - Rcrit = P/4 - (S-1)/2 - ½ ln((1 + P/2 + S)/(1 + S))
  -- Wait: (1 + P/2 + S)/(1 + S) = 1 + P/(2(1+S)), and ln(1 + u) ≤ u = P/(2(1+S))!
  -- And P/4 - (S-1)/2 - P/(4(1+S)) = P/(4(1+S)) * (1 + S - 1) - (S-1)/2 = ... wait:
  -- P/4 - (S-1)/2 = P/4 - (P²/4)/(2(S+1)) = P/4 * (1 - P/(2(S+1)))
  -- Wait: 1 + P/2 + S = (1 + S) * (1 + P/(2(1+S))).
  -- Actually even simpler: P/4 - (S-1)/2 = (P/2 + 1 - S)/2, and
  -- P/(2(1+S)) = 2(S-1)/P ... let's check:
  -- ln((1 + P/2 + S)/(1 + S)) ≤ (1 + P/2 + S)/(1 + S) - 1 = P / (2(1 + S))!
  -- So ½ ln(...) ≤ P / (4(1 + S)).
  -- Compare P/4 - (S-1)/2 vs P/(4(1+S)):
  -- Difference = (P(1+S) - 2(S-1)(1+S) - P) / (4(1+S)) = (P S - 2(S² - 1)) / (4(1+S))
  -- = (P S - P²/2) / (4(1+S)) = P (S - P/2) / (4(1+S)) > 0 since S = √(1 + P²/4) > P/2!!
  have hR0 : R0_var P = (1 / 2 : ℝ) * Real.log ((1 + S) / 2) + P / 4 - (S - 1) / 2 := by
    linarith [h4.1, h4.2.1, h4.2.2]
  have hRc : Rcrit P = (1 / 2 : ℝ) * Real.log ((1 + P / 2 + S) / 2) := by
    unfold Rcrit; congr 2; ring
  rw [hR0, hRc]
  have hdiv : Real.log ((1 + P / 2 + S) / 2) - Real.log ((1 + S) / 2) =
      Real.log ((1 + P / 2 + S) / (1 + S)) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1; field_simp [(show 1 + S ≠ 0 by positivity)]
  have hlog_ub : Real.log ((1 + P / 2 + S) / (1 + S)) ≤ P / (2 * (1 + S)) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity) (by positivity) :
      0 < (1 + P / 2 + S) / (1 + S))
    have h2 : (1 + P / 2 + S) / (1 + S) - 1 = P / (2 * (1 + S)) := by
      field_simp [(show 1 + S ≠ 0 by positivity)]; ring
    linarith
  have hS_gt : P / 2 < S := by rw [hS, Real.lt_sqrt (by positivity)]; nlinarith
  have hdiff : P / (4 * (1 + S)) ≤ P / 4 - (S - 1) / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hSsq, hS_gt]
  have hhalf : (1 / 2 : ℝ) * (P / (2 * (1 + S))) = P / (4 * (1 + S)) := by
    field_simp [(show 1 + S ≠ 0 by positivity)]; norm_num
  linarith

/-- **Theorem 2(2) (Exact high-rate pair-energy exponent and phase separation):**
    For every `P > 0`:
    1. `G⁻(R, P) = G⁺(R, P) = R_0(P) - R` for all `R ≥ R_crit(P)`,
    2. At `R = R_crit(P)`, `G⁻ = G⁺ = F⁻ = F⁺ = R_0(P) - R_crit(P)`,
    3. On `(R_crit(P), C(P))`, `G⁻(R, P) = G⁺(R, P) = R_0(P) - R < E_sp(R, P) = F⁻(R, P) = F⁺(R, P)`,
    4. `G⁻(R_0(P), P) = G⁺(R_0(P), P) = 0`, and `G⁻(R, P) < 0 ∧ G⁺(R, P) < 0` for `R > R_0(P)`. -/
theorem theorem2_high_rate_phase (hSphere : ∀ n : ℕ, 3 ≤ n → UniformSphereMarginal n)
    (hSG : ShannonGallagerInput)
    {P : ℝ} (hP : 0 < P) :
    (∀ R : ℝ, Rcrit P ≤ R → Gminus R P = R0_var P - R ∧ Gplus R P = R0_var P - R) ∧
    (Gminus (Rcrit P) P = R0_var P - Rcrit P ∧ Gplus (Rcrit P) P = R0_var P - Rcrit P ∧
      Fminus (Rcrit P) P = R0_var P - Rcrit P ∧ Fplus (Rcrit P) P = R0_var P - Rcrit P) ∧
    (∀ R : ℝ, Rcrit P < R → R < C_awgn P →
      Gminus R P = R0_var P - R ∧ Gplus R P = R0_var P - R ∧
      R0_var P - R < Esp R P ∧ Fminus R P = Esp R P ∧ Fplus R P = Esp R P) ∧
    (Gminus (R0_var P) P = 0 ∧ Gplus (R0_var P) P = 0) ∧
    (∀ R : ℝ, R0_var P < R → Gminus R P < 0 ∧ Gplus R P < 0) := by
  have hRc_pos := Rcrit_pos hP
  have hRc_lt_C := Rcrit_lt_C hP
  have h4 := theorem2_R0_fourway hP
  have hEsp_Rc : Esp (Rcrit P) P = R0_var P - Rcrit P := by linarith [h4.1, h4.2.1]
  have hhigh : ∀ R : ℝ, Rcrit P ≤ R → Gminus R P = R0_var P - R ∧ Gplus R P = R0_var P - R := by
    intro R hR
    have hR_pos : 0 < R := lt_of_lt_of_le hRc_pos hR
    have h1 := Gminus_ge_R0_sub hSphere hR_pos hP
    have h2 := Gminus_le_Gplus hR_pos hP
    have h3 := (proposition1_G_slope hP hRc_pos hR).2
    have h4' := Gplus_le_Fplus hRc_pos hP
    have h5 := hSG.shannon_sphere_packing hP hRc_pos hRc_lt_C
    exact ⟨by linarith, by linarith⟩
  refine ⟨hhigh, ?_, ?_, ?_, ?_⟩
  · have hg := hhigh (Rcrit P) le_rfl
    have hf := hSG.high_rate_exact hP le_rfl hRc_lt_C
    exact ⟨hg.1, hg.2, by linarith [hf.1], by linarith [hf.2]⟩
  · intro R hRc hRC
    have hg := hhigh R hRc.le
    have hf := hSG.high_rate_exact hP hRc.le hRC
    exact ⟨hg.1, hg.2, hSG.esp_gt_cutoff_line hP hRc hRC, hf.1, hf.2⟩
  · have hg := hhigh (R0_var P) (Rcrit_le_R0 hP)
    exact ⟨by linarith [hg.1], by linarith [hg.2]⟩
  · intro R hR
    have hg := hhigh R ((Rcrit_le_R0 hP).trans hR.le)
    exact ⟨by linarith [hg.1], by linarith [hg.2]⟩

/-- **Theorem 2(3) (Slope `≤ -1` in the pair-energy regime):**
    Whenever `0 < R₁ < R₂` and `G±(R₂, P) = F±(R₂, P)`, we have
    `F±(R₁, P) - F±(R₂, P) ≥ R₂ - R₁`. -/
theorem theorem2_slope_bound
    {P R₁ R₂ : ℝ} (hP : 0 < P) (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) :
    (Gminus R₂ P = Fminus R₂ P → R₂ - R₁ ≤ Fminus R₁ P - Fminus R₂ P) ∧
    (Gplus R₂ P = Fplus R₂ P → R₂ - R₁ ≤ Fplus R₁ P - Fplus R₂ P) := by
  have hslope := proposition1_G_slope hP hR₁ hR₁₂.le
  have hGm := Gminus_le_Fminus hR₁ hP
  have hGp := Gplus_le_Fplus hR₁ hP
  exact ⟨fun h => by linarith [hslope.1], fun h => by linarith [hslope.2]⟩

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
