import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AdaptiveCutoff
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AdaptiveLogIntegral
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MLReliability
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.KeylessPrune

/-! Assembly of Step 2 (adaptive-cutoff keyless achievability):
uniform `O(w^(-1/2))` testing upper bounds for deterministic keyless codes
in both compact-shift (TV and MD) and shrinking-shift (TV) regimes. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

variable {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem activeLogScore_eq_activeScore (W : DMC Bool Z) :
    activeLogScore (dmcRow W false) (dmcRow W true) = activeScore W := by
  funext z
  unfold activeLogScore activeScore dmcRow
  dsimp only
  by_cases h : W.trans true z = 0
  · simp [h]
  · simp [h]

/-- Approximation of the fixed-cutoff total mass `p_0 = P_{Q₁^w}(L_X ≤ exp m₀)`
by `floorSelf b (binaryVariance W) w` to accuracy `O(w^(-1/2))`. -/
theorem fixedCutoffTotalMass_approx.{v} {Z : Type v} [Fintype Z]
    (W : DMC Bool Z) (hw : ∀ z, 0 < W.trans false z)
    (hV : 0 < binaryVariance W) {D V ε L : ℝ} (hVb : 0 < V)
    (hDE : D = klNats (dmcRow W true) (dmcRow W false)) (hL : 0 ≤ L) :
    let Q₀ := dmcRow W false
    let Q₁ := dmcRow W true
    let b := Real.sqrt V * gaussQinv (1 - ε)
    ∃ C > 0, ∀ {w : ℕ}, 1 ≤ w → ∀ m₀ : ℝ,
      |m₀ - binaryRate D V ε w| ≤ L →
      |fixedCutoffTotalMass Q₀ Q₁ w m₀ - floorSelf b (binaryVariance W) w| ≤ C / Real.sqrt w := by
  intro Q₀ Q₁ b
  obtain ⟨Bbe, hBbe, hBE⟩ := petrov_berryEsseen_finite.{v}
  let ℓ := activeScore W
  let VW := binaryVariance W
  have hmean : finiteMean Q₁ ℓ = D := by
    rw [hDE, klNats_eq_sum]
    unfold finiteMean ℓ activeScore Q₁ dmcRow
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : W.trans true z ≤ 0
    · have h0 : W.trans true z = 0 := le_antisymm hz (W.nonneg true z)
      simp [hz, h0]
    · simp [hz]
  let ρ := finiteThirdCentered Q₁ ℓ
  have hρ_nn : 0 ≤ ρ := Finset.sum_nonneg fun z _ => mul_nonneg (Q₁.nonneg z) (by positivity)
  let C := Bbe * ρ / (VW ^ (3 / 2 : ℝ)) + L / Real.sqrt VW
  have hC_nn : 0 ≤ C := by unfold C; positivity
  refine ⟨C + 1, by linarith, fun {w} hw1 m₀ hm₀ => ?_⟩
  have hw0 : 0 < w := hw1
  have hw' : (0 : ℝ) < w := Nat.cast_pos.mpr hw0
  -- Identify `fixedCutoffTotalMass Q₀ Q₁ w m₀` with `scoreCDF` on `supp(Q₁)`
  let score (x : Fin w → Z) := ∑ j : Fin w, ℓ (x j)
  have hmass_eq : fixedCutoffTotalMass Q₀ Q₁ w m₀ = scoreCDF (iidDist Q₁ w) score m₀ := by
    unfold fixedCutoffTotalMass scoreCDF
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hzero : (iidDist Q₁ w).pmf x = 0
    · simp [hzero]
    · have hpos (j : Fin w) : 0 < Q₁.pmf (x j) := by
        have hne : Q₁.pmf (x j) ≠ 0 := by
          intro h0
          apply hzero
          unfold iidDist; exact Finset.prod_eq_zero (Finset.mem_univ j) h0
        exact lt_of_le_of_ne (Q₁.nonneg _) (Ne.symm hne)
      have hlik_pos : 0 < activeWordLikelihood Q₀ Q₁ x :=
        Finset.prod_pos fun j _ => div_pos (hpos j) (hw (x j))
      have hlog : Real.log (activeWordLikelihood Q₀ Q₁ x) = score x := by
        unfold activeWordLikelihood score ℓ activeScore Q₀ Q₁ dmcRow
        dsimp only
        have hne (j : Fin w) : W.trans true (x j) / W.trans false (x j) ≠ 0 :=
          (div_pos (hpos j) (hw (x j))).ne'
        rw [Real.log_prod fun j _ => hne j]
      have hiff : activeWordLikelihood Q₀ Q₁ x ≤ Real.exp m₀ ↔ score x ≤ m₀ := by
        rw [← hlog, Real.log_le_iff_le_exp hlik_pos]
      simp [hiff]
  rw [hmass_eq]
  -- Apply `hBE` (`PetrovBerryEsseenBound`) to `Q₁` and `g = ℓ - D`
  let g (z : Z) := ℓ z - D
  have hg_mean : finiteMean Q₁ g = 0 := by
    unfold finiteMean g
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Q₁.sum_one, one_mul, ← hmean]
    unfold finiteMean; ring
  have hg_var : finiteMean Q₁ (fun z => (g z) ^ 2) = VW := by
    unfold VW binaryVariance finiteVariance
    rw [hmean]
  let σ := Real.sqrt ((w : ℝ) * VW)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (mul_pos hw' hV)
  have hleft (t : ℝ) :
      |scoreCDFLeft (iidDist Q₁ w) score t - stdNormalCDF ((t - (w : ℝ) * D) / σ)| ≤
      Bbe * ((w : ℝ) * ρ) / σ ^ 3 := by
    have h := hBE Q₁ g hg_mean w hw0 (hg_var.symm ▸ hV) ((t - (w : ℝ) * D) / σ)
    dsimp only at h
    rw [hg_var] at h
    have hcdf : scoreCDFLeft (iidDist Q₁ w) (fun x => (∑ j, g (x j)) / σ) ((t - (w : ℝ) * D) / σ) =
        scoreCDFLeft (iidDist Q₁ w) score t := by
      unfold scoreCDFLeft
      refine Finset.sum_congr rfl fun x _ => ?_
      have hsum : (∑ j : Fin w, g (x j)) = score x - (w : ℝ) * D := by
        unfold g score; simp [Finset.sum_sub_distrib, nsmul_eq_mul]
      dsimp only
      refine if_congr ?_ rfl rfl
      rw [hsum, div_lt_div_iff_of_pos_right hσ_pos, sub_lt_sub_iff_right]
    have hrho : finiteMean Q₁ (fun z => |g z| ^ 3) = ρ := by
      unfold ρ finiteThirdCentered; rw [hmean]
    rwa [hcdf, hrho] at h
  -- Upgrade strict CDF to closed CDF by right continuity of `stdNormalCDF`
  have hclosed :
      |scoreCDF (iidDist Q₁ w) score m₀ - stdNormalCDF ((m₀ - (w : ℝ) * D) / σ)| ≤
      Bbe * ((w : ℝ) * ρ) / σ ^ 3 := by
    rw [abs_le]
    constructor
    · have h1 := (abs_le.mp (hleft m₀)).1
      have h2 : scoreCDFLeft (iidDist Q₁ w) score m₀ ≤ scoreCDF (iidDist Q₁ w) score m₀ :=
        Finset.sum_le_sum fun x _ => by
          by_cases hx : score x < m₀
          · simp [hx, hx.le]
          · simp [hx]; split_ifs <;> [exact ProbDist.nonneg _ _; exact le_rfl]
      linarith
    · apply le_of_forall_pos_le_add
      intro δ hδ
      have hlt : m₀ < m₀ + δ * σ := by linarith [mul_pos hδ hσ_pos]
      have h1 : scoreCDF (iidDist Q₁ w) score m₀ ≤ scoreCDFLeft (iidDist Q₁ w) score (m₀ + δ * σ) :=
        Finset.sum_le_sum fun x _ => by
          by_cases hx : score x ≤ m₀
          · simp [hx, hx.trans_lt hlt]
          · simp [hx]; split_ifs <;> [exact ProbDist.nonneg _ _; exact le_rfl]
      have h2 := (abs_le.mp (hleft (m₀ + δ * σ))).2
      have hlip := (abs_le.mp (stdNormalCDF_lip ((m₀ + δ * σ - (w : ℝ) * D) / σ)
        ((m₀ - (w : ℝ) * D) / σ))).2
      have hsub : (m₀ + δ * σ - (w : ℝ) * D) / σ - (m₀ - (w : ℝ) * D) / σ = δ := by
        field_simp [hσ_pos.ne']; ring
      rw [hsub, abs_of_pos hδ] at hlip
      linarith
  have hrate_eq : (binaryRate D V ε w - (w : ℝ) * D) / σ = (b + Real.log w / (2 * Real.sqrt w)) / Real.sqrt VW := by
    unfold binaryRate σ b
    rw [if_pos hVb, Real.sqrt_mul hw'.le]
    field_simp [(Real.sqrt_pos.mpr hw').ne', (Real.sqrt_pos.mpr hV).ne']
    ring
  have hshift : |stdNormalCDF ((m₀ - (w : ℝ) * D) / σ) - floorSelf b VW w| ≤ L / (Real.sqrt VW * Real.sqrt w) := by
    unfold floorSelf
    rw [← hrate_eq]
    refine (stdNormalCDF_lip _ _).trans ?_
    rw [show (m₀ - (w : ℝ) * D) / σ - (binaryRate D V ε w - (w : ℝ) * D) / σ =
      (m₀ - binaryRate D V ε w) / σ by ring, abs_div, abs_of_pos hσ_pos]
    rw [show σ = Real.sqrt VW * Real.sqrt w by unfold σ; rw [Real.sqrt_mul hw'.le, mul_comm]]
    exact div_le_div_of_nonneg_right hm₀ (by positivity)
  have hbe_simp : Bbe * ((w : ℝ) * ρ) / σ ^ 3 = (Bbe * ρ / VW ^ (3 / 2 : ℝ)) / Real.sqrt w := by
    have hσ3 : σ ^ 3 = (w : ℝ) * Real.sqrt w * VW ^ (3 / 2 : ℝ) := by
      unfold σ
      rw [Real.sqrt_mul hw'.le, mul_pow, pow_succ (Real.sqrt w) 2, Real.sq_sqrt hw'.le]
      have hV3 : (Real.sqrt VW) ^ 3 = VW ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hV.le]
        congr 1; norm_num
      rw [hV3]
    rw [hσ3]
    field_simp [hw'.ne', (Real.sqrt_pos.mpr hw').ne', (Real.rpow_pos_of_pos hV _).ne']
  have htri := abs_sub_le (scoreCDF (iidDist Q₁ w) score m₀)
    (stdNormalCDF ((m₀ - (w : ℝ) * D) / σ)) (floorSelf b VW w)
  have hC1 : C / Real.sqrt w ≤ (C + 1) / Real.sqrt w :=
    div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  have hsum : (Bbe * ρ / VW ^ (3 / 2 : ℝ)) / Real.sqrt w + L / (Real.sqrt VW * Real.sqrt w) =
      C / Real.sqrt w := by
    unfold C; field_simp [(Real.sqrt_pos.mpr hV).ne', (Real.sqrt_pos.mpr hw').ne']
  linarith [htri, hclosed, hbe_simp, hshift, hsum, hC1]

/-- Variance of the sample mean of `M₀` i.i.d. uniform draws on `ShellWord n w` is at most
`(1 / M₀) * E_S[f(S)²]`. -/
theorem shell_iid_average_var_le {n w M₀ : ℕ} [Nonempty (ShellWord n w)] (hM₀ : 0 < M₀)
    (f : ShellWord n w → ℝ) :
    let Ω := Fin M₀ → ShellWord n w
    let μ := finiteMean (ProbDist.uniform : ProbDist (ShellWord n w)) f
    let avg (X : Ω) := (∑ j : Fin M₀, f (X j)) / (M₀ : ℝ)
    finiteMean (ProbDist.uniform : ProbDist Ω) (fun X => avg X - μ) = 0 ∧
    finiteMean (ProbDist.uniform : ProbDist Ω) (fun X => (avg X - μ) ^ 2) ≤
      finiteMean (ProbDist.uniform : ProbDist (ShellWord n w)) (fun S => (f S) ^ 2) / (M₀ : ℝ) := by
  intro Ω μ avg
  have hM' : (0 : ℝ) < M₀ := Nat.cast_pos.mpr hM₀
  have hPeq : (ProbDist.uniform : ProbDist Ω) = iidDist (ProbDist.uniform : ProbDist (ShellWord n w)) M₀ := by
    have hext (P Q : ProbDist Ω) (h : P.pmf = Q.pmf) : P = Q := by cases P; cases Q; congr
    apply hext
    funext X
    simp [ProbDist.uniform, iidDist, Ω, Fintype.card_fun]
  rw [hPeq]
  have hmean : finiteMean (iidDist (ProbDist.uniform : ProbDist (ShellWord n w)) M₀)
      (fun X => ∑ j : Fin M₀, f (X j)) = (M₀ : ℝ) * μ :=
    finiteMean_iid_sum _ f M₀
  constructor
  · have hrw (X : Ω) : avg X - μ = ((∑ j : Fin M₀, f (X j)) - (M₀ : ℝ) * μ) / (M₀ : ℝ) := by
      unfold avg; field_simp [hM'.ne']
    simp_rw [hrw, finiteMean, ← mul_div_assoc, ← Finset.sum_div]
    have hnum : (∑ X : Ω, (iidDist (ProbDist.uniform : ProbDist (ShellWord n w)) M₀).pmf X *
        ((∑ j : Fin M₀, f (X j)) - (M₀ : ℝ) * μ)) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ProbDist.sum_one, one_mul]
      change finiteMean (iidDist (ProbDist.uniform : ProbDist (ShellWord n w)) M₀)
        (fun X => ∑ j : Fin M₀, f (X j)) - (M₀ : ℝ) * μ = 0
      linarith [hmean]
    rw [hnum, zero_div]
  · have hrw (X : Ω) : (avg X - μ) ^ 2 = ((∑ j : Fin M₀, f (X j)) - (M₀ : ℝ) * μ) ^ 2 / (M₀ : ℝ) ^ 2 := by
      unfold avg; field_simp [hM'.ne']
    simp_rw [hrw, finiteMean, ← mul_div_assoc, ← Finset.sum_div]
    rw [← hmean]
    change finiteVariance (iidDist (ProbDist.uniform : ProbDist (ShellWord n w)) M₀)
      (fun X => ∑ j : Fin M₀, f (X j)) / (M₀ : ℝ) ^ 2 ≤ _
    rw [finiteVariance_iid_sum]
    have hvar_le : finiteVariance (ProbDist.uniform : ProbDist (ShellWord n w)) f ≤
        finiteMean (ProbDist.uniform : ProbDist (ShellWord n w)) (fun S => (f S) ^ 2) := by
      unfold finiteVariance
      change finiteMean (ProbDist.uniform : ProbDist (ShellWord n w)) (fun S => (f S - μ) ^ 2) ≤ _
      unfold finiteMean
      have hsq (S : ShellWord n w) :
          (ProbDist.uniform : ProbDist (ShellWord n w)).pmf S * (f S - μ) ^ 2 =
          (ProbDist.uniform : ProbDist (ShellWord n w)).pmf S * (f S) ^ 2 -
          2 * μ * ((ProbDist.uniform : ProbDist (ShellWord n w)).pmf S * f S) +
          μ ^ 2 * (ProbDist.uniform : ProbDist (ShellWord n w)).pmf S := by ring
      simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ProbDist.sum_one]
      change finiteMean (ProbDist.uniform : ProbDist (ShellWord n w)) (fun S => (f S) ^ 2) -
        2 * μ * μ + μ ^ 2 * 1 ≤
        finiteMean (ProbDist.uniform : ProbDist (ShellWord n w)) (fun S => (f S) ^ 2)
      nlinarith [sq_nonneg μ]
    calc
      (M₀ : ℝ) * finiteVariance (ProbDist.uniform : ProbDist (ShellWord n w)) f / (M₀ : ℝ) ^ 2
          = finiteVariance (ProbDist.uniform : ProbDist (ShellWord n w)) f / (M₀ : ℝ) := by
            field_simp [hM'.ne']
      _ ≤ finiteMean (ProbDist.uniform : ProbDist (ShellWord n w)) (fun S => (f S) ^ 2) / (M₀ : ℝ) :=
            div_le_div_of_nonneg_right hvar_le hM'.le

/-- Core Substep 2b+2c expectation bound: for any `n, w, M₀, r, lam`, given the typical-set
unit-interval bound `Cunit`, the log-scale integral bound `Llog`, the fixed-cutoff L1 error `L0`,
and the atypical null mass `Pbad`, the expected positive-part shortfall over uniform `M₀`-books
satisfies
`E_X[∑ z, max (lam * N(z) - R_X(z)) 0] ≤ (∑ z, max (lam * N(z) - r * G(z)) 0) + error`. -/
theorem expected_posPart_le_adaptive (W : DMC Bool Z) (hw_pos : ∀ z, 0 < W.trans false z)
    {n w M₀ : ℕ} (hw1 : 1 ≤ w) (hwn : w ≤ n) (hM₀ : 0 < M₀)
    (hs : ∀ z, |referenceScore (dmcRow W false) (fun _ : Unit => dmcRow W true) n (fun _ => w) z| ≤ 1 / 2)
    (Tset : Finset (Fin n → Z))
    {r lam Cunit Llog L0 Pbad : ℝ} (hr : 0 < r) (hlam : 0 < lam)
    (hCunit : 0 < Cunit) (hLlog : 0 ≤ Llog) (hL0 : 0 ≤ L0) (hPbad : 0 ≤ Pbad)
    (hunit : ∀ z ∈ Tset, ∀ u : ℝ,
      let N := iidDist (dmcRow W false) n
      let G := iidDist (referenceMarginal (dmcRow W false) (fun _ : Unit => dmcRow W true) hw_pos n (fun _ => w) hs) n
      (∑ S : ShellWord n w,
        if Real.exp u ≤ wordLikelihood (dmcRow W false) (dmcRow W true) S z ∧
           wordLikelihood (dmcRow W false) (dmcRow W true) S z < Real.exp (u + 1)
        then wordLikelihood (dmcRow W false) (dmcRow W true) S z else 0) / (n.choose w : ℝ) ≤
      Cunit * (G.pmf z / N.pmf z) / Real.sqrt w)
    (hlog_int :
      let N := iidDist (dmcRow W false) n
      let G := iidDist (referenceMarginal (dmcRow W false) (fun _ : Unit => dmcRow W true) hw_pos n (fun _ => w) hs) n
      ∑ z, G.pmf z * |Real.log (adaptiveScale w r (G.pmf z / N.pmf z) lam)| ≤ Llog)
    (hl0_err :
      let N := iidDist (dmcRow W false) n
      let G := iidDist (referenceMarginal (dmcRow W false) (fun _ : Unit => dmcRow W true) hw_pos n (fun _ => w) hs) n
      ∑ z, |fixedCutoffMass (dmcRow W false) (dmcRow W true) w (Real.log M₀) z - r * G.pmf z| ≤ L0)
    (hbad_err : eventMass (iidDist (dmcRow W false) n) Tsetᶜ ≤ Pbad) :
    let Q₀ := dmcRow W false
    let Q₁ := dmcRow W true
    let N := iidDist Q₀ n
    let G := iidDist (referenceMarginal Q₀ (fun _ : Unit => Q₁) hw_pos n (fun _ => w) hs) n
    let C2 := 2 / (1 - Real.exp (-1)) * Cunit
    (∑ X : Fin M₀ → ShellWord n w, ∑ z, max (lam * N.pmf z - keylessEmpirical W X z) 0) /
      (Fintype.card (Fin M₀ → ShellWord n w) : ℝ) ≤
    (∑ z, max (lam * N.pmf z - r * G.pmf z) 0) +
      L0 + Cunit * (1 + Llog) / Real.sqrt w + (Real.sqrt C2 + C2) / Real.sqrt w + lam * Pbad := by
  intro Q₀ Q₁ N G C2
  have hM' : (0 : ℝ) < M₀ := Nat.cast_pos.mpr hM₀
  have hw0 : 0 < w := hw1
  have hw' : (0 : ℝ) < w := Nat.cast_pos.mpr hw0
  have hC2 : 0 < C2 := by
    have : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    unfold C2; positivity
  letI : Nonempty (ShellWord n w) := ⟨⟨Finset.univ.filter (fun i : Fin n => i.val < w),
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      have hb : (Finset.univ.filter (fun i : Fin n => i.val < w)) =
          (Finset.univ : Finset (Fin w)).map ⟨Fin.castLE hwn, Fin.castLE_injective hwn⟩ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        exact ⟨fun hi => ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
      rw [hb, Finset.card_map, Finset.card_univ, Fintype.card_fin]⟩⟩⟩
  let Ω := Fin M₀ → ShellWord n w
  letI : Nonempty Ω := ⟨fun _ => Classical.arbitrary _⟩
  let PΩ : ProbDist Ω := ProbDist.uniform
  let PS : ProbDist (ShellWord n w) := ProbDist.uniform
  have hcardΩ : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  -- Rewrite LHS as `∑ z, finiteMean PΩ (fun X => max (lam * N.pmf z - keylessEmpirical W X z) 0)`
  have hlhs_eq :
      (∑ X : Ω, ∑ z, max (lam * N.pmf z - keylessEmpirical W X z) 0) / (Fintype.card Ω : ℝ) =
      ∑ z, finiteMean PΩ (fun X => max (lam * N.pmf z - keylessEmpirical W X z) 0) := by
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold finiteMean PΩ ProbDist.uniform
    dsimp only
    rw [← Finset.mul_sum, one_div, inv_mul_eq_div]
  rw [hlhs_eq]
  -- Pointwise bound for `z ∈ Tset`
  have htyp (z : Fin n → Z) (hz : z ∈ Tset) :
      finiteMean PΩ (fun X => max (lam * N.pmf z - keylessEmpirical W X z) 0) ≤
      max (lam * N.pmf z - r * G.pmf z) 0 +
      |fixedCutoffMass Q₀ Q₁ w (Real.log M₀) z - r * G.pmf z| +
      Cunit * G.pmf z * (1 + |Real.log (adaptiveScale w r (G.pmf z / N.pmf z) lam)|) / Real.sqrt w +
      (Real.sqrt C2 * Real.sqrt (N.pmf z * G.pmf z) + C2 * G.pmf z) / Real.sqrt w := by
    have hNpos : 0 < N.pmf z := by
      dsimp only [N, iidDist]; exact Finset.prod_pos fun i _ => hw_pos (z i)
    let g := G.pmf z / N.pmf z
    have hg_nn : 0 ≤ g := div_nonneg (G.nonneg z) hNpos.le
    let d := adaptiveScale w r g lam
    have hd_pos : 0 < d := adaptiveScale_pos hw0 r g lam
    have hd_le1 : d ≤ 1 := adaptiveScale_le_one w r g lam
    have hd_ge : 1 / Real.sqrt w ≤ d := adaptiveScale_ge_inv_sqrt hw1 r g lam
    let m₀ := Real.log M₀
    let T := m₀ + Real.log d
    have hTm : T ≤ m₀ := by linarith [Real.log_nonpos hd_pos.le hd_le1]
    let f (S : ShellWord n w) : ℝ :=
      if wordLikelihood Q₀ Q₁ S z ≤ Real.exp T then wordLikelihood Q₀ Q₁ S z else 0
    have hμ_eq : finiteMean PS f = fixedCutoffDensity Q₀ Q₁ w T z := by
      unfold finiteMean PS ProbDist.uniform fixedCutoffDensity f
      dsimp only
      rw [← Finset.mul_sum, one_div, inv_mul_eq_div, Fintype.card_coe, binarySupports_card]
    let avg (X : Ω) : ℝ := (∑ j : Fin M₀, f (X j)) / (M₀ : ℝ)
    let μT := fixedCutoffDensity Q₀ Q₁ w T z
    have hY_ge (X : Ω) : avg X ≤ keylessEmpirical W X z / N.pmf z := by
      have hlik_eq (S : ShellWord n w) : shellMLLaw W S z / N.pmf z = wordLikelihood Q₀ Q₁ S z := by
        unfold shellMLLaw N iidDist wordLikelihood Q₀ Q₁ dmcRow DMC.power
        dsimp only
        rw [← Finset.prod_div_distrib, ← Finset.prod_ite_mem_eq S.val]
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hi : i ∈ S.val
        · simp [hi]
        · simp [hi, div_self (hw_pos (z i)).ne']
      unfold avg keylessEmpirical
      rw [div_div, mul_comm (M₀ : ℝ) (N.pmf z), ← div_div]
      refine div_le_div_of_nonneg_right ?_ hM'.le
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [hlik_eq (X j)]
      unfold f
      split_ifs
      · exact le_rfl
      · exact Finset.prod_nonneg fun i _ => div_nonneg (Q₁.nonneg _) (hw_pos _).le
    have hpt (X : Ω) :
        max (lam * N.pmf z - keylessEmpirical W X z) 0 ≤
        N.pmf z * (max ((lam - r * g) - (avg X - μT)) 0 + |μT - r * g|) := by
      have heq : lam * N.pmf z - keylessEmpirical W X z =
          N.pmf z * (lam - keylessEmpirical W X z / N.pmf z) := by
        field_simp [hNpos.ne']
      rw [heq]
      have hmul : max (N.pmf z * (lam - keylessEmpirical W X z / N.pmf z)) 0 =
          N.pmf z * max (lam - keylessEmpirical W X z / N.pmf z) 0 := by
        rw [mul_max_of_nonneg _ _ hNpos.le, mul_zero]
      rw [hmul]
      exact mul_le_mul_of_nonneg_left
        (posPart_le_of_truncation (lam := lam) (rg := r * g) (muT := μT) (hY_ge X)) hNpos.le
    have hmean_step :
        finiteMean PΩ (fun X => max (lam * N.pmf z - keylessEmpirical W X z) 0) ≤
        N.pmf z * (finiteMean PΩ (fun X => max ((lam - r * g) - (avg X - μT)) 0) + |μT - r * g|) := by
      have h1 : finiteMean PΩ (fun X => max (lam * N.pmf z - keylessEmpirical W X z) 0) ≤
          finiteMean PΩ (fun X => N.pmf z * (max ((lam - r * g) - (avg X - μT)) 0 + |μT - r * g|)) :=
        Finset.sum_le_sum fun X _ => mul_le_mul_of_nonneg_left (hpt X) (PΩ.nonneg X)
      refine h1.trans_eq ?_
      unfold finiteMean
      have h2 : (∑ X : Ω, PΩ.pmf X * (N.pmf z * (max (lam - r * g - (avg X - μT)) 0 + |μT - r * g|))) =
          N.pmf z * ((∑ X : Ω, PΩ.pmf X * max (lam - r * g - (avg X - μT)) 0) +
            (∑ X : Ω, PΩ.pmf X) * |μT - r * g|) := by
        rw [mul_add, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun X _ => by ring
      rw [h2, PΩ.sum_one, one_mul]
    -- Bound variance of `avg X - μT` via `shell_iid_average_var_le` and `adaptive_second_moment_le`
    obtain ⟨hξ_mean, hξ_var⟩ := shell_iid_average_var_le hM₀ f
    rw [hμ_eq] at hξ_mean hξ_var
    have hvar_bound :
        finiteMean PΩ (fun X => (avg X - μT) ^ 2) ≤ C2 * g * d / Real.sqrt w := by
      refine hξ_var.trans ?_
      have hf2 : finiteMean PS (fun S => (f S) ^ 2) =
          (∑ S : ShellWord n w, if wordLikelihood Q₀ Q₁ S z ≤ Real.exp T
            then (wordLikelihood Q₀ Q₁ S z) ^ 2 else 0) / (n.choose w : ℝ) := by
        unfold finiteMean PS ProbDist.uniform f
        dsimp only
        rw [← Finset.mul_sum, one_div, inv_mul_eq_div, Fintype.card_coe, binarySupports_card]
        congr 1
        refine Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
      rw [hf2]
      have hsec := adaptive_second_moment_le Q₀ Q₁ hw_pos hwn hCunit.le hg_nn z (hunit z hz) T
      have hexpT : Real.exp T / (M₀ : ℝ) = d := by
        unfold T m₀
        rw [Real.exp_add, Real.exp_log hM', Real.exp_log hd_pos, mul_div_cancel_left₀ _ hM'.ne']
      calc
        _ ≤ ((2 / (1 - Real.exp (-1))) * Real.exp T * Cunit * g / Real.sqrt w) / (M₀ : ℝ) :=
          div_le_div_of_nonneg_right hsec hM'.le
        _ = C2 * g * (Real.exp T / (M₀ : ℝ)) / Real.sqrt w := by unfold C2; ring
        _ = C2 * g * d / Real.sqrt w := by rw [hexpT]
    -- Fluctuation bound: split on `|lam - r * g| < 1 / √w` vs `≥ 1 / √w`
    have hfluct :
        finiteMean PΩ (fun X => max ((lam - r * g) - (avg X - μT)) 0) - max (lam - r * g) 0 ≤
        (Real.sqrt C2 * Real.sqrt g + C2 * g) / Real.sqrt w := by
      let Δ := lam - r * g
      by_cases hsmall : |Δ| < 1 / Real.sqrt w
      · have hd_eq : d = 1 / Real.sqrt w := by
          unfold d adaptiveScale
          rw [show |r * g - lam| = |Δ| by unfold Δ; rw [abs_sub_comm]]
          rw [max_eq_left hsmall.le]
          exact min_eq_right (div_le_one_of_le₀ (Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hw1))
            (Real.sqrt_nonneg _))
        refine (expect_posPart_sub_le_sqrt PΩ (fun X => avg X - μT) Δ).trans ?_
        have h1 : Real.sqrt (finiteMean PΩ (fun X => (avg X - μT) ^ 2)) ≤
            Real.sqrt (C2 * g / (w : ℝ)) := by
          apply Real.sqrt_le_sqrt
          refine hvar_bound.trans_eq ?_
          rw [hd_eq, mul_one_div, div_div, Real.mul_self_sqrt hw'.le]
        refine h1.trans ?_
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul hC2.le]
        have hnn : 0 ≤ C2 * g / Real.sqrt w := by positivity
        rw [add_div]; linarith
      · have hge : 1 / Real.sqrt w ≤ |Δ| := not_lt.mp hsmall
        have hΔ_ne : Δ ≠ 0 := by
          intro h0; rw [h0, abs_zero] at hge
          linarith [one_div_pos.mpr (Real.sqrt_pos.mpr hw')]
        have hd_le : d ≤ |Δ| := by
          unfold d adaptiveScale
          rw [show |r * g - lam| = |Δ| by unfold Δ; rw [abs_sub_comm]]
          exact (min_le_right _ _).trans (max_le hge le_rfl)
        refine (expect_posPart_sub_le_div PΩ (fun X => avg X - μT) hξ_mean hΔ_ne).trans ?_
        have h1 : finiteMean PΩ (fun X => (avg X - μT) ^ 2) / |Δ| ≤ C2 * g / Real.sqrt w := by
          calc
            _ ≤ (C2 * g * d / Real.sqrt w) / |Δ| := div_le_div_of_nonneg_right hvar_bound (abs_nonneg Δ)
            _ = (C2 * g / Real.sqrt w) * (d / |Δ|) := by ring
            _ ≤ (C2 * g / Real.sqrt w) * 1 :=
              mul_le_mul_of_nonneg_left ((div_le_one (abs_pos.mpr hΔ_ne)).mpr hd_le) (by positivity)
            _ = C2 * g / Real.sqrt w := mul_one _
        refine h1.trans ?_
        rw [add_div]
        exact le_add_of_nonneg_left (by positivity)
    -- Shortfall bound `|μT - r * g| ≤ |l₀ - r * g| + (l₀ - μT)`
    have hshort := adaptive_shortfall_le Q₀ Q₁ hw_pos hwn hCunit.le hg_nn z (hunit z hz) hTm
    have hμ_diff : |μT - r * g| ≤ |fixedCutoffDensity Q₀ Q₁ w m₀ z - r * g| +
        Cunit * g * (1 + |Real.log d|) / Real.sqrt w := by
      have htri := abs_sub_le μT (fixedCutoffDensity Q₀ Q₁ w m₀ z) (r * g)
      have habs : |μT - fixedCutoffDensity Q₀ Q₁ w m₀ z| = fixedCutoffDensity Q₀ Q₁ w m₀ z - μT := by
        rw [abs_sub_comm, abs_of_nonneg hshort.1]
      have hsub : m₀ - T = |Real.log d| := by
        unfold T; rw [sub_add_cancel_left, abs_of_nonpos (Real.log_nonpos hd_pos.le hd_le1)]
      rw [habs] at htri
      rw [hsub] at hshort
      linarith [hshort.2]
    -- Multiply through by `N.pmf z`
    have hNg : N.pmf z * g = G.pmf z := mul_div_cancel₀ _ hNpos.ne'
    have hNsqrtg : N.pmf z * Real.sqrt g = Real.sqrt (N.pmf z * G.pmf z) := by
      calc
        N.pmf z * Real.sqrt g = Real.sqrt ((N.pmf z) ^ 2) * Real.sqrt g := by rw [Real.sqrt_sq hNpos.le]
        _ = Real.sqrt ((N.pmf z) ^ 2 * g) := (Real.sqrt_mul (sq_nonneg _) g).symm
        _ = Real.sqrt (N.pmf z * G.pmf z) := by rw [sq, mul_assoc, hNg]
    have hmax_eq : N.pmf z * max (lam - r * g) 0 = max (lam * N.pmf z - r * G.pmf z) 0 := by
      rw [mul_max_of_nonneg _ _ hNpos.le, mul_zero, mul_sub, mul_comm (N.pmf z) lam,
        ← mul_assoc, mul_comm (N.pmf z) r, mul_assoc, hNg]
    have hl0_eq : N.pmf z * |fixedCutoffDensity Q₀ Q₁ w m₀ z - r * g| =
        |fixedCutoffMass Q₀ Q₁ w m₀ z - r * G.pmf z| := by
      rw [← abs_of_pos hNpos, ← abs_mul, mul_sub]
      congr 1
      unfold fixedCutoffMass
      rw [← mul_assoc, mul_comm (N.pmf z) r, mul_assoc, hNg]
    have hcomb : finiteMean PΩ (fun X => max ((lam - r * g) - (avg X - μT)) 0) + |μT - r * g| ≤
        max (lam - r * g) 0 + |fixedCutoffDensity Q₀ Q₁ w m₀ z - r * g| +
        Cunit * g * (1 + |Real.log d|) / Real.sqrt w +
        (Real.sqrt C2 * Real.sqrt g + C2 * g) / Real.sqrt w := by
      linarith [hfluct, hμ_diff]
    refine hmean_step.trans ((mul_le_mul_of_nonneg_left hcomb hNpos.le).trans_eq ?_)
    have hc1 : N.pmf z * (Cunit * g * (1 + |Real.log d|) / Real.sqrt w) =
        Cunit * G.pmf z * (1 + |Real.log d|) / Real.sqrt w := by
      rw [← mul_div_assoc]; congr 1; rw [← hNg]; ring
    have hc2 : N.pmf z * ((Real.sqrt C2 * Real.sqrt g + C2 * g) / Real.sqrt w) =
        (Real.sqrt C2 * Real.sqrt (N.pmf z * G.pmf z) + C2 * G.pmf z) / Real.sqrt w := by
      rw [← mul_div_assoc]; congr 1
      rw [mul_add, ← mul_assoc, mul_comm (N.pmf z) (Real.sqrt C2), mul_assoc,
        hNsqrtg, ← mul_assoc, mul_comm (N.pmf z) C2, mul_assoc, hNg]
    rw [mul_add, mul_add, mul_add, hmax_eq, hl0_eq, hc1, hc2]
  -- Pointwise bound for `z ∉ Tset`
  have hatyp (z : Fin n → Z) :
      finiteMean PΩ (fun X => max (lam * N.pmf z - keylessEmpirical W X z) 0) ≤ lam * N.pmf z := by
    have hpt (X : Ω) : max (lam * N.pmf z - keylessEmpirical W X z) 0 ≤ lam * N.pmf z := by
      have hnn : 0 ≤ keylessEmpirical W X z := by
        unfold keylessEmpirical shellMLLaw DMC.power
        dsimp only
        exact div_nonneg (Finset.sum_nonneg fun j _ => Finset.prod_nonneg fun i _ => W.nonneg _ _) hM'.le
      exact max_le (by linarith) (mul_nonneg hlam.le (N.nonneg z))
    unfold finiteMean
    calc
      _ ≤ ∑ X : Ω, PΩ.pmf X * (lam * N.pmf z) :=
        Finset.sum_le_sum fun X _ => mul_le_mul_of_nonneg_left (hpt X) (PΩ.nonneg X)
      _ = lam * N.pmf z := by rw [← Finset.sum_mul, PΩ.sum_one, one_mul]
  -- Sum over `z ∈ Tset` and `z ∈ Tsetᶜ`
  rw [← Finset.sum_add_sum_compl Tset]
  have hsum_atyp : (∑ z ∈ Tsetᶜ, finiteMean PΩ (fun X => max (lam * N.pmf z - keylessEmpirical W X z) 0)) ≤
      lam * Pbad := by
    calc
      _ ≤ ∑ z ∈ Tsetᶜ, lam * N.pmf z := Finset.sum_le_sum fun z _ => hatyp z
      _ = lam * eventMass N Tsetᶜ := (Finset.mul_sum _ _ _).symm
      _ ≤ lam * Pbad := mul_le_mul_of_nonneg_left hbad_err hlam.le
  have hcs : (∑ z : Fin n → Z, Real.sqrt (N.pmf z * G.pmf z)) ≤ 1 := by
    have h := Real.sum_sqrt_mul_sqrt_le Finset.univ N.nonneg G.nonneg
    simp_rw [← Real.sqrt_mul (N.nonneg _)] at h
    rw [N.sum_one, G.sum_one, Real.sqrt_one, one_mul] at h
    exact h
  have hsum_typ : (∑ z ∈ Tset, finiteMean PΩ (fun X => max (lam * N.pmf z - keylessEmpirical W X z) 0)) ≤
      (∑ z, max (lam * N.pmf z - r * G.pmf z) 0) +
      L0 + Cunit * (1 + Llog) / Real.sqrt w + (Real.sqrt C2 + C2) / Real.sqrt w := by
    calc
      _ ≤ ∑ z ∈ Tset, (max (lam * N.pmf z - r * G.pmf z) 0 +
            |fixedCutoffMass Q₀ Q₁ w (Real.log M₀) z - r * G.pmf z| +
            Cunit * G.pmf z * (1 + |Real.log (adaptiveScale w r (G.pmf z / N.pmf z) lam)|) / Real.sqrt w +
            (Real.sqrt C2 * Real.sqrt (N.pmf z * G.pmf z) + C2 * G.pmf z) / Real.sqrt w) :=
          Finset.sum_le_sum fun z hz => htyp z hz
      _ ≤ ∑ z : Fin n → Z, (max (lam * N.pmf z - r * G.pmf z) 0 +
            |fixedCutoffMass Q₀ Q₁ w (Real.log M₀) z - r * G.pmf z| +
            Cunit * G.pmf z * (1 + |Real.log (adaptiveScale w r (G.pmf z / N.pmf z) lam)|) / Real.sqrt w +
            (Real.sqrt C2 * Real.sqrt (N.pmf z * G.pmf z) + C2 * G.pmf z) / Real.sqrt w) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ => by
            have h1 : 0 ≤ max (lam * N.pmf z - r * G.pmf z) 0 := le_max_right _ _
            have h2 : 0 ≤ |fixedCutoffMass Q₀ Q₁ w (Real.log M₀) z - r * G.pmf z| := abs_nonneg _
            have h3 : 0 ≤ Cunit * G.pmf z * (1 + |Real.log (adaptiveScale w r (G.pmf z / N.pmf z) lam)|) / Real.sqrt w := by
              have := G.nonneg z; positivity
            have h4 : 0 ≤ (Real.sqrt C2 * Real.sqrt (N.pmf z * G.pmf z) + C2 * G.pmf z) / Real.sqrt w := by
              have := G.nonneg z; positivity
            linarith
      _ = (∑ z, max (lam * N.pmf z - r * G.pmf z) 0) +
          (∑ z, |fixedCutoffMass Q₀ Q₁ w (Real.log M₀) z - r * G.pmf z|) +
          Cunit * ((∑ z, G.pmf z) + ∑ z, G.pmf z * |Real.log (adaptiveScale w r (G.pmf z / N.pmf z) lam)|) / Real.sqrt w +
          (Real.sqrt C2 * (∑ z, Real.sqrt (N.pmf z * G.pmf z)) + C2 * (∑ z, G.pmf z)) / Real.sqrt w := by
          simp_rw [Finset.sum_add_distrib, ← Finset.sum_div, mul_add, mul_one,
            Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      _ ≤ _ := by
          rw [G.sum_one, mul_one]
          have h3 : Cunit * (1 + ∑ z, G.pmf z * |Real.log (adaptiveScale w r (G.pmf z / N.pmf z) lam)|) / Real.sqrt w ≤
              Cunit * (1 + Llog) / Real.sqrt w :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hCunit.le) (Real.sqrt_nonneg _)
          have h4 : (Real.sqrt C2 * (∑ z, Real.sqrt (N.pmf z * G.pmf z)) + C2) / Real.sqrt w ≤
              (Real.sqrt C2 + C2) / Real.sqrt w :=
            div_le_div_of_nonneg_right (by nlinarith [Real.sqrt_nonneg C2, hcs]) (Real.sqrt_nonneg _)
          linarith [hl0_err, h3, h4]
  linarith

/-- Selection + pruning of a deterministic keyless code from an expected positive-part bound. -/
theorem keyless_select_prune_posPart (B : DMC Bool Y) (W : DMC Bool Z)
    {n w M₀ : ℕ} (hM₀ : 0 < M₀) (hw : w ≤ n)
    {ε lam target : ℝ} (hlam : 0 < lam) (htarget : 0 ≤ target)
    (hfail : shellMLFailure B ε n w M₀ ≤ 1 / 2)
    (hexp : (∑ X : Fin M₀ → ShellWord n w,
      ∑ z, max (lam * (iidDist (dmcRow W false) n).pmf z - keylessEmpirical W X z) 0) /
      (Fintype.card (Fin M₀ → ShellWord n w) : ℝ) ≤ target) :
    ∃ m : ℕ, (M₀ : ℝ) - Real.sqrt M₀ ≤ m ∧ m ≤ M₀ ∧
      KeylessMeasure B W ε n (fun R =>
        ∑ z, max (lam * (iidDist (dmcRow W false) n).pmf z - R.pmf z) 0 ≤
          target + 2 * lam * shellMLFailure B ε n w M₀ + 2 / Real.sqrt M₀) m := by
  let N := iidDist (dmcRow W false) n
  let Ω := Fin M₀ → ShellWord n w
  letI : Nonempty (ShellWord n w) := ⟨⟨Finset.univ.filter (fun i : Fin n => i.val < w),
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      have hb : (Finset.univ.filter (fun i : Fin n => i.val < w)) =
          (Finset.univ : Finset (Fin w)).map ⟨Fin.castLE hw, Fin.castLE_injective hw⟩ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        exact ⟨fun hi => ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
      rw [hb, Finset.card_map, Finset.card_univ, Fintype.card_fin]⟩⟩⟩
  letI : Nonempty Ω := ⟨fun _ => Classical.arbitrary _⟩
  let F (X : Ω) := ∑ z, max (lam * N.pmf z - keylessEmpirical W X z) 0
  have hF_nn (X : Ω) : 0 ≤ F X := Finset.sum_nonneg fun z _ => le_max_right _ _
  have hF_le (X : Ω) : F X ≤ lam := by
    calc
      F X ≤ ∑ z, lam * N.pmf z := Finset.sum_le_sum fun z _ =>
        max_le (by
          have : 0 ≤ keylessEmpirical W X z := by
            unfold keylessEmpirical shellMLLaw DMC.power
            dsimp only
            exact div_nonneg (Finset.sum_nonneg fun j _ => Finset.prod_nonneg fun i _ => W.nonneg _ _)
              (Nat.cast_nonneg _)
          linarith) (mul_nonneg hlam.le (N.nonneg z))
      _ = lam := by rw [← Finset.mul_sum, N.sum_one, mul_one]
  -- Existence of `X` with `MLGood B ε X` and `F X ≤ target / (1 - fail) ≤ target + 2 * lam * fail`
  have hexists : ∃ X : Ω, MLGood B ε X ∧ F X ≤ target + 2 * lam * shellMLFailure B ε n w M₀ := by
    by_contra! hall
    let Good := Finset.univ.filter (fun X : Ω => MLGood B ε X)
    have hcardΩ : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hgood_frac : (Good.card : ℝ) / (Fintype.card Ω : ℝ) = 1 - shellMLFailure B ε n w M₀ := by
      unfold shellMLFailure
      have hc : (Good.card : ℝ) + ((Finset.univ.filter fun X : Ω => ¬ MLGood B ε X).card : ℝ) =
          (Fintype.card Ω : ℝ) := by
        have hnat : Good.card + (Finset.univ.filter fun X : Ω => ¬ MLGood B ε X).card = Fintype.card Ω := by
          have hdisj : Disjoint Good (Finset.univ.filter fun X : Ω => ¬ MLGood B ε X) := by
            rw [Finset.disjoint_left]
            intro X h1 h2
            exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
          rw [← Finset.card_union_of_disjoint hdisj]
          have hunion : Good ∪ (Finset.univ.filter fun X : Ω => ¬ MLGood B ε X) = Finset.univ := by
            ext X; simp only [Good, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            exact em (MLGood B ε X)
          rw [hunion, Finset.card_univ]
        exact_mod_cast hnat
      change (Good.card : ℝ) / (Fintype.card Ω : ℝ) =
        1 - ((Finset.univ.filter fun X : Ω => ¬ MLGood B ε X).card : ℝ) / (Fintype.card Ω : ℝ)
      field_simp [hcardΩ.ne']
      linarith
    have hfail_nn : 0 ≤ shellMLFailure B ε n w M₀ := by unfold shellMLFailure; positivity
    have hgood_pos : 1 / 2 ≤ 1 - shellMLFailure B ε n w M₀ := by linarith
    have hgt : (target + 2 * lam * shellMLFailure B ε n w M₀) * (Good.card : ℝ) < ∑ X ∈ Good, F X := by
      have hGne : Good.Nonempty := by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hne, Finset.card_empty, Nat.cast_zero, zero_div] at hgood_frac
        linarith
      calc
        _ = ∑ _ ∈ Good, (target + 2 * lam * shellMLFailure B ε n w M₀) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ < ∑ X ∈ Good, F X := Finset.sum_lt_sum_of_nonempty hGne fun X hX =>
          hall X (Finset.mem_filter.mp hX).2
    have htot : ∑ X ∈ Good, F X ≤ ∑ X : Ω, F X :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun X _ _ => hF_nn X
    have hdiv : (target + 2 * lam * shellMLFailure B ε n w M₀) * (1 - shellMLFailure B ε n w M₀) < target := by
      have h1 := (div_lt_div_iff_of_pos_right hcardΩ).mpr (hgt.trans_le htot)
      rw [mul_div_assoc, hgood_frac] at h1
      exact h1.trans_le hexp
    -- Since `target ≤ lam`? Wait: if `target ≥ lam`, then `F X ≤ lam ≤ target` contradicts `hall` directly!
    by_cases htl : target ≤ lam
    · have h1 : lam * shellMLFailure B ε n w M₀ ≤
          2 * lam * shellMLFailure B ε n w M₀ * (1 - shellMLFailure B ε n w M₀) := by
        have hm := mul_le_mul_of_nonneg_left
          (show (1 : ℝ) ≤ 2 * (1 - shellMLFailure B ε n w M₀) by linarith)
          (mul_nonneg hlam.le hfail_nn)
        linarith
      have h2 : target * shellMLFailure B ε n w M₀ ≤ lam * shellMLFailure B ε n w M₀ :=
        mul_le_mul_of_nonneg_right htl hfail_nn
      linarith [hdiv, h1, h2]
    · obtain ⟨X, hX⟩ : ∃ X : Ω, MLGood B ε X := by
        have hGne : Good.Nonempty := by
          by_contra hne
          rw [Finset.not_nonempty_iff_eq_empty] at hne
          rw [hne, Finset.card_empty, Nat.cast_zero, zero_div] at hgood_frac
          linarith
        obtain ⟨X, hX⟩ := hGne
        exact ⟨X, (Finset.mem_filter.mp hX).2⟩
      have h1 := hall X hX
      have h2 := hF_le X
      nlinarith [hfail_nn, hlam]
  obtain ⟨X, hgood, hFX⟩ := hexists
  -- Prune `X` to the surviving messages `K`, exactly as in `keyless_prune`
  obtain ⟨K, hK, hs, d, _, herr⟩ := hgood
  letI : Nonempty (Fin M₀) := ⟨⟨0, hM₀⟩⟩
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe K)
  let i : Fin K.card ↪ Fin M₀ := ⟨fun j => (e.symm j).val,
    fun _ _ hh => e.symm.injective (Subtype.ext hh)⟩
  let enc := fun j k => decide (k ∈ (X (i j)).val)
  let dec := fun y => e (d y)
  letI : Nonempty (Fin K.card) := ⟨⟨0, hK.card_pos⟩⟩
  refine ⟨K.card, hs, by simpa using Finset.card_le_univ K, hK.card_pos, enc, dec, ?_, ?_⟩
  · intro j
    simp only [dec, Ne, Equiv.apply_eq_iff_eq_symm_apply]
    exact herr (e.symm j)
  · let Q := fun j => dmcRow (W.power n) (fun k => decide (k ∈ (X j).val))
    let R := codebookWardenLaw W ProbDist.uniform enc
    have hR : R.pmf = fun z => (∑ j, (Q (i j)).pmf z) / Fintype.card (Fin K.card) := by
      funext z
      simp only [R, codebookWardenLaw, mixtureDist, ProbDist.uniform]
      rw [← Finset.mul_sum, one_div, inv_mul_eq_div]
    have hM' : (0 : ℝ) < M₀ := Nat.cast_pos.mpr hM₀
    have hcost : finiteTV R.pmf (keylessEmpirical W X) ≤ 1 / Real.sqrt M₀ := by
      have hu := embeddedWarden_tv Q i
      rw [hR]
      simp only [Fintype.card_fin] at hu ⊢
      refine hu.trans ?_
      have hl := div_le_div_of_nonneg_right (show (M₀ : ℝ) - Real.sqrt M₀ ≤ K.card from hs) hM'.le
      rw [sub_div, div_self hM'.ne'] at hl
      have he : Real.sqrt M₀ / (M₀ : ℝ) = 1 / Real.sqrt M₀ := by
        rw [div_eq_div_iff hM'.ne' (Real.sqrt_pos.mpr hM').ne', Real.mul_self_sqrt hM'.le, one_mul]
      rw [he] at hl
      linarith
    have hlip :
        (∑ z, max (lam * N.pmf z - R.pmf z) 0) ≤
        F X + 2 * finiteTV R.pmf (keylessEmpirical W X) := by
      have h2tv : 2 * finiteTV R.pmf (keylessEmpirical W X) =
          ∑ z, |R.pmf z - keylessEmpirical W X z| := by
        unfold finiteTV; ring
      rw [h2tv, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun z _ => ?_
      apply max_le _ (add_nonneg (le_max_right _ _) (abs_nonneg _))
      have h1 : lam * N.pmf z - R.pmf z ≤
          (lam * N.pmf z - keylessEmpirical W X z) + |R.pmf z - keylessEmpirical W X z| := by
        linarith [le_abs_self (keylessEmpirical W X z - R.pmf z),
          abs_sub_comm (R.pmf z) (keylessEmpirical W X z)]
      exact h1.trans (add_le_add (le_max_left _ _) le_rfl)
    change (∑ z, max (lam * N.pmf z - R.pmf z) 0) ≤ _
    have hcost2 : 2 * finiteTV R.pmf (keylessEmpirical W X) ≤ 2 / Real.sqrt M₀ := by
      have := mul_le_mul_of_nonneg_left hcost zero_le_two
      linarith [show 2 * (1 / Real.sqrt M₀) = 2 / Real.sqrt M₀ by ring]
    linarith [hlip, hFX, hcost2]

end

open Lean in
run_cmd do
  for decl in [``activeLogScore_eq_activeScore, ``fixedCutoffTotalMass_approx,
      ``shell_iid_average_var_le, ``expected_posPart_le_adaptive,
      ``keyless_select_prune_posPart] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
