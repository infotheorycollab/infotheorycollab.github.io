import InfoTheory.PaperProofs.WatermarkPackingSupport.Defs
import InfoTheory.PaperProofs.WatermarkPackingSupport.Coupling
import InfoTheory.PaperProofs.WatermarkPackingSupport.Concentration

/-!
# Theorem 1: Prescribed-Key Fractional Packing Converse and Rounding

Proves Theorem 1 (`thm:round`) of *Exact-Cover Watermarking With a Prescribed Key Law*:
1. **Converse** (`theorem1_converse`): Every `J`-message exact code of error `e`
   satisfies `1 - e ≤ V(J)`.
2. **Achievability / Rounding** (`theorem1_achievability`): For `0 < η < 1/4`,
   `H = |Y| (1 + |T|)`, `D = ⌈100 η⁻² ln(8 J H)⌉`, if `J D ≤ η B` then there exists a
   `J`-message exact code of error at most `1 - V(B) + 5 η`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace InfoTheory.PaperProofs.WatermarkPacking

namespace WatermarkModel

variable {M : WatermarkModel}

/-! ### Converse (Theorem 1, first part) -/

/-- Augmented decoder distribution on `Option (Fin J)` assigning failure mass `⊥` (`none`)
the residual probability `1 - ∑ m, dec k t m`. -/
private def decOpt {J : ℕ} (C : M.Code J) (k : M.K) (t : M.T) : Option (Fin J) → ℝ
  | some m => C.dec k t m
  | none => 1 - ∑ m : Fin J, C.dec k t m

private lemma decOpt_nonneg {J : ℕ} (C : M.Code J) (k : M.K) (t : M.T) (o : Option (Fin J)) :
    0 ≤ decOpt C k t o := by
  cases o with
  | none => exact sub_nonneg.mpr (C.dec_sum k t)
  | some m => exact C.dec_nonneg k t m

private lemma decOpt_sum {J : ℕ} (C : M.Code J) (k : M.K) (t : M.T) :
    ∑ o : Option (Fin J), decOpt C k t o = 1 := by
  rw [Fintype.sum_option]
  simp [decOpt]

/-- Auxiliary identity: the marginal of the product decoder distribution `∏_t decOpt k t (f t)`
over `M.T → Option (Fin J)` at coordinate `t₀` and value `some m` equals `dec k t₀ m`. -/
private lemma prod_dec_marginal {J : ℕ} (C : M.Code J) (k : M.K) (t₀ : M.T) (m : Fin J) :
    ∑ f ∈ Finset.univ.filter (fun f : M.T → Option (Fin J) => f t₀ = some m),
      ∏ t : M.T, decOpt C k t (f t) = C.dec k t₀ m := by
  have hrew : (∑ f ∈ Finset.univ.filter (fun f : M.T → Option (Fin J) => f t₀ = some m),
      ∏ t : M.T, decOpt C k t (f t)) =
      ∑ f : M.T → Option (Fin J), ∏ t : M.T,
        (decOpt C k t (f t) * if t = t₀ then (if f t = some m then (1 : ℝ) else 0) else 1) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.prod_mul_distrib]
    have hprod_ind : (∏ t : M.T, if t = t₀ then (if f t = some m then (1 : ℝ) else 0) else 1) =
        if f t₀ = some m then 1 else 0 := by
      rw [Finset.prod_ite_eq']
      simp
    rw [hprod_ind]
    split_ifs <;> simp
  rw [hrew]
  rw [← Fintype.prod_sum (fun t o => decOpt C k t o * if t = t₀ then (if o = some m then (1 : ℝ) else 0) else 1)]
  have hterm : ∀ t : M.T,
      (∑ o : Option (Fin J), decOpt C k t o * if t = t₀ then (if o = some m then (1 : ℝ) else 0) else 1) =
        if t = t₀ then C.dec k t₀ m else 1 := by
    intro t
    by_cases ht : t = t₀
    · subst ht
      simp only [↓reduceIte, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, decOpt]
    · simp only [ht, ↓reduceIte, mul_one, decOpt_sum C k t]
  simp_rw [hterm]
  simp

/-- **Lemma 1 (`lem:converse`, Randomized-Decoder Pooling Converse):**
Every `J`-message exact-cover code (allowing sub-stochastic failure output `⊥`) satisfies
`inf_{W ∈ 𝒲} (1 / J) ∑_m (1 - e(m, W)) ≤ V(J)`. -/
theorem lemma1_converse_avg {J : ℕ} (hJ : 0 < J) (C : M.Code J) (hExact : C.IsExact) :
    sInf ((fun W : Channel M.Y M.T => (J : ℝ)⁻¹ * ∑ m : Fin J, C.success m W) '' M.𝒲) ≤
      M.V (J : ℝ) := by
  have hJpos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hJne : (J : ℝ) ≠ 0 := ne_of_gt hJpos
  let μ : M.K → (M.T → Option (Fin J)) → ℝ := fun k f => ∏ t : M.T, decOpt C k t (f t)
  have hμ_nonneg : ∀ k f, 0 ≤ μ k f := fun k f =>
    Finset.prod_nonneg fun t _ => decOpt_nonneg C k t (f t)
  have hμ_sum : ∀ k, ∑ f : M.T → Option (Fin J), μ k f = 1 := fun k => by
    simp only [μ, ← Fintype.prod_sum, decOpt_sum, Finset.prod_const_one]
  let reg : (M.T → Option (Fin J)) → Fin J → Finset M.T :=
    fun f m => Finset.univ.filter (fun t : M.T => f t = some m)
  let π : M.Packing (J : ℝ) :=
    { a := fun k S => (J : ℝ)⁻¹ * ∑ m : Fin J,
        ∑ f ∈ Finset.univ.filter (fun f : M.T → Option (Fin J) => reg f m = S), μ k f
      x := fun k S y => (J : ℝ)⁻¹ * ∑ m : Fin J,
        (∑ f ∈ Finset.univ.filter (fun f : M.T → Option (Fin J) => reg f m = S), μ k f) * C.Q m k y
      a_nonneg := fun k S =>
        mul_nonneg (inv_nonneg.mpr (le_of_lt hJpos))
          (Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun f _ => hμ_nonneg k f)
      x_nonneg := fun k S y =>
        mul_nonneg (inv_nonneg.mpr (le_of_lt hJpos))
          (Finset.sum_nonneg fun m _ =>
            mul_nonneg (Finset.sum_nonneg fun f _ => hμ_nonneg k f) (C.Q_nonneg m k y))
      a_sum := fun k => by
        rw [← Finset.mul_sum, Finset.sum_comm]
        have hpart : ∀ m : Fin J,
            ∑ S : Finset M.T,
              ∑ f ∈ Finset.univ.filter (fun f : M.T → Option (Fin J) => reg f m = S), μ k f = 1 := by
          intro m
          rw [Finset.sum_fiberwise_of_maps_to (g := fun f => reg f m)
            (fun _ _ => Finset.mem_univ _)]
          exact hμ_sum k
        simp_rw [hpart, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one, inv_mul_cancel₀ hJne]
      a_budget := fun k t => by
        rw [← Finset.mul_sum, Finset.sum_comm]
        have hinner : ∑ m : Fin J,
            ∑ S ∈ Finset.univ.filter (fun S : Finset M.T => t ∈ S),
              ∑ f ∈ Finset.univ.filter (fun f : M.T → Option (Fin J) => reg f m = S), μ k f ≤ 1 := by
          have hm : ∀ m : Fin J,
              (∑ S ∈ Finset.univ.filter (fun S : Finset M.T => t ∈ S),
                ∑ f ∈ Finset.univ.filter (fun f : M.T → Option (Fin J) => reg f m = S), μ k f) =
              ∑ f ∈ Finset.univ.filter (fun f : M.T → Option (Fin J) => f t = some m), μ k f := by
            intro m
            rw [← Finset.sum_biUnion]
            · refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext f
              simp [reg]
            · intro S₁ _ S₂ _ hne
              exact Finset.disjoint_left.mpr fun f hf1 hf2 =>
                hne ((Finset.mem_filter.mp hf1).2.symm.trans (Finset.mem_filter.mp hf2).2)
          simp_rw [hm]
          have htot : ∑ o : Option (Fin J),
              ∑ f ∈ Finset.univ.filter (fun f : M.T → Option (Fin J) => f t = o), μ k f = 1 := by
            rw [Finset.sum_fiberwise_of_maps_to (g := fun f : M.T → Option (Fin J) => f t)
              (fun _ _ => Finset.mem_univ _)]
            exact hμ_sum k
          rw [Fintype.sum_option] at htot
          have hnone : 0 ≤ ∑ f ∈ Finset.univ.filter (fun f : M.T → Option (Fin J) => f t = none), μ k f :=
            Finset.sum_nonneg fun f _ => hμ_nonneg k f
          linarith
        exact mul_le_of_le_one_right (inv_nonneg.mpr (le_of_lt hJpos)) hinner
      x_sum_y := fun k S => by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Finset.mul_sum, C.Q_sum m k, mul_one]
      x_dom := fun k S y => by
        have hQdom : ∀ m : Fin J, M.p k * C.Q m k y ≤ M.P y := fun m => by
          rw [← hExact m y]
          exact (C.summable_pQ m y).le_tsum k (fun k' _ => mul_nonneg (M.p_nonneg k') (C.Q_nonneg m k' y))
        calc M.p k * ((J : ℝ)⁻¹ * ∑ m : Fin J,
              (∑ f ∈ Finset.univ.filter (fun f : M.T → Option (Fin J) => reg f m = S), μ k f) * C.Q m k y)
            = (J : ℝ)⁻¹ * ∑ m : Fin J,
              (∑ f ∈ Finset.univ.filter (fun f : M.T → Option (Fin J) => reg f m = S), μ k f) *
                (M.p k * C.Q m k y) := by
              rw [mul_left_comm, Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun m _ => by ring
          _ ≤ (J : ℝ)⁻¹ * ∑ m : Fin J,
              (∑ f ∈ Finset.univ.filter (fun f : M.T → Option (Fin J) => reg f m = S), μ k f) * M.P y := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_)
                (inv_nonneg.mpr (le_of_lt hJpos))
              exact mul_le_mul_of_nonneg_left (hQdom m)
                (Finset.sum_nonneg fun f _ => hμ_nonneg k f)
          _ = ((J : ℝ)⁻¹ * ∑ m : Fin J,
              ∑ f ∈ Finset.univ.filter (fun f : M.T → Option (Fin J) => reg f m = S), μ k f) * M.P y := by
              rw [← Finset.sum_mul, mul_assoc]
      x_cover := fun y => by
        have hsimpl : ∀ k : M.K,
            (∑ S : Finset M.T, M.p k * ((J : ℝ)⁻¹ * ∑ m : Fin J,
              (∑ f ∈ Finset.univ.filter (fun f : M.T → Option (Fin J) => reg f m = S), μ k f) *
                C.Q m k y)) =
            (J : ℝ)⁻¹ * ∑ m : Fin J, M.p k * C.Q m k y := by
          intro k
          have h1 : (∑ S : Finset M.T, M.p k * ((J : ℝ)⁻¹ * ∑ m : Fin J,
              (∑ f ∈ Finset.univ.filter (fun f : M.T → Option (Fin J) => reg f m = S), μ k f) *
                C.Q m k y)) =
              (J : ℝ)⁻¹ * ∑ m : Fin J,
                (∑ S : Finset M.T,
                  ∑ f ∈ Finset.univ.filter (fun f : M.T → Option (Fin J) => reg f m = S), μ k f) *
                (M.p k * C.Q m k y) := by
            calc ∑ S : Finset M.T, M.p k * ((J : ℝ)⁻¹ * ∑ m : Fin J,
                  (∑ f ∈ Finset.univ.filter (fun f : M.T → Option (Fin J) => reg f m = S), μ k f) *
                    C.Q m k y)
                = (J : ℝ)⁻¹ * ∑ S : Finset M.T, ∑ m : Fin J,
                    (∑ f ∈ Finset.univ.filter (fun f : M.T → Option (Fin J) => reg f m = S), μ k f) *
                      (M.p k * C.Q m k y) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun S _ => ?_
                  rw [mul_left_comm, Finset.mul_sum]
                  congr 1
                  refine Finset.sum_congr rfl fun m _ => by ring
              _ = (J : ℝ)⁻¹ * ∑ m : Fin J,
                    (∑ S : Finset M.T,
                      ∑ f ∈ Finset.univ.filter (fun f : M.T → Option (Fin J) => reg f m = S), μ k f) *
                    (M.p k * C.Q m k y) := by
                  congr 1
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun m _ => (Finset.sum_mul _ _ _).symm
          rw [h1]
          congr 1
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_fiberwise_of_maps_to (g := fun f => reg f m)
            (fun _ _ => Finset.mem_univ _), hμ_sum k, one_mul]
        simp_rw [hsimpl]
        have hsum_m : HasSum (fun k : M.K => ∑ m : Fin J, M.p k * C.Q m k y)
            (∑ m : Fin J, M.P y) := by
          refine hasSum_sum fun m _ => ?_
          rw [← hExact m y]
          exact (C.summable_pQ m y).hasSum
        have hscaled := hsum_m.mul_left (J : ℝ)⁻¹
        have hval : (J : ℝ)⁻¹ * ∑ _m : Fin J, M.P y = M.P y := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hJne, one_mul]
        rwa [hval] at hscaled }
  have hobj_eq : ∀ W : Channel M.Y M.T,
      π.channelObj W = (J : ℝ)⁻¹ * ∑ m : Fin J, C.success m W := by
    intro W
    have hk_eq : ∀ k : M.K,
        M.p k * ∑ S : Finset M.T, ∑ y : M.Y, π.x k S y * W.probSet y S =
          (J : ℝ)⁻¹ * ∑ m : Fin J,
            M.p k * ∑ y : M.Y, C.Q m k y * ∑ t : M.T, W.prob y t * C.dec k t m := by
      intro k
      have hinner : ∑ S : Finset M.T, ∑ y : M.Y, π.x k S y * W.probSet y S =
          (J : ℝ)⁻¹ * ∑ m : Fin J, ∑ y : M.Y, C.Q m k y * ∑ t : M.T, W.prob y t * C.dec k t m := by
        have h1 : ∑ S : Finset M.T, ∑ y : M.Y, π.x k S y * W.probSet y S =
            (J : ℝ)⁻¹ * ∑ m : Fin J, ∑ y : M.Y, C.Q m k y *
              ∑ S : Finset M.T,
                (∑ f ∈ Finset.univ.filter (fun f : M.T → Option (Fin J) => reg f m = S), μ k f) *
                  W.probSet y S := by
          simp only [π]
          simp_rw [mul_assoc, ← Finset.mul_sum]
          congr 1
          trans ∑ S : Finset M.T, ∑ m : Fin J, ∑ y : M.Y,
              C.Q m k y * ((∑ f ∈ Finset.univ.filter (fun f : M.T → Option (Fin J) => reg f m = S), μ k f) *
                W.probSet y S)
          · refine Finset.sum_congr rfl fun S _ => ?_
            trans ∑ y : M.Y, ∑ m : Fin J,
                C.Q m k y * ((∑ f ∈ Finset.univ.filter (fun f : M.T → Option (Fin J) => reg f m = S), μ k f) *
                  W.probSet y S)
            · refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun m _ => by ring
            exact Finset.sum_comm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
        rw [h1]
        congr 1
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun y _ => ?_
        congr 1
        calc ∑ S : Finset M.T,
              (∑ f ∈ Finset.univ.filter (fun f : M.T → Option (Fin J) => reg f m = S), μ k f) *
                W.probSet y S
            = ∑ S : Finset M.T,
                ∑ f ∈ Finset.univ.filter (fun f : M.T → Option (Fin J) => reg f m = S),
                  μ k f * W.probSet y (reg f m) := by
              refine Finset.sum_congr rfl fun S _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun f hf => ?_
              rw [(Finset.mem_filter.mp hf).2]
          _ = ∑ f : M.T → Option (Fin J), μ k f * W.probSet y (reg f m) :=
              Finset.sum_fiberwise_of_maps_to (g := fun f => reg f m)
                (fun _ _ => Finset.mem_univ _) _
          _ = ∑ f : M.T → Option (Fin J), ∑ t : M.T,
                if f t = some m then μ k f * W.prob y t else 0 := by
              refine Finset.sum_congr rfl fun f _ => ?_
              unfold Channel.probSet
              rw [Finset.mul_sum, Finset.sum_filter]
          _ = ∑ t : M.T, ∑ f : M.T → Option (Fin J),
                if f t = some m then μ k f * W.prob y t else 0 := Finset.sum_comm
          _ = ∑ t : M.T, W.prob y t * C.dec k t m := by
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [← Finset.sum_filter, ← Finset.sum_mul, mul_comm, prod_dec_marginal C k t m]
      rw [hinner, mul_left_comm, Finset.mul_sum]
    unfold Packing.channelObj
    simp_rw [hk_eq]
    rw [tsum_mul_left, Summable.tsum_finsetSum (fun m _ => C.summable_success m W)]
    rfl
  have hImgEq : (fun W : Channel M.Y M.T => (J : ℝ)⁻¹ * ∑ m : Fin J, C.success m W) '' M.𝒲 =
      π.channelObj '' M.𝒲 := by
    ext v; simp [hobj_eq]
  rw [hImgEq]
  exact π.obj_le_V

/-- **Theorem 1 (Converse):** Every `J`-message exact code of error at most `e` satisfies
`1 - e ≤ V(J)`. -/
theorem theorem1_converse {J : ℕ} (hJ : 0 < J) (C : M.Code J) (hExact : C.IsExact)
    {e : ℝ} (hErr : C.HasErrorAtMost e) :
    1 - e ≤ M.V (J : ℝ) := by
  have hJpos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  refine le_trans ?_ (M.lemma1_converse_avg hJ C hExact)
  apply le_csInf (M.𝒲_nonempty.image _)
  rintro _ ⟨W, hW, rfl⟩
  calc 1 - e = (J : ℝ)⁻¹ * ∑ _m : Fin J, (1 - e) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hJpos), one_mul]
    _ ≤ (J : ℝ)⁻¹ * ∑ m : Fin J, C.success m W :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hErr m W hW)
          (inv_nonneg.mpr (le_of_lt hJpos))

/-! ### Achievability / Rounding (Theorem 1, second part) -/

/-- Rounding parameter `D = ⌈100 η⁻² ln(8 J H)⌉`. -/
noncomputable def roundingD (M : WatermarkModel) (J : ℕ) (η : ℝ) : ℕ :=
  Nat.ceil (100 * η⁻¹ ^ 2 * Real.log (8 * (J : ℝ) * (M.alphabetH : ℝ)))

lemma roundingD_pos {J : ℕ} (hJ : 0 < J) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4) :
    0 < M.roundingD J η := by
  have hJH : (8 : ℝ) ≤ 8 * (J : ℝ) * (M.alphabetH : ℝ) := by
    have hJ1 : (1 : ℝ) ≤ (J : ℝ) := Nat.one_le_cast.mpr hJ
    have hH1 : (1 : ℝ) ≤ (M.alphabetH : ℝ) := Nat.one_le_cast.mpr M.alphabetH_pos
    nlinarith
  have hlog : (1 : ℝ) < Real.log (8 * (J : ℝ) * (M.alphabetH : ℝ)) := by
    have hexp : Real.exp 1 < 8 := by linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le hexp hJH)
  have hval : (0 : ℝ) < 100 * η⁻¹ ^ 2 * Real.log (8 * (J : ℝ) * (M.alphabetH : ℝ)) := by
    positivity
  exact Nat.ceil_pos.mpr hval

/-- Union bound arithmetic: `2 J H exp(-η² D / 3) < 1`. -/
private lemma union_bound_lt_one {J : ℕ} (hJ : 0 < J) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4) :
    2 * (J : ℝ) * (M.alphabetH : ℝ) *
      Real.exp (-(η ^ 2 * (M.roundingD J η : ℝ) / 3)) < 1 := by
  have hJpos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hHpos : (0 : ℝ) < (M.alphabetH : ℝ) := Nat.cast_pos.mpr M.alphabetH_pos
  have hJH : (8 : ℝ) ≤ 8 * (J : ℝ) * (M.alphabetH : ℝ) := by
    have hJ1 : (1 : ℝ) ≤ (J : ℝ) := Nat.one_le_cast.mpr hJ
    have hH1 : (1 : ℝ) ≤ (M.alphabetH : ℝ) := Nat.one_le_cast.mpr M.alphabetH_pos
    nlinarith
  have hlog_pos : 0 < Real.log (8 * (J : ℝ) * (M.alphabetH : ℝ)) :=
    Real.log_pos (by linarith)
  have hDge : 100 * η⁻¹ ^ 2 * Real.log (8 * (J : ℝ) * (M.alphabetH : ℝ)) ≤
      (M.roundingD J η : ℝ) := Nat.le_ceil _
  have hexp_arg : Real.log (8 * (J : ℝ) * (M.alphabetH : ℝ)) ≤
      η ^ 2 * (M.roundingD J η : ℝ) / 3 := by
    have hmul := mul_le_mul_of_nonneg_left hDge (sq_nonneg η)
    have hsimp : η ^ 2 * (100 * η⁻¹ ^ 2 * Real.log (8 * (J : ℝ) * (M.alphabetH : ℝ))) =
        100 * Real.log (8 * (J : ℝ) * (M.alphabetH : ℝ)) := by
      field_simp [ne_of_gt hη0]
    rw [hsimp] at hmul
    linarith
  have hexp_le : Real.exp (-(η ^ 2 * (M.roundingD J η : ℝ) / 3)) ≤
      (8 * (J : ℝ) * (M.alphabetH : ℝ))⁻¹ := by
    calc Real.exp (-(η ^ 2 * (M.roundingD J η : ℝ) / 3))
        ≤ Real.exp (-Real.log (8 * (J : ℝ) * (M.alphabetH : ℝ))) :=
          Real.exp_le_exp.mpr (neg_le_neg hexp_arg)
      _ = (8 * (J : ℝ) * (M.alphabetH : ℝ))⁻¹ := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]
  calc 2 * (J : ℝ) * (M.alphabetH : ℝ) *
        Real.exp (-(η ^ 2 * (M.roundingD J η : ℝ) / 3))
      ≤ 2 * (J : ℝ) * (M.alphabetH : ℝ) * (8 * (J : ℝ) * (M.alphabetH : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = 1 / 4 := by field_simp [ne_of_gt hJpos, ne_of_gt hHpos]; ring
    _ < 1 := by norm_num

private def equivSelf {A B C : Type*} (m : B) : {i : A × B × C // ¬ i.2.1 ≠ m} ≃ A × C where
  toFun i := (i.1.1, i.1.2.2)
  invFun p := ⟨(p.1, m, p.2), by simp⟩
  left_inv := fun ⟨⟨a, b, c⟩, hb⟩ => by simp only [not_not] at hb; subst hb; rfl
  right_inv := fun ⟨_, _⟩ => rfl

private lemma sum_equivSelf {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq B]
    (m : B) (f : {i : A × B × C // ¬ i.2.1 ≠ m} → ℝ) :
    ∑ i : {i : A × B × C // ¬ i.2.1 ≠ m}, f i =
      ∑ a : A, ∑ c : C, f ⟨(a, m, c), by simp⟩ := by
  rw [Fintype.sum_equiv (equivSelf m) f (fun p : A × C => f ⟨(p.1, m, p.2), by simp⟩)]
  · exact Fintype.sum_prod_type _
  · rintro ⟨⟨a, b, c⟩, hb⟩
    simp only [not_not] at hb
    subst hb; rfl

set_option maxHeartbeats 400000 in
/-- **Theorem 1 (Achievability / Rounding):** If `J D ≤ η B` where `0 < η < 1/4` and
`D = ⌈100 η⁻² ln(8 J H)⌉`, then there exists a `J`-message exact-cover code with a
deterministic decoder and worst-case error at most `1 - V(B) + 5 η`. -/
theorem theorem1_achievability {J : ℕ} (hJ : 0 < J) {B η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1 / 4)
    (hcond : (J : ℝ) * (M.roundingD J η : ℝ) ≤ η * B) :
    ∃ C : M.Code J, C.IsExact ∧ C.IsDeterministic ∧ C.HasErrorAtMost (1 - M.V B + 5 * η) := by
  let D : ℕ := M.roundingD J η
  have hDpos : 0 < D := M.roundingD_pos hJ hη0 hη1
  have hDposR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hDpos
  have hJposR : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hBgeD : (D : ℝ) ≤ B := by
    have hJ1 : (1 : ℝ) ≤ (J : ℝ) := Nat.one_le_cast.mpr hJ
    have : (D : ℝ) ≤ (J : ℝ) * (D : ℝ) := le_mul_of_one_le_left (le_of_lt hDposR) hJ1
    have : (D : ℝ) ≤ η * B := le_trans this hcond
    nlinarith
  have hBpos : 0 < B := lt_of_lt_of_le hDposR hBgeD
  -- Step 1: Pick a near-optimal packing within η/2 of V(B)
  obtain ⟨π, hπ⟩ := M.exists_packing_gt hBpos (by linarith : 0 < η / 2)
  -- Step 2: Truncate the countable key space K to a finite subset K₀ with tail mass ≤ η/2
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : Finset M.K, 1 - ∑ k ∈ K₀, M.p k ≤ η / 2 := by
    have htend : Filter.Tendsto (fun s : Finset M.K => ∑ k ∈ s, M.p k) Filter.atTop (nhds 1) :=
      M.p_sum
    have hmem : Set.Ioi (1 - η / 2) ∈ nhds (1 : ℝ) := Ioi_mem_nhds (by linarith)
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (htend.eventually hmem)
    exact ⟨K₀, by linarith [hK₀ K₀ le_rfl]⟩
  -- Conditional text distribution Q_pack k S y = x k S y / a k S (with fallback P y if a k S = 0)
  let Qp : M.K → Finset M.T → M.Y → ℝ := fun k S y =>
    if π.a k S = 0 then M.P y else π.x k S y / π.a k S
  have hQp_nonneg : ∀ k S y, 0 ≤ Qp k S y := fun k S y => by
    dsimp [Qp]; split_ifs
    · exact M.P_nonneg y
    · exact div_nonneg (π.x_nonneg k S y) (π.a_nonneg k S)
  have hQp_sum : ∀ k S, ∑ y : M.Y, Qp k S y = 1 := fun k S => by
    dsimp [Qp]; split_ifs with ha
    · exact M.P_sum
    · rw [← Finset.sum_div, π.x_sum_y, div_self ha]
  have hQp_mul : ∀ k S y, π.a k S * Qp k S y = π.x k S y := fun k S y => by
    dsimp [Qp]; split_ifs with ha
    · have hx0 : π.x k S y = 0 := by
        have hle := Finset.single_le_sum (fun y' _ => π.x_nonneg k S y') (Finset.mem_univ y)
        rw [π.x_sum_y, ha] at hle
        exact le_antisymm hle (π.x_nonneg k S y)
      rw [ha, zero_mul, hx0]
    · exact mul_div_cancel₀ _ ha
  have hQp_dom : ∀ k S y, M.p k * Qp k S y ≤ M.P y := fun k S y => by
    dsimp [Qp]; split_ifs with ha
    · exact mul_le_of_le_one_left (M.P_nonneg y) (M.p_le_one k)
    · have hapos : 0 < π.a k S := lt_of_le_of_ne (π.a_nonneg k S) (Ne.symm ha)
      rw [mul_div_assoc', div_le_iff₀ hapos, mul_comm (M.P y)]
      exact π.x_dom k S y
  -- Normalized target mass s_val k y t = (∑_{S ∋ t} p_k x_{kSy}) / P(y)
  let sval : M.K → M.Y → M.T → ℝ := fun k y t =>
    (∑ S ∈ Finset.univ.filter (fun S : Finset M.T => t ∈ S), M.p k * π.x k S y) / M.P y
  have hsval_nonneg : ∀ k y t, 0 ≤ sval k y t := fun k y t =>
    div_nonneg (Finset.sum_nonneg fun S _ => mul_nonneg (M.p_nonneg k) (π.x_nonneg k S y))
      (M.P_nonneg y)
  have hsval_le_invB : ∀ k y t, sval k y t ≤ B⁻¹ := fun k y t => by
    dsimp [sval]
    rw [div_le_iff₀ (M.P_pos y)]
    calc ∑ S ∈ Finset.univ.filter (fun S : Finset M.T => t ∈ S), M.p k * π.x k S y
        ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset M.T => t ∈ S), π.a k S * M.P y :=
          Finset.sum_le_sum fun S _ => π.x_dom k S y
      _ = (∑ S ∈ Finset.univ.filter (fun S : Finset M.T => t ∈ S), π.a k S) * M.P y :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ B⁻¹ * M.P y := mul_le_mul_of_nonneg_right (π.a_budget k t) (M.P_nonneg y)
  have hsum_mass_le_one : ∀ y : M.Y,
      ∑ k : K₀, (∑ S : Finset M.T, M.p k.1 * π.x k.1 S y) / M.P y ≤ 1 := fun y => by
    rw [← Finset.sum_div, div_le_one (M.P_pos y)]
    have hsum_sub : ∑ k : K₀, ∑ S : Finset M.T, M.p k.1 * π.x k.1 S y =
        ∑ k ∈ K₀, ∑ S : Finset M.T, M.p k * π.x k S y :=
      Finset.sum_coe_sort K₀ (fun k => ∑ S : Finset M.T, M.p k * π.x k S y)
    rw [hsum_sub, ← (π.x_cover y).tsum_eq]
    exact (π.x_cover y).summable.sum_le_tsum K₀
      (fun k _ => Finset.sum_nonneg fun S _ => mul_nonneg (M.p_nonneg k) (π.x_nonneg k S y))
  have hsum_sval_le_one : ∀ y t, ∑ k : K₀, sval k.1 y t ≤ 1 := fun y t => by
    calc ∑ k : K₀, sval k.1 y t
        ≤ ∑ k : K₀, (∑ S : Finset M.T, M.p k.1 * π.x k.1 S y) / M.P y := by
          refine Finset.sum_le_sum fun k _ => div_le_div_of_nonneg_right ?_ (M.P_nonneg y)
          exact Finset.sum_le_univ_sum_of_nonneg fun S =>
            mul_nonneg (M.p_nonneg k.1) (π.x_nonneg k.1 S y)
      _ ≤ 1 := hsum_mass_le_one y
  -- Step 3: Finite product probability space over Idx = K₀ × Fin J × Fin D
  let Idx := K₀ × Fin J × Fin D
  let μ : Idx → Finset M.T → ℝ := fun i S => π.a i.1.1 S
  have hμ_nonneg : ∀ i S, 0 ≤ μ i S := fun i S => π.a_nonneg i.1.1 S
  have hμ_sum : ∀ i, ∑ S : Finset M.T, μ i S = 1 := fun i => π.a_sum i.1.1
  -- Collision indicator for message m at key k and output t
  let Cind : (Idx → Finset M.T) → Fin J → K₀ → M.T → ℝ := fun ω m k t =>
    if ∃ m' : Fin J, m' ≠ m ∧ ∃ l : Fin D, t ∈ ω (k, m', l) then 1 else 0
  -- Bad events
  let BadColl : Fin J → M.Y → M.T → (Idx → Finset M.T) → Prop := fun m y t ω =>
    2 * η < ∑ k : K₀, Cind ω m k t * sval k.1 y t
  let BadAcc : Fin J → M.Y → M.T → (Idx → Finset M.T) → Prop := fun m y t ω =>
    ∑ k : K₀, ∑ l : Fin D,
      (1 - Cind ω m k t) * (if t ∈ ω (k, m, l) then (1 : ℝ) else 0) *
        (M.p k.1 * Qp k.1 (ω (k, m, l)) y / ((D : ℝ) * M.P y)) <
      ∑ k : K₀, (1 - Cind ω m k t) * sval k.1 y t - η
  let BadMassUp : Fin J → M.Y → (Idx → Finset M.T) → Prop := fun m y ω =>
    η < ∑ k : K₀, ∑ l : Fin D,
      M.p k.1 * Qp k.1 (ω (k, m, l)) y / ((D : ℝ) * M.P y) -
      ∑ k : K₀, (∑ S : Finset M.T, M.p k.1 * π.x k.1 S y) / M.P y
  let BadMassLo : Fin J → M.Y → (Idx → Finset M.T) → Prop := fun m y ω =>
    ∑ k : K₀, ∑ l : Fin D,
      M.p k.1 * Qp k.1 (ω (k, m, l)) y / ((D : ℝ) * M.P y) -
      ∑ k : K₀, (∑ S : Finset M.T, M.p k.1 * π.x k.1 S y) / M.P y < -η
  -- Bound 1: Pr(BadColl m y t) ≤ exp(-η² D / 3)
  have hBadColl : ∀ m y t,
      prodProbEvent μ (BadColl m y t) ≤ Real.exp (-(η ^ 2 * (D : ℝ) / 3)) := by
    intro m y t
    -- Re-index Idx → Finset M.T as K₀ → (Fin J × Fin D → Finset M.T)
    let eK : (Idx → Finset M.T) ≃ (K₀ → (Fin J × Fin D → Finset M.T)) := Equiv.curry K₀ (Fin J × Fin D) (Finset M.T)
    let ν : K₀ → (Fin J × Fin D → Finset M.T) → ℝ :=
      fun k σ => prodProb (fun _ : Fin J × Fin D => π.a k.1) σ
    have hν_nonneg : ∀ k σ, 0 ≤ ν k σ := fun k σ => prodProb_nonneg (fun _ => π.a_nonneg k.1) σ
    have hν_sum : ∀ k, ∑ σ : Fin J × Fin D → Finset M.T, ν k σ = 1 :=
      fun k => prodProb_sum_one (fun _ => π.a_sum k.1)
    let Xk : K₀ → (Fin J × Fin D → Finset M.T) → ℝ := fun k σ =>
      (if ∃ m' : Fin J, m' ≠ m ∧ ∃ l : Fin D, t ∈ σ (m', l) then (1 : ℝ) else 0) * sval k.1 y t
    have hprob_eq : prodProbEvent μ (BadColl m y t) =
        prodProbEvent ν (fun τ => 2 * η < ∑ k : K₀, Xk k (τ k)) := by
      unfold prodProbEvent
      rw [Fintype.sum_equiv eK _ (fun τ => if 2 * η < ∑ k : K₀, Xk k (τ k) then prodProb ν τ else 0)]
      intro ω
      have hprod : prodProb μ ω = prodProb ν (eK ω) := by
        unfold prodProb ν
        rw [Fintype.prod_prod_type]
        rfl
      have hcond_eq : BadColl m y t ω ↔ 2 * η < ∑ k : K₀, Xk k (eK ω k) := Iff.rfl
      by_cases h : BadColl m y t ω
      · simp only [h, ↓reduceIte, hcond_eq.mp h, hprod]
      · simp only [h, ↓reduceIte, mt hcond_eq.mpr h]
    -- Bound E[Xk k] ≤ η * sval k y t
    have hmean_k : ∀ k : K₀,
        ∑ σ : Fin J × Fin D → Finset M.T, ν k σ * Xk k σ ≤ η * sval k.1 y t := by
      intro k
      have hcoll_prob : ∑ σ : Fin J × Fin D → Finset M.T,
          ν k σ * (if ∃ m' : Fin J, m' ≠ m ∧ ∃ l : Fin D, t ∈ σ (m', l) then (1 : ℝ) else 0) ≤
          (J : ℝ) * (D : ℝ) * B⁻¹ := by
        have hpt : ∀ σ : Fin J × Fin D → Finset M.T,
            (if ∃ m' : Fin J, m' ≠ m ∧ ∃ l : Fin D, t ∈ σ (m', l) then (1 : ℝ) else 0) ≤
            ∑ p : Fin J × Fin D, if t ∈ σ p then (1 : ℝ) else 0 := by
          intro σ
          split_ifs with h
          · rcases h with ⟨m', _, l, ht⟩
            calc (1 : ℝ) = if t ∈ σ (m', l) then 1 else 0 := by simp [ht]
              _ ≤ ∑ p : Fin J × Fin D, if t ∈ σ p then (1 : ℝ) else 0 :=
                Finset.single_le_sum (f := fun p : Fin J × Fin D => if t ∈ σ p then (1 : ℝ) else 0)
                  (fun p _ => by by_cases h' : t ∈ σ p <;> simp [h']) (Finset.mem_univ (m', l))
          · exact Finset.sum_nonneg fun p _ => by by_cases h' : t ∈ σ p <;> simp [h']
        calc ∑ σ : Fin J × Fin D → Finset M.T,
              ν k σ * (if ∃ m' : Fin J, m' ≠ m ∧ ∃ l : Fin D, t ∈ σ (m', l) then (1 : ℝ) else 0)
            ≤ ∑ σ : Fin J × Fin D → Finset M.T,
              ν k σ * ∑ p : Fin J × Fin D, if t ∈ σ p then (1 : ℝ) else 0 :=
              Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hpt σ) (hν_nonneg k σ)
          _ = ∑ p : Fin J × Fin D, ∑ σ : Fin J × Fin D → Finset M.T,
              ν k σ * (if t ∈ σ p then (1 : ℝ) else 0) := by
              simp_rw [Finset.mul_sum]; exact Finset.sum_comm
          _ ≤ ∑ _p : Fin J × Fin D, B⁻¹ := by
              refine Finset.sum_le_sum fun p₀ _ => ?_
              have hmarg : ∑ σ : Fin J × Fin D → Finset M.T,
                  ν k σ * (if t ∈ σ p₀ then (1 : ℝ) else 0) =
                  ∑ S ∈ Finset.univ.filter (fun S : Finset M.T => t ∈ S), π.a k.1 S := by
                have hrew : (fun σ : Fin J × Fin D → Finset M.T =>
                    if t ∈ σ p₀ then (1 : ℝ) else 0) =
                    (fun σ => ∏ p : Fin J × Fin D,
                      if p = p₀ then (if t ∈ σ p then (1 : ℝ) else 0) else 1) := by
                  ext σ; rw [Finset.prod_ite_eq']; simp
                change prodExpect (fun _ : Fin J × Fin D => π.a k.1)
                  (fun σ => if t ∈ σ p₀ then (1 : ℝ) else 0) = _
                rw [hrew]
                rw [prodExpect_prod (fun _ : Fin J × Fin D => π.a k.1)
                  (fun p S => if p = p₀ then (if t ∈ S then (1 : ℝ) else 0) else 1)]
                have hterm : ∀ p : Fin J × Fin D,
                    (∑ S : Finset M.T, π.a k.1 S *
                      if p = p₀ then (if t ∈ S then (1 : ℝ) else 0) else 1) =
                    if p = p₀ then ∑ S ∈ Finset.univ.filter (fun S : Finset M.T => t ∈ S), π.a k.1 S
                    else 1 := by
                  intro p
                  by_cases hp : p = p₀
                  · subst hp
                    simp only [↓reduceIte, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
                  · simp only [hp, ↓reduceIte, mul_one, π.a_sum k.1]
                simp_rw [hterm]
                simp
              rw [hmarg]
              exact π.a_budget k.1 t
          _ = (J : ℝ) * (D : ℝ) * B⁻¹ := by
              simp [Fintype.card_prod, Fintype.card_fin]
      have hJD_invB : (J : ℝ) * (D : ℝ) * B⁻¹ ≤ η := by
        rw [mul_inv_le_iff₀ hBpos]
        linarith
      calc ∑ σ : Fin J × Fin D → Finset M.T, ν k σ * Xk k σ
          = (∑ σ : Fin J × Fin D → Finset M.T,
              ν k σ * (if ∃ m' : Fin J, m' ≠ m ∧ ∃ l : Fin D, t ∈ σ (m', l) then (1 : ℝ) else 0)) *
              sval k.1 y t := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun σ _ => by dsimp [Xk]; ring
        _ ≤ ((J : ℝ) * (D : ℝ) * B⁻¹) * sval k.1 y t :=
            mul_le_mul_of_nonneg_right hcoll_prob (hsval_nonneg k.1 y t)
        _ ≤ η * sval k.1 y t := mul_le_mul_of_nonneg_right hJD_invB (hsval_nonneg k.1 y t)
    have hmean_tot : ∑ k : K₀, ∑ σ : Fin J × Fin D → Finset M.T, ν k σ * Xk k σ ≤ η := by
      calc ∑ k : K₀, ∑ σ : Fin J × Fin D → Finset M.T, ν k σ * Xk k σ
          ≤ ∑ k : K₀, η * sval k.1 y t := Finset.sum_le_sum fun k _ => hmean_k k
        _ = η * ∑ k : K₀, sval k.1 y t := (Finset.mul_sum _ _ _).symm
        _ ≤ η * 1 := mul_le_mul_of_nonneg_left (hsum_sval_le_one y t) (le_of_lt hη0)
        _ = η := mul_one η
    rw [hprob_eq]
    have hmono : prodProbEvent ν (fun τ => 2 * η < ∑ k : K₀, Xk k (τ k)) ≤
        prodProbEvent ν (fun τ => η < ∑ k : K₀, (Xk k (τ k) -
          ∑ σ : Fin J × Fin D → Finset M.T, ν k σ * Xk k σ)) := by
      refine prodProbEvent_mono hν_nonneg fun τ hτ => ?_
      rw [Finset.sum_sub_distrib]
      linarith
    refine le_trans hmono ?_
    have hbern := bernstein_upper hν_nonneg hν_sum (c := B⁻¹) (inv_pos.mpr hBpos) hη0 hη1
      (X := Xk)
      (fun k σ => ⟨by dsimp [Xk]; split_ifs <;> simp [hsval_nonneg],
        by dsimp [Xk]; split_ifs
           · rw [one_mul]; exact hsval_le_invB k.1 y t
           · rw [zero_mul]; exact inv_nonneg.mpr (le_of_lt hBpos)⟩)
      (by linarith)
    refine le_trans hbern (Real.exp_le_exp.mpr ?_)
    have h1 : η ^ 2 / (3 * B⁻¹) = η ^ 2 * B / 3 := by field_simp [ne_of_gt hBpos]
    rw [h1]
    have : η ^ 2 * (D : ℝ) / 3 ≤ η ^ 2 * B / 3 := by nlinarith [sq_nonneg η]
    linarith
  -- Bound 2: Pr(BadAcc m y t) ≤ exp(-η² D / 3)
  have hBadAcc : ∀ m y t,
      prodProbEvent μ (BadAcc m y t) ≤ Real.exp (-(η ^ 2 * (D : ℝ) / 3)) := by
    intro m y t
    have hDsimp : η ^ 2 / (3 * (D : ℝ)⁻¹) = η ^ 2 * (D : ℝ) / 3 := by field_simp [ne_of_gt hDposR]
    rw [← hDsimp]
    refine prodProbEvent_split_bernstein_lower (fun i : Idx => i.2.1 ≠ m)
      hμ_nonneg hμ_sum (BadAcc m y t) (inv_pos.mpr hDposR) hη0 hη1 ?_
    intro ω₁
    -- Fix rival draws ω₁; Cind depends only on ω₁
    let cFix : K₀ → ℝ := fun k =>
      if ∃ m' : Fin J, ∃ hm' : m' ≠ m, ∃ l : Fin D, t ∈ ω₁ ⟨(k, m', l), hm'⟩ then 1 else 0
    have hcFix_eq : ∀ (ω₂ : {i : Idx // ¬ i.2.1 ≠ m} → Finset M.T) (k : K₀),
        Cind (fun i => if h : i.2.1 ≠ m then ω₁ ⟨i, h⟩ else ω₂ ⟨i, h⟩) m k t = cFix k := by
      intro ω₂ k
      dsimp only [Cind, cFix]
      refine if_congr ?_ rfl rfl
      constructor
      · rintro ⟨m', hm', l, ht⟩
        exact ⟨m', hm', l, by simpa [hm'] using ht⟩
      · rintro ⟨m', hm', l, ht⟩
        exact ⟨m', hm', l, by simpa [hm'] using ht⟩
    let Xself : {i : Idx // ¬ i.2.1 ≠ m} → Finset M.T → ℝ := fun i S =>
      (1 - cFix i.1.1) * (if t ∈ S then (1 : ℝ) else 0) *
        (M.p i.1.1.1 * Qp i.1.1.1 S y / ((D : ℝ) * M.P y))
    have hXself_bound : ∀ i S, 0 ≤ Xself i S ∧ Xself i S ≤ (D : ℝ)⁻¹ := by
      intro i S
      have hc0 : 0 ≤ 1 - cFix i.1.1 := by dsimp [cFix]; split_ifs <;> norm_num
      have hc1 : 1 - cFix i.1.1 ≤ 1 := by dsimp [cFix]; split_ifs <;> norm_num
      have hDP_pos : 0 < (D : ℝ) * M.P y := mul_pos hDposR (M.P_pos y)
      have hq0 : 0 ≤ M.p i.1.1.1 * Qp i.1.1.1 S y / ((D : ℝ) * M.P y) :=
        div_nonneg (mul_nonneg (M.p_nonneg _) (hQp_nonneg _ _ _)) (le_of_lt hDP_pos)
      have hq1 : M.p i.1.1.1 * Qp i.1.1.1 S y / ((D : ℝ) * M.P y) ≤ (D : ℝ)⁻¹ := by
        rw [div_le_iff₀ hDP_pos]
        have : (D : ℝ)⁻¹ * ((D : ℝ) * M.P y) = M.P y := by field_simp [ne_of_gt hDposR]
        rw [this]
        exact hQp_dom _ _ _
      have ht0 : 0 ≤ (if t ∈ S then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have ht1 : (if t ∈ S then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      constructor
      · exact mul_nonneg (mul_nonneg hc0 ht0) hq0
      · calc Xself i S ≤ 1 * 1 * (D : ℝ)⁻¹ :=
              mul_le_mul (mul_le_mul hc1 ht1 ht0 (by norm_num)) hq1 hq0 (by norm_num)
          _ = (D : ℝ)⁻¹ := by ring
    have hXself_mean_i : ∀ i : {i : Idx // ¬ i.2.1 ≠ m},
        ∑ S : Finset M.T, μ i.1 S * Xself i S =
          (1 - cFix i.1.1) * sval i.1.1.1 y t / (D : ℝ) := by
      intro i
      dsimp only [μ, Xself, sval]
      have h1 : ∀ S : Finset M.T,
          π.a i.1.1.1 S * ((1 - cFix i.1.1) * (if t ∈ S then (1 : ℝ) else 0) *
            (M.p i.1.1.1 * Qp i.1.1.1 S y / ((D : ℝ) * M.P y))) =
          (1 - cFix i.1.1) / ((D : ℝ) * M.P y) *
            (if t ∈ S then M.p i.1.1.1 * π.x i.1.1.1 S y else 0) := by
        intro S
        split_ifs
        · rw [← hQp_mul i.1.1.1 S y]; ring
        · ring
      simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_filter]
      rw [← Finset.mul_sum]
      ring
    have hsum_mean : ∑ i : {i : Idx // ¬ i.2.1 ≠ m}, ∑ S : Finset M.T, μ i.1 S * Xself i S =
        ∑ k : K₀, (1 - cFix k) * sval k.1 y t := by
      simp_rw [hXself_mean_i]
      rw [sum_equivSelf m]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ (ne_of_gt hDposR)]
    have hsum_mean_le : ∑ i : {i : Idx // ¬ i.2.1 ≠ m}, ∑ S : Finset M.T, μ i.1 S * Xself i S ≤ 1 := by
      rw [hsum_mean]
      calc ∑ k : K₀, (1 - cFix k) * sval k.1 y t
          ≤ ∑ k : K₀, 1 * sval k.1 y t := Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_right (by dsimp [cFix]; split_ifs <;> norm_num) (hsval_nonneg k.1 y t)
        _ = ∑ k : K₀, sval k.1 y t := by simp
        _ ≤ 1 := hsum_sval_le_one y t
    refine ⟨Xself, hXself_bound, hsum_mean_le, fun ω₂ h => ?_⟩
    dsimp only [BadAcc] at h
    simp_rw [hcFix_eq ω₂] at h
    rw [Finset.sum_sub_distrib, hsum_mean]
    have hlhs : (∑ k : K₀, ∑ l : Fin D,
        (1 - cFix k) * (if t ∈ (if h : m ≠ m then ω₁ ⟨(k, m, l), h⟩ else ω₂ ⟨(k, m, l), h⟩)
          then (1 : ℝ) else 0) *
        (M.p k.1 * Qp k.1 (if h : m ≠ m then ω₁ ⟨(k, m, l), h⟩ else ω₂ ⟨(k, m, l), h⟩) y /
          ((D : ℝ) * M.P y))) =
        ∑ i : {i : Idx // ¬ i.2.1 ≠ m}, Xself i (ω₂ i) := by
      rw [sum_equivSelf m]
      simp [Xself]
    rw [hlhs] at h
    linarith
  -- Bound 3 & 4: Pr(BadMassUp m y) ≤ exp(-η² D / 3) and Pr(BadMassLo m y) ≤ exp(-η² D / 3)
  have hBadMass : ∀ m y,
      prodProbEvent μ (BadMassUp m y) ≤ Real.exp (-(η ^ 2 * (D : ℝ) / 3)) ∧
      prodProbEvent μ (BadMassLo m y) ≤ Real.exp (-(η ^ 2 * (D : ℝ) / 3)) := by
    intro m y
    have hDP_pos : 0 < (D : ℝ) * M.P y := mul_pos hDposR (M.P_pos y)
    let Xm : {i : Idx // ¬ i.2.1 ≠ m} → Finset M.T → ℝ := fun i S =>
      M.p i.1.1.1 * Qp i.1.1.1 S y / ((D : ℝ) * M.P y)
    have hXm_bound : ∀ i S, 0 ≤ Xm i S ∧ Xm i S ≤ (D : ℝ)⁻¹ := fun i S => by
      constructor
      · exact div_nonneg (mul_nonneg (M.p_nonneg _) (hQp_nonneg _ _ _)) (le_of_lt hDP_pos)
      · rw [div_le_iff₀ hDP_pos]
        have : (D : ℝ)⁻¹ * ((D : ℝ) * M.P y) = M.P y := by field_simp [ne_of_gt hDposR]
        rw [this]; exact hQp_dom _ _ _
    have hXm_mean_i : ∀ i : {i : Idx // ¬ i.2.1 ≠ m},
        ∑ S : Finset M.T, μ i.1 S * Xm i S =
          (∑ S : Finset M.T, M.p i.1.1.1 * π.x i.1.1.1 S y) / ((D : ℝ) * M.P y) := by
      intro i
      dsimp only [μ, Xm]
      have h1 : ∀ S : Finset M.T,
          π.a i.1.1.1 S * (M.p i.1.1.1 * Qp i.1.1.1 S y / ((D : ℝ) * M.P y)) =
          (M.p i.1.1.1 * π.x i.1.1.1 S y) / ((D : ℝ) * M.P y) := by
        intro S; rw [← hQp_mul i.1.1.1 S y]; ring
      simp_rw [h1, ← Finset.sum_div]
    have hXm_sum_mean : ∑ i : {i : Idx // ¬ i.2.1 ≠ m}, ∑ S : Finset M.T, μ i.1 S * Xm i S =
        ∑ k : K₀, (∑ S : Finset M.T, M.p k.1 * π.x k.1 S y) / M.P y := by
      simp_rw [hXm_mean_i]
      rw [sum_equivSelf m]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [ne_of_gt hDposR, ne_of_gt (M.P_pos y)]
    have hXm_sum_le : ∑ i : {i : Idx // ¬ i.2.1 ≠ m}, ∑ S : Finset M.T, μ i.1 S * Xm i S ≤ 1 := by
      rw [hXm_sum_mean]; exact hsum_mass_le_one y
    have hlhs_eq : ∀ (ω₁ : {i : Idx // i.2.1 ≠ m} → Finset M.T)
        (ω₂ : {i : Idx // ¬ i.2.1 ≠ m} → Finset M.T),
        (∑ k : K₀, ∑ l : Fin D,
          M.p k.1 * Qp k.1 (if h : m ≠ m then ω₁ ⟨(k, m, l), h⟩ else ω₂ ⟨(k, m, l), h⟩) y /
            ((D : ℝ) * M.P y)) =
        ∑ i : {i : Idx // ¬ i.2.1 ≠ m}, Xm i (ω₂ i) := by
      intro ω₁ ω₂
      rw [sum_equivSelf m]
      simp [Xm]
    have hDsimp : η ^ 2 / (3 * (D : ℝ)⁻¹) = η ^ 2 * (D : ℝ) / 3 := by field_simp [ne_of_gt hDposR]
    constructor
    · rw [← hDsimp]
      refine prodProbEvent_split_bernstein_upper (fun i : Idx => i.2.1 ≠ m)
        hμ_nonneg hμ_sum (BadMassUp m y) (inv_pos.mpr hDposR) hη0 hη1 fun ω₁ =>
        ⟨Xm, hXm_bound, hXm_sum_le, fun ω₂ h => ?_⟩
      dsimp only [BadMassUp] at h
      rw [Finset.sum_sub_distrib, hXm_sum_mean, ← hlhs_eq ω₁ ω₂]
      exact h
    · rw [← hDsimp]
      refine prodProbEvent_split_bernstein_lower (fun i : Idx => i.2.1 ≠ m)
        hμ_nonneg hμ_sum (BadMassLo m y) (inv_pos.mpr hDposR) hη0 hη1 fun ω₁ =>
        ⟨Xm, hXm_bound, hXm_sum_le, fun ω₂ h => ?_⟩
      dsimp only [BadMassLo] at h
      rw [Finset.sum_sub_distrib, hXm_sum_mean, ← hlhs_eq ω₁ ω₂]
      exact h
  -- Step 4: Union bound implies existence of a good realization ω*
  let Good : (Idx → Finset M.T) → Prop := fun ω =>
    (∀ m y t, ¬ BadColl m y t ω) ∧
    (∀ m y t, ¬ BadAcc m y t ω) ∧
    (∀ m y, ¬ BadMassUp m y ω ∧ ¬ BadMassLo m y ω)
  obtain ⟨ωstar, hGood⟩ : ∃ ω : Idx → Finset M.T, Good ω := by
    classical
    by_contra hno
    push Not at hno
    have hall : ∀ ω : Idx → Finset M.T,
        (∃ m y t, BadColl m y t ω) ∨ (∃ m y t, BadAcc m y t ω) ∨
        (∃ m y, BadMassUp m y ω) ∨ (∃ m y, BadMassLo m y ω) := by
      intro ω
      have h := hno ω
      dsimp only [Good] at h
      by_cases h1 : ∀ m y t, ¬ BadColl m y t ω
      · by_cases h2 : ∀ m y t, ¬ BadAcc m y t ω
        · have h3 : ¬ ∀ m y, ¬ BadMassUp m y ω ∧ ¬ BadMassLo m y ω := fun h3 => h ⟨h1, h2, h3⟩
          push Not at h3
          rcases h3 with ⟨m, y, h3⟩
          by_cases hu : BadMassUp m y ω
          · exact Or.inr (Or.inr (Or.inl ⟨m, y, hu⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨m, y, h3 hu⟩))
        · push Not at h2; exact Or.inr (Or.inl h2)
      · push Not at h1; exact Or.inl h1
    -- Sum of probabilities of all bad events ≥ ∑ ω, prodProb μ ω = 1
    have hge1 : (1 : ℝ) ≤
        (∑ m : Fin J, ∑ y : M.Y, ∑ t : M.T, prodProbEvent μ (BadColl m y t)) +
        (∑ m : Fin J, ∑ y : M.Y, ∑ t : M.T, prodProbEvent μ (BadAcc m y t)) +
        (∑ m : Fin J, ∑ y : M.Y, prodProbEvent μ (BadMassUp m y)) +
        (∑ m : Fin J, ∑ y : M.Y, prodProbEvent μ (BadMassLo m y)) := by
      rw [← prodProb_sum_one hμ_sum]
      unfold prodProbEvent
      have hswap3 : ∀ (E : Fin J → M.Y → M.T → (Idx → Finset M.T) → Prop),
          (∑ m : Fin J, ∑ y : M.Y, ∑ t : M.T, ∑ ω : Idx → Finset M.T,
            if E m y t ω then prodProb μ ω else 0) =
          ∑ ω : Idx → Finset M.T, ∑ m : Fin J, ∑ y : M.Y, ∑ t : M.T,
            if E m y t ω then prodProb μ ω else 0 := by
        intro E
        trans ∑ m : Fin J, ∑ y : M.Y, ∑ ω : Idx → Finset M.T, ∑ t : M.T,
            if E m y t ω then prodProb μ ω else 0
        · refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun y _ => Finset.sum_comm
        trans ∑ m : Fin J, ∑ ω : Idx → Finset M.T, ∑ y : M.Y, ∑ t : M.T,
            if E m y t ω then prodProb μ ω else 0
        · refine Finset.sum_congr rfl fun m _ => Finset.sum_comm
        exact Finset.sum_comm
      have hswap2 : ∀ (E : Fin J → M.Y → (Idx → Finset M.T) → Prop),
          (∑ m : Fin J, ∑ y : M.Y, ∑ ω : Idx → Finset M.T,
            if E m y ω then prodProb μ ω else 0) =
          ∑ ω : Idx → Finset M.T, ∑ m : Fin J, ∑ y : M.Y,
            if E m y ω then prodProb μ ω else 0 := by
        intro E
        trans ∑ m : Fin J, ∑ ω : Idx → Finset M.T, ∑ y : M.Y,
            if E m y ω then prodProb μ ω else 0
        · refine Finset.sum_congr rfl fun m _ => Finset.sum_comm
        exact Finset.sum_comm
      rw [hswap3 BadColl, hswap3 BadAcc, hswap2 BadMassUp, hswap2 BadMassLo]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ω _ => ?_
      have hp := prodProb_nonneg hμ_nonneg ω
      have h1_nn : 0 ≤ ∑ m : Fin J, ∑ y : M.Y, ∑ t : M.T,
          if BadColl m y t ω then prodProb μ ω else 0 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith
      have h2_nn : 0 ≤ ∑ m : Fin J, ∑ y : M.Y, ∑ t : M.T,
          if BadAcc m y t ω then prodProb μ ω else 0 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith
      have h3_nn : 0 ≤ ∑ m : Fin J, ∑ y : M.Y,
          if BadMassUp m y ω then prodProb μ ω else 0 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith
      have h4_nn : 0 ≤ ∑ m : Fin J, ∑ y : M.Y,
          if BadMassLo m y ω then prodProb μ ω else 0 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith
      rcases hall ω with ⟨m, y, t, h⟩ | ⟨m, y, t, h⟩ | ⟨m, y, h⟩ | ⟨m, y, h⟩
      · have hle : prodProb μ ω ≤ ∑ m' : Fin J, ∑ y' : M.Y, ∑ t' : M.T,
            if BadColl m' y' t' ω then prodProb μ ω else 0 := by
          refine le_trans ?_ (Finset.single_le_sum (fun m' _ =>
            Finset.sum_nonneg fun y' _ => Finset.sum_nonneg fun t' _ => by split_ifs <;> linarith)
            (Finset.mem_univ m))
          refine le_trans ?_ (Finset.single_le_sum (fun y' _ =>
            Finset.sum_nonneg fun t' _ => by split_ifs <;> linarith) (Finset.mem_univ y))
          calc prodProb μ ω = if BadColl m y t ω then prodProb μ ω else 0 := by simp [h]
            _ ≤ ∑ t' : M.T, if BadColl m y t' ω then prodProb μ ω else 0 :=
              Finset.single_le_sum (f := fun t' : M.T => if BadColl m y t' ω then prodProb μ ω else 0)
                (fun t' _ => by by_cases ht' : BadColl m y t' ω <;> simp [ht', hp]) (Finset.mem_univ t)
        linarith
      · have hle : prodProb μ ω ≤ ∑ m' : Fin J, ∑ y' : M.Y, ∑ t' : M.T,
            if BadAcc m' y' t' ω then prodProb μ ω else 0 := by
          refine le_trans ?_ (Finset.single_le_sum (fun m' _ =>
            Finset.sum_nonneg fun y' _ => Finset.sum_nonneg fun t' _ => by split_ifs <;> linarith)
            (Finset.mem_univ m))
          refine le_trans ?_ (Finset.single_le_sum (fun y' _ =>
            Finset.sum_nonneg fun t' _ => by split_ifs <;> linarith) (Finset.mem_univ y))
          calc prodProb μ ω = if BadAcc m y t ω then prodProb μ ω else 0 := by simp [h]
            _ ≤ ∑ t' : M.T, if BadAcc m y t' ω then prodProb μ ω else 0 :=
              Finset.single_le_sum (f := fun t' : M.T => if BadAcc m y t' ω then prodProb μ ω else 0)
                (fun t' _ => by by_cases ht' : BadAcc m y t' ω <;> simp [ht', hp]) (Finset.mem_univ t)
        linarith
      · have hle : prodProb μ ω ≤ ∑ m' : Fin J, ∑ y' : M.Y,
            if BadMassUp m' y' ω then prodProb μ ω else 0 := by
          refine le_trans ?_ (Finset.single_le_sum (fun m' _ =>
            Finset.sum_nonneg fun y' _ => by split_ifs <;> linarith) (Finset.mem_univ m))
          calc prodProb μ ω = if BadMassUp m y ω then prodProb μ ω else 0 := by simp [h]
            _ ≤ ∑ y' : M.Y, if BadMassUp m y' ω then prodProb μ ω else 0 :=
              Finset.single_le_sum (f := fun y' : M.Y => if BadMassUp m y' ω then prodProb μ ω else 0)
                (fun y' _ => by by_cases hy' : BadMassUp m y' ω <;> simp [hy', hp]) (Finset.mem_univ y)
        linarith
      · have hle : prodProb μ ω ≤ ∑ m' : Fin J, ∑ y' : M.Y,
            if BadMassLo m' y' ω then prodProb μ ω else 0 := by
          refine le_trans ?_ (Finset.single_le_sum (fun m' _ =>
            Finset.sum_nonneg fun y' _ => by split_ifs <;> linarith) (Finset.mem_univ m))
          calc prodProb μ ω = if BadMassLo m y ω then prodProb μ ω else 0 := by simp [h]
            _ ≤ ∑ y' : M.Y, if BadMassLo m y' ω then prodProb μ ω else 0 :=
              Finset.single_le_sum (f := fun y' : M.Y => if BadMassLo m y' ω then prodProb μ ω else 0)
                (fun y' _ => by by_cases hy' : BadMassLo m y' ω <;> simp [hy', hp]) (Finset.mem_univ y)
        linarith
    -- Upper bound the sum of bad event probabilities by 2 J H exp(-η² D / 3) < 1
    let Ebound := Real.exp (-(η ^ 2 * (D : ℝ) / 3))
    have h1 : ∑ m : Fin J, ∑ y : M.Y, ∑ t : M.T, prodProbEvent μ (BadColl m y t) ≤
        (J : ℝ) * (Fintype.card M.Y : ℝ) * (Fintype.card M.T : ℝ) * Ebound := by
      calc ∑ m : Fin J, ∑ y : M.Y, ∑ t : M.T, prodProbEvent μ (BadColl m y t)
          ≤ ∑ _m : Fin J, ∑ _y : M.Y, ∑ _t : M.T, Ebound :=
            Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun y _ =>
              Finset.sum_le_sum fun t _ => hBadColl m y t
        _ = (J : ℝ) * (Fintype.card M.Y : ℝ) * (Fintype.card M.T : ℝ) * Ebound := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    have h2 : ∑ m : Fin J, ∑ y : M.Y, ∑ t : M.T, prodProbEvent μ (BadAcc m y t) ≤
        (J : ℝ) * (Fintype.card M.Y : ℝ) * (Fintype.card M.T : ℝ) * Ebound := by
      calc ∑ m : Fin J, ∑ y : M.Y, ∑ t : M.T, prodProbEvent μ (BadAcc m y t)
          ≤ ∑ _m : Fin J, ∑ _y : M.Y, ∑ _t : M.T, Ebound :=
            Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun y _ =>
              Finset.sum_le_sum fun t _ => hBadAcc m y t
        _ = (J : ℝ) * (Fintype.card M.Y : ℝ) * (Fintype.card M.T : ℝ) * Ebound := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    have h3 : ∑ m : Fin J, ∑ y : M.Y, prodProbEvent μ (BadMassUp m y) ≤
        (J : ℝ) * (Fintype.card M.Y : ℝ) * Ebound := by
      calc ∑ m : Fin J, ∑ y : M.Y, prodProbEvent μ (BadMassUp m y)
          ≤ ∑ _m : Fin J, ∑ _y : M.Y, Ebound :=
            Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun y _ => (hBadMass m y).1
        _ = (J : ℝ) * (Fintype.card M.Y : ℝ) * Ebound := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    have h4 : ∑ m : Fin J, ∑ y : M.Y, prodProbEvent μ (BadMassLo m y) ≤
        (J : ℝ) * (Fintype.card M.Y : ℝ) * Ebound := by
      calc ∑ m : Fin J, ∑ y : M.Y, prodProbEvent μ (BadMassLo m y)
          ≤ ∑ _m : Fin J, ∑ _y : M.Y, Ebound :=
            Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun y _ => (hBadMass m y).2
        _ = (J : ℝ) * (Fintype.card M.Y : ℝ) * Ebound := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hHcast : (M.alphabetH : ℝ) = (Fintype.card M.Y : ℝ) * (1 + (Fintype.card M.T : ℝ)) := by
      unfold alphabetH; push_cast; ring
    have hlt1 := M.union_bound_lt_one hJ hη0 hη1
    change 2 * (J : ℝ) * (M.alphabetH : ℝ) * Ebound < 1 at hlt1
    rw [hHcast] at hlt1
    linarith
  -- Step 5: Construct approximate code C₀ from ωstar
  rcases hGood with ⟨hNoColl, hNoAcc, hNoMass⟩
  let m0 : Fin J := ⟨0, hJ⟩
  -- Deterministic decoder: decode to the unique message m' with t ∈ ωstar (k, m', l) if any, else m0
  let detDec : M.K → M.T → Fin J := fun k t =>
    if hk : k ∈ K₀ then
      if h : ∃ m' : Fin J, (∃ l : Fin D, t ∈ ωstar (⟨k, hk⟩, m', l)) ∧
          ∀ m'' : Fin J, (∃ l : Fin D, t ∈ ωstar (⟨k, hk⟩, m'', l)) → m'' = m' then
        Classical.choose h
      else m0
    else m0
  have hdetDec_unique : ∀ (k : K₀) (m : Fin J) (t : M.T),
      Cind ωstar m k t = 0 → (∃ l : Fin D, t ∈ ωstar (k, m, l)) → detDec k.1 t = m := by
    intro k m t hC ht
    have hno_rival : ∀ m'' : Fin J, (∃ l : Fin D, t ∈ ωstar (k, m'', l)) → m'' = m := by
      intro m'' hm''
      by_contra hne
      have : Cind ωstar m k t = 1 := by
        dsimp only [Cind]; rw [if_pos ⟨m'', hne, hm''⟩]
      linarith
    have hex : ∃ m' : Fin J, (∃ l : Fin D, t ∈ ωstar (k, m', l)) ∧
        ∀ m'' : Fin J, (∃ l : Fin D, t ∈ ωstar (k, m'', l)) → m'' = m' :=
      ⟨m, ht, hno_rival⟩
    dsimp only [detDec]
    rw [dif_pos k.2, dif_pos hex]
    have hspec := Classical.choose_spec hex
    exact hno_rival (Classical.choose hex) hspec.1
  let C₀ : M.Code J :=
    { Q := fun m k y =>
        if hk : k ∈ K₀ then
          (D : ℝ)⁻¹ * ∑ l : Fin D, Qp k (ωstar (⟨k, hk⟩, m, l)) y
        else
          ∑ S : Finset M.T, π.x k S y
      Q_nonneg := fun m k y => by
        split_ifs
        · exact mul_nonneg (inv_nonneg.mpr (le_of_lt hDposR))
            (Finset.sum_nonneg fun l _ => hQp_nonneg _ _ _)
        · exact Finset.sum_nonneg fun S _ => π.x_nonneg k S y
      Q_sum := fun m k => by
        split_ifs
        · rw [← Finset.mul_sum, Finset.sum_comm]
          simp_rw [hQp_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_one, inv_mul_cancel₀ (ne_of_gt hDposR)]
        · rw [Finset.sum_comm]
          simp_rw [π.x_sum_y, π.a_sum]
      dec := fun k t m => if detDec k t = m then 1 else 0
      dec_nonneg := fun k t m => by split_ifs <;> norm_num
      dec_sum := fun k t => le_of_eq (by simp) }
  -- Verify C₀.HasTVAtMost (η / 2)
  have hTV : C₀.HasTVAtMost (η / 2) := by
    intro m
    have hdiff : ∀ y : M.Y,
        |C₀.marginal m y - M.P y| ≤ η * M.P y := by
      intro y
      have hsub_eq : C₀.marginal m y - M.P y =
          M.P y * (∑ k : K₀, ∑ l : Fin D,
            M.p k.1 * Qp k.1 (ωstar (k, m, l)) y / ((D : ℝ) * M.P y) -
            ∑ k : K₀, (∑ S : Finset M.T, M.p k.1 * π.x k.1 S y) / M.P y) := by
        unfold Code.marginal
        rw [← (π.x_cover y).tsum_eq]
        rw [← (C₀.summable_pQ m y).tsum_sub (π.x_cover y).summable]
        have hsupp : ∀ k : M.K, k ∉ K₀ →
            M.p k * C₀.Q m k y - ∑ S : Finset M.T, M.p k * π.x k S y = 0 := by
          intro k hk
          simp only [C₀, dif_neg hk, Finset.mul_sum, sub_self]
        rw [tsum_eq_sum (s := K₀) hsupp]
        rw [← Finset.sum_coe_sort K₀]
        rw [Finset.sum_sub_distrib, mul_sub]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [C₀, dif_pos k.2]
          rw [(π.x_cover y).tsum_eq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          field_simp [ne_of_gt hDposR, ne_of_gt (M.P_pos y)]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [(π.x_cover y).tsum_eq, mul_div_cancel₀ _ (ne_of_gt (M.P_pos y))]
      rw [hsub_eq, abs_mul, abs_of_pos (M.P_pos y), mul_comm (M.P y)]
      refine mul_le_mul_of_nonneg_right ?_ (M.P_nonneg y)
      rw [abs_le]
      have hUp := (hNoMass m y).1
      have hLo := (hNoMass m y).2
      dsimp only [BadMassUp, BadMassLo] at hUp hLo
      push Not at hUp hLo
      exact ⟨hLo, hUp⟩
    unfold tvDist
    calc (1 / 2 : ℝ) * ∑ y : M.Y, |C₀.marginal m y - M.P y|
        ≤ (1 / 2 : ℝ) * ∑ y : M.Y, η * M.P y :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hdiff y) (by norm_num)
      _ = (1 / 2 : ℝ) * (η * ∑ y : M.Y, M.P y) := by rw [← Finset.mul_sum]
      _ = η / 2 := by rw [M.P_sum]; ring
  -- Verify C₀.HasErrorAtMost (1 - M.V B + 4 * η)
  have hErr0 : C₀.HasErrorAtMost (1 - M.V B + 4 * η) := by
    intro m W hW
    -- Lower bound C₀.success m W by restricting to k ∈ K₀
    have hsucc_ge_K0 :
        ∑ k : K₀, M.p k.1 * ∑ y : M.Y, C₀.Q m k.1 y * ∑ t : M.T, W.prob y t * C₀.dec k.1 t m ≤
          C₀.success m W := by
      unfold Code.success
      rw [Finset.sum_coe_sort K₀ (fun k => M.p k * ∑ y : M.Y, C₀.Q m k y *
        ∑ t : M.T, W.prob y t * C₀.dec k t m)]
      exact (C₀.summable_success m W).sum_le_tsum K₀ (fun k _ => C₀.success_term_nonneg m W k)
    -- Pointwise lower bound for each (y, t)
    have hyt_ge : ∀ y t,
        M.P y * (∑ k : K₀, sval k.1 y t - 3 * η) ≤
          ∑ k : K₀, M.p k.1 * C₀.Q m k.1 y * C₀.dec k.1 t m := by
      intro y t
      have h1 := hNoColl m y t
      have h2 := hNoAcc m y t
      dsimp only [BadColl, BadAcc] at h1 h2
      push Not at h1 h2
      have hcomb : ∑ k : K₀, sval k.1 y t - 3 * η ≤
          ∑ k : K₀, ∑ l : Fin D,
            (1 - Cind ωstar m k t) * (if t ∈ ωstar (k, m, l) then (1 : ℝ) else 0) *
              (M.p k.1 * Qp k.1 (ωstar (k, m, l)) y / ((D : ℝ) * M.P y)) := by
        have hsplit : ∑ k : K₀, (1 - Cind ωstar m k t) * sval k.1 y t =
            ∑ k : K₀, sval k.1 y t - ∑ k : K₀, Cind ωstar m k t * sval k.1 y t := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left hcomb (M.P_nonneg y)
      refine le_trans hmul ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      simp only [C₀, dif_pos k.2]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun l _ => ?_
      have hval_eq : M.P y * ((1 - Cind ωstar m k t) * (if t ∈ ωstar (k, m, l) then (1 : ℝ) else 0) *
          (M.p k.1 * Qp k.1 (ωstar (k, m, l)) y / ((D : ℝ) * M.P y))) =
          (1 - Cind ωstar m k t) * (if t ∈ ωstar (k, m, l) then (1 : ℝ) else 0) *
            (M.p k.1 * ((D : ℝ)⁻¹ * Qp k.1 (ωstar (k, m, l)) y)) := by
        field_simp [ne_of_gt hDposR, ne_of_gt (M.P_pos y)]
      rw [hval_eq]
      have hfac_le : (1 - Cind ωstar m k t) * (if t ∈ ωstar (k, m, l) then (1 : ℝ) else 0) ≤
          if detDec k.1 t = m then 1 else 0 := by
        by_cases hC : Cind ωstar m k t = 0
        · by_cases ht : t ∈ ωstar (k, m, l)
          · rw [hC, if_pos ht, if_pos (hdetDec_unique k m t hC ⟨l, ht⟩)]
            norm_num
          · rw [if_neg ht, mul_zero]; split_ifs <;> norm_num
        · have hC1 : Cind ωstar m k t = 1 := by
            dsimp only [Cind] at hC ⊢; split_ifs at hC ⊢ <;> tauto
          rw [hC1, sub_self, zero_mul]; split_ifs <;> norm_num
      have hterm_nn : 0 ≤ M.p k.1 * ((D : ℝ)⁻¹ * Qp k.1 (ωstar (k, m, l)) y) :=
        mul_nonneg (M.p_nonneg _) (mul_nonneg (inv_nonneg.mpr (le_of_lt hDposR)) (hQp_nonneg _ _ _))
      have hmul_le := mul_le_mul_of_nonneg_right hfac_le hterm_nn
      linarith
    -- Integrate against W.prob y t
    have hK0_ge :
        ∑ k : K₀, M.p k.1 * ∑ S : Finset M.T, ∑ y : M.Y, π.x k.1 S y * W.probSet y S - 3 * η ≤
          ∑ k : K₀, M.p k.1 * ∑ y : M.Y, C₀.Q m k.1 y * ∑ t : M.T, W.prob y t * C₀.dec k.1 t m := by
      have hrhs : (∑ k : K₀, M.p k.1 * ∑ y : M.Y, C₀.Q m k.1 y *
          ∑ t : M.T, W.prob y t * C₀.dec k.1 t m) =
          ∑ y : M.Y, ∑ t : M.T, W.prob y t *
            ∑ k : K₀, M.p k.1 * C₀.Q m k.1 y * C₀.dec k.1 t m := by
        trans ∑ k : K₀, ∑ y : M.Y, ∑ t : M.T,
            W.prob y t * (M.p k.1 * C₀.Q m k.1 y * C₀.dec k.1 t m)
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
        trans ∑ y : M.Y, ∑ k : K₀, ∑ t : M.T,
            W.prob y t * (M.p k.1 * C₀.Q m k.1 y * C₀.dec k.1 t m)
        · exact Finset.sum_comm
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm
      rw [hrhs]
      have hlhs : (∑ y : M.Y, ∑ t : M.T, W.prob y t * (M.P y * (∑ k : K₀, sval k.1 y t - 3 * η))) =
          ∑ k : K₀, M.p k.1 * ∑ S : Finset M.T, ∑ y : M.Y, π.x k.1 S y * W.probSet y S - 3 * η := by
        have h1 : (∑ y : M.Y, ∑ t : M.T, W.prob y t * (M.P y * (∑ k : K₀, sval k.1 y t - 3 * η))) =
            (∑ y : M.Y, ∑ t : M.T, W.prob y t * (M.P y * ∑ k : K₀, sval k.1 y t)) -
            (∑ y : M.Y, ∑ t : M.T, W.prob y t * (M.P y * (3 * η))) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
        rw [h1]
        congr 1
        · have hinner : ∀ y t, W.prob y t * (M.P y * ∑ k : K₀, sval k.1 y t) =
              ∑ k : K₀, M.p k.1 * ∑ S : Finset M.T,
                if t ∈ S then π.x k.1 S y * W.prob y t else 0 := by
            intro y t
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            dsimp only [sval]
            rw [mul_div_cancel₀ _ (ne_of_gt (M.P_pos y)), Finset.mul_sum, Finset.sum_filter,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
          simp_rw [hinner]
          trans ∑ y : M.Y, ∑ k : K₀, ∑ t : M.T, M.p k.1 * ∑ S : Finset M.T,
              if t ∈ S then π.x k.1 S y * W.prob y t else 0
          · refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp_rw [← Finset.mul_sum]
          congr 1
          trans ∑ y : M.Y, ∑ S : Finset M.T, ∑ t : M.T,
              if t ∈ S then π.x k.1 S y * W.prob y t else 0
          · refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun y _ => ?_
          unfold Channel.probSet
          rw [Finset.mul_sum, ← Finset.sum_filter]
          simp
        · calc ∑ y : M.Y, ∑ t : M.T, W.prob y t * (M.P y * (3 * η))
              = ∑ y : M.Y, (∑ t : M.T, W.prob y t) * (M.P y * (3 * η)) := by
                refine Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm
            _ = (∑ y : M.Y, M.P y) * (3 * η) := by
                simp_rw [W.sum_one, one_mul, ← Finset.sum_mul]
            _ = 3 * η := by rw [M.P_sum, one_mul]
      rw [← hlhs]
      exact Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun t _ =>
        mul_le_mul_of_nonneg_left (hyt_ge y t) (W.nonneg y t)
    -- Bound tail ∑_{k ∉ K₀} of π.channelObj W by η / 2
    have htail : π.channelObj W -
        ∑ k : K₀, M.p k.1 * ∑ S : Finset M.T, ∑ y : M.Y, π.x k.1 S y * W.probSet y S ≤ η / 2 := by
      unfold Packing.channelObj
      rw [Finset.sum_coe_sort K₀ (fun k => M.p k * ∑ S : Finset M.T, ∑ y : M.Y, π.x k S y * W.probSet y S)]
      have hsplit := (π.summable_channelObj W).sum_add_tsum_compl (s := K₀)
      have hpsplit := M.p_summable.sum_add_tsum_compl (s := K₀)
      rw [M.p_sum.tsum_eq] at hpsplit
      have hcomp_le : (∑' k : ↑((K₀ : Set M.K)ᶜ),
          M.p k.1 * ∑ S : Finset M.T, ∑ y : M.Y, π.x k.1 S y * W.probSet y S) ≤
          ∑' k : ↑((K₀ : Set M.K)ᶜ), M.p k.1 := by
        refine ((π.summable_channelObj W).subtype _).tsum_le_tsum
          (fun k => π.channelObj_term_le_p W k.1) (M.p_summable.subtype _)
      linarith
    have hobj_ge : M.V B - η / 2 ≤ π.channelObj W :=
      le_trans (le_of_lt hπ) (π.obj_le_channelObj hW)
    linarith
  -- Step 6: Repair C₀ to an exact-cover code via maximal coupling (preserving deterministic decoder)
  refine ⟨C₀.repair, C₀.repair_isExact, ?_, ?_⟩
  · intro k t m
    change (if detDec k t = m then (1 : ℝ) else 0) = 0 ∨
      (if detDec k t = m then (1 : ℝ) else 0) = 1
    split_ifs <;> simp
  · have hrep := C₀.repair_hasErrorAtMost hErr0 hTV
    intro m W hW
    have h := hrep m W hW
    linarith

/-- **Theorem 1 (Combined):** Converse and rounding bound for prescribed-key watermarking. -/
theorem theorem1_prescribed_key_rounding (M : WatermarkModel) :
    (∀ (J : ℕ) (_ : 0 < J) (C : M.Code J), C.IsExact → ∀ e : ℝ, C.HasErrorAtMost e →
      1 - e ≤ M.V (J : ℝ)) ∧
    (∀ (J : ℕ) (_ : 0 < J) (B η : ℝ), 0 < η → η < 1 / 4 →
      (J : ℝ) * (M.roundingD J η : ℝ) ≤ η * B →
      ∃ C : M.Code J, C.IsExact ∧ C.IsDeterministic ∧ C.HasErrorAtMost (1 - M.V B + 5 * η)) :=
  ⟨fun _ hJ C hE _ hErr => M.theorem1_converse hJ C hE hErr,
   fun _ hJ _ _ hη0 hη1 hcond => M.theorem1_achievability hJ hη0 hη1 hcond⟩

end WatermarkModel

end InfoTheory.PaperProofs.WatermarkPacking
