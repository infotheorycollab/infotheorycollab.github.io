import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.BiasDoublingTheorem
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.PhasePlateauBias
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.EssentialTemplateLower

/-! All-degree exact-vs.-cumulative phase drops and the nine-bit cubic witness
`x_3 = 37/128` (Theorem 6). -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open InfoTheory.Problems.ReedMullerCapacityGeneralDmc
open CssStabilizerGvBarriers ReedMullerGeneralDmc
open Asymptotics Filter Finset Set
open scoped BigOperators Classical

/-- The 9-bit cubic witness `G_{3, 3}` has trivial translation stabilizer `K(G_{3, 3}) = {0}`. -/
theorem phaseMonomialWord_3_3_essential :
    ∀ a : BitVector (3 * 3), (∀ x, phaseMonomialWord 3 3 (x + a) = phaseMonomialWord 3 3 x) → a = 0 := by
  intro a ha
  by_contra hne
  -- Find a coordinate idx = (t0, j0) where a idx ≠ 0
  have hex : ∃ p : Fin 3 × Fin 3, a (finProdFinEquiv p) ≠ 0 := by
    by_contra! hall
    apply hne; funext idx
    have h := hall (finProdFinEquiv.symm idx)
    rwa [Equiv.apply_symm_apply] at h
  obtain ⟨⟨t0, j0⟩, hj0⟩ := hex
  -- For each triple t ≠ t0, pick a point u_t ∈ (Fin 3 → ZMod 2) avoiding (1,1,1) and (1,1,1) + v_t
  let tripleA (t : Fin 3) : BitVector 3 := fun j => a (finProdFinEquiv (t, j))
  have hAvoid (t : Fin 3) : ∃ u : BitVector 3, u ≠ (fun _ => 1) ∧ u + tripleA t ≠ (fun _ => 1) := by
    let bad : Finset (BitVector 3) := {fun _ => 1, (fun _ => 1) - tripleA t}
    have hlt : bad.card < Fintype.card (BitVector 3) := by
      have h1 : bad.card ≤ 2 := Finset.card_le_two
      have h2 : Fintype.card (BitVector 3) = 8 := by decide
      omega
    obtain ⟨u, _, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨u, ?_, ?_⟩
    · intro heq; exact hu (Finset.mem_insert_self _ _ |> fun h => heq ▸ h)
    · intro heq
      apply hu
      refine Finset.mem_insert_of_mem (Finset.mem_singleton.2 ?_)
      exact eq_sub_of_add_eq heq
  choose uAvoid huAvoid1 huAvoid2 using hAvoid
  let x : BitVector (3 * 3) := fun idx =>
    let p := finProdFinEquiv.symm idx
    if p.1 = t0 then 1 else uAvoid p.1 p.2
  have hprod_eq (u : BitVector 3) : (∏ j : Fin 3, u j) = 1 ↔ u = fun _ => 1 := by
    constructor
    · intro h
      funext j
      by_contra hnj
      have h0 : u j = 0 := ((by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (u j)).resolve_right hnj
      rw [Finset.prod_eq_zero (Finset.mem_univ j) h0] at h
      exact zero_ne_one h
    · rintro rfl; simp
  have hprod_zero (u : BitVector 3) (h : u ≠ fun _ => 1) : (∏ j : Fin 3, u j) = 0 := by
    have hne1 : (∏ j : Fin 3, u j) ≠ 1 := fun h1 => h ((hprod_eq u).1 h1)
    exact ((by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (∏ j : Fin 3, u j)).resolve_right hne1
  have hx_val : phaseMonomialWord 3 3 x = 1 := by
    unfold phaseMonomialWord
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t0)]
    have h0 : (∏ i : Fin 3, x (finProdFinEquiv (t0, i))) = 1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      simp [x]
    have hrest : ∑ t ∈ Finset.univ.erase t0, ∏ i : Fin 3, x (finProdFinEquiv (t, i)) = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have hne_t : t ≠ t0 := (Finset.mem_erase.1 ht).1
      have hfun : (fun i : Fin 3 => x (finProdFinEquiv (t, i))) = uAvoid t := by
        funext i; simp [x, hne_t]
      exact hprod_zero (uAvoid t) (huAvoid1 t) |> fun h => by simpa [hfun] using h
    change (∏ i : Fin 3, x (finProdFinEquiv (t0, i))) +
      ∑ t ∈ Finset.univ.erase t0, ∏ i : Fin 3, x (finProdFinEquiv (t, i)) = 1
    rw [h0, hrest, add_zero]
  have hxa_val : phaseMonomialWord 3 3 (x + a) = 0 := by
    unfold phaseMonomialWord
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t0)]
    have h0 : (∏ i : Fin 3, (x + a) (finProdFinEquiv (t0, i))) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ j0) ?_
      simp only [Pi.add_apply, x, Equiv.symm_apply_apply, ite_true]
      have h1 : a (finProdFinEquiv (t0, j0)) = 1 :=
        ((by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (a (finProdFinEquiv (t0, j0)))).resolve_left hj0
      rw [h1]; decide
    have hrest : ∑ t ∈ Finset.univ.erase t0, ∏ i : Fin 3, (x + a) (finProdFinEquiv (t, i)) = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have hne_t : t ≠ t0 := (Finset.mem_erase.1 ht).1
      have hfun : (fun i : Fin 3 => (x + a) (finProdFinEquiv (t, i))) = uAvoid t + tripleA t := by
        funext i; simp [x, hne_t, tripleA]
      have h0' := hprod_zero (uAvoid t + tripleA t) (huAvoid2 t)
      have hprod_eq : (∏ i : Fin 3, (x + a) (finProdFinEquiv (t, i))) =
          ∏ i : Fin 3, (uAvoid t + tripleA t) i :=
        Finset.prod_congr rfl fun i _ => congrFun hfun i
      rw [hprod_eq]; exact h0'
    change (∏ i : Fin 3, (x + a) (finProdFinEquiv (t0, i))) +
      ∑ t ∈ Finset.univ.erase t0, ∏ i : Fin 3, (x + a) (finProdFinEquiv (t, i)) = 0
    rw [h0, hrest, add_zero]
  have hcontra := ha x
  rw [hx_val, hxa_val] at hcontra
  exact zero_ne_one hcontra

/-- At `d = 3`, `k_3 = 3`, `β_3 = 27/64`, and `x_3 = 37/128`. -/
theorem cubic_phase_parameters :
    degreePhaseExponent 3 (by decide) = 3 ∧
    degreePhaseBias 3 (by decide) = 27 / 64 ∧
    degreePhaseWeight 3 (by decide) 0 = 37 / 128 := by
  have hbounds := degree_phase_bias_bounds (d := 3) (by decide)
  have hk3 : degreePhaseExponent 3 (by decide) = 3 := by
    have hlo : 3 ≤ degreePhaseExponent 3 (by decide) := hbounds.1
    have hhi : degreePhaseExponent 3 (by decide) ≤ 2 ^ (3 - 1) - 1 := hbounds.2.1
    omega
  refine ⟨hk3, ?_, ?_⟩
  · unfold degreePhaseBias; rw [hk3]; norm_num
  · unfold degreePhaseWeight degreePhaseBias; rw [hk3]; norm_num

/-- Theorem 6 (All-Degree Exact-vs.-Cumulative Phase Drop):
For every `d ≥ 3`, `k_d ∈ [3, 2^{d-1} - 1]`, `x_d ∈ (1/4, 1/4 + 2^{-(d+1)}]` is `d`-attainable,
and:
1. Full power-of-`m` phase drop at `x_d`: cumulative is `choose(m, d - 1) + O(m^{d-2})` while
   exact is `O(m^{d-2})`.
2. Strict drop on every plateau height `r ≥ 0` at `x_{d, r} = (1 - 2^{-r} β_d)/2`:
   cumulative is `(r + 1) choose(m, d - 1) + O(m^{d-2})` while exact is `r choose(m, d - 1) + O(m^{d-2})`. -/
theorem all_degree_phase_drop (hReg : NonclassicalRegularity) (hKT : KasamiTokuraLowWeightBias)
    {d : ℕ} (hd : 3 ≤ d) :
    let k_d := degreePhaseExponent d hd
    let x_d := degreePhaseWeight d hd 0
    3 ≤ k_d ∧ k_d ≤ 2 ^ (d - 1) - 1 ∧
    x_d ∈ Ioc (1 / 4 : ℝ) (1 / 4 + 1 / (2 : ℝ) ^ (d + 1)) ∧
    reedMullerAttainable d x_d ∧
    ((fun m : ℕ => Real.logb 2 (rmLowWeightCount m d ⌊x_d * (2 : ℝ) ^ m⌋₊ : ℝ) -
      (m.choose (d - 1) : ℝ)) =O[atTop] (fun m : ℕ => (m : ℝ) ^ (d - 2))) ∧
    ((fun m : ℕ => Real.logb 2 (rmExactRelWeightCount m d x_d : ℝ)) =O[atTop]
      (fun m : ℕ => (m : ℝ) ^ (d - 2))) ∧
    (∀ r : ℕ,
      let x_dr := degreePhaseWeight d hd r
      x_dr ∈ Ioo (1 / 4 : ℝ) (1 / 2) ∧
      reedMullerAttainable d x_dr ∧
      ((fun m : ℕ => Real.logb 2 (rmLowWeightCount m d ⌊x_dr * (2 : ℝ) ^ m⌋₊ : ℝ) -
        ((r + 1 : ℕ) : ℝ) * (m.choose (d - 1) : ℝ)) =O[atTop] (fun m : ℕ => (m : ℝ) ^ (d - 2))) ∧
      ((fun m : ℕ => Real.logb 2 (rmExactRelWeightCount m d x_dr : ℝ) -
        (r : ℝ) * (m.choose (d - 1) : ℝ)) =O[atTop] (fun m : ℕ => (m : ℝ) ^ (d - 2)))) := by
  intro k_d x_d
  have hbounds := degree_phase_bias_bounds hd
  have hbase_range := degreePhaseWeight_base_range hd
  have h4pow : 4 * (2 : ℝ) ^ (d - 1) = (2 : ℝ) ^ (d + 1) := by
    have : d + 1 = (d - 1) + 2 := by omega
    rw [this, pow_add]; norm_num; ring
  have hx_d_range : x_d ∈ Ioc (1 / 4 : ℝ) (1 / 4 + 1 / (2 : ℝ) ^ (d + 1)) := by
    rwa [h4pow] at hbase_range
  -- Helper for general plateau height r : ℕ
  have hPlateau (r : ℕ) :
      let x_dr := degreePhaseWeight d hd r
      x_dr ∈ Ioo (1 / 4 : ℝ) (1 / 2) ∧
      reedMullerAttainable d x_dr ∧
      ((fun m : ℕ => Real.logb 2 (rmLowWeightCount m d ⌊x_dr * (2 : ℝ) ^ m⌋₊ : ℝ) -
        ((r + 1 : ℕ) : ℝ) * (m.choose (d - 1) : ℝ)) =O[atTop] (fun m : ℕ => (m : ℝ) ^ (d - 2))) ∧
      ((fun m : ℕ => Real.logb 2 (rmExactRelWeightCount m d x_dr : ℝ) -
        (r : ℝ) * (m.choose (d - 1) : ℝ)) =O[atTop] (fun m : ℕ => (m : ℝ) ^ (d - 2))) := by
    intro x_dr
    have hβ_pos : 0 < degreePhaseBias d hd := by
      have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ (d - 1) := by
        have : (2 : ℕ) ^ 2 ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        exact_mod_cast this
      have hinv : 1 / (2 : ℝ) ^ (d - 1) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hpow
      linarith [hbounds.2.2.1]
    have hβ_lt : degreePhaseBias d hd / (2 : ℝ) ^ r < 1 / 2 := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
      have h2 : degreePhaseBias d hd / (2 : ℝ) ^ r ≤ degreePhaseBias d hd :=
        div_le_self hβ_pos.le h1
      linarith [hbounds.2.2.2]
    have hx_dr_mem : x_dr ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by
      dsimp [x_dr, degreePhaseWeight]
      have hpos : 0 < degreePhaseBias d hd / (2 : ℝ) ^ r := div_pos hβ_pos (by positivity)
      exact ⟨by linarith, by linarith⟩
    have hAt_dr := degreePhaseWeight_attainable hd r
    obtain ⟨hGr_t, hGr_e⟩ := degreePhaseWeight_coefficients hKT hd r
    have hβ_eq : 1 - 2 * x_dr = degreePhaseBias d hd / (2 : ℝ) ^ r := by
      dsimp [x_dr, degreePhaseWeight]; ring
    -- Cumulative count at x_dr has e = r + 1
    have hcum := (fixed_degree_cumulative_medium hReg hd (ℓ := 1) (x := x_dr) le_rfl (by omega)
      (by norm_num; exact hx_dr_mem.1.le) (by norm_num; exact hx_dr_mem.2)).2.2
    have he_eq : ⌊Real.logb 2 (1 / (1 - (2 : ℝ) ^ 1 * x_dr))⌋₊ = r + 1 := by
      have hβ_Ioc : degreePhaseBias d hd / (2 : ℝ) ^ r ∈ Ioc (0 : ℝ) 1 :=
        ⟨div_pos hβ_pos (by positivity), by linarith⟩
      have h1 : ⌊Real.logb 2 (1 / (1 - (2 : ℝ) ^ 1 * x_dr))⌋₊ = biasDoublingBound (degreePhaseBias d hd / (2 : ℝ) ^ r) := by
        unfold biasDoublingBound binaryLog
        rw [pow_one, hβ_eq, Real.logb]
      rw [h1]
      have hle1 : biasDoublingBound (degreePhaseBias d hd / (2 : ℝ) ^ r) ≤ r + 1 :=
        hGr_e.2 ((dyadic_bias_le_one_iff hβ_Ioc _).2 le_rfl)
      have hle2 : r + 1 ≤ biasDoublingBound (degreePhaseBias d hd / (2 : ℝ) ^ r) :=
        (dyadic_bias_le_one_iff hβ_Ioc (r + 1)).1 hGr_e.1
      exact le_antisymm hle1 hle2
    rw [he_eq, show d - 1 - 1 = d - 2 by omega] at hcum
    -- Exact count at x_dr has t_d = r
    obtain ⟨t_d, ht_d, hEx⟩ := all_degree_bias_doubling_formula hReg hd ⟨by linarith [hx_dr_mem.1], hx_dr_mem.2⟩ hAt_dr
    rw [hβ_eq] at ht_d
    have ht_eq : t_d = r := ht_d.unique hGr_t
    rw [ht_eq] at hEx
    exact ⟨hx_dr_mem, hAt_dr, hcum, hEx⟩
  have h0 := hPlateau 0
  refine ⟨hbounds.1, hbounds.2.1, hx_d_range, h0.2.1, ?_, ?_, hPlateau⟩
  · simpa only [Nat.zero_add, Nat.cast_one, one_mul] using h0.2.2.1
  · simpa only [Nat.cast_zero, zero_mul, sub_zero] using h0.2.2.2

/-- Cubic (`d = 3`) 9-bit witness `x_3 = 37/128`:
cumulative log count is `choose(m, 2) + O(m)` while exact log count is `e_* * m + O(1)`
with `e_* ≥ 9` (hence `Θ(m)`). -/
theorem cubic_nine_bit_phase_drop (hReg : NonclassicalRegularity) (hKT : KasamiTokuraLowWeightBias) :
    degreePhaseExponent 3 (by decide) = 3 ∧
    degreePhaseWeight 3 (by decide) 0 = 37 / 128 ∧
    ((fun m : ℕ => Real.logb 2 (rmLowWeightCount m 3 ⌊(37 / 128 : ℝ) * (2 : ℝ) ^ m⌋₊ : ℝ) -
      (m.choose 2 : ℝ)) =O[atTop] (fun m : ℕ => (m : ℝ))) ∧
    (∃ eStar : ℕ, 9 ≤ eStar ∧
      (fun m : ℕ => Real.logb 2 (rmExactRelWeightCount m 3 (37 / 128) : ℝ) -
        (eStar : ℝ) * (m : ℝ)) =O[atTop] (fun _ : ℕ => (1 : ℝ))) := by
  obtain ⟨hk3, hβ3, hx3⟩ := cubic_phase_parameters
  have hdrop := all_degree_phase_drop hReg hKT (d := 3) le_rfl
  have hAt : reedMullerAttainable 3 (37 / 128 : ℝ) := hx3 ▸ hdrop.2.2.2.1
  have hcum : (fun m : ℕ => Real.logb 2 (rmLowWeightCount m 3 ⌊(37 / 128 : ℝ) * (2 : ℝ) ^ m⌋₊ : ℝ) -
      (m.choose 2 : ℝ)) =O[atTop] (fun m : ℕ => (m : ℝ)) := by
    have h := hdrop.2.2.2.2.1
    rw [hx3] at h
    simpa using h
  have hexO : (fun m : ℕ => Real.logb 2 (rmExactRelWeightCount m 3 (37 / 128) : ℝ)) =O[atTop]
      (fun m : ℕ => (m : ℝ)) := by
    have h := hdrop.2.2.2.2.2.1
    rw [hx3] at h
    simpa using h
  -- Apply Theorem 3 to exact count at 37/128
  obtain ⟨C₀, sStar, eStar, hsLo, hsHi, hePos, hMax, ⟨Hstar, _, hHstarW, hHstarE⟩, hAsymp⟩ :=
    weighted_template_characterization hReg (d := 3) le_rfl (x := 37 / 128) (by norm_num) .exact hAt
  dsimp only [TemplateTarget.count] at hAsymp
  -- Since log₂ A = O(m), sStar must be 1!
  have hsEq1 : sStar = 1 := by
    by_contra hne
    have hs2 : 2 ≤ sStar := by omega
    obtain ⟨k, hk⟩ : ∃ k, sStar = k + 1 := ⟨sStar - 1, by omega⟩
    have hk1 : 1 ≤ k := by omega
    -- Compare lower bound eStar * choose(m, k+1) - C1 * m^k with upper bound C2 * m ≤ C2 * m^k
    obtain ⟨C1, hC1⟩ := isBigO_iff.1 hAsymp
    obtain ⟨C2, hC2⟩ := isBigO_iff.1 hexO
    have hl : ∀ᶠ m : ℕ in atTop, (eStar : ℝ) * (m.choose (k + 1) : ℝ) - C1 * (m : ℝ) ^ k ≤
        Real.logb 2 (rmExactRelWeightCount m 3 (37 / 128) : ℝ) := by
      filter_upwards [hC1] with m hm
      rw [hk, Nat.add_sub_cancel] at hm
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ k)] at hm
      linarith [(abs_le.1 hm).1]
    have hu : ∀ᶠ m : ℕ in atTop, Real.logb 2 (rmExactRelWeightCount m 3 (37 / 128) : ℝ) ≤
        (0 : ℝ) * (m.choose (k + 1) : ℝ) + (max C2 0) * (m : ℝ) ^ k := by
      filter_upwards [hC2, eventually_ge_atTop 1] with m hm hm1
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ))] at hm
      have hmk : (m : ℝ) ≤ (m : ℝ) ^ k := by
        simpa using pow_le_pow_right₀ (by exact_mod_cast hm1 : (1 : ℝ) ≤ m) hk1
      have h1 : Real.logb 2 (rmExactRelWeightCount m 3 (37 / 128) : ℝ) ≤ C2 * (m : ℝ) := (abs_le.1 hm).2
      have h2 : C2 * (m : ℝ) ≤ max C2 0 * (m : ℝ) ^ k := by
        have hC2' : C2 ≤ max C2 0 := le_max_left _ _
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have hmax0 : 0 ≤ max C2 0 := le_max_right _ _
        nlinarith
      linarith
    have hle0 := leading_coefficient_le_of_bounds hl hu
    have : (1 : ℝ) ≤ (eStar : ℝ) := by exact_mod_cast hePos
    linarith
  subst hsEq1
  -- Lower bound eStar ≥ 9 from essential_template_graph_shell_lower on phaseMonomialWord 3 3
  have heGe9 : 9 ≤ eStar := by
    have hwt : rmWordWeight (phaseMonomialWord 3 3) = 148 := by
      have hrel := phaseMonomialWord_relative_weight (d := 3) (k := 3) (by decide)
      have hfilt : (Finset.univ.filter fun x => phaseMonomialWord 3 3 x = 1).card = rmWordWeight (phaseMonomialWord 3 3) := rfl
      rw [hfilt] at hrel
      have hval : (rmWordWeight (phaseMonomialWord 3 3) : ℝ) = 148 := by linarith
      exact_mod_cast hval
    have hlow : ∀ᶠ m : ℕ in atTop, (9 : ℝ) * (m.choose 1 : ℝ) - (81 : ℝ) * (m : ℝ) ^ 0 ≤
        Real.logb 2 (rmExactRelWeightCount m 3 (37 / 128) : ℝ) := by
      filter_upwards [eventually_ge_atTop 9] with m hm
      let n := m - 9
      have hmn : 9 + n = m := by omega
      have hcard := essential_template_graph_shell_lower (phaseMonomialWord_mem 3 3) phaseMonomialWord_3_3_essential n
      rw [indexedReedMuller_weightCount, hwt] at hcard
      have h9n : 3 * 3 + n = m := by omega
      have h9 : 3 * 3 = 9 := rfl
      rw [h9n, h9] at hcard
      have hle_ex : Nat.card {g : reedMullerCode m 3 // rmWordWeight g.val = 148 * 2 ^ n} ≤
          rmExactRelWeightCount m 3 (37 / 128) := by
        unfold rmExactRelWeightCount
        let inc : {g : reedMullerCode m 3 // rmWordWeight g.val = 148 * 2 ^ n} →
            {g : reedMullerCode m 3 // (rmWordWeight g.val : ℝ) / (2 : ℝ) ^ m = 37 / 128} :=
          fun g => ⟨g.val, by
            rw [g.property]
            have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ 9 * (2 : ℝ) ^ n := by rw [← pow_add, hmn]
            rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hpow]
            field_simp; ring⟩
        exact Nat.card_le_card_of_injective inc fun _ _ h => Subtype.ext (Subtype.mk.inj h)
      have hpow_le : (2 : ℝ) ^ (9 * n) ≤ (rmExactRelWeightCount m 3 (37 / 128) : ℝ) := by
        exact_mod_cast hcard.trans hle_ex
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow_le
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
      push_cast at hlog
      have hn_eq : (n : ℝ) = (m : ℝ) - 9 := by
        dsimp [n]; rw [Nat.cast_sub hm]; simp
      rw [hn_eq] at hlog
      simp only [Nat.choose_one_right, pow_zero, mul_one]
      linarith
    obtain ⟨U, hU⟩ := isBigO_iff.1 hAsymp
    have hup : ∀ᶠ m : ℕ in atTop, Real.logb 2 (rmExactRelWeightCount m 3 (37 / 128) : ℝ) ≤
        (eStar : ℝ) * (m.choose 1 : ℝ) + U * (m : ℝ) ^ 0 := by
      filter_upwards [hU] with m hm
      simp only [Nat.sub_self, pow_zero, Real.norm_eq_abs, abs_one, mul_one] at hm ⊢
      linarith [(abs_le.1 hm).2]
    exact_mod_cast leading_coefficient_le_of_bounds (k := 0) hlow hup
  refine ⟨hk3, hx3, hcum, eStar, heGe9, ?_⟩
  simpa only [Nat.choose_one_right, Nat.sub_self, pow_zero] using hAsymp

open Lean in
run_cmd do
  for name in #[``phaseMonomialWord_3_3_essential, ``cubic_phase_parameters,
      ``all_degree_phase_drop, ``cubic_nine_bit_phase_drop] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
