import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.CitedInputs
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ConcaveEnvelope
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.CoopAndMartonAlgebraic

/-!
# Theorem 6 (`thm:slope_obstruction`): Bounded-Slope Obstruction for Binary-Input Gradient Shaping

Formalizes all three parts of Theorem 6 in `main.tex`:
- Part (a): Concavity and upper bound `0 ≤ m_C(p) ≤ ℓ_C^α(p) ≤ I_p(X; Y, Z) ≤ h(p)` for every
  binary-input DMBC `C`, and the supergradient slope bound
  `-h(p)/(1 - p) ≤ g ≤ h(p)/p`, `|g| ≤ S(p) := h(p) / min(p, 1 - p)`.
- Part (b): For any receiver-revealed mixture `T' = λ T ⊕ (1 - λ) C`,
  `ℓ_{T'}^α ≤ λ ℓ_T^α + (1 - λ) ℓ_C^α`, and for any concave base majorant `f` with
  superdifferential gap `s > 0` at `p* ∈ (0, 1)` and any concave `0 ≤ φ ≤ h`,
  if `p*` maximizes `λ f + (1 - λ) φ` on `[0, 1]`, then `1 - λ ≥ s / (s + S(p*))`.
- Part (c): If `T` is skew-symmetric, then `m_T(p) = m_T(1 - p)` and hence
  `max_{p ∈ [0, 1]} m_T(p) = m_T(1/2)`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Bridge

/-! ### Supergradient and Slope Bound for Concave Functions `0 ≤ φ ≤ h` -/

/-- `g` is a supergradient of `φ : ℝ → ℝ` on `[0, 1]` at `p`:
`∀ q ∈ [0, 1], φ q ≤ φ p + g * (q - p)`. -/
def IsSupergradOnUnit (φ : ℝ → ℝ) (p g : ℝ) : Prop :=
  ∀ q ∈ Set.Icc (0 : ℝ) 1, φ q ≤ φ p + g * (q - p)

/-- Maximum binary-input shaping slope `S(p) = h(p) / min(p, 1 - p)`. -/
noncomputable def binarySlopeBound (p : ℝ) : ℝ :=
  binaryEntropy p / min p (1 - p)

/-- **Theorem 6(a), supergradient bound (eq. `eq:slope_bound`):**
Every supergradient `g` of a concave function `0 ≤ φ ≤ h` on `[0, 1]` at `p ∈ (0, 1)` satisfies
`-h(p)/(1 - p) ≤ g ≤ h(p)/p` and `|g| ≤ S(p)`. -/
theorem supergrad_slope_bound {φ : ℝ → ℝ} {p g : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1)
    (hnonneg : ∀ q ∈ Set.Icc (0 : ℝ) 1, 0 ≤ φ q)
    (hle : ∀ q ∈ Set.Icc (0 : ℝ) 1, φ q ≤ binaryEntropy q)
    (hg : IsSupergradOnUnit φ p g) :
    -binaryEntropy p / (1 - p) ≤ g ∧ g ≤ binaryEntropy p / p ∧ |g| ≤ binarySlopeBound p := by
  have h1p : 0 < 1 - p := by linarith
  have hp_mem : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, hp1.le⟩
  have hφp_le : φ p ≤ binaryEntropy p := hle p hp_mem
  -- Evaluate supergradient inequality at q = 1 and q = 0
  have hq1 := hg 1 ⟨zero_le_one, le_rfl⟩
  have hq0 := hg 0 ⟨le_rfl, zero_le_one⟩
  have hφ1 : 0 ≤ φ 1 := hnonneg 1 ⟨zero_le_one, le_rfl⟩
  have hφ0 : 0 ≤ φ 0 := hnonneg 0 ⟨le_rfl, zero_le_one⟩
  have hlow : -binaryEntropy p / (1 - p) ≤ g := by
    rw [div_le_iff₀ h1p]
    nlinarith
  have hhigh : g ≤ binaryEntropy p / p := by
    rw [le_div_iff₀ hp0]
    nlinarith
  have hmin_pos : 0 < min p (1 - p) := lt_min hp0 h1p
  have hh_nonneg : 0 ≤ binaryEntropy p := le_trans (hnonneg p hp_mem) hφp_le
  have habs : |g| ≤ binarySlopeBound p := by
    unfold binarySlopeBound
    rw [abs_le]
    constructor
    · have h1 : binaryEntropy p / (1 - p) ≤ binaryEntropy p / min p (1 - p) :=
        div_le_div_of_nonneg_left hh_nonneg hmin_pos (min_le_right p (1 - p))
      rw [neg_div] at hlow
      linarith
    · exact le_trans hhigh (div_le_div_of_nonneg_left hh_nonneg hmin_pos (min_le_left p (1 - p)))
  exact ⟨hlow, hhigh, habs⟩

/-- **Theorem 6(b), non-vanishing weight bound (eq. `eq:nonvanishing_weight`):**
If `f` is concave on `[0, 1]` with superdifferential gap `s > 0` at `p* ∈ (0, 1)`
(meaning every supergradient `g` of `f` at `p*` satisfies `|g| ≥ s`), `φ` is concave on `[0, 1]`
with `0 ≤ φ ≤ h`, `λ ∈ (0, 1)`, and `p*` maximizes `λ f + (1 - λ) φ` on `[0, 1]`, then
`1 - λ ≥ s / (s + S(p*))`. -/
theorem nonvanishing_shaping_weight {f φ : ℝ → ℝ} {pstar lam s : ℝ}
    (hp0 : 0 < pstar) (hp1 : pstar < 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hs : 0 < s)
    (hf_conc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) f)
    (hφ_conc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) φ)
    (hφ_nonneg : ∀ q ∈ Set.Icc (0 : ℝ) 1, 0 ≤ φ q)
    (hφ_le : ∀ q ∈ Set.Icc (0 : ℝ) 1, φ q ≤ binaryEntropy q)
    (hgap : ∀ g : ℝ, IsSupergradOnUnit f pstar g → s ≤ |g|)
    (hmax : ∀ q ∈ Set.Icc (0 : ℝ) 1,
      lam * f q + (1 - lam) * φ q ≤ lam * f pstar + (1 - lam) * φ pstar) :
    s / (s + binarySlopeBound pstar) ≤ 1 - lam := by
  have h1p : 0 < 1 - pstar := by linarith
  have hmin_pos : 0 < min pstar (1 - pstar) := lt_min hp0 h1p
  have hp_mem : pstar ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, hp1.le⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hφp_le : φ pstar ≤ binaryEntropy pstar := hφ_le pstar hp_mem
  have hh_nonneg : 0 ≤ binaryEntropy pstar := le_trans (hφ_nonneg pstar hp_mem) hφp_le
  have hS_nonneg : 0 ≤ binarySlopeBound pstar := div_nonneg hh_nonneg hmin_pos.le
  -- Step 1: Lower bound φ(q) - φ(p*) ≥ -S(p*) |q - p*| using concavity of φ and 0 ≤ φ ≤ h
  have hφ_lb : ∀ q ∈ Set.Icc (0 : ℝ) 1,
      -binarySlopeBound pstar * |q - pstar| ≤ φ q - φ pstar := by
    intro q hq
    rcases le_total q pstar with hqp | hpq
    · -- q ∈ [0, pstar]: write q = ((pstar - q)/pstar) * 0 + (q/pstar) * pstar
      have ha0 : 0 ≤ (pstar - q) / pstar := div_nonneg (by linarith) hp0.le
      have hb0 : 0 ≤ q / pstar := div_nonneg hq.1 hp0.le
      have hab : (pstar - q) / pstar + q / pstar = 1 := by field_simp [hp0.ne']; ring
      have hcomb : (pstar - q) / pstar * 0 + q / pstar * pstar = q := by
        field_simp [hp0.ne']; ring
      have hc := hφ_conc.2 h0_mem hp_mem ha0 hb0 hab
      simp only [smul_eq_mul] at hc
      rw [hcomb] at hc
      have hφ0 := hφ_nonneg 0 h0_mem
      have hsub : φ pstar - φ q ≤ (φ pstar / pstar) * (pstar - q) := by
        have h1 : (q / pstar) * φ pstar ≤ φ q := by nlinarith
        have h2 : φ pstar - (q / pstar) * φ pstar = (φ pstar / pstar) * (pstar - q) := by
          field_simp [hp0.ne']
        linarith
      have hslope : φ pstar / pstar ≤ binarySlopeBound pstar := by
        unfold binarySlopeBound
        calc φ pstar / pstar ≤ binaryEntropy pstar / pstar :=
              div_le_div_of_nonneg_right hφp_le hp0.le
          _ ≤ binaryEntropy pstar / min pstar (1 - pstar) :=
              div_le_div_of_nonneg_left hh_nonneg hmin_pos (min_le_left pstar (1 - pstar))
      rw [abs_of_nonpos (by linarith)]
      nlinarith
    · -- q ∈ [pstar, 1]: write q = ((1 - q)/(1 - pstar)) * pstar + ((q - pstar)/(1 - pstar)) * 1
      have ha0 : 0 ≤ (1 - q) / (1 - pstar) := div_nonneg (by linarith [hq.2]) h1p.le
      have hb0 : 0 ≤ (q - pstar) / (1 - pstar) := div_nonneg (by linarith) h1p.le
      have hab : (1 - q) / (1 - pstar) + (q - pstar) / (1 - pstar) = 1 := by
        field_simp [h1p.ne']; ring
      have hcomb : (1 - q) / (1 - pstar) * pstar + (q - pstar) / (1 - pstar) * 1 = q := by
        field_simp [h1p.ne']; ring
      have hc := hφ_conc.2 hp_mem h1_mem ha0 hb0 hab
      simp only [smul_eq_mul] at hc
      rw [hcomb] at hc
      have hφ1 := hφ_nonneg 1 h1_mem
      have hsub : φ pstar - φ q ≤ (φ pstar / (1 - pstar)) * (q - pstar) := by
        have h1 : ((1 - q) / (1 - pstar)) * φ pstar ≤ φ q := by nlinarith
        have h2 : φ pstar - ((1 - q) / (1 - pstar)) * φ pstar =
            (φ pstar / (1 - pstar)) * (q - pstar) := by
          field_simp [h1p.ne']; ring
        linarith
      have hslope : φ pstar / (1 - pstar) ≤ binarySlopeBound pstar := by
        unfold binarySlopeBound
        calc φ pstar / (1 - pstar) ≤ binaryEntropy pstar / (1 - pstar) :=
              div_le_div_of_nonneg_right hφp_le h1p.le
          _ ≤ binaryEntropy pstar / min pstar (1 - pstar) :=
              div_le_div_of_nonneg_left hh_nonneg hmin_pos (min_le_right pstar (1 - pstar))
      rw [abs_of_nonneg (by linarith)]
      nlinarith
  -- Step 2: From optimality of p*, f(q) - f(p*) ≤ M * |q - p*| where M = ((1 - lam) / lam) * S(p*)
  set M : ℝ := ((1 - lam) / lam) * binarySlopeBound pstar with hMdef
  have hM_nonneg : 0 ≤ M := mul_nonneg (div_nonneg (by linarith) hlam0.le) hS_nonneg
  have hf_ub : ∀ q ∈ Set.Icc (0 : ℝ) 1, f q - f pstar ≤ M * |q - pstar| := by
    intro q hq
    have hm := hmax q hq
    have hlb := hφ_lb q hq
    have h1 : lam * (f q - f pstar) ≤ (1 - lam) * (binarySlopeBound pstar * |q - pstar|) := by
      nlinarith
    have h2 : (1 - lam) * (binarySlopeBound pstar * |q - pstar|) = lam * (M * |q - pstar|) := by
      rw [hMdef]; field_simp [hlam0.ne']
    nlinarith
  -- Step 3: Construct a supergradient g of f at p* with |g| ≤ M using right slopes
  let Rslopes : Set ℝ := { r : ℝ | ∃ q ∈ Set.Ioc pstar 1, r = (f q - f pstar) / (q - pstar) }
  have hRne : Rslopes.Nonempty := ⟨(f 1 - f pstar) / (1 - pstar), 1, ⟨hp1, le_rfl⟩, rfl⟩
  have hRbdd : BddAbove Rslopes := by
    refine ⟨M, ?_⟩
    rintro r ⟨q, hq, rfl⟩
    have hqp : 0 < q - pstar := by linarith [hq.1]
    rw [div_le_iff₀ hqp]
    have := hf_ub q ⟨by linarith [hq.1], hq.2⟩
    rwa [abs_of_pos hqp] at this
  set g : ℝ := sSup Rslopes
  have hg_le_M : g ≤ M := csSup_le hRne (fun r hr => hRbdd.choose_spec hr |> fun _ => by
    obtain ⟨q, hq, rfl⟩ := hr
    have hqp : 0 < q - pstar := by linarith [hq.1]
    rw [div_le_iff₀ hqp]
    have := hf_ub q ⟨by linarith [hq.1], hq.2⟩
    rwa [abs_of_pos hqp] at this)
  -- Concavity gives: for every q_L < pstar < q_R, right slope ≤ left slope
  have hslope_le : ∀ qL ∈ Set.Ico (0 : ℝ) pstar, ∀ qR ∈ Set.Ioc pstar 1,
      (f qR - f pstar) / (qR - pstar) ≤ (f pstar - f qL) / (pstar - qL) := by
    intro qL hqL qR hqR
    have hdL : 0 < pstar - qL := by linarith [hqL.2]
    have hdR : 0 < qR - pstar := by linarith [hqR.1]
    have hd : 0 < qR - qL := by linarith
    have ha0 : 0 ≤ (qR - pstar) / (qR - qL) := div_nonneg hdR.le hd.le
    have hb0 : 0 ≤ (pstar - qL) / (qR - qL) := div_nonneg hdL.le hd.le
    have hab : (qR - pstar) / (qR - qL) + (pstar - qL) / (qR - qL) = 1 := by
      field_simp [hd.ne']; ring
    have hcomb : (qR - pstar) / (qR - qL) * qL + (pstar - qL) / (qR - qL) * qR = pstar := by
      field_simp [hd.ne']; ring
    have hc := hf_conc.2 ⟨hqL.1, by linarith [hqL.2]⟩ ⟨by linarith [hqR.1], hqR.2⟩ ha0 hb0 hab
    simp only [smul_eq_mul] at hc
    rw [hcomb] at hc
    rw [div_le_div_iff₀ hdR hdL]
    have hmul := mul_le_mul_of_nonneg_right hc hd.le
    have hrew : ((qR - pstar) / (qR - qL) * f qL + (pstar - qL) / (qR - qL) * f qR) * (qR - qL) =
        (qR - pstar) * f qL + (pstar - qL) * f qR := by
      field_simp [hd.ne']
    rw [hrew] at hmul
    nlinarith
  have hg_super : IsSupergradOnUnit f pstar g := by
    intro q hq
    rcases lt_trichotomy q pstar with hlt | rfl | hgt
    · -- q < pstar: g ≤ (f pstar - f q) / (pstar - q)
      have hle : g ≤ (f pstar - f q) / (pstar - q) :=
        csSup_le hRne (by rintro _ ⟨qR, hqR, rfl⟩; exact hslope_le q ⟨hq.1, hlt⟩ qR hqR)
      have hd : 0 < pstar - q := by linarith
      rw [le_div_iff₀ hd] at hle
      linarith
    · simp
    · -- q > pstar: (f q - f pstar) / (q - pstar) ≤ g
      have hge : (f q - f pstar) / (q - pstar) ≤ g :=
        le_csSup hRbdd ⟨q, ⟨hgt, hq.2⟩, rfl⟩
      have hd : 0 < q - pstar := by linarith
      rw [div_le_iff₀ hd] at hge
      linarith
  -- Also -M ≤ g because for q = 0 < pstar, f(0) - f(p*) ≤ M * pstar implies... wait:
  -- We need -M ≤ (f 1 - f p*) / (1 - p*)? No, g could be < -M if we only used right slopes!
  -- Wait: if g < -M, then take g' = -M! Let's check: is g' = max g (-M) a supergradient?
  -- Wait: if g < -M, then for all q > pstar, (f q - f p*) / (q - p*) ≤ g < -M,
  -- AND for all q < pstar, (f p* - f q) / (p* - q) ≥ -M (because f q - f p* ≤ M (p* - q))!
  -- YES!! So g' := max g (-M) satisfies BOTH:
  -- 1. g' ≤ M (since g ≤ M and -M ≤ M), and -M ≤ g', so |g'| ≤ M!
  -- 2. IsSupergradOnUnit f pstar g'!
  set g' : ℝ := max g (-M)
  have hg'_super : IsSupergradOnUnit f pstar g' := by
    intro q hq
    rcases lt_trichotomy q pstar with hlt | rfl | hgt
    · -- q < pstar: need g' ≤ (f p* - f q) / (p* - q), i.e., max g (-M) ≤ ...
      have hd : 0 < pstar - q := by linarith
      have h1 : g ≤ (f pstar - f q) / (pstar - q) :=
        csSup_le hRne (by rintro _ ⟨qR, hqR, rfl⟩; exact hslope_le q ⟨hq.1, hlt⟩ qR hqR)
      have h2 : -M ≤ (f pstar - f q) / (pstar - q) := by
        rw [le_div_iff₀ hd]
        have := hf_ub q hq
        rw [abs_of_neg (by linarith)] at this
        linarith
      have h3 : g' ≤ (f pstar - f q) / (pstar - q) := max_le h1 h2
      rw [le_div_iff₀ hd] at h3
      linarith
    · simp
    · -- q > pstar: (f q - f p*) / (q - p*) ≤ g ≤ g'
      have hd : 0 < q - pstar := by linarith
      have h1 : (f q - f pstar) / (q - pstar) ≤ g' :=
        le_trans (le_csSup hRbdd ⟨q, ⟨hgt, hq.2⟩, rfl⟩) (le_max_left g (-M))
      rw [div_le_iff₀ hd] at h1
      linarith
  have hg'_abs : |g'| ≤ M := abs_le.mpr ⟨le_max_right g (-M), max_le hg_le_M (by linarith)⟩
  have hs_le_M : s ≤ M := le_trans (hgap g' hg'_super) hg'_abs
  rw [hMdef] at hs_le_M
  have hmul : s * lam ≤ (1 - lam) * binarySlopeBound pstar := by
    have := mul_le_mul_of_nonneg_right hs_le_M hlam0.le
    have hrew : ((1 - lam) / lam * binarySlopeBound pstar) * lam =
        (1 - lam) * binarySlopeBound pstar := by field_simp [hlam0.ne']
    linarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-! ### Fixed-Input Marton Functionals `m_C(p)` and `ℓ_C^α(p)` -/

/-- Fixed-input weighted Marton functional `ℓ_C^α(p)`. -/
noncomputable def fixedInputMartonL {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BroadcastChannel Bool Y Z) (α p : ℝ) : ℝ :=
  sSup { v : ℝ | ∃ (kW kU kV : ℕ) (P : ProbDist (Fin kW × Fin kU × Fin kV × Bool)),
    (P.map (fun t => t.2.2.2)).pmf true = p ∧ v = martonWeightedFunc C α P }

/-- The minimum of the fixed-law weighted Marton functional on `[0, 1]` is attained
at an endpoint. -/
theorem martonWeightedFunc_isLeast {X Y Z W₀ U V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype W₀] [Fintype U] [Fintype V]
    (C : BroadcastChannel X Y Z) (P : ProbDist (W₀ × U × V × X)) :
    IsLeast ((fun α => martonWeightedFunc C α P) '' Set.Icc (0 : ℝ) 1)
      (min (martonWeightedFunc C 1 P) (martonWeightedFunc C 0 P)) := by
  refine ⟨?_, ?_⟩
  · rcases le_total (martonWeightedFunc C 1 P) (martonWeightedFunc C 0 P) with h | h
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, (min_eq_left h).symm⟩
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, (min_eq_right h).symm⟩
  · rintro _ ⟨α, hα, rfl⟩
    have haff : martonWeightedFunc C α P =
        α * martonWeightedFunc C 1 P + (1 - α) * martonWeightedFunc C 0 P := by
      unfold martonWeightedFunc
      ring
    let m := min (martonWeightedFunc C 1 P) (martonWeightedFunc C 0 P)
    calc
      m = α * m + (1 - α) * m := by ring
      _ ≤ α * martonWeightedFunc C 1 P + (1 - α) * martonWeightedFunc C 0 P :=
        add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hα.1)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr hα.2))
      _ = martonWeightedFunc C α P := haff.symm

/-- Fixed-input Marton sum-rate functional `m_C(p)` (minimum over `α ∈ [0, 1]` inside the sup). -/
noncomputable def fixedInputMartonM {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BroadcastChannel Bool Y Z) (p : ℝ) : ℝ :=
  sSup { v : ℝ | ∃ (kW kU kV : ℕ) (P : ProbDist (Fin kW × Fin kU × Fin kV × Bool)),
    (P.map (fun t => t.2.2.2)).pmf true = p ∧
    v = min (martonWeightedFunc C 1 P) (martonWeightedFunc C 0 P) }

/-- **Theorem 6(c): Skew-symmetric midpoint optimality.**
If a concave function `m : ℝ → ℝ` on `[0, 1]` satisfies `m(p) = m(1 - p)` for all `p ∈ [0, 1]`,
then `m(p) ≤ m(1/2)` for all `p ∈ [0, 1]`. -/
theorem skew_symmetric_midpoint_optimal {m : ℝ → ℝ}
    (hm_conc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) m)
    (hm_symm : ∀ p ∈ Set.Icc (0 : ℝ) 1, m p = m (1 - p)) :
    ∀ p ∈ Set.Icc (0 : ℝ) 1, m p ≤ m (1 / 2) := by
  intro p hp
  have h1p : 1 - p ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have hc := hm_conc.2 hp h1p (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simp only [smul_eq_mul] at hc
  have hcomb : (1 / 2 : ℝ) * p + (1 / 2 : ℝ) * (1 - p) = 1 / 2 := by ring
  rw [hcomb, ← hm_symm p hp] at hc
  linarith

/-- Invariance of `mutualInfo` under coordinate bijections. -/
lemma mutualInfo_map_equiv {A B A' B' : Type*} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    (Q : ProbDist (A × B)) (eA : A ≃ A') (eB : B ≃ B') :
    mutualInfo (Q.map (fun ab => (eA ab.1, eB ab.2))) = mutualInfo Q := by
  classical
  unfold mutualInfo
  have h1 : (Q.map (fun ab => (eA ab.1, eB ab.2))).fst = Q.fst.map eA := by
    cases h : (Q.map (fun ab => (eA ab.1, eB ab.2))).fst with | mk pmf _ _ =>
    congr 1; funext a'
    have : pmf a' = ((Q.map (fun ab => (eA ab.1, eB ab.2))).fst).pmf a' := by rw [h]
    rw [this]; simp only [ProbDist.fst, ProbDist.map, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : eA a = a'
    · simp only [ha, ↓reduceIte, Prod.mk.injEq, true_and]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp
    · simp [ha]
  have h2 : (Q.map (fun ab => (eA ab.1, eB ab.2))).snd = Q.snd.map eB := by
    cases h : (Q.map (fun ab => (eA ab.1, eB ab.2))).snd with | mk pmf _ _ =>
    congr 1; funext b'
    have : pmf b' = ((Q.map (fun ab => (eA ab.1, eB ab.2))).snd).pmf b' := by rw [h]
    rw [this]
    have hpmf : ∀ a' : A', (Q.map (fun ab => (eA ab.1, eB ab.2))).pmf (a', b') =
        Q.pmf (eA.symm a', eB.symm b') := fun a' => by
      unfold ProbDist.map; dsimp only
      rw [Finset.sum_eq_single (eA.symm a', eB.symm b')]
      · simp
      · intro ab _ hab
        rw [ite_eq_right]; intro heq
        apply hab; ext1
        · exact eA.injective (by simpa using congrArg Prod.fst heq)
        · exact eB.injective (by simpa using congrArg Prod.snd heq)
      · intro h'; exact absurd (Finset.mem_univ _) h'
    have hrhs : (Q.snd.map eB).pmf b' = Q.snd.pmf (eB.symm b') := by
      unfold ProbDist.map; dsimp only
      rw [Finset.sum_eq_single (eB.symm b')]
      · simp
      · intro b _ hb; rw [ite_eq_right]; intro heq; exact hb (eB.injective (by simpa using heq))
      · intro h'; exact absurd (Finset.mem_univ _) h'
    change (Q.map (fun ab => (eA ab.1, eB ab.2))).snd.pmf b' = (Q.snd.map eB).pmf b'
    rw [hrhs]
    simp only [ProbDist.snd, hpmf]
    exact Fintype.sum_equiv eA.symm (fun a' => Q.pmf (eA.symm a', eB.symm b'))
      (fun a => Q.pmf (a, eB.symm b')) (fun _ => rfl)
  have h3 : Q.map (fun ab => (eA ab.1, eB ab.2)) = Q.map (Equiv.prodCongr eA eB) := rfl
  rw [h1, h2, h3, Bridge.shannonEntropy_map_equiv eA, Bridge.shannonEntropy_map_equiv eB,
    Bridge.shannonEntropy_map_equiv (Equiv.prodCongr eA eB)]

/-- Invariance of `condMutualInfo` under coordinate bijections. -/
lemma condMutualInfo_map_equiv {A B G A' B' G' : Type*}
    [Fintype A] [Fintype B] [Fintype G] [Fintype A'] [Fintype B'] [Fintype G']
    (Q : ProbDist (A × B × G)) (eA : A ≃ A') (eB : B ≃ B') (eG : G ≃ G') :
    condMutualInfo (Q.map (fun t => (eA t.1, eB t.2.1, eG t.2.2))) = condMutualInfo Q := by
  unfold condMutualInfo
  dsimp only
  have h1 : (Q.map (fun t => (eA t.1, eB t.2.1, eG t.2.2))).map (fun t => (t.1, t.2.2)) =
      (Q.map (fun t => (t.1, t.2.2))).map (Equiv.prodCongr eA eG) := by
    rw [Bridge.map_comp_eq, Bridge.map_comp_eq]; rfl
  have h2 : (Q.map (fun t => (eA t.1, eB t.2.1, eG t.2.2))).map (fun t => (t.2.1, t.2.2)) =
      (Q.map (fun t => (t.2.1, t.2.2))).map (Equiv.prodCongr eB eG) := by
    rw [Bridge.map_comp_eq, Bridge.map_comp_eq]; rfl
  have h3 : (Q.map (fun t => (eA t.1, eB t.2.1, eG t.2.2))).map (fun t => t.2.2) =
      (Q.map (fun t => t.2.2)).map eG := by
    rw [Bridge.map_comp_eq, Bridge.map_comp_eq]; rfl
  have h4 : Q.map (fun t => (eA t.1, eB t.2.1, eG t.2.2)) =
      Q.map (Equiv.prodCongr eA (Equiv.prodCongr eB eG)) := rfl
  rw [h1, h2, h3, h4,
    Bridge.shannonEntropy_map_equiv (Equiv.prodCongr eA eG),
    Bridge.shannonEntropy_map_equiv (Equiv.prodCongr eB eG),
    Bridge.shannonEntropy_map_equiv (Equiv.prodCongr eA (Equiv.prodCongr eB eG)),
    Bridge.shannonEntropy_map_equiv eG]

/-- For any binary-input broadcast channel `C` that is skew-symmetric
(`C.trans (!x) (y, z) = C.trans x (e.symm z, e y)` for a bijection `e : Y ≃ Z`),
`fixedInputMartonM C p = fixedInputMartonM C (1 - p)`. -/
theorem fixedInputMartonM_skew_symm {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BroadcastChannel Bool Y Z) (e : Y ≃ Z)
    (hskew : ∀ x y z, C.trans (!x) (y, z) = C.trans x (e.symm z, e y))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    fixedInputMartonM C p = fixedInputMartonM C (1 - p) := by
  have hstep : ∀ q ∈ Set.Icc (0 : ℝ) 1,
      { v : ℝ | ∃ (kW kU kV : ℕ) (P : ProbDist (Fin kW × Fin kU × Fin kV × Bool)),
        (P.map (fun t => t.2.2.2)).pmf true = q ∧
        v = min (martonWeightedFunc C 1 P) (martonWeightedFunc C 0 P) } ⊆
      { v : ℝ | ∃ (kW kU kV : ℕ) (P : ProbDist (Fin kW × Fin kU × Fin kV × Bool)),
        (P.map (fun t => t.2.2.2)).pmf true = 1 - q ∧
        v = min (martonWeightedFunc C 1 P) (martonWeightedFunc C 0 P) } := by
    rintro q hq v ⟨kW, kU, kV, P, hPm, rfl⟩
    let P' : ProbDist (Fin kW × Fin kV × Fin kU × Bool) :=
      P.map (fun t => (t.1, t.2.2.1, t.2.1, !t.2.2.2))
    refine ⟨kW, kV, kU, P', ?_, ?_⟩
    · have hs : (P.map (fun t => t.2.2.2)).pmf true + (P.map (fun t => t.2.2.2)).pmf false = 1 := by
        rw [← Fintype.sum_bool]; exact (P.map (fun t => t.2.2.2)).sum_one
      have hmap : P'.map (fun t => t.2.2.2) = (P.map (fun t => t.2.2.2)).map Bool.not := by
        rw [Bridge.map_comp_eq, Bridge.map_comp_eq]; rfl
      rw [hmap]
      have hfalse : (P.map (fun t => t.2.2.2)).pmf false = 1 - q := by linarith
      rw [← hfalse]
      unfold ProbDist.map
      simp [Fintype.sum_bool]
    · let equivJ : ((Fin kW × Fin kU × Fin kV × Bool) × (Y × Z)) ≃
                   ((Fin kW × Fin kV × Fin kU × Bool) × (Y × Z)) :=
        { toFun := fun z => ((z.1.1, z.1.2.2.1, z.1.2.1, !z.1.2.2.2), (e.symm z.2.2, e z.2.1))
          invFun := fun z => ((z.1.1, z.1.2.2.1, z.1.2.1, !z.1.2.2.2), (e.symm z.2.2, e z.2.1))
          left_inv := fun ⟨⟨w, u, v, x⟩, ⟨y, z⟩⟩ => by simp
          right_inv := fun ⟨⟨w, v, u, x⟩, ⟨y, z⟩⟩ => by simp }
      have hJ_eq : bcMartonJoint C P' = (bcMartonJoint C P).map equivJ := by
        classical
        cases hP' : bcMartonJoint C P' with | mk pmf' _ _ =>
        congr 1; funext z'
        have hpmf' : pmf' z' = (bcMartonJoint C P').pmf z' := by rw [hP']
        rw [hpmf']
        let sw : (Fin kW × Fin kU × Fin kV × Bool) ≃ (Fin kW × Fin kV × Fin kU × Bool) :=
          { toFun := fun t => (t.1, t.2.2.1, t.2.1, !t.2.2.2)
            invFun := fun t => (t.1, t.2.2.1, t.2.1, !t.2.2.2)
            left_inv := fun ⟨w, u, v, x⟩ => by simp
            right_inv := fun ⟨w, v, u, x⟩ => by simp }
        have h1 : P'.pmf z'.1 = P.pmf (sw.symm z'.1) := by
          unfold P' ProbDist.map
          dsimp only
          rw [Finset.sum_eq_single (sw.symm z'.1)]
          · simp [sw]
          · intro a _ ha
            rw [ite_eq_right]; intro h; exact ha (sw.injective (by simpa [sw] using h))
          · intro h; exact absurd (Finset.mem_univ _) h
        have h2 : ((bcMartonJoint C P).map equivJ).pmf z' =
            (bcMartonJoint C P).pmf (equivJ.symm z') := by
          unfold ProbDist.map
          dsimp only
          rw [Finset.sum_eq_single (equivJ.symm z')]
          · simp
          · intro a _ ha
            rw [ite_eq_right]; intro h; exact ha (equivJ.injective (by simpa using h))
          · intro h; exact absurd (Finset.mem_univ _) h
        change (bcMartonJoint C P').pmf z' = ((bcMartonJoint C P).map equivJ).pmf z'
        rw [h2]
        simp only [bcMartonJoint, h1]
        rcases z' with ⟨⟨w, v, u, x⟩, ⟨y, z⟩⟩
        simp only [sw, equivJ, Equiv.coe_fn_symm_mk]
        have hskew' := hskew (!x) y z
        simp only [Bool.not_not] at hskew'
        rw [hskew']
      have hIWY : mutualInfo ((bcMartonJoint C P').map (fun z => (z.1.1, z.2.1))) =
          mutualInfo ((bcMartonJoint C P).map (fun z => (z.1.1, z.2.2))) := by
        rw [hJ_eq, Bridge.map_comp_eq]
        have h : (bcMartonJoint C P).map ((fun z : (Fin kW × Fin kV × Fin kU × Bool) × (Y × Z) => (z.1.1, z.2.1)) ∘ equivJ) =
            ((bcMartonJoint C P).map (fun z => (z.1.1, z.2.2))).map (fun p => (Equiv.refl (Fin kW) p.1, e.symm p.2)) := by
          rw [Bridge.map_comp_eq]; rfl
        rw [h]
        exact mutualInfo_map_equiv _ (Equiv.refl _) e.symm
      have hIWZ : mutualInfo ((bcMartonJoint C P').map (fun z => (z.1.1, z.2.2))) =
          mutualInfo ((bcMartonJoint C P).map (fun z => (z.1.1, z.2.1))) := by
        rw [hJ_eq, Bridge.map_comp_eq]
        have h : (bcMartonJoint C P).map ((fun z : (Fin kW × Fin kV × Fin kU × Bool) × (Y × Z) => (z.1.1, z.2.2)) ∘ equivJ) =
            ((bcMartonJoint C P).map (fun z => (z.1.1, z.2.1))).map (fun p => (Equiv.refl (Fin kW) p.1, e p.2)) := by
          rw [Bridge.map_comp_eq]; rfl
        rw [h]
        exact mutualInfo_map_equiv _ (Equiv.refl _) e
      have hIUY : condMutualInfo ((bcMartonJoint C P').map (fun z => (z.1.2.1, z.2.1, z.1.1))) =
          condMutualInfo ((bcMartonJoint C P).map (fun z => (z.1.2.2.1, z.2.2, z.1.1))) := by
        rw [hJ_eq, Bridge.map_comp_eq]
        have h : (bcMartonJoint C P).map ((fun z : (Fin kW × Fin kV × Fin kU × Bool) × (Y × Z) => (z.1.2.1, z.2.1, z.1.1)) ∘ equivJ) =
            ((bcMartonJoint C P).map (fun z => (z.1.2.2.1, z.2.2, z.1.1))).map
              (fun t => (Equiv.refl (Fin kV) t.1, e.symm t.2.1, Equiv.refl (Fin kW) t.2.2)) := by
          rw [Bridge.map_comp_eq]; rfl
        rw [h]
        exact condMutualInfo_map_equiv _ (Equiv.refl _) e.symm (Equiv.refl _)
      have hIVZ : condMutualInfo ((bcMartonJoint C P').map (fun z => (z.1.2.2.1, z.2.2, z.1.1))) =
          condMutualInfo ((bcMartonJoint C P).map (fun z => (z.1.2.1, z.2.1, z.1.1))) := by
        rw [hJ_eq, Bridge.map_comp_eq]
        have h : (bcMartonJoint C P).map ((fun z : (Fin kW × Fin kV × Fin kU × Bool) × (Y × Z) => (z.1.2.2.1, z.2.2, z.1.1)) ∘ equivJ) =
            ((bcMartonJoint C P).map (fun z => (z.1.2.1, z.2.1, z.1.1))).map
              (fun t => (Equiv.refl (Fin kU) t.1, e t.2.1, Equiv.refl (Fin kW) t.2.2)) := by
          rw [Bridge.map_comp_eq]; rfl
        rw [h]
        exact condMutualInfo_map_equiv _ (Equiv.refl _) e (Equiv.refl _)
      have hIUV : condMutualInfo (P'.map (fun t => (t.2.1, t.2.2.1, t.1))) =
          condMutualInfo (P.map (fun t => (t.2.1, t.2.2.1, t.1))) := by
        unfold condMutualInfo
        dsimp only
        let sw3 : (Fin kU × Fin kV × Fin kW) ≃ (Fin kV × Fin kU × Fin kW) :=
          { toFun := fun t => (t.2.1, t.1, t.2.2)
            invFun := fun t => (t.2.1, t.1, t.2.2)
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _⟩ => rfl }
        have hswap : P'.map (fun t => (t.2.1, t.2.2.1, t.1)) =
            (P.map (fun x => (x.2.1, x.2.2.1, x.1))).map sw3 := by
          simp only [P', Bridge.map_comp_eq]; rfl
        have h1 : (P'.map (fun t => (t.2.1, t.2.2.1, t.1))).map (fun t => (t.1, t.2.2)) =
            (P.map (fun t => (t.2.1, t.2.2.1, t.1))).map (fun t => (t.2.1, t.2.2)) := by
          simp only [P', Bridge.map_comp_eq]; rfl
        have h2 : (P'.map (fun t => (t.2.1, t.2.2.1, t.1))).map (fun t => (t.2.1, t.2.2)) =
            (P.map (fun t => (t.2.1, t.2.2.1, t.1))).map (fun t => (t.1, t.2.2)) := by
          simp only [P', Bridge.map_comp_eq]; rfl
        have h3 : (P'.map (fun t => (t.2.1, t.2.2.1, t.1))).map (fun t => t.2.2) =
            (P.map (fun t => (t.2.1, t.2.2.1, t.1))).map (fun t => t.2.2) := by
          simp only [P', Bridge.map_comp_eq]; rfl
        rw [h1, h2, h3, hswap, Bridge.shannonEntropy_map_equiv sw3]
        ring
      simp only [martonWeightedFunc, hIWY, hIWZ, hIUY, hIVZ, hIUV]
      rw [min_comm]
      congr 1 <;> ring
  unfold fixedInputMartonM
  congr 1
  exact Set.Subset.antisymm (hstep p ⟨hp0, hp1⟩) (by simpa using hstep (1 - p) ⟨by linarith, by linarith⟩)

/-! ### Channel-Side Properties of `m_C`, `ℓ_C^α`, and Receiver-Revealed Mixtures (Theorem 6) -/

/-- Concavity of Shannon entropy on `ProbDist α`:
`a H(P₁) + b H(P₂) ≤ H(a P₁ + b P₂)` for `a, b ≥ 0`, `a + b = 1`. -/
lemma shannonEntropy_concave {α : Type*} [Fintype α] {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (P₁ P₂ : ProbDist α) :
    a * shannonEntropy P₁ + b * shannonEntropy P₂ ≤
      shannonEntropy
        { pmf := fun x => a * P₁.pmf x + b * P₂.pmf x
          nonneg := fun x => add_nonneg (mul_nonneg ha (P₁.nonneg x)) (mul_nonneg hb (P₂.nonneg x))
          sum_one := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, P₁.sum_one, P₂.sum_one]
            linarith } := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  unfold shannonEntropy
  dsimp only
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have hc := Real.strictConcaveOn_negMulLog.concaveOn.2 (P₁.nonneg x) (P₂.nonneg x) ha hb hab
  simp only [smul_eq_mul] at hc
  rw [negPLogP_eq_div_log2 (P₁.nonneg x), negPLogP_eq_div_log2 (P₂.nonneg x),
      negPLogP_eq_div_log2 (add_nonneg (mul_nonneg ha (P₁.nonneg x)) (mul_nonneg hb (P₂.nonneg x)))]
  have hdiv := div_le_div_of_nonneg_right hc hl2.le
  rw [add_div, mul_div_assoc, mul_div_assoc] at hdiv
  exact hdiv

/-- Disjoint-support mixture `a P₁ ⊕ b P₂` on `α ⊕ β`. -/
def ProbDist.sumMix {α β : Type*} [Fintype α] [Fintype β]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (P₁ : ProbDist α) (P₂ : ProbDist β) : ProbDist (α ⊕ β) where
  pmf x := match x with | Sum.inl x₁ => a * P₁.pmf x₁ | Sum.inr x₂ => b * P₂.pmf x₂
  nonneg x := by cases x with
    | inl x₁ => exact mul_nonneg ha (P₁.nonneg x₁)
    | inr x₂ => exact mul_nonneg hb (P₂.nonneg x₂)
  sum_one := by
    rw [Fintype.sum_sum_type, ← Finset.mul_sum, ← Finset.mul_sum, P₁.sum_one, P₂.sum_one]
    linarith

/-- Shannon entropy of a disjoint-support mixture on `α ⊕ β`:
`H(a P₁ ⊕ b P₂) = negPLogP a + negPLogP b + a H(P₁) + b H(P₂)`. -/
lemma shannonEntropy_sum_mix {α β : Type*} [Fintype α] [Fintype β]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (P₁ : ProbDist α) (P₂ : ProbDist β) :
    shannonEntropy (ProbDist.sumMix ha hb hab P₁ P₂) =
    negPLogP a + negPLogP b + a * shannonEntropy P₁ + b * shannonEntropy P₂ := by
  unfold shannonEntropy ProbDist.sumMix
  dsimp only
  rw [Fintype.sum_sum_type]
  have h1 : (∑ x₁ : α, negPLogP (a * P₁.pmf x₁)) = negPLogP a + a * ∑ x₁ : α, negPLogP (P₁.pmf x₁) := by
    simp_rw [negPLogP_mul_nonneg ha (P₁.nonneg _), Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, P₁.sum_one, one_mul]
  have h2 : (∑ x₂ : β, negPLogP (b * P₂.pmf x₂)) = negPLogP b + b * ∑ x₂ : β, negPLogP (P₂.pmf x₂) := by
    simp_rw [negPLogP_mul_nonneg hb (P₂.nonneg _), Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, P₂.sum_one, one_mul]
  rw [h1, h2]
  ring

/-- Entropy of a disjoint-support pushforward of a mixture `a P₁ ⊕ b P₂` along an injection `g`. -/
private lemma shannonEntropy_disjoint_pushforward
    {S₁ S₂ A₁ A₂ B : Type*} [Fintype S₁] [Fintype S₂] [Fintype A₁] [Fintype A₂] [Fintype B]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (P₁ : ProbDist S₁) (P₂ : ProbDist S₂)
    (f₁ : S₁ → A₁) (f₂ : S₂ → A₂) (g : A₁ ⊕ A₂ → B) (hg : Function.Injective g) :
    shannonEntropy ((ProbDist.sumMix ha hb hab P₁ P₂).map
        (fun s => match s with | Sum.inl t => g (Sum.inl (f₁ t)) | Sum.inr t => g (Sum.inr (f₂ t)))) =
      negPLogP a + negPLogP b + a * shannonEntropy (P₁.map f₁) + b * shannonEntropy (P₂.map f₂) := by
  classical
  let Q : ProbDist (A₁ ⊕ A₂) := ProbDist.sumMix ha hb hab (P₁.map f₁) (P₂.map f₂)
  have hQ_eq : (ProbDist.sumMix ha hb hab P₁ P₂).map
        (fun s => match s with | Sum.inl t => g (Sum.inl (f₁ t)) | Sum.inr t => g (Sum.inr (f₂ t))) =
      Q.map g := by
    refine probDist_eq_of_pmf_eq fun b0 => ?_
    simp only [ProbDist.map, Fintype.sum_sum_type, ProbDist.sumMix, Q]
    congr 1
    · trans (∑ a₁ : A₁, ∑ t : S₁, if g (Sum.inl a₁) = b0 then (if f₁ t = a₁ then a * P₁.pmf t else 0) else 0)
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_eq_single (f₁ t)]
        · simp
        · intro a₁ _ ha₁; simp [ha₁.symm]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · refine Finset.sum_congr rfl fun a₁ _ => ?_
        by_cases h : g (Sum.inl a₁) = b0
        · simp only [h, ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
        · simp [h]
    · trans (∑ a₂ : A₂, ∑ t : S₂, if g (Sum.inr a₂) = b0 then (if f₂ t = a₂ then b * P₂.pmf t else 0) else 0)
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_eq_single (f₂ t)]
        · simp
        · intro a₂ _ ha₂; simp [ha₂.symm]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · refine Finset.sum_congr rfl fun a₂ _ => ?_
        by_cases h : g (Sum.inr a₂) = b0
        · simp only [h, ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
        · simp [h]
  have hH_inj : shannonEntropy (Q.map g) = shannonEntropy Q := by
    have h1 : shannonEntropy (Q.map g) ≤ shannonEntropy Q := Bridge.shannonEntropy_map_le g Q
    let inv : B → A₁ ⊕ A₂ := fun b0 =>
      if h : ∃ x, g x = b0 then h.choose else
        Classical.choice (by
          by_contra hne
          haveI : IsEmpty (A₁ ⊕ A₂) := not_nonempty_iff.mp hne
          have hs := Q.sum_one; simp at hs)
    have hinv : (Q.map g).map inv = Q := by
      rw [Bridge.map_comp_eq]
      refine probDist_eq_of_pmf_eq fun x => ?_
      unfold ProbDist.map; dsimp only
      rw [Finset.sum_eq_single x]
      · have hgi : inv (g x) = x := by
          have hex : ∃ y, g y = g x := ⟨x, rfl⟩
          simp only [inv, dif_pos hex]
          exact hg hex.choose_spec
        simp [hgi]
      · intro y _ hy
        have hgi : inv (g y) = y := by
          have hex : ∃ z, g z = g y := ⟨y, rfl⟩
          simp only [inv, dif_pos hex]
          exact hg hex.choose_spec
        simp [hgi, hy]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    have h2 : shannonEntropy Q ≤ shannonEntropy (Q.map g) :=
      calc shannonEntropy Q = shannonEntropy ((Q.map g).map inv) := by rw [hinv]
        _ ≤ shannonEntropy (Q.map g) := Bridge.shannonEntropy_map_le inv (Q.map g)
    exact le_antisymm h1 h2
  rw [hQ_eq, hH_inj]
  exact shannonEntropy_sum_mix ha hb hab (P₁.map f₁) (P₂.map f₂)

private lemma probDist_map_pair_fst {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (Q : ProbDist α) (f : α → β) (g : α → γ) :
    (Q.map (fun a => (f a, g a))).fst = Q.map f := by
  classical
  refine probDist_eq_of_pmf_eq fun b => ?_
  simp only [ProbDist.fst, ProbDist.map]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : f a = b
  · rw [if_pos h, Finset.sum_eq_single (g a)]
    · simp [h]
    · intro c _ hc; rw [ite_eq_right]; intro heq; exact hc (Prod.mk.inj heq).2.symm
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [if_neg h]; refine Finset.sum_eq_zero fun c _ => by simp only [Prod.mk.injEq, h, false_and, ↓reduceIte]

private lemma probDist_map_pair_snd {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (Q : ProbDist α) (f : α → β) (g : α → γ) :
    (Q.map (fun a => (f a, g a))).snd = Q.map g := by
  classical
  refine probDist_eq_of_pmf_eq fun c => ?_
  simp only [ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : g a = c
  · rw [if_pos h, Finset.sum_eq_single (f a)]
    · simp [h]
    · intro b _ hb; rw [ite_eq_right]; intro heq; exact hb (Prod.mk.inj heq).1.symm
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [if_neg h]; refine Finset.sum_eq_zero fun b _ => by simp only [Prod.mk.injEq, h, and_false, ↓reduceIte]

private lemma bcMartonJoint_map_fst {X Y₀ Z₀ W₀ U V : Type*}
    [Fintype X] [Fintype Y₀] [Fintype Z₀] [Fintype W₀] [Fintype U] [Fintype V]
    (W₀' : BroadcastChannel X Y₀ Z₀) (P : ProbDist (W₀ × U × V × X)) :
    (bcMartonJoint W₀' P).map Prod.fst = P := by
  classical
  refine probDist_eq_of_pmf_eq fun t => ?_
  unfold ProbDist.map bcMartonJoint; dsimp only
  rw [Fintype.sum_prod_type, Finset.sum_eq_single t]
  · simp only [↓reduceIte, ← Finset.mul_sum, W₀'.sum_one, mul_one]
  · intro t' _ ht'; refine Finset.sum_eq_zero fun yz _ => by simp [ht']
  · intro h'; exact absurd (Finset.mem_univ _) h'

/-- Helper: `I(A; B) ≤ I(A; B, C)` (dropping `C` does not increase mutual information). -/
lemma mutualInfo_le_pair_right {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (Q : ProbDist (A × B × C)) :
    mutualInfo (Q.map (fun t => (t.1, t.2.1))) ≤ mutualInfo (Q.map (fun t => (t.1, (t.2.1, t.2.2)))) := by
  have hdiff : mutualInfo (Q.map (fun t => (t.1, (t.2.1, t.2.2)))) -
      mutualInfo (Q.map (fun t => (t.1, t.2.1))) = condMutualInfo (Q.map (fun t => (t.1, t.2.2, t.2.1))) := by
    unfold mutualInfo condMutualInfo
    simp only [Bridge.map_comp_eq, Function.comp_def]
    let e1 : (A × B × C) ≃ (A × C × B) :=
      { toFun := fun t => (t.1, t.2.2, t.2.1)
        invFun := fun t => (t.1, t.2.2, t.2.1)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    have he1 : Q.map (fun t => (t.1, t.2.2, t.2.1)) =
        (Q.map (fun t => (t.1, (t.2.1, t.2.2)))).map e1 := by rw [Bridge.map_comp_eq]; rfl
    have he2 : Q.map (fun t => (t.2.2, t.2.1)) =
        (Q.map (fun t => (t.2.1, t.2.2))).map (Equiv.prodComm B C) := by rw [Bridge.map_comp_eq]; rfl
    rw [probDist_map_pair_fst, probDist_map_pair_snd, probDist_map_pair_fst, probDist_map_pair_snd,
      he1, he2, Bridge.shannonEntropy_map_equiv e1,
      Bridge.shannonEntropy_map_equiv (Equiv.prodComm B C)]
    ring
  linarith [Bridge.condMutualInfo_nonneg (Q.map (fun t => (t.1, t.2.2, t.2.1)))]

/-- Helper: `I(A; B | G) ≤ I(A; B, C | G)`. -/
lemma condMutualInfo_le_pair_right {A B C G : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype G]
    (Q : ProbDist (A × B × C × G)) :
    condMutualInfo (Q.map (fun t => (t.1, t.2.1, t.2.2.2))) ≤
    condMutualInfo (Q.map (fun t => (t.1, (t.2.1, t.2.2.1), t.2.2.2))) := by
  have hdiff : condMutualInfo (Q.map (fun t => (t.1, (t.2.1, t.2.2.1), t.2.2.2))) -
      condMutualInfo (Q.map (fun t => (t.1, t.2.1, t.2.2.2))) =
      condMutualInfo (Q.map (fun t => (t.1, t.2.2.1, (t.2.1, t.2.2.2)))) := by
    unfold condMutualInfo
    simp only [Bridge.map_comp_eq, Function.comp_def]
    let e1 : ((B × C) × G) ≃ (C × (B × G)) :=
      { toFun := fun t => (t.1.2, (t.1.1, t.2))
        invFun := fun t => ((t.2.1, t.1), t.2.2)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    let e2 : (A × (B × C) × G) ≃ (A × C × (B × G)) :=
      { toFun := fun t => (t.1, t.2.1.2, (t.2.1.1, t.2.2))
        invFun := fun t => (t.1, (t.2.2.1, t.2.1), t.2.2.2)
        left_inv := fun ⟨_, ⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, ⟨_, _⟩⟩ => rfl }
    have he1 : Q.map (fun t => (t.2.2.1, (t.2.1, t.2.2.2))) =
        (Q.map (fun t => ((t.2.1, t.2.2.1), t.2.2.2))).map e1 := by rw [Bridge.map_comp_eq]; rfl
    have he2 : Q.map (fun t => (t.1, t.2.2.1, (t.2.1, t.2.2.2))) =
        (Q.map (fun t => (t.1, (t.2.1, t.2.2.1), t.2.2.2))).map e2 := by rw [Bridge.map_comp_eq]; rfl
    have he3 : shannonEntropy (Q.map (fun t => (t.1, (t.2.1, t.2.2.2)))) =
        shannonEntropy (Q.map (fun t => (t.1, t.2.1, t.2.2.2))) := rfl
    rw [he1, he2, he3, Bridge.shannonEntropy_map_equiv e1, Bridge.shannonEntropy_map_equiv e2]
    ring
  linarith [Bridge.condMutualInfo_nonneg (Q.map (fun t => (t.1, t.2.2.1, (t.2.1, t.2.2.2))))]

/-- **Theorem 6(a), pointwise upper bound `L_C^α(P) ≤ I(X; Y, Z)`:**
For any finite DMBC `C`, `α ∈ [0, 1]`, and `P : ProbDist (W₀ × U × V × X)`,
`martonWeightedFunc C α P ≤ C.mutualInfo (P.map (fun t => t.2.2.2))`. -/
theorem martonWeightedFunc_le_joint_mutualInfo {X Y Z W₀ U V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype W₀] [Fintype U] [Fintype V]
    (C : BroadcastChannel X Y Z) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (P : ProbDist (W₀ × U × V × X)) :
    martonWeightedFunc C α P ≤ C.mutualInfo (P.map (fun t => t.2.2.2)) := by
  set J := bcMartonJoint C P
  -- Step 1: Data processing I(W₀, U, V; Y, Z) ≤ I(X; Y, Z)
  have hdpi : mutualInfo (J.map (fun z => ((z.1.1, z.1.2.1, z.1.2.2.1), z.2))) ≤
      C.mutualInfo (P.map (fun t => t.2.2.2)) := by
    have hX_joint : J.map (fun z => (z.1.2.2.2, z.2)) = C.joint (P.map (fun t => t.2.2.2)) := by
      classical
      refine probDist_eq_of_pmf_eq fun xyz => ?_
      rcases xyz with ⟨x, y, z⟩
      simp only [ProbDist.map, J, bcMartonJoint, DMC.joint, Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x' _ => ?_
      by_cases hx : x' = x
      · subst hx
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single y]
        · rw [Finset.sum_eq_single z]
          · simp
          · intro z' _ hz'; simp only [Prod.mk.injEq, hz', and_false, ↓reduceIte]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        · intro y' _ hy'; refine Finset.sum_eq_zero fun z' _ => by simp only [Prod.mk.injEq, hy', false_and, and_false, ↓reduceIte]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · simp only [hx, ↓reduceIte, zero_mul]
        refine Finset.sum_eq_zero fun y' _ => Finset.sum_eq_zero fun z' _ => by simp only [Prod.mk.injEq, hx, false_and, ↓reduceIte]
    have hdiff : mutualInfo (J.map (fun z => (z.1.2.2.2, z.2))) -
        mutualInfo (J.map (fun z => ((z.1.1, z.1.2.1, z.1.2.2.1), z.2))) =
        condMutualInfo (J.map (fun z => (z.1.2.2.2, z.2, (z.1.1, z.1.2.1, z.1.2.2.1)))) -
        condMutualInfo (J.map (fun z => ((z.1.1, z.1.2.1, z.1.2.2.1), z.2, z.1.2.2.2))) := by
      unfold mutualInfo condMutualInfo
      simp only [Bridge.map_comp_eq, Function.comp_def]
      let e1 : (X × (Y × Z) × (W₀ × U × V)) ≃ ((W₀ × U × V) × (Y × Z) × X) :=
        { toFun := fun t => (t.2.2, t.2.1, t.1)
          invFun := fun t => (t.2.2, t.2.1, t.1)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      have he1 : J.map (fun z => ((z.1.1, z.1.2.1, z.1.2.2.1), z.2, z.1.2.2.2)) =
          (J.map (fun z => (z.1.2.2.2, z.2, (z.1.1, z.1.2.1, z.1.2.2.1)))).map e1 := by
        rw [Bridge.map_comp_eq]; rfl
      have he2 : J.map (fun z => (z.2, (z.1.1, z.1.2.1, z.1.2.2.1))) =
          (J.map (fun z => ((z.1.1, z.1.2.1, z.1.2.2.1), z.2))).map (Equiv.prodComm _ _) := by
        rw [Bridge.map_comp_eq]; rfl
      have he3 : J.map (fun z => (z.2, z.1.2.2.2)) =
          (J.map (fun z => (z.1.2.2.2, z.2))).map (Equiv.prodComm _ _) := by
        rw [Bridge.map_comp_eq]; rfl
      have he4 : J.map (fun z => ((z.1.1, z.1.2.1, z.1.2.2.1), z.1.2.2.2)) =
          (J.map (fun z => (z.1.2.2.2, (z.1.1, z.1.2.1, z.1.2.2.1)))).map (Equiv.prodComm _ _) := by
        rw [Bridge.map_comp_eq]; rfl
      rw [probDist_map_pair_fst, probDist_map_pair_snd, probDist_map_pair_fst, probDist_map_pair_snd,
        he1, he2, he3, he4,
        Bridge.shannonEntropy_map_equiv e1,
        Bridge.shannonEntropy_map_equiv (Equiv.prodComm _ _),
        Bridge.shannonEntropy_map_equiv (Equiv.prodComm _ _),
        Bridge.shannonEntropy_map_equiv (Equiv.prodComm _ _)]
      ring
    have hmarkov : condMutualInfo (J.map (fun z => ((z.1.1, z.1.2.1, z.1.2.2.1), z.2, z.1.2.2.2))) = 0 := by
      rw [Bridge.condMutualInfo_eq_zero_iff]
      classical
      set Q := J.map (fun z => ((z.1.1, z.1.2.1, z.1.2.2.1), z.2, z.1.2.2.2))
      refine probDist_eq_of_pmf_eq fun t => ?_
      rcases t with ⟨⟨w, u, v⟩, yz, x⟩
      have hQ : ∀ (w : W₀) (u : U) (v : V) (yz : Y × Z) (x : X),
          Q.pmf ((w, u, v), yz, x) = P.pmf (w, u, v, x) * C.trans x yz := by
        intro w u v yz x
        rcases yz with ⟨y, z⟩
        simp only [Q, ProbDist.map, J, bcMartonJoint, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single w]
        · rw [Finset.sum_eq_single u]
          · rw [Finset.sum_eq_single v]
            · rw [Finset.sum_eq_single x]
              · rw [Finset.sum_eq_single y]
                · rw [Finset.sum_eq_single z]
                  · simp
                  · intro z' _ hz'; simp only [Prod.mk.injEq, hz', and_false, false_and, ↓reduceIte]
                  · intro h'; exact absurd (Finset.mem_univ _) h'
                · intro y' _ hy'; refine Finset.sum_eq_zero fun z' _ => by simp only [Prod.mk.injEq, hy', false_and, and_false, ↓reduceIte]
                · intro h'; exact absurd (Finset.mem_univ _) h'
              · intro x' _ hx'; refine Finset.sum_eq_zero fun y' _ => Finset.sum_eq_zero fun z' _ => by simp only [Prod.mk.injEq, hx', and_false, ↓reduceIte]
              · intro h'; exact absurd (Finset.mem_univ _) h'
            · intro v' _ hv'; refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun y' _ =>
                Finset.sum_eq_zero fun z' _ => by simp only [Prod.mk.injEq, hv', false_and, and_false, ↓reduceIte]
            · intro h'; exact absurd (Finset.mem_univ _) h'
          · intro u' _ hu'; refine Finset.sum_eq_zero fun v' _ => Finset.sum_eq_zero fun x' _ =>
              Finset.sum_eq_zero fun y' _ => Finset.sum_eq_zero fun z' _ => by simp only [Prod.mk.injEq, hu', false_and, and_false, ↓reduceIte]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        · intro w' _ hw'; refine Finset.sum_eq_zero fun u' _ => Finset.sum_eq_zero fun v' _ =>
            Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun y' _ =>
            Finset.sum_eq_zero fun z' _ => by simp only [Prod.mk.injEq, hw', false_and, and_false, ↓reduceIte]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      have hQ1 : (Q.map (fun t => (t.1, t.2.2))).pmf ((w, u, v), x) = P.pmf (w, u, v, x) := by
        simp only [ProbDist.map, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single w]
        · rw [Finset.sum_eq_single u]
          · rw [Finset.sum_eq_single v]
            · trans (∑ y' : Y, ∑ z' : Z, Q.pmf ((w, u, v), (y', z'), x))
              · refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun z' _ => ?_
                rw [Finset.sum_eq_single x]
                · simp
                · intro x' _ hx'; simp [hx']
                · intro h'; exact absurd (Finset.mem_univ _) h'
              · simp_rw [hQ, ← Finset.mul_sum, ← Fintype.sum_prod_type, C.sum_one, mul_one]
            · intro v' _ hv'; refine Finset.sum_eq_zero fun y' _ => Finset.sum_eq_zero fun z' _ =>
                Finset.sum_eq_zero fun x' _ => by simp [hv']
            · intro h'; exact absurd (Finset.mem_univ _) h'
          · intro u' _ hu'; refine Finset.sum_eq_zero fun v' _ => Finset.sum_eq_zero fun y' _ =>
              Finset.sum_eq_zero fun z' _ => Finset.sum_eq_zero fun x' _ => by simp [hu']
          · intro h'; exact absurd (Finset.mem_univ _) h'
        · intro w' _ hw'; refine Finset.sum_eq_zero fun u' _ => Finset.sum_eq_zero fun v' _ =>
            Finset.sum_eq_zero fun y' _ => Finset.sum_eq_zero fun z' _ =>
            Finset.sum_eq_zero fun x' _ => by simp [hw']
        · intro h'; exact absurd (Finset.mem_univ _) h'
      have hQ3 : (Q.map (fun t => t.2.2)).pmf x =
          ∑ w' : W₀, ∑ u' : U, ∑ v' : V, P.pmf (w', u', v', x) := by
        simp only [ProbDist.map, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun w' _ => Finset.sum_congr rfl fun u' _ =>
          Finset.sum_congr rfl fun v' _ => ?_
        trans (∑ y' : Y, ∑ z' : Z, Q.pmf ((w', u', v'), (y', z'), x))
        · refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun z' _ => ?_
          rw [Finset.sum_eq_single x]
          · simp
          · intro x' _ hx'; simp [hx']
          · intro h'; exact absurd (Finset.mem_univ _) h'
        · simp_rw [hQ, ← Finset.mul_sum, ← Fintype.sum_prod_type, C.sum_one, mul_one]
      have hQ2 : (Q.map (fun t => (t.2.1, t.2.2))).pmf (yz, x) =
          (Q.map (fun t => t.2.2)).pmf x * C.trans x yz := by
        rcases yz with ⟨y, z⟩
        rw [hQ3, Finset.sum_mul]
        simp only [ProbDist.map, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun w' _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u' _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun v' _ => ?_
        rw [Finset.sum_eq_single y]
        · rw [Finset.sum_eq_single z]
          · rw [Finset.sum_eq_single x]
            · simp [hQ]
            · intro x' _ hx'; simp only [Prod.mk.injEq, hx', and_false, ↓reduceIte]
            · intro h'; exact absurd (Finset.mem_univ _) h'
          · intro z' _ hz'; refine Finset.sum_eq_zero fun x' _ => by simp only [Prod.mk.injEq, hz', and_false, false_and, ↓reduceIte]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        · intro y' _ hy'; refine Finset.sum_eq_zero fun z' _ => Finset.sum_eq_zero fun x' _ => by simp only [Prod.mk.injEq, hy', false_and, and_false, ↓reduceIte]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      simp only [Bridge.condIndepDist]
      by_cases hx0 : (Q.map (fun t => t.2.2)).pmf x = 0
      · rw [if_pos hx0, hQ]
        rw [hQ3] at hx0
        have hle : P.pmf (w, u, v, x) ≤ ∑ w' : W₀, ∑ u' : U, ∑ v' : V, P.pmf (w', u', v', x) := by
          have h1 : P.pmf (w, u, v, x) ≤ ∑ v' : V, P.pmf (w, u, v', x) :=
            Finset.single_le_sum (fun v' _ => P.nonneg _) (Finset.mem_univ v)
          have h2 : (∑ v' : V, P.pmf (w, u, v', x)) ≤ ∑ u' : U, ∑ v' : V, P.pmf (w, u', v', x) :=
            Finset.single_le_sum (fun u' _ => Finset.sum_nonneg fun v' _ => P.nonneg _) (Finset.mem_univ u)
          have h3 : (∑ u' : U, ∑ v' : V, P.pmf (w, u', v', x)) ≤
              ∑ w' : W₀, ∑ u' : U, ∑ v' : V, P.pmf (w', u', v', x) :=
            Finset.single_le_sum (fun w' _ => Finset.sum_nonneg fun u' _ =>
              Finset.sum_nonneg fun v' _ => P.nonneg _) (Finset.mem_univ w)
          linarith
        have hp0 : P.pmf (w, u, v, x) = 0 := le_antisymm (by linarith) (P.nonneg _)
        rw [hp0, zero_mul]
      · rw [if_neg hx0, hQ1, hQ2, hQ]
        field_simp [hx0]
    unfold DMC.mutualInfo
    rw [← hX_joint]
    linarith [Bridge.condMutualInfo_nonneg (J.map (fun z => (z.1.2.2.2, z.2, (z.1.1, z.1.2.1, z.1.2.2.1))))]
  -- Step 2: Chain rule I(W₀; Y,Z) + I(U; Y,Z | W₀) + I(V; Y,Z | U, W₀) = I(W₀, U, V; Y, Z)
  have hchain_UV :
      mutualInfo (J.map (fun z => (z.1.1, z.2))) +
      condMutualInfo (J.map (fun z => (z.1.2.1, z.2, z.1.1))) +
      condMutualInfo (J.map (fun z => (z.1.2.2.1, z.2, (z.1.2.1, z.1.1)))) =
      mutualInfo (J.map (fun z => ((z.1.1, z.1.2.1, z.1.2.2.1), z.2))) := by
    unfold mutualInfo condMutualInfo
    simp only [Bridge.map_comp_eq, Function.comp_def]
    let e_wuv : (V × (U × W₀)) ≃ (W₀ × U × V) :=
      { toFun := fun t => (t.2.2, t.2.1, t.1)
        invFun := fun t => (t.2.2, (t.2.1, t.1))
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    let e_wuvyz : (V × (Y × Z) × (U × W₀)) ≃ ((W₀ × U × V) × (Y × Z)) :=
      { toFun := fun t => ((t.2.2.2, t.2.2.1, t.1), t.2.1)
        invFun := fun t => (t.1.2.2, t.2, (t.1.2.1, t.1.1))
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl }
    let e_uyzw : (U × (Y × Z) × W₀) ≃ ((Y × Z) × (U × W₀)) :=
      { toFun := fun t => (t.2.1, (t.1, t.2.2))
        invFun := fun t => (t.2.1, t.1, t.2.2)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    have he1 : J.map (fun z => (z.2, z.1.1)) = (J.map (fun z => (z.1.1, z.2))).map (Equiv.prodComm _ _) := by
      rw [Bridge.map_comp_eq]; rfl
    have he2 : J.map (fun z => (z.1.1, z.1.2.1, z.1.2.2.1)) =
        (J.map (fun z => (z.1.2.2.1, (z.1.2.1, z.1.1)))).map e_wuv := by rw [Bridge.map_comp_eq]; rfl
    have he3 : J.map (fun z => ((z.1.1, z.1.2.1, z.1.2.2.1), z.2)) =
        (J.map (fun z => (z.1.2.2.1, z.2, (z.1.2.1, z.1.1)))).map e_wuvyz := by rw [Bridge.map_comp_eq]; rfl
    have he4 : J.map (fun z => (z.2, (z.1.2.1, z.1.1))) =
        (J.map (fun z => (z.1.2.1, z.2, z.1.1))).map e_uyzw := by rw [Bridge.map_comp_eq]; rfl
    rw [probDist_map_pair_fst, probDist_map_pair_snd, probDist_map_pair_fst, probDist_map_pair_snd,
      he1, he2, he3, he4,
      Bridge.shannonEntropy_map_equiv (Equiv.prodComm _ _),
      Bridge.shannonEntropy_map_equiv e_wuv,
      Bridge.shannonEntropy_map_equiv e_wuvyz,
      Bridge.shannonEntropy_map_equiv e_uyzw]
    ring
  -- Step 3: Compare I(W₀; Y) + I(U; Y | W₀) + I(V; Z | W₀) - I(U; V | W₀) to the chain rule
  have hbranch1 :
      mutualInfo (J.map (fun z => (z.1.1, z.2.1))) +
      condMutualInfo (J.map (fun z => (z.1.2.1, z.2.1, z.1.1))) +
      condMutualInfo (J.map (fun z => (z.1.2.2.1, z.2.2, z.1.1))) -
      condMutualInfo (P.map (fun t => (t.2.1, t.2.2.1, t.1))) ≤
      mutualInfo (J.map (fun z => ((z.1.1, z.1.2.1, z.1.2.2.1), z.2))) := by
    have h1 : mutualInfo (J.map (fun z => (z.1.1, z.2.1))) ≤
        mutualInfo (J.map (fun z => (z.1.1, z.2))) := by
      have h := mutualInfo_le_pair_right (J.map (fun z => (z.1.1, z.2.1, z.2.2)))
      rw [Bridge.map_comp_eq, Bridge.map_comp_eq] at h
      exact h
    have h2 : condMutualInfo (J.map (fun z => (z.1.2.1, z.2.1, z.1.1))) ≤
        condMutualInfo (J.map (fun z => (z.1.2.1, z.2, z.1.1))) := by
      have h := condMutualInfo_le_pair_right (J.map (fun z => (z.1.2.1, z.2.1, z.2.2, z.1.1)))
      rw [Bridge.map_comp_eq, Bridge.map_comp_eq] at h
      exact h
    have hP_eq : P = J.map Prod.fst := (bcMartonJoint_map_fst C P).symm
    have h3 : condMutualInfo (J.map (fun z => (z.1.2.2.1, z.2.2, z.1.1))) -
        condMutualInfo (P.map (fun t => (t.2.1, t.2.2.1, t.1))) ≤
        condMutualInfo (J.map (fun z => (z.1.2.2.1, z.2.2, (z.1.2.1, z.1.1)))) := by
      have hid : condMutualInfo (J.map (fun z => (z.1.2.2.1, z.2.2, z.1.1))) -
          condMutualInfo (J.map (fun z => (z.1.2.1, z.1.2.2.1, z.1.1))) =
          condMutualInfo (J.map (fun z => (z.1.2.2.1, z.2.2, (z.1.2.1, z.1.1)))) -
          condMutualInfo (J.map (fun z => (z.1.2.1, z.1.2.2.1, (z.2.2, z.1.1)))) := by
        unfold condMutualInfo
        simp only [Bridge.map_comp_eq, Function.comp_def]
        let e1 : (U × V × (Z × W₀)) ≃ (V × Z × (U × W₀)) :=
          { toFun := fun t => (t.2.1, t.2.2.1, (t.1, t.2.2.2))
            invFun := fun t => (t.2.2.1, t.1, (t.2.1, t.2.2.2))
            left_inv := fun ⟨_, _, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _, _⟩ => rfl }
        let e2 : (V × (Z × W₀)) ≃ (V × Z × W₀) := Equiv.refl _
        let e3 : (U × (Z × W₀)) ≃ (Z × (U × W₀)) :=
          { toFun := fun t => (t.2.1, (t.1, t.2.2))
            invFun := fun t => (t.2.1, (t.1, t.2.2))
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _⟩ => rfl }
        let e4 : (V × (U × W₀)) ≃ (U × V × W₀) :=
          { toFun := fun t => (t.2.1, t.1, t.2.2)
            invFun := fun t => (t.2.1, (t.1, t.2.2))
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _⟩ => rfl }
        have he1 : J.map (fun z => (z.1.2.2.1, z.2.2, (z.1.2.1, z.1.1))) =
            (J.map (fun z => (z.1.2.1, z.1.2.2.1, (z.2.2, z.1.1)))).map e1 := by
          rw [Bridge.map_comp_eq]; rfl
        have he2 : shannonEntropy (J.map (fun z => (z.1.2.2.1, (z.2.2, z.1.1)))) =
            shannonEntropy (J.map (fun z => (z.1.2.2.1, z.2.2, z.1.1))) := rfl
        have he3 : J.map (fun z => (z.2.2, (z.1.2.1, z.1.1))) =
            (J.map (fun z => (z.1.2.1, (z.2.2, z.1.1)))).map e3 := by rw [Bridge.map_comp_eq]; rfl
        have he4 : J.map (fun z => (z.1.2.1, z.1.2.2.1, z.1.1)) =
            (J.map (fun z => (z.1.2.2.1, (z.1.2.1, z.1.1)))).map e4 := by rw [Bridge.map_comp_eq]; rfl
        rw [he1, he2, he3, he4,
          Bridge.shannonEntropy_map_equiv e1,
          Bridge.shannonEntropy_map_equiv e3,
          Bridge.shannonEntropy_map_equiv e4]
        ring
      have hPmap : P.map (fun t => (t.2.1, t.2.2.1, t.1)) =
          J.map (fun z => (z.1.2.1, z.1.2.2.1, z.1.1)) := by
        rw [hP_eq, Bridge.map_comp_eq]; rfl
      rw [hPmap, hid]
      linarith [Bridge.condMutualInfo_nonneg (J.map (fun z => (z.1.2.1, z.1.2.2.1, (z.2.2, z.1.1))))]
    have h4 : condMutualInfo (J.map (fun z => (z.1.2.2.1, z.2.2, (z.1.2.1, z.1.1)))) ≤
        condMutualInfo (J.map (fun z => (z.1.2.2.1, z.2, (z.1.2.1, z.1.1)))) := by
      have hsub := condMutualInfo_le_pair_right (J.map (fun z => (z.1.2.2.1, z.2.2, z.2.1, (z.1.2.1, z.1.1))))
      have hsw : condMutualInfo ((J.map (fun z => (z.1.2.2.1, z.2.2, z.2.1, (z.1.2.1, z.1.1)))).map
          (fun t => (t.1, (t.2.1, t.2.2.1), t.2.2.2))) =
          condMutualInfo (J.map (fun z => (z.1.2.2.1, z.2, (z.1.2.1, z.1.1)))) := by
        rw [Bridge.map_comp_eq]
        have : J.map ((fun t : V × Z × Y × (U × W₀) => (t.1, (t.2.1, t.2.2.1), t.2.2.2)) ∘
            fun z => (z.1.2.2.1, z.2.2, z.2.1, (z.1.2.1, z.1.1))) =
            (J.map (fun z => (z.1.2.2.1, z.2, (z.1.2.1, z.1.1)))).map
              (fun t => (Equiv.refl V t.1, Equiv.prodComm Y Z t.2.1, Equiv.refl (U × W₀) t.2.2)) := by
          rw [Bridge.map_comp_eq]; rfl
        rw [this]
        exact condMutualInfo_map_equiv _ (Equiv.refl _) (Equiv.prodComm _ _) (Equiv.refl _)
      rw [hsw] at hsub
      rw [Bridge.map_comp_eq] at hsub
      exact hsub
    linarith
  -- Step 4: Symmetric branch for I(W₀; Z) ≥ I(W₀; Y)
  have hbranch2 :
      mutualInfo (J.map (fun z => (z.1.1, z.2.2))) +
      condMutualInfo (J.map (fun z => (z.1.2.1, z.2.1, z.1.1))) +
      condMutualInfo (J.map (fun z => (z.1.2.2.1, z.2.2, z.1.1))) -
      condMutualInfo (P.map (fun t => (t.2.1, t.2.2.1, t.1))) ≤
      mutualInfo (J.map (fun z => ((z.1.1, z.1.2.1, z.1.2.2.1), z.2))) := by
    -- Apply hbranch1 to the swapped channel C_swap (swapping Y ↔ Z and U ↔ V)!
    let Csw : BroadcastChannel X Z Y :=
      { trans := fun x zy => C.trans x (zy.2, zy.1)
        nonneg := fun x zy => C.nonneg x (zy.2, zy.1)
        sum_one := fun x => by
          rw [Fintype.sum_equiv (Equiv.prodComm Z Y) (fun zy => C.trans x (zy.2, zy.1))
            (fun yz => C.trans x yz) (fun _ => rfl)]
          exact C.sum_one x }
    let Psw : ProbDist (W₀ × V × U × X) := P.map (fun t => (t.1, t.2.2.1, t.2.1, t.2.2.2))
    let Jsw := bcMartonJoint Csw Psw
    let swAll : ((W₀ × U × V × X) × (Y × Z)) ≃ ((W₀ × V × U × X) × (Z × Y)) :=
      { toFun := fun z => ((z.1.1, z.1.2.2.1, z.1.2.1, z.1.2.2.2), (z.2.2, z.2.1))
        invFun := fun z => ((z.1.1, z.1.2.2.1, z.1.2.1, z.1.2.2.2), (z.2.2, z.2.1))
        left_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _⟩⟩ => rfl }
    have hJsw : Jsw = J.map swAll := by
      classical
      refine probDist_eq_of_pmf_eq fun z' => ?_
      rcases z' with ⟨⟨w, v, u, x⟩, ⟨z0, y0⟩⟩
      let sw1 : (W₀ × U × V × X) ≃ (W₀ × V × U × X) :=
        { toFun := fun t => (t.1, t.2.2.1, t.2.1, t.2.2.2)
          invFun := fun t => (t.1, t.2.2.1, t.2.1, t.2.2.2)
          left_inv := fun ⟨_, _, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _, _⟩ => rfl }
      have h1 : Psw.pmf (w, v, u, x) = P.pmf (w, u, v, x) := by
        unfold Psw ProbDist.map; dsimp only
        rw [Finset.sum_eq_single (w, u, v, x)]
        · simp
        · intro t _ ht; rw [ite_eq_right]; intro heq
          exact ht (sw1.injective (by simpa [sw1] using heq))
        · intro h'; exact absurd (Finset.mem_univ _) h'
      have h2 : (J.map swAll).pmf ((w, v, u, x), (z0, y0)) = J.pmf ((w, u, v, x), (y0, z0)) := by
        unfold ProbDist.map; dsimp only
        rw [Finset.sum_eq_single ((w, u, v, x), (y0, z0))]
        · simp [swAll]
        · intro t _ ht; rw [ite_eq_right]; intro heq
          exact ht (swAll.injective (by simpa [swAll] using heq))
        · intro h'; exact absurd (Finset.mem_univ _) h'
      rw [h2]; simp only [Jsw, bcMartonJoint, Csw, h1, J]
    -- Use the exact same chain rule + 4 bounds on Jsw, or simply prove directly on J:
    -- Actually, we can just apply hbranch1's exact 4-line proof with U ↔ V and Y ↔ Z!
    have hchain_VU :
        mutualInfo (J.map (fun z => (z.1.1, z.2))) +
        condMutualInfo (J.map (fun z => (z.1.2.2.1, z.2, z.1.1))) +
        condMutualInfo (J.map (fun z => (z.1.2.1, z.2, (z.1.2.2.1, z.1.1)))) =
        mutualInfo (J.map (fun z => ((z.1.1, z.1.2.1, z.1.2.2.1), z.2))) := by
      have hsw_c : mutualInfo (Jsw.map (fun z => (z.1.1, z.2))) +
          condMutualInfo (Jsw.map (fun z => (z.1.2.1, z.2, z.1.1))) +
          condMutualInfo (Jsw.map (fun z => (z.1.2.2.1, z.2, (z.1.2.1, z.1.1)))) =
          mutualInfo (Jsw.map (fun z => ((z.1.1, z.1.2.1, z.1.2.2.1), z.2))) := by
        unfold mutualInfo condMutualInfo
        simp only [Bridge.map_comp_eq, Function.comp_def]
        let e_wvu : (U × (V × W₀)) ≃ (W₀ × V × U) :=
          { toFun := fun t => (t.2.2, t.2.1, t.1)
            invFun := fun t => (t.2.2, (t.2.1, t.1))
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _⟩ => rfl }
        let e_wvuzy : (U × (Z × Y) × (V × W₀)) ≃ ((W₀ × V × U) × (Z × Y)) :=
          { toFun := fun t => ((t.2.2.2, t.2.2.1, t.1), t.2.1)
            invFun := fun t => (t.1.2.2, t.2, (t.1.2.1, t.1.1))
            left_inv := fun ⟨_, _, _, _⟩ => rfl
            right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl }
        let e_vzyw : (V × (Z × Y) × W₀) ≃ ((Z × Y) × (V × W₀)) :=
          { toFun := fun t => (t.2.1, (t.1, t.2.2))
            invFun := fun t => (t.2.1, t.1, t.2.2)
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _⟩ => rfl }
        have he1 : Jsw.map (fun z => (z.2, z.1.1)) =
            (Jsw.map (fun z => (z.1.1, z.2))).map (Equiv.prodComm _ _) := by rw [Bridge.map_comp_eq]; rfl
        have he2 : Jsw.map (fun z => (z.1.1, z.1.2.1, z.1.2.2.1)) =
            (Jsw.map (fun z => (z.1.2.2.1, (z.1.2.1, z.1.1)))).map e_wvu := by rw [Bridge.map_comp_eq]; rfl
        have he3 : Jsw.map (fun z => ((z.1.1, z.1.2.1, z.1.2.2.1), z.2)) =
            (Jsw.map (fun z => (z.1.2.2.1, z.2, (z.1.2.1, z.1.1)))).map e_wvuzy := by rw [Bridge.map_comp_eq]; rfl
        have he4 : Jsw.map (fun z => (z.2, (z.1.2.1, z.1.1))) =
            (Jsw.map (fun z => (z.1.2.1, z.2, z.1.1))).map e_vzyw := by rw [Bridge.map_comp_eq]; rfl
        rw [probDist_map_pair_fst, probDist_map_pair_snd, probDist_map_pair_fst, probDist_map_pair_snd,
          he1, he2, he3, he4,
          Bridge.shannonEntropy_map_equiv (Equiv.prodComm _ _),
          Bridge.shannonEntropy_map_equiv e_wvu,
          Bridge.shannonEntropy_map_equiv e_wvuzy,
          Bridge.shannonEntropy_map_equiv e_vzyw]
        ring
      have h1 : mutualInfo (Jsw.map (fun z => (z.1.1, z.2))) =
          mutualInfo (J.map (fun z => (z.1.1, z.2))) := by
        rw [hJsw, Bridge.map_comp_eq]
        have : J.map ((fun z : (W₀ × V × U × X) × (Z × Y) => (z.1.1, z.2)) ∘ swAll) =
            (J.map (fun z => (z.1.1, z.2))).map (fun p => (Equiv.refl W₀ p.1, Equiv.prodComm Y Z p.2)) := by
          rw [Bridge.map_comp_eq]; rfl
        rw [this]; exact mutualInfo_map_equiv _ (Equiv.refl _) (Equiv.prodComm _ _)
      have h2 : condMutualInfo (Jsw.map (fun z => (z.1.2.1, z.2, z.1.1))) =
          condMutualInfo (J.map (fun z => (z.1.2.2.1, z.2, z.1.1))) := by
        rw [hJsw, Bridge.map_comp_eq]
        have : J.map ((fun z : (W₀ × V × U × X) × (Z × Y) => (z.1.2.1, z.2, z.1.1)) ∘ swAll) =
            (J.map (fun z => (z.1.2.2.1, z.2, z.1.1))).map
              (fun t => (Equiv.refl V t.1, Equiv.prodComm Y Z t.2.1, Equiv.refl W₀ t.2.2)) := by
          rw [Bridge.map_comp_eq]; rfl
        rw [this]; exact condMutualInfo_map_equiv _ (Equiv.refl _) (Equiv.prodComm _ _) (Equiv.refl _)
      have h3 : condMutualInfo (Jsw.map (fun z => (z.1.2.2.1, z.2, (z.1.2.1, z.1.1)))) =
          condMutualInfo (J.map (fun z => (z.1.2.1, z.2, (z.1.2.2.1, z.1.1)))) := by
        rw [hJsw, Bridge.map_comp_eq]
        have : J.map ((fun z : (W₀ × V × U × X) × (Z × Y) => (z.1.2.2.1, z.2, (z.1.2.1, z.1.1))) ∘ swAll) =
            (J.map (fun z => (z.1.2.1, z.2, (z.1.2.2.1, z.1.1)))).map
              (fun t => (Equiv.refl U t.1, Equiv.prodComm Y Z t.2.1, Equiv.refl (V × W₀) t.2.2)) := by
          rw [Bridge.map_comp_eq]; rfl
        rw [this]; exact condMutualInfo_map_equiv _ (Equiv.refl _) (Equiv.prodComm _ _) (Equiv.refl _)
      have h4 : mutualInfo (Jsw.map (fun z => ((z.1.1, z.1.2.1, z.1.2.2.1), z.2))) =
          mutualInfo (J.map (fun z => ((z.1.1, z.1.2.1, z.1.2.2.1), z.2))) := by
        rw [hJsw, Bridge.map_comp_eq]
        let eW : (W₀ × U × V) ≃ (W₀ × V × U) :=
          { toFun := fun t => (t.1, t.2.2, t.2.1)
            invFun := fun t => (t.1, t.2.2, t.2.1)
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _⟩ => rfl }
        have : J.map ((fun z : (W₀ × V × U × X) × (Z × Y) => ((z.1.1, z.1.2.1, z.1.2.2.1), z.2)) ∘ swAll) =
            (J.map (fun z => ((z.1.1, z.1.2.1, z.1.2.2.1), z.2))).map
              (fun p => (eW p.1, Equiv.prodComm Y Z p.2)) := by
          rw [Bridge.map_comp_eq]; rfl
        rw [this]; exact mutualInfo_map_equiv _ eW (Equiv.prodComm _ _)
      linarith
    have h1 : mutualInfo (J.map (fun z => (z.1.1, z.2.2))) ≤
        mutualInfo (J.map (fun z => (z.1.1, z.2))) := by
      have hsub := mutualInfo_le_pair_right (J.map (fun z => (z.1.1, z.2.2, z.2.1)))
      have hsw : mutualInfo ((J.map (fun z => (z.1.1, z.2.2, z.2.1))).map (fun t => (t.1, (t.2.1, t.2.2)))) =
          mutualInfo (J.map (fun z => (z.1.1, z.2))) := by
        rw [Bridge.map_comp_eq]
        have : J.map ((fun t : W₀ × Z × Y => (t.1, (t.2.1, t.2.2))) ∘ fun z => (z.1.1, z.2.2, z.2.1)) =
            (J.map (fun z => (z.1.1, z.2))).map (fun p => (Equiv.refl W₀ p.1, Equiv.prodComm Y Z p.2)) := by
          rw [Bridge.map_comp_eq]; rfl
        rw [this]; exact mutualInfo_map_equiv _ (Equiv.refl _) (Equiv.prodComm _ _)
      rw [hsw] at hsub
      rw [Bridge.map_comp_eq] at hsub
      exact hsub
    have h2 : condMutualInfo (J.map (fun z => (z.1.2.2.1, z.2.2, z.1.1))) ≤
        condMutualInfo (J.map (fun z => (z.1.2.2.1, z.2, z.1.1))) := by
      have hsub := condMutualInfo_le_pair_right (J.map (fun z => (z.1.2.2.1, z.2.2, z.2.1, z.1.1)))
      have hsw : condMutualInfo ((J.map (fun z => (z.1.2.2.1, z.2.2, z.2.1, z.1.1))).map
          (fun t => (t.1, (t.2.1, t.2.2.1), t.2.2.2))) =
          condMutualInfo (J.map (fun z => (z.1.2.2.1, z.2, z.1.1))) := by
        rw [Bridge.map_comp_eq]
        have : J.map ((fun t : V × Z × Y × W₀ => (t.1, (t.2.1, t.2.2.1), t.2.2.2)) ∘
            fun z => (z.1.2.2.1, z.2.2, z.2.1, z.1.1)) =
            (J.map (fun z => (z.1.2.2.1, z.2, z.1.1))).map
              (fun t => (Equiv.refl V t.1, Equiv.prodComm Y Z t.2.1, Equiv.refl W₀ t.2.2)) := by
          rw [Bridge.map_comp_eq]; rfl
        rw [this]; exact condMutualInfo_map_equiv _ (Equiv.refl _) (Equiv.prodComm _ _) (Equiv.refl _)
      rw [hsw] at hsub
      rw [Bridge.map_comp_eq] at hsub
      exact hsub
    have hP_eq : P = J.map Prod.fst := (bcMartonJoint_map_fst C P).symm
    have h3 : condMutualInfo (J.map (fun z => (z.1.2.1, z.2.1, z.1.1))) -
        condMutualInfo (P.map (fun t => (t.2.1, t.2.2.1, t.1))) ≤
        condMutualInfo (J.map (fun z => (z.1.2.1, z.2.1, (z.1.2.2.1, z.1.1)))) := by
      have hid : condMutualInfo (J.map (fun z => (z.1.2.1, z.2.1, z.1.1))) -
          condMutualInfo (J.map (fun z => (z.1.2.1, z.1.2.2.1, z.1.1))) =
          condMutualInfo (J.map (fun z => (z.1.2.1, z.2.1, (z.1.2.2.1, z.1.1)))) -
          condMutualInfo (J.map (fun z => (z.1.2.1, z.1.2.2.1, (z.2.1, z.1.1)))) := by
        unfold condMutualInfo
        simp only [Bridge.map_comp_eq, Function.comp_def]
        let e1 : (U × V × (Y × W₀)) ≃ (U × Y × (V × W₀)) :=
          { toFun := fun t => (t.1, t.2.2.1, (t.2.1, t.2.2.2))
            invFun := fun t => (t.1, t.2.2.1, (t.2.1, t.2.2.2))
            left_inv := fun ⟨_, _, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _, _⟩ => rfl }
        let e3 : (V × (Y × W₀)) ≃ (Y × (V × W₀)) :=
          { toFun := fun t => (t.2.1, (t.1, t.2.2))
            invFun := fun t => (t.2.1, (t.1, t.2.2))
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _⟩ => rfl }
        have he1 : J.map (fun z => (z.1.2.1, z.2.1, (z.1.2.2.1, z.1.1))) =
            (J.map (fun z => (z.1.2.1, z.1.2.2.1, (z.2.1, z.1.1)))).map e1 := by
          rw [Bridge.map_comp_eq]; rfl
        have he2 : shannonEntropy (J.map (fun z => (z.1.2.1, (z.2.1, z.1.1)))) =
            shannonEntropy (J.map (fun z => (z.1.2.1, z.2.1, z.1.1))) := rfl
        have he3 : J.map (fun z => (z.2.1, (z.1.2.2.1, z.1.1))) =
            (J.map (fun z => (z.1.2.2.1, (z.2.1, z.1.1)))).map e3 := by rw [Bridge.map_comp_eq]; rfl
        have he4 : shannonEntropy (J.map (fun z => (z.1.2.1, (z.1.2.2.1, z.1.1)))) =
            shannonEntropy (J.map (fun z => (z.1.2.1, z.1.2.2.1, z.1.1))) := rfl
        rw [he1, he2, he3, he4,
          Bridge.shannonEntropy_map_equiv e1,
          Bridge.shannonEntropy_map_equiv e3]
        ring
      have hPmap : P.map (fun t => (t.2.1, t.2.2.1, t.1)) =
          J.map (fun z => (z.1.2.1, z.1.2.2.1, z.1.1)) := by
        rw [hP_eq, Bridge.map_comp_eq]; rfl
      rw [hPmap, hid]
      linarith [Bridge.condMutualInfo_nonneg (J.map (fun z => (z.1.2.1, z.1.2.2.1, (z.2.1, z.1.1))))]
    have h4 : condMutualInfo (J.map (fun z => (z.1.2.1, z.2.1, (z.1.2.2.1, z.1.1)))) ≤
        condMutualInfo (J.map (fun z => (z.1.2.1, z.2, (z.1.2.2.1, z.1.1)))) := by
      have h := condMutualInfo_le_pair_right (J.map (fun z => (z.1.2.1, z.2.1, z.2.2, (z.1.2.2.1, z.1.1))))
      rw [Bridge.map_comp_eq, Bridge.map_comp_eq] at h
      exact h
    linarith
  unfold martonWeightedFunc
  dsimp only
  nlinarith

/-- For any binary-input DMC `W`, `W.mutualInfo P ≤ binaryEntropy (P.pmf true)`. -/
lemma dmc_mutualInfo_le_binaryEntropy {β : Type*} [Fintype β]
    (W : DMC Bool β) (P : ProbDist Bool) :
    W.mutualInfo P ≤ binaryEntropy (P.pmf true) := by
  unfold DMC.mutualInfo
  have hfst : (W.joint P).fst = P := by
    refine probDist_eq_of_pmf_eq fun x => ?_
    simp only [ProbDist.fst, DMC.joint]
    rw [← Finset.mul_sum, W.sum_one x, mul_one]
  have hmi : mutualInfo (W.joint P) = shannonEntropy P - condEntropy (W.joint P) := by
    unfold mutualInfo condEntropy
    rw [hfst]
    ring
  have hH : shannonEntropy P = binaryEntropy (P.pmf true) := by
    unfold shannonEntropy binaryEntropy
    rw [Fintype.sum_bool]
    have hs : P.pmf true + P.pmf false = 1 := by rw [← Fintype.sum_bool]; exact P.sum_one
    rw [show P.pmf false = 1 - P.pmf true by linarith]
  rw [hmi, hH]
  linarith [Bridge.condEntropy_nonneg (W.joint P)]

private lemma mutualInfo_fin1_left {B : Type*} [Fintype B] (Q : ProbDist (Fin 1 × B)) :
    mutualInfo Q = 0 := by
  unfold mutualInfo
  have hf0 : shannonEntropy Q.fst = 0 := by
    unfold shannonEntropy
    rw [Fintype.sum_unique]
    have h1 : Q.fst.pmf default = 1 := by
      have hs := Q.fst.sum_one; rwa [Fintype.sum_unique] at hs
    rw [h1, Known.Certificates.BinarySkewSymmetricBc.negPLogP_one]
  have hs : shannonEntropy Q.snd = shannonEntropy Q := by
    let e : (Fin 1 × B) ≃ B :=
      { toFun := Prod.snd
        invFun := fun b => (0, b)
        left_inv := fun ⟨a, b⟩ => by fin_cases a; rfl
        right_inv := fun _ => rfl }
    have hm : Q.snd = Q.map e := by
      classical
      refine probDist_eq_of_pmf_eq fun b => ?_
      simp only [ProbDist.snd, ProbDist.map, Fintype.sum_prod_type, Fin.sum_univ_one, e]
      rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'; simp [hb']
      · intro h'; exact absurd (Finset.mem_univ _) h'
    rw [hm, Bridge.shannonEntropy_map_equiv e]
  rw [hf0, hs]; ring

private lemma condMutualInfo_fin1 {B : Type*} [Fintype B] (Q : ProbDist (Fin 1 × B × Fin 1)) :
    condMutualInfo Q = 0 := by
  unfold condMutualInfo; dsimp only
  let e1 : (Fin 1 × Fin 1) ≃ Fin 1 :=
    { toFun := fun _ => 0, invFun := fun _ => (0, 0),
      left_inv := fun ⟨a, b⟩ => by fin_cases a; fin_cases b; rfl,
      right_inv := fun a => by fin_cases a; rfl }
  let e2 : (Fin 1 × B × Fin 1) ≃ (B × Fin 1) :=
    { toFun := fun t => t.2, invFun := fun t => (0, t),
      left_inv := fun ⟨a, b, c⟩ => by fin_cases a; rfl,
      right_inv := fun _ => rfl }
  have h1 : Q.map (fun t => t.2.2) = (Q.map (fun t => (t.1, t.2.2))).map e1 := by
    rw [Bridge.map_comp_eq]
    congr 1; funext t; rcases t with ⟨_, _, c⟩; fin_cases c; rfl
  have h2 : shannonEntropy (Q.map (fun t => (t.2.1, t.2.2))) = shannonEntropy Q :=
    Bridge.shannonEntropy_map_equiv e2 Q
  rw [h1, h2, Bridge.shannonEntropy_map_equiv e1]
  ring

/-- **Theorem 6(a), channel-level bounds `0 ≤ m_C(p) ≤ ℓ_C^α(p) ≤ I_p(X; Y, Z) ≤ h(p)`:** -/
theorem fixedInputMarton_bounds {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BroadcastChannel Bool Y Z) {α p : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ fixedInputMartonM C p ∧
    fixedInputMartonM C p ≤ fixedInputMartonL C α p ∧
    fixedInputMartonL C α p ≤ C.mutualInfo (ProbDist.bernoulli p hp0 hp1) ∧
    C.mutualInfo (ProbDist.bernoulli p hp0 hp1) ≤ binaryEntropy p := by
  have hP0 : ∃ P0 : ProbDist (Fin 1 × Fin 1 × Fin 1 × Bool),
      (P0.map (fun t => t.2.2.2)).pmf true = p ∧
      ∀ β : ℝ, martonWeightedFunc C β P0 = 0 := by
    let P0 : ProbDist (Fin 1 × Fin 1 × Fin 1 × Bool) :=
      (ProbDist.bernoulli p hp0 hp1).map (fun x => (0, 0, 0, x))
    refine ⟨P0, ?_, fun β => ?_⟩
    · have hm : P0.map (fun t => t.2.2.2) = ProbDist.bernoulli p hp0 hp1 := by
        rw [Bridge.map_comp_eq]
        classical
        refine probDist_eq_of_pmf_eq fun b => ?_
        unfold ProbDist.map; dsimp only
        rw [Finset.sum_eq_single b]
        · simp
        · intro b' _ hb'; simp [hb']
        · intro h'; exact absurd (Finset.mem_univ _) h'
      rw [hm]; simp [ProbDist.bernoulli]
    · -- All auxiliaries are Fin 1 (Unique), so every MI and CMI is 0
      unfold martonWeightedFunc
      dsimp only
      rw [mutualInfo_fin1_left, mutualInfo_fin1_left, condMutualInfo_fin1, condMutualInfo_fin1, condMutualInfo_fin1]
      ring
  have hpx_eq : ∀ {kW kU kV : ℕ} (P : ProbDist (Fin kW × Fin kU × Fin kV × Bool)),
      (P.map (fun t => t.2.2.2)).pmf true = p →
      P.map (fun t => t.2.2.2) = ProbDist.bernoulli p hp0 hp1 := by
    intro kW kU kV P hpm
    refine probDist_eq_of_pmf_eq fun b => ?_
    have hs : (P.map (fun t => t.2.2.2)).pmf true + (P.map (fun t => t.2.2.2)).pmf false = 1 := by
      rw [← Fintype.sum_bool]; exact (P.map (fun t => t.2.2.2)).sum_one
    cases b <;> simp [ProbDist.bernoulli] <;> linarith
  have hbddL : BddAbove { v : ℝ | ∃ (kW kU kV : ℕ) (P : ProbDist (Fin kW × Fin kU × Fin kV × Bool)),
      (P.map (fun t => t.2.2.2)).pmf true = p ∧ v = martonWeightedFunc C α P } := by
    refine ⟨C.mutualInfo (ProbDist.bernoulli p hp0 hp1), ?_⟩
    rintro v ⟨kW, kU, kV, P, hpm, rfl⟩
    rw [← hpx_eq P hpm]
    exact martonWeightedFunc_le_joint_mutualInfo C hα0 hα1 P
  have hbddM : BddAbove { v : ℝ | ∃ (kW kU kV : ℕ) (P : ProbDist (Fin kW × Fin kU × Fin kV × Bool)),
      (P.map (fun t => t.2.2.2)).pmf true = p ∧
      v = min (martonWeightedFunc C 1 P) (martonWeightedFunc C 0 P) } := by
    refine ⟨C.mutualInfo (ProbDist.bernoulli p hp0 hp1), ?_⟩
    rintro v ⟨kW, kU, kV, P, hpm, rfl⟩
    rw [← hpx_eq P hpm]
    exact le_trans (min_le_left _ _) (martonWeightedFunc_le_joint_mutualInfo C zero_le_one le_rfl P)
  obtain ⟨P0, hP0_m, hP0_v⟩ := hP0
  have hneM : { v : ℝ | ∃ (kW kU kV : ℕ) (P : ProbDist (Fin kW × Fin kU × Fin kV × Bool)),
      (P.map (fun t => t.2.2.2)).pmf true = p ∧
      v = min (martonWeightedFunc C 1 P) (martonWeightedFunc C 0 P) }.Nonempty :=
    ⟨0, 1, 1, 1, P0, hP0_m, by rw [hP0_v 1, hP0_v 0, min_self]⟩
  have hneL : { v : ℝ | ∃ (kW kU kV : ℕ) (P : ProbDist (Fin kW × Fin kU × Fin kV × Bool)),
      (P.map (fun t => t.2.2.2)).pmf true = p ∧ v = martonWeightedFunc C α P }.Nonempty :=
    ⟨0, 1, 1, 1, P0, hP0_m, (hP0_v α).symm⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact le_csSup hbddM ⟨1, 1, 1, P0, hP0_m, by rw [hP0_v 1, hP0_v 0, min_self]⟩
  · refine csSup_le hneM ?_
    rintro v ⟨kW, kU, kV, P, hpm, rfl⟩
    have hmin_le : min (martonWeightedFunc C 1 P) (martonWeightedFunc C 0 P) ≤
        martonWeightedFunc C α P :=
      (martonWeightedFunc_isLeast C P).2 ⟨α, ⟨hα0, hα1⟩, rfl⟩
    exact le_trans hmin_le (le_csSup hbddL ⟨kW, kU, kV, P, hpm, rfl⟩)
  · refine csSup_le hneL ?_
    rintro v ⟨kW, kU, kV, P, hpm, rfl⟩
    rw [← hpx_eq P hpm]
    exact martonWeightedFunc_le_joint_mutualInfo C hα0 hα1 P
  · have h := dmc_mutualInfo_le_binaryEntropy C (ProbDist.bernoulli p hp0 hp1)
    simpa [ProbDist.bernoulli] using h

/-- Time-sharing superadditivity of `martonWeightedFunc`: mixing two auxiliary distributions
`P₁, P₂` with weights `a, b ≥ 0`, `a + b = 1` over disjoint `W₀` supports yields a valid
distribution `Pmix` whose `L_C^α` is at least `a * L_C^α(P₁) + b * L_C^α(P₂)`. -/
lemma martonWeightedFunc_timeSharing {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BroadcastChannel Bool Y Z)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    {kW₁ kU₁ kV₁ kW₂ kU₂ kV₂ : ℕ}
    (P₁ : ProbDist (Fin kW₁ × Fin kU₁ × Fin kV₁ × Bool))
    (P₂ : ProbDist (Fin kW₂ × Fin kU₂ × Fin kV₂ × Bool)) :
    ∃ (kW kU kV : ℕ) (Pmix : ProbDist (Fin kW × Fin kU × Fin kV × Bool)),
      (Pmix.map (fun t => t.2.2.2)).pmf true =
        a * (P₁.map (fun t => t.2.2.2)).pmf true + b * (P₂.map (fun t => t.2.2.2)).pmf true ∧
      ∀ α ∈ Set.Icc (0 : ℝ) 1,
        a * martonWeightedFunc C α P₁ + b * martonWeightedFunc C α P₂ ≤
          martonWeightedFunc C α Pmix := by
  classical
  -- Use sum-type bijection Fin (kW₁ + kW₂) ≃ Fin kW₁ ⊕ Fin kW₂, etc.
  let eW : Fin kW₁ ⊕ Fin kW₂ ≃ Fin (kW₁ + kW₂) := finSumFinEquiv
  let eU : Fin kU₁ ⊕ Fin kU₂ ≃ Fin (kU₁ + kU₂) := finSumFinEquiv
  let eV : Fin kV₁ ⊕ Fin kV₂ ≃ Fin (kV₁ + kV₂) := finSumFinEquiv
  let Psum : ProbDist ((Fin kW₁ × Fin kU₁ × Fin kV₁ × Bool) ⊕ (Fin kW₂ × Fin kU₂ × Fin kV₂ × Bool)) :=
    ProbDist.sumMix ha hb hab P₁ P₂
  let emb : (Fin kW₁ × Fin kU₁ × Fin kV₁ × Bool) ⊕ (Fin kW₂ × Fin kU₂ × Fin kV₂ × Bool) →
      Fin (kW₁ + kW₂) × Fin (kU₁ + kU₂) × Fin (kV₁ + kV₂) × Bool := fun s =>
    match s with
    | Sum.inl t => (eW (Sum.inl t.1), eU (Sum.inl t.2.1), eV (Sum.inl t.2.2.1), t.2.2.2)
    | Sum.inr t => (eW (Sum.inr t.1), eU (Sum.inr t.2.1), eV (Sum.inr t.2.2.1), t.2.2.2)
  let Pmix : ProbDist (Fin (kW₁ + kW₂) × Fin (kU₁ + kU₂) × Fin (kV₁ + kV₂) × Bool) := Psum.map emb
  refine ⟨kW₁ + kW₂, kU₁ + kU₂, kV₁ + kV₂, Pmix, ?_, ?_⟩
  · -- X-marginal
    rw [show Pmix.map (fun t => t.2.2.2) = Psum.map (fun s => match s with
        | Sum.inl t => t.2.2.2 | Sum.inr t => t.2.2.2) by
      rw [Bridge.map_comp_eq]; congr 1; funext s; cases s <;> rfl]
    simp only [ProbDist.map, Fintype.sum_sum_type, Psum, ProbDist.sumMix]
    rw [Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
  · intro α hα
    -- Helper for bcMartonJoint C Pmix as pushforward of Jsum
    let J₁ := bcMartonJoint C P₁
    let J₂ := bcMartonJoint C P₂
    let Jsum : ProbDist (((Fin kW₁ × Fin kU₁ × Fin kV₁ × Bool) × (Y × Z)) ⊕
                         ((Fin kW₂ × Fin kU₂ × Fin kV₂ × Bool) × (Y × Z))) :=
      ProbDist.sumMix ha hb hab J₁ J₂
    have hJmix : bcMartonJoint C Pmix = Jsum.map (fun s => match s with
        | Sum.inl z => (emb (Sum.inl z.1), z.2)
        | Sum.inr z => (emb (Sum.inr z.1), z.2)) := by
      refine probDist_eq_of_pmf_eq fun z => ?_
      rcases z with ⟨t, yz⟩
      simp only [bcMartonJoint, ProbDist.map, Pmix, Psum, Jsum, ProbDist.sumMix, J₁, J₂, Fintype.sum_sum_type]
      rw [add_mul, Finset.sum_mul, Finset.sum_mul]
      congr 1
      · conv_rhs => rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun t₁ _ => ?_
        by_cases ht : emb (Sum.inl t₁) = t
        · rw [if_pos ht, Finset.sum_eq_single yz]
          · simp only [ht, ↓reduceIte]
            have hx : t.2.2.2 = t₁.2.2.2 := by rw [← ht]
            rw [hx]; ring
          · intro yz' _ hyz'; simp only [Prod.mk.injEq, hyz', and_false, ↓reduceIte]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        · rw [if_neg ht, zero_mul]
          symm; refine Finset.sum_eq_zero fun yz' _ => by simp only [Prod.mk.injEq, ht, false_and, ↓reduceIte]
      · conv_rhs => rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun t₂ _ => ?_
        by_cases ht : emb (Sum.inr t₂) = t
        · rw [if_pos ht, Finset.sum_eq_single yz]
          · simp only [ht, ↓reduceIte]
            have hx : t.2.2.2 = t₂.2.2.2 := by rw [← ht]
            rw [hx]; ring
          · intro yz' _ hyz'; simp only [Prod.mk.injEq, hyz', and_false, ↓reduceIte]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        · rw [if_neg ht, zero_mul]
          symm; refine Finset.sum_eq_zero fun yz' _ => by simp only [Prod.mk.injEq, ht, false_and, ↓reduceIte]
    -- Now compare each of the 5 terms of martonWeightedFunc!
    have hIWY : a * mutualInfo (J₁.map (fun z => (z.1.1, z.2.1))) +
        b * mutualInfo (J₂.map (fun z => (z.1.1, z.2.1))) ≤
        mutualInfo ((bcMartonJoint C Pmix).map (fun z => (z.1.1, z.2.1))) := by
      rw [hJmix, Bridge.map_comp_eq]
      unfold mutualInfo
      rw [probDist_map_pair_fst, probDist_map_pair_snd,
        probDist_map_pair_fst, probDist_map_pair_snd]
      have hfstM : (Jsum.map ((fun z : (Fin (kW₁ + kW₂) × Fin (kU₁ + kU₂) × Fin (kV₁ + kV₂) × Bool) × (Y × Z) => (z.1.1, z.2.1)) ∘
          fun s => match s with | Sum.inl z => (emb (Sum.inl z.1), z.2) | Sum.inr z => (emb (Sum.inr z.1), z.2))).fst =
          Jsum.map (fun s => match s with | Sum.inl z => eW (Sum.inl z.1.1) | Sum.inr z => eW (Sum.inr z.1.1)) := by
        trans (Jsum.map (fun s => (match s with | Sum.inl z => eW (Sum.inl z.1.1) | Sum.inr z => eW (Sum.inr z.1.1),
          match s with | Sum.inl z => z.2.1 | Sum.inr z => z.2.1))).fst
        · congr 2; funext s; cases s <;> rfl
        · exact probDist_map_pair_fst Jsum _ _
      have hsndM : (Jsum.map ((fun z : (Fin (kW₁ + kW₂) × Fin (kU₁ + kU₂) × Fin (kV₁ + kV₂) × Bool) × (Y × Z) => (z.1.1, z.2.1)) ∘
          fun s => match s with | Sum.inl z => (emb (Sum.inl z.1), z.2) | Sum.inr z => (emb (Sum.inr z.1), z.2))).snd =
          Jsum.map (fun s => match s with | Sum.inl z => z.2.1 | Sum.inr z => z.2.1) := by
        trans (Jsum.map (fun s => (match s with | Sum.inl z => eW (Sum.inl z.1.1) | Sum.inr z => eW (Sum.inr z.1.1),
          match s with | Sum.inl z => z.2.1 | Sum.inr z => z.2.1))).snd
        · congr 2; funext s; cases s <;> rfl
        · exact probDist_map_pair_snd Jsum _ _
      rw [hfstM, hsndM]
      have hW : shannonEntropy (Jsum.map (fun s => match s with | Sum.inl z => eW (Sum.inl z.1.1) | Sum.inr z => eW (Sum.inr z.1.1))) =
          negPLogP a + negPLogP b + a * shannonEntropy (J₁.map (fun z => z.1.1)) +
          b * shannonEntropy (J₂.map (fun z => z.1.1)) := by
        convert shannonEntropy_disjoint_pushforward ha hb hab J₁ J₂ (fun z => z.1.1) (fun z => z.1.1) eW eW.injective using 2
        exact probDist_eq_of_pmf_eq fun _ => by simp only [ProbDist.map, Jsum]; refine Finset.sum_congr rfl fun s _ => by cases s <;> simp
      have hWY : shannonEntropy (Jsum.map ((fun z : (Fin (kW₁ + kW₂) × Fin (kU₁ + kU₂) × Fin (kV₁ + kV₂) × Bool) × (Y × Z) => (z.1.1, z.2.1)) ∘
          fun s => match s with | Sum.inl z => (emb (Sum.inl z.1), z.2) | Sum.inr z => (emb (Sum.inr z.1), z.2))) =
          negPLogP a + negPLogP b + a * shannonEntropy (J₁.map (fun z => (z.1.1, z.2.1))) +
          b * shannonEntropy (J₂.map (fun z => (z.1.1, z.2.1))) := by
        let g : (Fin kW₁ × Y) ⊕ (Fin kW₂ × Y) → Fin (kW₁ + kW₂) × Y := fun x =>
          match x with | Sum.inl p => (eW (Sum.inl p.1), p.2) | Sum.inr p => (eW (Sum.inr p.1), p.2)
        have hg : Function.Injective g := by
          intro x₁ x₂ h
          cases x₁ with
          | inl p₁ => cases x₂ with
            | inl p₂ =>
              have h1 := eW.injective (congrArg Prod.fst h)
              have h2 := congrArg Prod.snd h
              exact congrArg Sum.inl (Prod.ext (Sum.inl.inj h1) h2)
            | inr p₂ => exact absurd (eW.injective (congrArg Prod.fst h)) (by simp)
          | inr p₁ => cases x₂ with
            | inl p₂ => exact absurd (eW.injective (congrArg Prod.fst h)) (by simp)
            | inr p₂ =>
              have h1 := eW.injective (congrArg Prod.fst h)
              have h2 := congrArg Prod.snd h
              exact congrArg Sum.inr (Prod.ext (Sum.inr.inj h1) h2)
        have := shannonEntropy_disjoint_pushforward ha hb hab J₁ J₂ (fun z => (z.1.1, z.2.1)) (fun z => (z.1.1, z.2.1)) g hg
        convert this using 2
        congr 1; funext s; cases s <;> rfl
      have hY : a * shannonEntropy (J₁.map (fun z => z.2.1)) +
          b * shannonEntropy (J₂.map (fun z => z.2.1)) ≤
          shannonEntropy (Jsum.map (fun s => match s with | Sum.inl z => z.2.1 | Sum.inr z => z.2.1)) := by
        have hYeq : Jsum.map (fun s => match s with | Sum.inl z => z.2.1 | Sum.inr z => z.2.1) =
            { pmf := fun y => a * (J₁.map (fun z => z.2.1)).pmf y +
                              b * (J₂.map (fun z => z.2.1)).pmf y
              nonneg := fun y => add_nonneg (mul_nonneg ha ((J₁.map _).nonneg y)) (mul_nonneg hb ((J₂.map _).nonneg y))
              sum_one := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                  (J₁.map _).sum_one, (J₂.map _).sum_one]; linarith } := by
          refine probDist_eq_of_pmf_eq fun y => ?_
          simp only [ProbDist.map, Fintype.sum_sum_type, Jsum, ProbDist.sumMix]
          rw [Finset.mul_sum, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
        rw [hYeq]
        exact shannonEntropy_concave ha hb hab _ _
      linarith
    have hIWZ : a * mutualInfo (J₁.map (fun z => (z.1.1, z.2.2))) +
        b * mutualInfo (J₂.map (fun z => (z.1.1, z.2.2))) ≤
        mutualInfo ((bcMartonJoint C Pmix).map (fun z => (z.1.1, z.2.2))) := by
      rw [hJmix, Bridge.map_comp_eq]
      unfold mutualInfo
      rw [probDist_map_pair_fst, probDist_map_pair_snd,
        probDist_map_pair_fst, probDist_map_pair_snd]
      have hfstM : (Jsum.map ((fun z : (Fin (kW₁ + kW₂) × Fin (kU₁ + kU₂) × Fin (kV₁ + kV₂) × Bool) × (Y × Z) => (z.1.1, z.2.2)) ∘
          fun s => match s with | Sum.inl z => (emb (Sum.inl z.1), z.2) | Sum.inr z => (emb (Sum.inr z.1), z.2))).fst =
          Jsum.map (fun s => match s with | Sum.inl z => eW (Sum.inl z.1.1) | Sum.inr z => eW (Sum.inr z.1.1)) := by
        trans (Jsum.map (fun s => (match s with | Sum.inl z => eW (Sum.inl z.1.1) | Sum.inr z => eW (Sum.inr z.1.1),
          match s with | Sum.inl z => z.2.2 | Sum.inr z => z.2.2))).fst
        · congr 2; funext s; cases s <;> rfl
        · exact probDist_map_pair_fst Jsum _ _
      have hsndM : (Jsum.map ((fun z : (Fin (kW₁ + kW₂) × Fin (kU₁ + kU₂) × Fin (kV₁ + kV₂) × Bool) × (Y × Z) => (z.1.1, z.2.2)) ∘
          fun s => match s with | Sum.inl z => (emb (Sum.inl z.1), z.2) | Sum.inr z => (emb (Sum.inr z.1), z.2))).snd =
          Jsum.map (fun s => match s with | Sum.inl z => z.2.2 | Sum.inr z => z.2.2) := by
        trans (Jsum.map (fun s => (match s with | Sum.inl z => eW (Sum.inl z.1.1) | Sum.inr z => eW (Sum.inr z.1.1),
          match s with | Sum.inl z => z.2.2 | Sum.inr z => z.2.2))).snd
        · congr 2; funext s; cases s <;> rfl
        · exact probDist_map_pair_snd Jsum _ _
      rw [hfstM, hsndM]
      have hW : shannonEntropy (Jsum.map (fun s => match s with | Sum.inl z => eW (Sum.inl z.1.1) | Sum.inr z => eW (Sum.inr z.1.1))) =
          negPLogP a + negPLogP b + a * shannonEntropy (J₁.map (fun z => z.1.1)) +
          b * shannonEntropy (J₂.map (fun z => z.1.1)) := by
        convert shannonEntropy_disjoint_pushforward ha hb hab J₁ J₂ (fun z => z.1.1) (fun z => z.1.1) eW eW.injective using 2
        exact probDist_eq_of_pmf_eq fun _ => by simp only [ProbDist.map, Jsum]; refine Finset.sum_congr rfl fun s _ => by cases s <;> simp
      have hWZ : shannonEntropy (Jsum.map ((fun z : (Fin (kW₁ + kW₂) × Fin (kU₁ + kU₂) × Fin (kV₁ + kV₂) × Bool) × (Y × Z) => (z.1.1, z.2.2)) ∘
          fun s => match s with | Sum.inl z => (emb (Sum.inl z.1), z.2) | Sum.inr z => (emb (Sum.inr z.1), z.2))) =
          negPLogP a + negPLogP b + a * shannonEntropy (J₁.map (fun z => (z.1.1, z.2.2))) +
          b * shannonEntropy (J₂.map (fun z => (z.1.1, z.2.2))) := by
        let g : (Fin kW₁ × Z) ⊕ (Fin kW₂ × Z) → Fin (kW₁ + kW₂) × Z := fun x =>
          match x with | Sum.inl p => (eW (Sum.inl p.1), p.2) | Sum.inr p => (eW (Sum.inr p.1), p.2)
        have hg : Function.Injective g := by
          intro x₁ x₂ h
          cases x₁ with
          | inl p₁ => cases x₂ with
            | inl p₂ =>
              have h1 := eW.injective (congrArg Prod.fst h)
              have h2 := congrArg Prod.snd h
              exact congrArg Sum.inl (Prod.ext (Sum.inl.inj h1) h2)
            | inr p₂ => exact absurd (eW.injective (congrArg Prod.fst h)) (by simp)
          | inr p₁ => cases x₂ with
            | inl p₂ => exact absurd (eW.injective (congrArg Prod.fst h)) (by simp)
            | inr p₂ =>
              have h1 := eW.injective (congrArg Prod.fst h)
              have h2 := congrArg Prod.snd h
              exact congrArg Sum.inr (Prod.ext (Sum.inr.inj h1) h2)
        have := shannonEntropy_disjoint_pushforward ha hb hab J₁ J₂ (fun z => (z.1.1, z.2.2)) (fun z => (z.1.1, z.2.2)) g hg
        convert this using 2
        congr 1; funext s; cases s <;> rfl
      have hZ : a * shannonEntropy (J₁.map (fun z => z.2.2)) +
          b * shannonEntropy (J₂.map (fun z => z.2.2)) ≤
          shannonEntropy (Jsum.map (fun s => match s with | Sum.inl z => z.2.2 | Sum.inr z => z.2.2)) := by
        have hZeq : Jsum.map (fun s => match s with | Sum.inl z => z.2.2 | Sum.inr z => z.2.2) =
            { pmf := fun z0 => a * (J₁.map (fun z => z.2.2)).pmf z0 +
                               b * (J₂.map (fun z => z.2.2)).pmf z0
              nonneg := fun z0 => add_nonneg (mul_nonneg ha ((J₁.map _).nonneg z0)) (mul_nonneg hb ((J₂.map _).nonneg z0))
              sum_one := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                  (J₁.map _).sum_one, (J₂.map _).sum_one]; linarith } := by
          refine probDist_eq_of_pmf_eq fun z0 => ?_
          simp only [ProbDist.map, Fintype.sum_sum_type, Jsum, ProbDist.sumMix]
          rw [Finset.mul_sum, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
        rw [hZeq]
        exact shannonEntropy_concave ha hb hab _ _
      linarith
    have hIUY : condMutualInfo ((bcMartonJoint C Pmix).map (fun z => (z.1.2.1, z.2.1, z.1.1))) =
        a * condMutualInfo (J₁.map (fun z => (z.1.2.1, z.2.1, z.1.1))) +
        b * condMutualInfo (J₂.map (fun z => (z.1.2.1, z.2.1, z.1.1))) := by
      rw [hJmix, Bridge.map_comp_eq]
      unfold condMutualInfo
      simp only [Bridge.map_comp_eq]
      let gUW : (Fin kU₁ × Fin kW₁) ⊕ (Fin kU₂ × Fin kW₂) → Fin (kU₁ + kU₂) × Fin (kW₁ + kW₂) :=
        fun x => match x with | Sum.inl p => (eU (Sum.inl p.1), eW (Sum.inl p.2)) | Sum.inr p => (eU (Sum.inr p.1), eW (Sum.inr p.2))
      have hgUW : Function.Injective gUW := by
        intro x₁ x₂ h; cases x₁ with
        | inl p₁ => cases x₂ with
          | inl p₂ => exact congrArg Sum.inl (Prod.ext (Sum.inl.inj (eU.injective (congrArg Prod.fst h))) (Sum.inl.inj (eW.injective (congrArg Prod.snd h))))
          | inr p₂ => exact absurd (eW.injective (congrArg Prod.snd h)) (by simp)
        | inr p₁ => cases x₂ with
          | inl p₂ => exact absurd (eW.injective (congrArg Prod.snd h)) (by simp)
          | inr p₂ => exact congrArg Sum.inr (Prod.ext (Sum.inr.inj (eU.injective (congrArg Prod.fst h))) (Sum.inr.inj (eW.injective (congrArg Prod.snd h))))
      let gYW : (Y × Fin kW₁) ⊕ (Y × Fin kW₂) → Y × Fin (kW₁ + kW₂) :=
        fun x => match x with | Sum.inl p => (p.1, eW (Sum.inl p.2)) | Sum.inr p => (p.1, eW (Sum.inr p.2))
      have hgYW : Function.Injective gYW := by
        intro x₁ x₂ h; cases x₁ with
        | inl p₁ => cases x₂ with
          | inl p₂ => exact congrArg Sum.inl (Prod.ext (by simpa [gYW] using congrArg Prod.fst h) (Sum.inl.inj (eW.injective (congrArg Prod.snd h))))
          | inr p₂ => exact absurd (eW.injective (congrArg Prod.snd h)) (by simp)
        | inr p₁ => cases x₂ with
          | inl p₂ => exact absurd (eW.injective (congrArg Prod.snd h)) (by simp)
          | inr p₂ => exact congrArg Sum.inr (Prod.ext (by simpa [gYW] using congrArg Prod.fst h) (Sum.inr.inj (eW.injective (congrArg Prod.snd h))))
      let gUYW : (Fin kU₁ × Y × Fin kW₁) ⊕ (Fin kU₂ × Y × Fin kW₂) → Fin (kU₁ + kU₂) × Y × Fin (kW₁ + kW₂) :=
        fun x => match x with | Sum.inl p => (eU (Sum.inl p.1), p.2.1, eW (Sum.inl p.2.2)) | Sum.inr p => (eU (Sum.inr p.1), p.2.1, eW (Sum.inr p.2.2))
      have hgUYW : Function.Injective gUYW := by
        intro x₁ x₂ h; cases x₁ with
        | inl p₁ => cases x₂ with
          | inl p₂ => exact congrArg Sum.inl (Prod.ext (Sum.inl.inj (eU.injective (congrArg Prod.fst h))) (Prod.ext (congrArg (fun q => q.2.1) h) (Sum.inl.inj (eW.injective (congrArg (fun q => q.2.2) h)))))
          | inr p₂ => exact absurd (eW.injective (congrArg (fun q => q.2.2) h)) (by simp)
        | inr p₁ => cases x₂ with
          | inl p₂ => exact absurd (eW.injective (congrArg (fun q => q.2.2) h)) (by simp)
          | inr p₂ => exact congrArg Sum.inr (Prod.ext (Sum.inr.inj (eU.injective (congrArg Prod.fst h))) (Prod.ext (congrArg (fun q => q.2.1) h) (Sum.inr.inj (eW.injective (congrArg (fun q => q.2.2) h)))))
      have h1 := shannonEntropy_disjoint_pushforward ha hb hab J₁ J₂ (fun z => (z.1.2.1, z.1.1)) (fun z => (z.1.2.1, z.1.1)) gUW hgUW
      have h2 := shannonEntropy_disjoint_pushforward ha hb hab J₁ J₂ (fun z => (z.2.1, z.1.1)) (fun z => (z.2.1, z.1.1)) gYW hgYW
      have h3 := shannonEntropy_disjoint_pushforward ha hb hab J₁ J₂ (fun z => (z.1.2.1, z.2.1, z.1.1)) (fun z => (z.1.2.1, z.2.1, z.1.1)) gUYW hgUYW
      have h4 := shannonEntropy_disjoint_pushforward ha hb hab J₁ J₂ (fun z => z.1.1) (fun z => z.1.1) eW eW.injective
      have hm1 : Jsum.map ((fun t : Fin (kU₁ + kU₂) × Y × Fin (kW₁ + kW₂) => (t.1, t.2.2)) ∘
          (fun z : (Fin (kW₁ + kW₂) × Fin (kU₁ + kU₂) × Fin (kV₁ + kV₂) × Bool) × (Y × Z) => (z.1.2.1, z.2.1, z.1.1)) ∘
          fun s => match s with | Sum.inl z => (emb (Sum.inl z.1), z.2) | Sum.inr z => (emb (Sum.inr z.1), z.2)) =
          Jsum.map (fun s => match s with | Sum.inl z => gUW (Sum.inl (z.1.2.1, z.1.1)) | Sum.inr z => gUW (Sum.inr (z.1.2.1, z.1.1))) := by
        congr 1; funext s; cases s <;> rfl
      have hm2 : Jsum.map ((fun t : Fin (kU₁ + kU₂) × Y × Fin (kW₁ + kW₂) => (t.2.1, t.2.2)) ∘
          (fun z : (Fin (kW₁ + kW₂) × Fin (kU₁ + kU₂) × Fin (kV₁ + kV₂) × Bool) × (Y × Z) => (z.1.2.1, z.2.1, z.1.1)) ∘
          fun s => match s with | Sum.inl z => (emb (Sum.inl z.1), z.2) | Sum.inr z => (emb (Sum.inr z.1), z.2)) =
          Jsum.map (fun s => match s with | Sum.inl z => gYW (Sum.inl (z.2.1, z.1.1)) | Sum.inr z => gYW (Sum.inr (z.2.1, z.1.1))) := by
        congr 1; funext s; cases s <;> rfl
      have hm3 : Jsum.map ((fun z : (Fin (kW₁ + kW₂) × Fin (kU₁ + kU₂) × Fin (kV₁ + kV₂) × Bool) × (Y × Z) => (z.1.2.1, z.2.1, z.1.1)) ∘
          fun s => match s with | Sum.inl z => (emb (Sum.inl z.1), z.2) | Sum.inr z => (emb (Sum.inr z.1), z.2)) =
          Jsum.map (fun s => match s with | Sum.inl z => gUYW (Sum.inl (z.1.2.1, z.2.1, z.1.1)) | Sum.inr z => gUYW (Sum.inr (z.1.2.1, z.2.1, z.1.1))) := by
        congr 1; funext s; cases s <;> rfl
      have hm4 : Jsum.map ((fun t : Fin (kU₁ + kU₂) × Y × Fin (kW₁ + kW₂) => t.2.2) ∘
          (fun z : (Fin (kW₁ + kW₂) × Fin (kU₁ + kU₂) × Fin (kV₁ + kV₂) × Bool) × (Y × Z) => (z.1.2.1, z.2.1, z.1.1)) ∘
          fun s => match s with | Sum.inl z => (emb (Sum.inl z.1), z.2) | Sum.inr z => (emb (Sum.inr z.1), z.2)) =
          Jsum.map (fun s => match s with | Sum.inl z => eW (Sum.inl z.1.1) | Sum.inr z => eW (Sum.inr z.1.1)) := by
        congr 1; funext s; cases s <;> rfl
      rw [hm1, hm2, hm3, hm4]
      have hh1 : shannonEntropy (Jsum.map (fun s => match s with | Sum.inl z => gUW (Sum.inl (z.1.2.1, z.1.1)) | Sum.inr z => gUW (Sum.inr (z.1.2.1, z.1.1)))) =
          negPLogP a + negPLogP b + a * shannonEntropy (J₁.map (fun z => (z.1.2.1, z.1.1))) + b * shannonEntropy (J₂.map (fun z => (z.1.2.1, z.1.1))) := by
        convert h1 using 2; exact probDist_eq_of_pmf_eq fun _ => by simp only [ProbDist.map, Jsum]; refine Finset.sum_congr rfl fun s _ => by cases s <;> simp
      have hh2 : shannonEntropy (Jsum.map (fun s => match s with | Sum.inl z => gYW (Sum.inl (z.2.1, z.1.1)) | Sum.inr z => gYW (Sum.inr (z.2.1, z.1.1)))) =
          negPLogP a + negPLogP b + a * shannonEntropy (J₁.map (fun z => (z.2.1, z.1.1))) + b * shannonEntropy (J₂.map (fun z => (z.2.1, z.1.1))) := by
        convert h2 using 2; exact probDist_eq_of_pmf_eq fun _ => by simp only [ProbDist.map, Jsum]; refine Finset.sum_congr rfl fun s _ => by cases s <;> simp
      have hh3 : shannonEntropy (Jsum.map (fun s => match s with | Sum.inl z => gUYW (Sum.inl (z.1.2.1, z.2.1, z.1.1)) | Sum.inr z => gUYW (Sum.inr (z.1.2.1, z.2.1, z.1.1)))) =
          negPLogP a + negPLogP b + a * shannonEntropy (J₁.map (fun z => (z.1.2.1, z.2.1, z.1.1))) + b * shannonEntropy (J₂.map (fun z => (z.1.2.1, z.2.1, z.1.1))) := by
        convert h3 using 2; exact probDist_eq_of_pmf_eq fun _ => by simp only [ProbDist.map, Jsum]; refine Finset.sum_congr rfl fun s _ => by cases s <;> simp
      have hh4 : shannonEntropy (Jsum.map (fun s => match s with | Sum.inl z => eW (Sum.inl z.1.1) | Sum.inr z => eW (Sum.inr z.1.1))) =
          negPLogP a + negPLogP b + a * shannonEntropy (J₁.map (fun z => z.1.1)) + b * shannonEntropy (J₂.map (fun z => z.1.1)) := by
        convert h4 using 2; exact probDist_eq_of_pmf_eq fun _ => by simp only [ProbDist.map, Jsum]; refine Finset.sum_congr rfl fun s _ => by cases s <;> simp
      rw [hh1, hh2, hh3, hh4]
      simp only [Function.comp_def]; ring
    have hIVZ : condMutualInfo ((bcMartonJoint C Pmix).map (fun z => (z.1.2.2.1, z.2.2, z.1.1))) =
        a * condMutualInfo (J₁.map (fun z => (z.1.2.2.1, z.2.2, z.1.1))) +
        b * condMutualInfo (J₂.map (fun z => (z.1.2.2.1, z.2.2, z.1.1))) := by
      rw [hJmix, Bridge.map_comp_eq]
      unfold condMutualInfo
      simp only [Bridge.map_comp_eq]
      let gVW : (Fin kV₁ × Fin kW₁) ⊕ (Fin kV₂ × Fin kW₂) → Fin (kV₁ + kV₂) × Fin (kW₁ + kW₂) :=
        fun x => match x with | Sum.inl p => (eV (Sum.inl p.1), eW (Sum.inl p.2)) | Sum.inr p => (eV (Sum.inr p.1), eW (Sum.inr p.2))
      have hgVW : Function.Injective gVW := by
        intro x₁ x₂ h; cases x₁ with
        | inl p₁ => cases x₂ with
          | inl p₂ => exact congrArg Sum.inl (Prod.ext (Sum.inl.inj (eV.injective (congrArg Prod.fst h))) (Sum.inl.inj (eW.injective (congrArg Prod.snd h))))
          | inr p₂ => exact absurd (eW.injective (congrArg Prod.snd h)) (by simp)
        | inr p₁ => cases x₂ with
          | inl p₂ => exact absurd (eW.injective (congrArg Prod.snd h)) (by simp)
          | inr p₂ => exact congrArg Sum.inr (Prod.ext (Sum.inr.inj (eV.injective (congrArg Prod.fst h))) (Sum.inr.inj (eW.injective (congrArg Prod.snd h))))
      let gZW : (Z × Fin kW₁) ⊕ (Z × Fin kW₂) → Z × Fin (kW₁ + kW₂) :=
        fun x => match x with | Sum.inl p => (p.1, eW (Sum.inl p.2)) | Sum.inr p => (p.1, eW (Sum.inr p.2))
      have hgZW : Function.Injective gZW := by
        intro x₁ x₂ h; cases x₁ with
        | inl p₁ => cases x₂ with
          | inl p₂ => exact congrArg Sum.inl (Prod.ext (by simpa [gZW] using congrArg Prod.fst h) (Sum.inl.inj (eW.injective (congrArg Prod.snd h))))
          | inr p₂ => exact absurd (eW.injective (congrArg Prod.snd h)) (by simp)
        | inr p₁ => cases x₂ with
          | inl p₂ => exact absurd (eW.injective (congrArg Prod.snd h)) (by simp)
          | inr p₂ => exact congrArg Sum.inr (Prod.ext (by simpa [gZW] using congrArg Prod.fst h) (Sum.inr.inj (eW.injective (congrArg Prod.snd h))))
      let gVZW : (Fin kV₁ × Z × Fin kW₁) ⊕ (Fin kV₂ × Z × Fin kW₂) → Fin (kV₁ + kV₂) × Z × Fin (kW₁ + kW₂) :=
        fun x => match x with | Sum.inl p => (eV (Sum.inl p.1), p.2.1, eW (Sum.inl p.2.2)) | Sum.inr p => (eV (Sum.inr p.1), p.2.1, eW (Sum.inr p.2.2))
      have hgVZW : Function.Injective gVZW := by
        intro x₁ x₂ h; cases x₁ with
        | inl p₁ => cases x₂ with
          | inl p₂ => exact congrArg Sum.inl (Prod.ext (Sum.inl.inj (eV.injective (congrArg Prod.fst h))) (Prod.ext (congrArg (fun q => q.2.1) h) (Sum.inl.inj (eW.injective (congrArg (fun q => q.2.2) h)))))
          | inr p₂ => exact absurd (eW.injective (congrArg (fun q => q.2.2) h)) (by simp)
        | inr p₁ => cases x₂ with
          | inl p₂ => exact absurd (eW.injective (congrArg (fun q => q.2.2) h)) (by simp)
          | inr p₂ => exact congrArg Sum.inr (Prod.ext (Sum.inr.inj (eV.injective (congrArg Prod.fst h))) (Prod.ext (congrArg (fun q => q.2.1) h) (Sum.inr.inj (eW.injective (congrArg (fun q => q.2.2) h)))))
      have h1 := shannonEntropy_disjoint_pushforward ha hb hab J₁ J₂ (fun z => (z.1.2.2.1, z.1.1)) (fun z => (z.1.2.2.1, z.1.1)) gVW hgVW
      have h2 := shannonEntropy_disjoint_pushforward ha hb hab J₁ J₂ (fun z => (z.2.2, z.1.1)) (fun z => (z.2.2, z.1.1)) gZW hgZW
      have h3 := shannonEntropy_disjoint_pushforward ha hb hab J₁ J₂ (fun z => (z.1.2.2.1, z.2.2, z.1.1)) (fun z => (z.1.2.2.1, z.2.2, z.1.1)) gVZW hgVZW
      have h4 := shannonEntropy_disjoint_pushforward ha hb hab J₁ J₂ (fun z => z.1.1) (fun z => z.1.1) eW eW.injective
      have hm1 : Jsum.map ((fun t : Fin (kV₁ + kV₂) × Z × Fin (kW₁ + kW₂) => (t.1, t.2.2)) ∘
          (fun z : (Fin (kW₁ + kW₂) × Fin (kU₁ + kU₂) × Fin (kV₁ + kV₂) × Bool) × (Y × Z) => (z.1.2.2.1, z.2.2, z.1.1)) ∘
          fun s => match s with | Sum.inl z => (emb (Sum.inl z.1), z.2) | Sum.inr z => (emb (Sum.inr z.1), z.2)) =
          Jsum.map (fun s => match s with | Sum.inl z => gVW (Sum.inl (z.1.2.2.1, z.1.1)) | Sum.inr z => gVW (Sum.inr (z.1.2.2.1, z.1.1))) := by
        congr 1; funext s; cases s <;> rfl
      have hm2 : Jsum.map ((fun t : Fin (kV₁ + kV₂) × Z × Fin (kW₁ + kW₂) => (t.2.1, t.2.2)) ∘
          (fun z : (Fin (kW₁ + kW₂) × Fin (kU₁ + kU₂) × Fin (kV₁ + kV₂) × Bool) × (Y × Z) => (z.1.2.2.1, z.2.2, z.1.1)) ∘
          fun s => match s with | Sum.inl z => (emb (Sum.inl z.1), z.2) | Sum.inr z => (emb (Sum.inr z.1), z.2)) =
          Jsum.map (fun s => match s with | Sum.inl z => gZW (Sum.inl (z.2.2, z.1.1)) | Sum.inr z => gZW (Sum.inr (z.2.2, z.1.1))) := by
        congr 1; funext s; cases s <;> rfl
      have hm3 : Jsum.map ((fun z : (Fin (kW₁ + kW₂) × Fin (kU₁ + kU₂) × Fin (kV₁ + kV₂) × Bool) × (Y × Z) => (z.1.2.2.1, z.2.2, z.1.1)) ∘
          fun s => match s with | Sum.inl z => (emb (Sum.inl z.1), z.2) | Sum.inr z => (emb (Sum.inr z.1), z.2)) =
          Jsum.map (fun s => match s with | Sum.inl z => gVZW (Sum.inl (z.1.2.2.1, z.2.2, z.1.1)) | Sum.inr z => gVZW (Sum.inr (z.1.2.2.1, z.2.2, z.1.1))) := by
        congr 1; funext s; cases s <;> rfl
      have hm4 : Jsum.map ((fun t : Fin (kV₁ + kV₂) × Z × Fin (kW₁ + kW₂) => t.2.2) ∘
          (fun z : (Fin (kW₁ + kW₂) × Fin (kU₁ + kU₂) × Fin (kV₁ + kV₂) × Bool) × (Y × Z) => (z.1.2.2.1, z.2.2, z.1.1)) ∘
          fun s => match s with | Sum.inl z => (emb (Sum.inl z.1), z.2) | Sum.inr z => (emb (Sum.inr z.1), z.2)) =
          Jsum.map (fun s => match s with | Sum.inl z => eW (Sum.inl z.1.1) | Sum.inr z => eW (Sum.inr z.1.1)) := by
        congr 1; funext s; cases s <;> rfl
      rw [hm1, hm2, hm3, hm4]
      have hh1 : shannonEntropy (Jsum.map (fun s => match s with | Sum.inl z => gVW (Sum.inl (z.1.2.2.1, z.1.1)) | Sum.inr z => gVW (Sum.inr (z.1.2.2.1, z.1.1)))) =
          negPLogP a + negPLogP b + a * shannonEntropy (J₁.map (fun z => (z.1.2.2.1, z.1.1))) + b * shannonEntropy (J₂.map (fun z => (z.1.2.2.1, z.1.1))) := by
        convert h1 using 2; exact probDist_eq_of_pmf_eq fun _ => by simp only [ProbDist.map, Jsum]; refine Finset.sum_congr rfl fun s _ => by cases s <;> simp
      have hh2 : shannonEntropy (Jsum.map (fun s => match s with | Sum.inl z => gZW (Sum.inl (z.2.2, z.1.1)) | Sum.inr z => gZW (Sum.inr (z.2.2, z.1.1)))) =
          negPLogP a + negPLogP b + a * shannonEntropy (J₁.map (fun z => (z.2.2, z.1.1))) + b * shannonEntropy (J₂.map (fun z => (z.2.2, z.1.1))) := by
        convert h2 using 2; exact probDist_eq_of_pmf_eq fun _ => by simp only [ProbDist.map, Jsum]; refine Finset.sum_congr rfl fun s _ => by cases s <;> simp
      have hh3 : shannonEntropy (Jsum.map (fun s => match s with | Sum.inl z => gVZW (Sum.inl (z.1.2.2.1, z.2.2, z.1.1)) | Sum.inr z => gVZW (Sum.inr (z.1.2.2.1, z.2.2, z.1.1)))) =
          negPLogP a + negPLogP b + a * shannonEntropy (J₁.map (fun z => (z.1.2.2.1, z.2.2, z.1.1))) + b * shannonEntropy (J₂.map (fun z => (z.1.2.2.1, z.2.2, z.1.1))) := by
        convert h3 using 2; exact probDist_eq_of_pmf_eq fun _ => by simp only [ProbDist.map, Jsum]; refine Finset.sum_congr rfl fun s _ => by cases s <;> simp
      have hh4 : shannonEntropy (Jsum.map (fun s => match s with | Sum.inl z => eW (Sum.inl z.1.1) | Sum.inr z => eW (Sum.inr z.1.1))) =
          negPLogP a + negPLogP b + a * shannonEntropy (J₁.map (fun z => z.1.1)) + b * shannonEntropy (J₂.map (fun z => z.1.1)) := by
        convert h4 using 2; exact probDist_eq_of_pmf_eq fun _ => by simp only [ProbDist.map, Jsum]; refine Finset.sum_congr rfl fun s _ => by cases s <;> simp
      rw [hh1, hh2, hh3, hh4]
      simp only [Function.comp_def]; ring
    have hIUV : condMutualInfo (Pmix.map (fun t => (t.2.1, t.2.2.1, t.1))) =
        a * condMutualInfo (P₁.map (fun t => (t.2.1, t.2.2.1, t.1))) +
        b * condMutualInfo (P₂.map (fun t => (t.2.1, t.2.2.1, t.1))) := by
      unfold condMutualInfo
      simp only [Pmix, Bridge.map_comp_eq]
      let gUW : (Fin kU₁ × Fin kW₁) ⊕ (Fin kU₂ × Fin kW₂) → Fin (kU₁ + kU₂) × Fin (kW₁ + kW₂) :=
        fun x => match x with | Sum.inl p => (eU (Sum.inl p.1), eW (Sum.inl p.2)) | Sum.inr p => (eU (Sum.inr p.1), eW (Sum.inr p.2))
      have hgUW : Function.Injective gUW := by
        intro x₁ x₂ h; cases x₁ with
        | inl p₁ => cases x₂ with
          | inl p₂ => exact congrArg Sum.inl (Prod.ext (Sum.inl.inj (eU.injective (congrArg Prod.fst h))) (Sum.inl.inj (eW.injective (congrArg Prod.snd h))))
          | inr p₂ => exact absurd (eW.injective (congrArg Prod.snd h)) (by simp)
        | inr p₁ => cases x₂ with
          | inl p₂ => exact absurd (eW.injective (congrArg Prod.snd h)) (by simp)
          | inr p₂ => exact congrArg Sum.inr (Prod.ext (Sum.inr.inj (eU.injective (congrArg Prod.fst h))) (Sum.inr.inj (eW.injective (congrArg Prod.snd h))))
      let gVW : (Fin kV₁ × Fin kW₁) ⊕ (Fin kV₂ × Fin kW₂) → Fin (kV₁ + kV₂) × Fin (kW₁ + kW₂) :=
        fun x => match x with | Sum.inl p => (eV (Sum.inl p.1), eW (Sum.inl p.2)) | Sum.inr p => (eV (Sum.inr p.1), eW (Sum.inr p.2))
      have hgVW : Function.Injective gVW := by
        intro x₁ x₂ h; cases x₁ with
        | inl p₁ => cases x₂ with
          | inl p₂ => exact congrArg Sum.inl (Prod.ext (Sum.inl.inj (eV.injective (congrArg Prod.fst h))) (Sum.inl.inj (eW.injective (congrArg Prod.snd h))))
          | inr p₂ => exact absurd (eW.injective (congrArg Prod.snd h)) (by simp)
        | inr p₁ => cases x₂ with
          | inl p₂ => exact absurd (eW.injective (congrArg Prod.snd h)) (by simp)
          | inr p₂ => exact congrArg Sum.inr (Prod.ext (Sum.inr.inj (eV.injective (congrArg Prod.fst h))) (Sum.inr.inj (eW.injective (congrArg Prod.snd h))))
      let gUVW : (Fin kU₁ × Fin kV₁ × Fin kW₁) ⊕ (Fin kU₂ × Fin kV₂ × Fin kW₂) → Fin (kU₁ + kU₂) × Fin (kV₁ + kV₂) × Fin (kW₁ + kW₂) :=
        fun x => match x with | Sum.inl p => (eU (Sum.inl p.1), eV (Sum.inl p.2.1), eW (Sum.inl p.2.2)) | Sum.inr p => (eU (Sum.inr p.1), eV (Sum.inr p.2.1), eW (Sum.inr p.2.2))
      have hgUVW : Function.Injective gUVW := by
        intro x₁ x₂ h; cases x₁ with
        | inl p₁ => cases x₂ with
          | inl p₂ => exact congrArg Sum.inl (Prod.ext (Sum.inl.inj (eU.injective (congrArg Prod.fst h))) (Prod.ext (Sum.inl.inj (eV.injective (congrArg (fun q => q.2.1) h))) (Sum.inl.inj (eW.injective (congrArg (fun q => q.2.2) h)))))
          | inr p₂ => exact absurd (eW.injective (congrArg (fun q => q.2.2) h)) (by simp)
        | inr p₁ => cases x₂ with
          | inl p₂ => exact absurd (eW.injective (congrArg (fun q => q.2.2) h)) (by simp)
          | inr p₂ => exact congrArg Sum.inr (Prod.ext (Sum.inr.inj (eU.injective (congrArg Prod.fst h))) (Prod.ext (Sum.inr.inj (eV.injective (congrArg (fun q => q.2.1) h))) (Sum.inr.inj (eW.injective (congrArg (fun q => q.2.2) h)))))
      have h1 := shannonEntropy_disjoint_pushforward ha hb hab P₁ P₂ (fun t => (t.2.1, t.1)) (fun t => (t.2.1, t.1)) gUW hgUW
      have h2 := shannonEntropy_disjoint_pushforward ha hb hab P₁ P₂ (fun t => (t.2.2.1, t.1)) (fun t => (t.2.2.1, t.1)) gVW hgVW
      have h3 := shannonEntropy_disjoint_pushforward ha hb hab P₁ P₂ (fun t => (t.2.1, t.2.2.1, t.1)) (fun t => (t.2.1, t.2.2.1, t.1)) gUVW hgUVW
      have h4 := shannonEntropy_disjoint_pushforward ha hb hab P₁ P₂ (fun t => t.1) (fun t => t.1) eW eW.injective
      have hm1 : Psum.map ((fun t : Fin (kU₁ + kU₂) × Fin (kV₁ + kV₂) × Fin (kW₁ + kW₂) => (t.1, t.2.2)) ∘
          (fun t : Fin (kW₁ + kW₂) × Fin (kU₁ + kU₂) × Fin (kV₁ + kV₂) × Bool => (t.2.1, t.2.2.1, t.1)) ∘ emb) =
          Psum.map (fun s => match s with | Sum.inl t => gUW (Sum.inl (t.2.1, t.1)) | Sum.inr t => gUW (Sum.inr (t.2.1, t.1))) := by
        congr 1; funext s; cases s <;> rfl
      have hm2 : Psum.map ((fun t : Fin (kU₁ + kU₂) × Fin (kV₁ + kV₂) × Fin (kW₁ + kW₂) => (t.2.1, t.2.2)) ∘
          (fun t : Fin (kW₁ + kW₂) × Fin (kU₁ + kU₂) × Fin (kV₁ + kV₂) × Bool => (t.2.1, t.2.2.1, t.1)) ∘ emb) =
          Psum.map (fun s => match s with | Sum.inl t => gVW (Sum.inl (t.2.2.1, t.1)) | Sum.inr t => gVW (Sum.inr (t.2.2.1, t.1))) := by
        congr 1; funext s; cases s <;> rfl
      have hm3 : Psum.map ((fun t : Fin (kW₁ + kW₂) × Fin (kU₁ + kU₂) × Fin (kV₁ + kV₂) × Bool => (t.2.1, t.2.2.1, t.1)) ∘ emb) =
          Psum.map (fun s => match s with | Sum.inl t => gUVW (Sum.inl (t.2.1, t.2.2.1, t.1)) | Sum.inr t => gUVW (Sum.inr (t.2.1, t.2.2.1, t.1))) := by
        congr 1; funext s; cases s <;> rfl
      have hm4 : Psum.map ((fun t : Fin (kU₁ + kU₂) × Fin (kV₁ + kV₂) × Fin (kW₁ + kW₂) => t.2.2) ∘
          (fun t : Fin (kW₁ + kW₂) × Fin (kU₁ + kU₂) × Fin (kV₁ + kV₂) × Bool => (t.2.1, t.2.2.1, t.1)) ∘ emb) =
          Psum.map (fun s => match s with | Sum.inl t => eW (Sum.inl t.1) | Sum.inr t => eW (Sum.inr t.1)) := by
        congr 1; funext s; cases s <;> rfl
      rw [hm1, hm2, hm3, hm4]
      have hh1 : shannonEntropy (Psum.map (fun s => match s with | Sum.inl t => gUW (Sum.inl (t.2.1, t.1)) | Sum.inr t => gUW (Sum.inr (t.2.1, t.1)))) =
          negPLogP a + negPLogP b + a * shannonEntropy (P₁.map (fun t => (t.2.1, t.1))) + b * shannonEntropy (P₂.map (fun t => (t.2.1, t.1))) := by
        convert h1 using 2; exact probDist_eq_of_pmf_eq fun _ => by simp only [ProbDist.map, Psum]; refine Finset.sum_congr rfl fun s _ => by cases s <;> simp
      have hh2 : shannonEntropy (Psum.map (fun s => match s with | Sum.inl t => gVW (Sum.inl (t.2.2.1, t.1)) | Sum.inr t => gVW (Sum.inr (t.2.2.1, t.1)))) =
          negPLogP a + negPLogP b + a * shannonEntropy (P₁.map (fun t => (t.2.2.1, t.1))) + b * shannonEntropy (P₂.map (fun t => (t.2.2.1, t.1))) := by
        convert h2 using 2; exact probDist_eq_of_pmf_eq fun _ => by simp only [ProbDist.map, Psum]; refine Finset.sum_congr rfl fun s _ => by cases s <;> simp
      have hh3 : shannonEntropy (Psum.map (fun s => match s with | Sum.inl t => gUVW (Sum.inl (t.2.1, t.2.2.1, t.1)) | Sum.inr t => gUVW (Sum.inr (t.2.1, t.2.2.1, t.1)))) =
          negPLogP a + negPLogP b + a * shannonEntropy (P₁.map (fun t => (t.2.1, t.2.2.1, t.1))) + b * shannonEntropy (P₂.map (fun t => (t.2.1, t.2.2.1, t.1))) := by
        convert h3 using 2; exact probDist_eq_of_pmf_eq fun _ => by simp only [ProbDist.map, Psum]; refine Finset.sum_congr rfl fun s _ => by cases s <;> simp
      have hh4 : shannonEntropy (Psum.map (fun s => match s with | Sum.inl t => eW (Sum.inl t.1) | Sum.inr t => eW (Sum.inr t.1))) =
          negPLogP a + negPLogP b + a * shannonEntropy (P₁.map (fun t => t.1)) + b * shannonEntropy (P₂.map (fun t => t.1)) := by
        convert h4 using 2; exact probDist_eq_of_pmf_eq fun _ => by simp only [ProbDist.map, Psum]; refine Finset.sum_congr rfl fun s _ => by cases s <;> simp
      rw [hh1, hh2, hh3, hh4]
      simp only [Function.comp_def]; ring
    unfold martonWeightedFunc
    dsimp only
    rw [hIUY, hIVZ, hIUV]
    nlinarith [hα.1, hα.2]

/-- **Theorem 6(a), concavity of `ℓ_C^α` on `[0, 1]` via time sharing:** -/
theorem fixedInputMartonL_concave {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BroadcastChannel Bool Y Z) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fixedInputMartonL C α) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [smul_eq_mul]
  have hp_mem : a * p₁ + b * p₂ ∈ Set.Icc (0 : ℝ) 1 := convex_Icc (0 : ℝ) 1 hp₁ hp₂ ha hb hab
  have hne : ∀ q ∈ Set.Icc (0 : ℝ) 1,
      { v : ℝ | ∃ (kW kU kV : ℕ) (P : ProbDist (Fin kW × Fin kU × Fin kV × Bool)),
        (P.map (fun t => t.2.2.2)).pmf true = q ∧ v = martonWeightedFunc C α P }.Nonempty := by
    intro q hq
    let P0 : ProbDist (Fin 1 × Fin 1 × Fin 1 × Bool) :=
      (ProbDist.bernoulli q hq.1 hq.2).map (fun x => (0, 0, 0, x))
    refine ⟨martonWeightedFunc C α P0, 1, 1, 1, P0, ?_, rfl⟩
    have hm : P0.map (fun t => t.2.2.2) = ProbDist.bernoulli q hq.1 hq.2 := by
      rw [Bridge.map_comp_eq]
      classical
      refine probDist_eq_of_pmf_eq fun x => ?_
      unfold ProbDist.map; dsimp only
      rw [Finset.sum_eq_single x]
      · simp
      · intro x' _ hx'; simp [hx']
      · intro h'; exact absurd (Finset.mem_univ _) h'
    rw [hm]; simp [ProbDist.bernoulli]
  have hbdd : BddAbove { v : ℝ | ∃ (kW kU kV : ℕ) (P : ProbDist (Fin kW × Fin kU × Fin kV × Bool)),
      (P.map (fun t => t.2.2.2)).pmf true = a * p₁ + b * p₂ ∧ v = martonWeightedFunc C α P } := by
    refine ⟨binaryEntropy (a * p₁ + b * p₂), ?_⟩
    rintro v ⟨kW, kU, kV, P, hpm, rfl⟩
    calc martonWeightedFunc C α P
        ≤ C.mutualInfo (P.map (fun t => t.2.2.2)) := martonWeightedFunc_le_joint_mutualInfo C hα0 hα1 P
      _ ≤ binaryEntropy ((P.map (fun t => t.2.2.2)).pmf true) := dmc_mutualInfo_le_binaryEntropy C _
      _ = binaryEntropy (a * p₁ + b * p₂) := by rw [hpm]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨v₁, ⟨kW₁, kU₁, kV₁, P₁, hpm₁, rfl⟩, hv₁⟩ :=
    exists_lt_of_lt_csSup (hne p₁ hp₁) (show fixedInputMartonL C α p₁ - ε < fixedInputMartonL C α p₁ by linarith)
  obtain ⟨v₂, ⟨kW₂, kU₂, kV₂, P₂, hpm₂, rfl⟩, hv₂⟩ :=
    exists_lt_of_lt_csSup (hne p₂ hp₂) (show fixedInputMartonL C α p₂ - ε < fixedInputMartonL C α p₂ by linarith)
  obtain ⟨kW, kU, kV, Pmix, hpm_mix, hle_mix⟩ := martonWeightedFunc_timeSharing C ha hb hab P₁ P₂
  rw [hpm₁, hpm₂] at hpm_mix
  have hsup : martonWeightedFunc C α Pmix ≤ fixedInputMartonL C α (a * p₁ + b * p₂) :=
    le_csSup hbdd ⟨kW, kU, kV, Pmix, hpm_mix, rfl⟩
  have h1 := hle_mix α ⟨hα0, hα1⟩
  nlinarith

/-- **Theorem 6(a), concavity of `m_C` on `[0, 1]` via time sharing:** -/
theorem fixedInputMartonM_concave {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BroadcastChannel Bool Y Z) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fixedInputMartonM C) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [smul_eq_mul]
  have hp_mem : a * p₁ + b * p₂ ∈ Set.Icc (0 : ℝ) 1 := convex_Icc (0 : ℝ) 1 hp₁ hp₂ ha hb hab
  have hne : ∀ q ∈ Set.Icc (0 : ℝ) 1,
      { v : ℝ | ∃ (kW kU kV : ℕ) (P : ProbDist (Fin kW × Fin kU × Fin kV × Bool)),
        (P.map (fun t => t.2.2.2)).pmf true = q ∧
        v = min (martonWeightedFunc C 1 P) (martonWeightedFunc C 0 P) }.Nonempty := by
    intro q hq
    let P0 : ProbDist (Fin 1 × Fin 1 × Fin 1 × Bool) :=
      (ProbDist.bernoulli q hq.1 hq.2).map (fun x => (0, 0, 0, x))
    refine ⟨min (martonWeightedFunc C 1 P0) (martonWeightedFunc C 0 P0), 1, 1, 1, P0, ?_, rfl⟩
    have hm : P0.map (fun t => t.2.2.2) = ProbDist.bernoulli q hq.1 hq.2 := by
      rw [Bridge.map_comp_eq]
      classical
      refine probDist_eq_of_pmf_eq fun x => ?_
      unfold ProbDist.map; dsimp only
      rw [Finset.sum_eq_single x]
      · simp
      · intro x' _ hx'; simp [hx']
      · intro h'; exact absurd (Finset.mem_univ _) h'
    rw [hm]; simp [ProbDist.bernoulli]
  have hbdd : BddAbove { v : ℝ | ∃ (kW kU kV : ℕ) (P : ProbDist (Fin kW × Fin kU × Fin kV × Bool)),
      (P.map (fun t => t.2.2.2)).pmf true = a * p₁ + b * p₂ ∧
      v = min (martonWeightedFunc C 1 P) (martonWeightedFunc C 0 P) } := by
    refine ⟨binaryEntropy (a * p₁ + b * p₂), ?_⟩
    rintro v ⟨kW, kU, kV, P, hpm, rfl⟩
    calc min (martonWeightedFunc C 1 P) (martonWeightedFunc C 0 P)
        ≤ martonWeightedFunc C 1 P := min_le_left _ _
      _ ≤ C.mutualInfo (P.map (fun t => t.2.2.2)) := martonWeightedFunc_le_joint_mutualInfo C zero_le_one le_rfl P
      _ ≤ binaryEntropy ((P.map (fun t => t.2.2.2)).pmf true) := dmc_mutualInfo_le_binaryEntropy C _
      _ = binaryEntropy (a * p₁ + b * p₂) := by rw [hpm]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨v₁, ⟨kW₁, kU₁, kV₁, P₁, hpm₁, rfl⟩, hv₁⟩ :=
    exists_lt_of_lt_csSup (hne p₁ hp₁) (show fixedInputMartonM C p₁ - ε < fixedInputMartonM C p₁ by linarith)
  obtain ⟨v₂, ⟨kW₂, kU₂, kV₂, P₂, hpm₂, rfl⟩, hv₂⟩ :=
    exists_lt_of_lt_csSup (hne p₂ hp₂) (show fixedInputMartonM C p₂ - ε < fixedInputMartonM C p₂ by linarith)
  obtain ⟨kW, kU, kV, Pmix, hpm_mix, hle_mix⟩ := martonWeightedFunc_timeSharing C ha hb hab P₁ P₂
  rw [hpm₁, hpm₂] at hpm_mix
  have hsup : min (martonWeightedFunc C 1 Pmix) (martonWeightedFunc C 0 Pmix) ≤
      fixedInputMartonM C (a * p₁ + b * p₂) :=
    le_csSup hbdd ⟨kW, kU, kV, Pmix, hpm_mix, rfl⟩
  have h1 := hle_mix 1 ⟨zero_le_one, le_rfl⟩
  have h0 := hle_mix 0 ⟨le_rfl, zero_le_one⟩
  have hmin : a * min (martonWeightedFunc C 1 P₁) (martonWeightedFunc C 0 P₁) +
      b * min (martonWeightedFunc C 1 P₂) (martonWeightedFunc C 0 P₂) ≤
      min (martonWeightedFunc C 1 Pmix) (martonWeightedFunc C 0 Pmix) := by
    refine le_min ?_ ?_
    · have := min_le_left (martonWeightedFunc C 1 P₁) (martonWeightedFunc C 0 P₁)
      have := min_le_left (martonWeightedFunc C 1 P₂) (martonWeightedFunc C 0 P₂)
      nlinarith
    · have := min_le_right (martonWeightedFunc C 1 P₁) (martonWeightedFunc C 0 P₁)
      have := min_le_right (martonWeightedFunc C 1 P₂) (martonWeightedFunc C 0 P₂)
      nlinarith
  nlinarith

/-- **Theorem 6(a), channel-level supergradient slope bound for `ℓ_C^α` and `m_C`:** -/
theorem fixedInputMarton_supergrad_slope_bound {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BroadcastChannel Bool Y Z) {α p g : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hp0 : 0 < p) (hp1 : p < 1) :
    (IsSupergradOnUnit (fixedInputMartonL C α) p g →
      -binaryEntropy p / (1 - p) ≤ g ∧ g ≤ binaryEntropy p / p ∧ |g| ≤ binarySlopeBound p) ∧
    (IsSupergradOnUnit (fixedInputMartonM C) p g →
      -binaryEntropy p / (1 - p) ≤ g ∧ g ≤ binaryEntropy p / p ∧ |g| ≤ binarySlopeBound p) := by
  refine ⟨fun hg => supergrad_slope_bound hp0 hp1
    (fun q hq => le_trans (fixedInputMarton_bounds C hα0 hα1 hq.1 hq.2).1
      (fixedInputMarton_bounds C hα0 hα1 hq.1 hq.2).2.1)
    (fun q hq => le_trans (fixedInputMarton_bounds C hα0 hα1 hq.1 hq.2).2.2.1
      (fixedInputMarton_bounds C hα0 hα1 hq.1 hq.2).2.2.2) hg,
    fun hg => supergrad_slope_bound hp0 hp1
    (fun q hq => (fixedInputMarton_bounds C hα0 hα1 hq.1 hq.2).1)
    (fun q hq => le_trans (fixedInputMarton_bounds C hα0 hα1 hq.1 hq.2).2.1
      (le_trans (fixedInputMarton_bounds C hα0 hα1 hq.1 hq.2).2.2.1
        (fixedInputMarton_bounds C hα0 hα1 hq.1 hq.2).2.2.2)) hg⟩

/-- Receiver-revealed mixture channel `T' = λ T ⊕ (1 - λ) C` sharing input `X`:
with probability `λ` both receivers observe `T`'s outputs tagged `Sum.inl`, and with probability
`1 - λ` both receivers observe `C`'s outputs tagged `Sum.inr`. -/
def receiverRevealedMix {X YT ZT YC ZC : Type*}
    [Fintype X] [Fintype YT] [Fintype ZT] [Fintype YC] [Fintype ZC]
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (T : BroadcastChannel X YT ZT) (C : BroadcastChannel X YC ZC) :
    BroadcastChannel X (YT ⊕ YC) (ZT ⊕ ZC) where
  trans x yz := match yz with
    | (Sum.inl y, Sum.inl z) => lam * T.trans x (y, z)
    | (Sum.inr y, Sum.inr z) => (1 - lam) * C.trans x (y, z)
    | _ => 0
  nonneg x yz := by
    rcases yz with ⟨y | y, z | z⟩
    · exact mul_nonneg h0 (T.nonneg x (y, z))
    · exact le_rfl
    · exact le_rfl
    · exact mul_nonneg (by linarith) (C.nonneg x (y, z))
  sum_one x := by
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
    simp_rw [Fintype.sum_sum_type]
    simp only [Finset.sum_const_zero, add_zero, zero_add]
    have h1 : (∑ y : YT, ∑ z : ZT, lam * T.trans x (y, z)) = lam := by
      simp_rw [← Finset.mul_sum]; rw [← Fintype.sum_prod_type, T.sum_one x, mul_one]
    have h2 : (∑ y : YC, ∑ z : ZC, (1 - lam) * C.trans x (y, z)) = 1 - lam := by
      simp_rw [← Finset.mul_sum]; rw [← Fintype.sum_prod_type, C.sum_one x, mul_one]
    rw [h1, h2]; ring

private lemma bcMartonJoint_IWY_fst {X Y₀ Z₀ W₀ U V : Type*}
    [Fintype X] [Fintype Y₀] [Fintype Z₀] [Fintype W₀] [Fintype U] [Fintype V]
    (W₀' : BroadcastChannel X Y₀ Z₀) (P : ProbDist (W₀ × U × V × X)) :
    ((bcMartonJoint W₀' P).map (fun z => (z.1.1, z.2.1))).fst = P.map (fun t => t.1) := by
  rw [probDist_map_pair_fst]
  trans ((bcMartonJoint W₀' P).map Prod.fst).map (fun t => t.1)
  · rw [Bridge.map_comp_eq]; rfl
  · rw [bcMartonJoint_map_fst]

private lemma bcMartonJoint_IWY_snd {X Y₀ Z₀ W₀ U V : Type*}
    [Fintype X] [Fintype Y₀] [Fintype Z₀] [Fintype W₀] [Fintype U] [Fintype V]
    (W₀' : BroadcastChannel X Y₀ Z₀) (P : ProbDist (W₀ × U × V × X)) :
    shannonEntropy ((bcMartonJoint W₀' P).map (fun z => (z.1.1, z.2.1))).snd =
    shannonEntropy ((bcMartonJoint W₀' P).map (fun z => ((), z.2.1))) := by
  rw [probDist_map_pair_snd]
  have h1 : (bcMartonJoint W₀' P).map (fun z => z.2.1) =
      ((bcMartonJoint W₀' P).map (fun z => ((), z.2.1))).map (Equiv.punitProd Y₀) := by
    rw [Bridge.map_comp_eq]; rfl
  rw [h1, Bridge.shannonEntropy_map_equiv (Equiv.punitProd Y₀)]

private lemma bcMartonJoint_IWZ_fst {X Y₀ Z₀ W₀ U V : Type*}
    [Fintype X] [Fintype Y₀] [Fintype Z₀] [Fintype W₀] [Fintype U] [Fintype V]
    (W₀' : BroadcastChannel X Y₀ Z₀) (P : ProbDist (W₀ × U × V × X)) :
    ((bcMartonJoint W₀' P).map (fun z => (z.1.1, z.2.2))).fst = P.map (fun t => t.1) := by
  rw [probDist_map_pair_fst]
  trans ((bcMartonJoint W₀' P).map Prod.fst).map (fun t => t.1)
  · rw [Bridge.map_comp_eq]; rfl
  · rw [bcMartonJoint_map_fst]

private lemma bcMartonJoint_IWZ_snd {X Y₀ Z₀ W₀ U V : Type*}
    [Fintype X] [Fintype Y₀] [Fintype Z₀] [Fintype W₀] [Fintype U] [Fintype V]
    (W₀' : BroadcastChannel X Y₀ Z₀) (P : ProbDist (W₀ × U × V × X)) :
    shannonEntropy ((bcMartonJoint W₀' P).map (fun z => (z.1.1, z.2.2))).snd =
    shannonEntropy ((bcMartonJoint W₀' P).map (fun z => ((), z.2.2))) := by
  rw [probDist_map_pair_snd]
  have h1 : (bcMartonJoint W₀' P).map (fun z => z.2.2) =
      ((bcMartonJoint W₀' P).map (fun z => ((), z.2.2))).map (Equiv.punitProd Z₀) := by
    rw [Bridge.map_comp_eq]; rfl
  rw [h1, Bridge.shannonEntropy_map_equiv (Equiv.punitProd Z₀)]

private lemma bcMartonJoint_IUY_eq {X Y₀ Z₀ W₀ U V : Type*}
    [Fintype X] [Fintype Y₀] [Fintype Z₀] [Fintype W₀] [Fintype U] [Fintype V]
    (W₀' : BroadcastChannel X Y₀ Z₀) (P : ProbDist (W₀ × U × V × X)) :
    condMutualInfo ((bcMartonJoint W₀' P).map (fun z => (z.1.2.1, z.2.1, z.1.1))) =
    shannonEntropy (P.map (fun t => (t.2.1, t.1))) +
    shannonEntropy ((bcMartonJoint W₀' P).map (fun z => (z.1.1, z.2.1))) -
    shannonEntropy ((bcMartonJoint W₀' P).map (fun z => ((z.1.2.1, z.1.1), z.2.1))) -
    shannonEntropy (P.map (fun t => t.1)) := by
  unfold condMutualInfo
  simp only [Bridge.map_comp_eq]
  have h1 : (bcMartonJoint W₀' P).map ((fun t : U × Y₀ × W₀ => (t.1, t.2.2)) ∘ fun z => (z.1.2.1, z.2.1, z.1.1)) =
      P.map (fun t => (t.2.1, t.1)) := by
    trans ((bcMartonJoint W₀' P).map Prod.fst).map (fun t => (t.2.1, t.1))
    · rw [Bridge.map_comp_eq]; rfl
    · rw [bcMartonJoint_map_fst]
  have h2 : (bcMartonJoint W₀' P).map ((fun t : U × Y₀ × W₀ => t.2.2) ∘ fun z => (z.1.2.1, z.2.1, z.1.1)) =
      P.map (fun t => t.1) := by
    trans ((bcMartonJoint W₀' P).map Prod.fst).map (fun t => t.1)
    · rw [Bridge.map_comp_eq]; rfl
    · rw [bcMartonJoint_map_fst]
  have h3 : (bcMartonJoint W₀' P).map ((fun t : U × Y₀ × W₀ => (t.2.1, t.2.2)) ∘ fun z => (z.1.2.1, z.2.1, z.1.1)) =
      ((bcMartonJoint W₀' P).map (fun z => (z.1.1, z.2.1))).map (Equiv.prodComm W₀ Y₀) := by
    rw [Bridge.map_comp_eq]; rfl
  let e : ((U × W₀) × Y₀) ≃ (U × Y₀ × W₀) :=
    { toFun := fun t => (t.1.1, t.2, t.1.2), invFun := fun t => ((t.1, t.2.2), t.2.1),
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl, right_inv := fun ⟨_, _, _⟩ => rfl }
  have h4 : (bcMartonJoint W₀' P).map (fun z => (z.1.2.1, z.2.1, z.1.1)) =
      ((bcMartonJoint W₀' P).map (fun z => ((z.1.2.1, z.1.1), z.2.1))).map e := by
    rw [Bridge.map_comp_eq]; rfl
  rw [h1, h2, h3, h4, Bridge.shannonEntropy_map_equiv (Equiv.prodComm W₀ Y₀),
    Bridge.shannonEntropy_map_equiv e]

private lemma bcMartonJoint_IVZ_eq {X Y₀ Z₀ W₀ U V : Type*}
    [Fintype X] [Fintype Y₀] [Fintype Z₀] [Fintype W₀] [Fintype U] [Fintype V]
    (W₀' : BroadcastChannel X Y₀ Z₀) (P : ProbDist (W₀ × U × V × X)) :
    condMutualInfo ((bcMartonJoint W₀' P).map (fun z => (z.1.2.2.1, z.2.2, z.1.1))) =
    shannonEntropy (P.map (fun t => (t.2.2.1, t.1))) +
    shannonEntropy ((bcMartonJoint W₀' P).map (fun z => (z.1.1, z.2.2))) -
    shannonEntropy ((bcMartonJoint W₀' P).map (fun z => ((z.1.2.2.1, z.1.1), z.2.2))) -
    shannonEntropy (P.map (fun t => t.1)) := by
  unfold condMutualInfo
  simp only [Bridge.map_comp_eq]
  have h1 : (bcMartonJoint W₀' P).map ((fun t : V × Z₀ × W₀ => (t.1, t.2.2)) ∘ fun z => (z.1.2.2.1, z.2.2, z.1.1)) =
      P.map (fun t => (t.2.2.1, t.1)) := by
    trans ((bcMartonJoint W₀' P).map Prod.fst).map (fun t => (t.2.2.1, t.1))
    · rw [Bridge.map_comp_eq]; rfl
    · rw [bcMartonJoint_map_fst]
  have h2 : (bcMartonJoint W₀' P).map ((fun t : V × Z₀ × W₀ => t.2.2) ∘ fun z => (z.1.2.2.1, z.2.2, z.1.1)) =
      P.map (fun t => t.1) := by
    trans ((bcMartonJoint W₀' P).map Prod.fst).map (fun t => t.1)
    · rw [Bridge.map_comp_eq]; rfl
    · rw [bcMartonJoint_map_fst]
  have h3 : (bcMartonJoint W₀' P).map ((fun t : V × Z₀ × W₀ => (t.2.1, t.2.2)) ∘ fun z => (z.1.2.2.1, z.2.2, z.1.1)) =
      ((bcMartonJoint W₀' P).map (fun z => (z.1.1, z.2.2))).map (Equiv.prodComm W₀ Z₀) := by
    rw [Bridge.map_comp_eq]; rfl
  let e : ((V × W₀) × Z₀) ≃ (V × Z₀ × W₀) :=
    { toFun := fun t => (t.1.1, t.2, t.1.2), invFun := fun t => ((t.1, t.2.2), t.2.1),
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl, right_inv := fun ⟨_, _, _⟩ => rfl }
  have h4 : (bcMartonJoint W₀' P).map (fun z => (z.1.2.2.1, z.2.2, z.1.1)) =
      ((bcMartonJoint W₀' P).map (fun z => ((z.1.2.2.1, z.1.1), z.2.2))).map e := by
    rw [Bridge.map_comp_eq]; rfl
  rw [h1, h2, h3, h4, Bridge.shannonEntropy_map_equiv (Equiv.prodComm W₀ Z₀),
    Bridge.shannonEntropy_map_equiv e]

private lemma shannonEntropy_receiverRevealedMix_Y {X YT ZT YC ZC W₀ U V A : Type*}
    [Fintype X] [Fintype YT] [Fintype ZT] [Fintype YC] [Fintype ZC]
    [Fintype W₀] [Fintype U] [Fintype V] [Fintype A]
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (T : BroadcastChannel X YT ZT) (C : BroadcastChannel X YC ZC)
    (P : ProbDist (W₀ × U × V × X)) (f : W₀ × U × V × X → A) :
    shannonEntropy ((bcMartonJoint (receiverRevealedMix lam h0 h1 T C) P).map (fun z => (f z.1, z.2.1))) =
    negPLogP lam + negPLogP (1 - lam) +
      lam * shannonEntropy ((bcMartonJoint T P).map (fun z => (f z.1, z.2.1))) +
      (1 - lam) * shannonEntropy ((bcMartonJoint C P).map (fun z => (f z.1, z.2.1))) := by
  classical
  have h1ml : 0 ≤ 1 - lam := by linarith
  have hsum_lam : lam + (1 - lam) = 1 := by ring
  let e : (A × YT) ⊕ (A × YC) ≃ A × (YT ⊕ YC) :=
    { toFun := fun s => match s with | Sum.inl p => (p.1, Sum.inl p.2) | Sum.inr p => (p.1, Sum.inr p.2)
      invFun := fun p => match p.2 with | Sum.inl y => Sum.inl (p.1, y) | Sum.inr y => Sum.inr (p.1, y)
      left_inv := fun s => by cases s <;> rfl
      right_inv := fun ⟨a, y⟩ => by cases y <;> rfl }
  let Q : ProbDist ((A × YT) ⊕ (A × YC)) :=
    ProbDist.sumMix h0 h1ml hsum_lam
      ((bcMartonJoint T P).map (fun z => (f z.1, z.2.1)))
      ((bcMartonJoint C P).map (fun z => (f z.1, z.2.1)))
  have hmap : (bcMartonJoint (receiverRevealedMix lam h0 h1 T C) P).map (fun z => (f z.1, z.2.1)) = Q.map e := by
    refine probDist_eq_of_pmf_eq fun ay => ?_
    rcases ay with ⟨a, y | y⟩
    · have hrhs : (Q.map e).pmf (a, Sum.inl y) = Q.pmf (Sum.inl (a, y)) := by
        unfold ProbDist.map; dsimp only
        rw [Finset.sum_eq_single (Sum.inl (a, y))]
        · simp [e]
        · intro s _ hs; rw [ite_eq_right]; intro heq; exact hs (e.injective (by simpa [e] using heq))
        · intro h'; exact absurd (Finset.mem_univ _) h'
      rw [hrhs]
      unfold Q ProbDist.sumMix ProbDist.map bcMartonJoint receiverRevealedMix
      dsimp only
      rw [Fintype.sum_prod_type]; conv_rhs => rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Fintype.sum_prod_type, Fintype.sum_sum_type]; conv_rhs => rw [Fintype.sum_prod_type, Finset.mul_sum]
      dsimp only
      conv_lhs => arg 2; rw [Finset.sum_eq_zero (fun y' _ => Finset.sum_eq_zero fun z' _ => by simp)]
      rw [add_zero]
      refine Finset.sum_congr rfl fun y' _ => ?_
      rw [Fintype.sum_sum_type, Finset.mul_sum]
      conv_lhs => arg 2; rw [Finset.sum_eq_zero (fun z' _ => by simp)]
      rw [add_zero]
      refine Finset.sum_congr rfl fun z' _ => ?_
      by_cases h : (f t, y') = (a, y)
      · rcases Prod.mk.inj h with ⟨hf, hy⟩; subst hy; simp [hf]; ring
      · have h' : ¬ ((f t, (Sum.inl y' : YT ⊕ YC)) = (a, Sum.inl y)) := by
          intro heq; rcases Prod.mk.inj heq with ⟨hf, hy⟩; exact h (Prod.ext hf (Sum.inl.inj hy))
        simp [h, h']
    · have hrhs : (Q.map e).pmf (a, Sum.inr y) = Q.pmf (Sum.inr (a, y)) := by
        unfold ProbDist.map; dsimp only
        rw [Finset.sum_eq_single (Sum.inr (a, y))]
        · simp [e]
        · intro s _ hs; rw [ite_eq_right]; intro heq; exact hs (e.injective (by simpa [e] using heq))
        · intro h'; exact absurd (Finset.mem_univ _) h'
      rw [hrhs]
      unfold Q ProbDist.sumMix ProbDist.map bcMartonJoint receiverRevealedMix
      dsimp only
      rw [Fintype.sum_prod_type]; conv_rhs => rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Fintype.sum_prod_type, Fintype.sum_sum_type]; conv_rhs => rw [Fintype.sum_prod_type, Finset.mul_sum]
      dsimp only
      rw [Finset.sum_eq_zero (fun y' _ => Finset.sum_eq_zero fun z' _ => by simp), zero_add]
      refine Finset.sum_congr rfl fun y' _ => ?_
      rw [Fintype.sum_sum_type, Finset.mul_sum]
      rw [Finset.sum_eq_zero (fun z' _ => by simp), zero_add]
      refine Finset.sum_congr rfl fun z' _ => ?_
      by_cases h : (f t, y') = (a, y)
      · rcases Prod.mk.inj h with ⟨hf, hy⟩; subst hy; simp [hf]; ring
      · have h' : ¬ ((f t, (Sum.inr y' : YT ⊕ YC)) = (a, Sum.inr y)) := by
          intro heq; rcases Prod.mk.inj heq with ⟨hf, hy⟩; exact h (Prod.ext hf (Sum.inr.inj hy))
        simp [h, h']
  rw [hmap, Bridge.shannonEntropy_map_equiv e]
  exact shannonEntropy_sum_mix h0 h1ml hsum_lam _ _

private lemma shannonEntropy_receiverRevealedMix_Z {X YT ZT YC ZC W₀ U V A : Type*}
    [Fintype X] [Fintype YT] [Fintype ZT] [Fintype YC] [Fintype ZC]
    [Fintype W₀] [Fintype U] [Fintype V] [Fintype A]
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (T : BroadcastChannel X YT ZT) (C : BroadcastChannel X YC ZC)
    (P : ProbDist (W₀ × U × V × X)) (f : W₀ × U × V × X → A) :
    shannonEntropy ((bcMartonJoint (receiverRevealedMix lam h0 h1 T C) P).map (fun z => (f z.1, z.2.2))) =
    negPLogP lam + negPLogP (1 - lam) +
      lam * shannonEntropy ((bcMartonJoint T P).map (fun z => (f z.1, z.2.2))) +
      (1 - lam) * shannonEntropy ((bcMartonJoint C P).map (fun z => (f z.1, z.2.2))) := by
  classical
  have h1ml : 0 ≤ 1 - lam := by linarith
  have hsum_lam : lam + (1 - lam) = 1 := by ring
  let e : (A × ZT) ⊕ (A × ZC) ≃ A × (ZT ⊕ ZC) :=
    { toFun := fun s => match s with | Sum.inl p => (p.1, Sum.inl p.2) | Sum.inr p => (p.1, Sum.inr p.2)
      invFun := fun p => match p.2 with | Sum.inl z => Sum.inl (p.1, z) | Sum.inr z => Sum.inr (p.1, z)
      left_inv := fun s => by cases s <;> rfl
      right_inv := fun ⟨a, z⟩ => by cases z <;> rfl }
  let Q : ProbDist ((A × ZT) ⊕ (A × ZC)) :=
    ProbDist.sumMix h0 h1ml hsum_lam
      ((bcMartonJoint T P).map (fun z => (f z.1, z.2.2)))
      ((bcMartonJoint C P).map (fun z => (f z.1, z.2.2)))
  have hmap : (bcMartonJoint (receiverRevealedMix lam h0 h1 T C) P).map (fun z => (f z.1, z.2.2)) = Q.map e := by
    refine probDist_eq_of_pmf_eq fun az => ?_
    rcases az with ⟨a, z | z⟩
    · have hrhs : (Q.map e).pmf (a, Sum.inl z) = Q.pmf (Sum.inl (a, z)) := by
        unfold ProbDist.map; dsimp only
        rw [Finset.sum_eq_single (Sum.inl (a, z))]
        · simp [e]
        · intro s _ hs; rw [ite_eq_right]; intro heq; exact hs (e.injective (by simpa [e] using heq))
        · intro h'; exact absurd (Finset.mem_univ _) h'
      rw [hrhs]
      unfold Q ProbDist.sumMix ProbDist.map bcMartonJoint receiverRevealedMix
      dsimp only
      rw [Fintype.sum_prod_type]; conv_rhs => rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Fintype.sum_prod_type, Fintype.sum_sum_type]; conv_rhs => rw [Fintype.sum_prod_type, Finset.mul_sum]
      dsimp only
      conv_lhs => arg 2; rw [Finset.sum_eq_zero (fun y' _ => Finset.sum_eq_zero fun z' _ => by cases z' <;> simp)]
      rw [add_zero]
      refine Finset.sum_congr rfl fun y' _ => ?_
      rw [Fintype.sum_sum_type, Finset.mul_sum]
      conv_lhs => arg 2; rw [Finset.sum_eq_zero (fun z' _ => by simp)]
      rw [add_zero]
      refine Finset.sum_congr rfl fun z' _ => ?_
      by_cases h : (f t, z') = (a, z)
      · rcases Prod.mk.inj h with ⟨hf, hz⟩; subst hz; simp [hf]; ring
      · have h' : ¬ ((f t, (Sum.inl z' : ZT ⊕ ZC)) = (a, Sum.inl z)) := by
          intro heq; rcases Prod.mk.inj heq with ⟨hf, hz⟩; exact h (Prod.ext hf (Sum.inl.inj hz))
        simp [h, h']
    · have hrhs : (Q.map e).pmf (a, Sum.inr z) = Q.pmf (Sum.inr (a, z)) := by
        unfold ProbDist.map; dsimp only
        rw [Finset.sum_eq_single (Sum.inr (a, z))]
        · simp [e]
        · intro s _ hs; rw [ite_eq_right]; intro heq; exact hs (e.injective (by simpa [e] using heq))
        · intro h'; exact absurd (Finset.mem_univ _) h'
      rw [hrhs]
      unfold Q ProbDist.sumMix ProbDist.map bcMartonJoint receiverRevealedMix
      dsimp only
      rw [Fintype.sum_prod_type]; conv_rhs => rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Fintype.sum_prod_type, Fintype.sum_sum_type]; conv_rhs => rw [Fintype.sum_prod_type, Finset.mul_sum]
      dsimp only
      rw [Finset.sum_eq_zero (fun y' _ => Finset.sum_eq_zero fun z' _ => by cases z' <;> simp), zero_add]
      refine Finset.sum_congr rfl fun y' _ => ?_
      rw [Fintype.sum_sum_type, Finset.mul_sum]
      rw [Finset.sum_eq_zero (fun z' _ => by simp), zero_add]
      refine Finset.sum_congr rfl fun z' _ => ?_
      by_cases h : (f t, z') = (a, z)
      · rcases Prod.mk.inj h with ⟨hf, hz⟩; subst hz; simp [hf]; ring
      · have h' : ¬ ((f t, (Sum.inr z' : ZT ⊕ ZC)) = (a, Sum.inr z)) := by
          intro heq; rcases Prod.mk.inj heq with ⟨hf, hz⟩; exact h (Prod.ext hf (Sum.inr.inj hz))
        simp [h, h']
  rw [hmap, Bridge.shannonEntropy_map_equiv e]
  exact shannonEntropy_sum_mix h0 h1ml hsum_lam _ _

/-- Exact additivity of `martonWeightedFunc` on a receiver-revealed mixture channel `λ T ⊕ (1 - λ) C`. -/
theorem martonWeightedFunc_receiverRevealedMix {X YT ZT YC ZC W₀ U V : Type*}
    [Fintype X] [Fintype YT] [Fintype ZT] [Fintype YC] [Fintype ZC]
    [Fintype W₀] [Fintype U] [Fintype V]
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (T : BroadcastChannel X YT ZT) (C : BroadcastChannel X YC ZC)
    (α : ℝ) (P : ProbDist (W₀ × U × V × X)) :
    martonWeightedFunc (receiverRevealedMix lam h0 h1 T C) α P =
      lam * martonWeightedFunc T α P + (1 - lam) * martonWeightedFunc C α P := by
  set T' := receiverRevealedMix lam h0 h1 T C
  set J' := bcMartonJoint T' P
  set JT := bcMartonJoint T P
  set JC := bcMartonJoint C P
  have hIWY : mutualInfo (J'.map (fun z => (z.1.1, z.2.1))) =
      lam * mutualInfo (JT.map (fun z => (z.1.1, z.2.1))) +
      (1 - lam) * mutualInfo (JC.map (fun z => (z.1.1, z.2.1))) := by
    unfold mutualInfo
    rw [bcMartonJoint_IWY_fst T' P, bcMartonJoint_IWY_fst T P, bcMartonJoint_IWY_fst C P,
      bcMartonJoint_IWY_snd T' P, bcMartonJoint_IWY_snd T P, bcMartonJoint_IWY_snd C P,
      shannonEntropy_receiverRevealedMix_Y lam h0 h1 T C P (fun _ => ()),
      shannonEntropy_receiverRevealedMix_Y lam h0 h1 T C P (fun t => t.1)]
    ring
  have hIWZ : mutualInfo (J'.map (fun z => (z.1.1, z.2.2))) =
      lam * mutualInfo (JT.map (fun z => (z.1.1, z.2.2))) +
      (1 - lam) * mutualInfo (JC.map (fun z => (z.1.1, z.2.2))) := by
    unfold mutualInfo
    rw [bcMartonJoint_IWZ_fst T' P, bcMartonJoint_IWZ_fst T P, bcMartonJoint_IWZ_fst C P,
      bcMartonJoint_IWZ_snd T' P, bcMartonJoint_IWZ_snd T P, bcMartonJoint_IWZ_snd C P,
      shannonEntropy_receiverRevealedMix_Z lam h0 h1 T C P (fun _ => ()),
      shannonEntropy_receiverRevealedMix_Z lam h0 h1 T C P (fun t => t.1)]
    ring
  have hIUY : condMutualInfo (J'.map (fun z => (z.1.2.1, z.2.1, z.1.1))) =
      lam * condMutualInfo (JT.map (fun z => (z.1.2.1, z.2.1, z.1.1))) +
      (1 - lam) * condMutualInfo (JC.map (fun z => (z.1.2.1, z.2.1, z.1.1))) := by
    rw [bcMartonJoint_IUY_eq T' P, bcMartonJoint_IUY_eq T P, bcMartonJoint_IUY_eq C P,
      shannonEntropy_receiverRevealedMix_Y lam h0 h1 T C P (fun t => t.1),
      shannonEntropy_receiverRevealedMix_Y lam h0 h1 T C P (fun t => (t.2.1, t.1))]
    ring
  have hIVZ : condMutualInfo (J'.map (fun z => (z.1.2.2.1, z.2.2, z.1.1))) =
      lam * condMutualInfo (JT.map (fun z => (z.1.2.2.1, z.2.2, z.1.1))) +
      (1 - lam) * condMutualInfo (JC.map (fun z => (z.1.2.2.1, z.2.2, z.1.1))) := by
    rw [bcMartonJoint_IVZ_eq T' P, bcMartonJoint_IVZ_eq T P, bcMartonJoint_IVZ_eq C P,
      shannonEntropy_receiverRevealedMix_Z lam h0 h1 T C P (fun t => t.1),
      shannonEntropy_receiverRevealedMix_Z lam h0 h1 T C P (fun t => (t.2.2.1, t.1))]
    ring
  unfold martonWeightedFunc
  dsimp only
  rw [hIWY, hIWZ, hIUY, hIVZ]
  ring

/-- **Theorem 6(b), subadditivity of `ℓ_{T'}^α` under receiver-revealed mixture:**
`ℓ_{λ T ⊕ (1 - λ) C}^α(p) ≤ λ ℓ_T^α(p) + (1 - λ) ℓ_C^α(p)`. -/
theorem fixedInputMartonL_receiverRevealedMix_le {YT ZT YC ZC : Type*}
    [Fintype YT] [Fintype ZT] [Fintype YC] [Fintype ZC]
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (T : BroadcastChannel Bool YT ZT) (C : BroadcastChannel Bool YC ZC)
    {α p : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    fixedInputMartonL (receiverRevealedMix lam h0 h1 T C) α p ≤
      lam * fixedInputMartonL T α p + (1 - lam) * fixedInputMartonL C α p := by
  have hne : { v : ℝ | ∃ (kW kU kV : ℕ) (P : ProbDist (Fin kW × Fin kU × Fin kV × Bool)),
      (P.map (fun t => t.2.2.2)).pmf true = p ∧
      v = martonWeightedFunc (receiverRevealedMix lam h0 h1 T C) α P }.Nonempty := by
    let P0 : ProbDist (Fin 1 × Fin 1 × Fin 1 × Bool) :=
      (ProbDist.bernoulli p hp0 hp1).map (fun x => (0, 0, 0, x))
    refine ⟨martonWeightedFunc (receiverRevealedMix lam h0 h1 T C) α P0, 1, 1, 1, P0, ?_, rfl⟩
    have hm : P0.map (fun t => t.2.2.2) = ProbDist.bernoulli p hp0 hp1 := by
      rw [Bridge.map_comp_eq]
      classical
      refine probDist_eq_of_pmf_eq fun x => ?_
      unfold ProbDist.map; dsimp only
      rw [Finset.sum_eq_single x]
      · simp
      · intro x' _ hx'; simp [hx']
      · intro h'; exact absurd (Finset.mem_univ _) h'
    rw [hm]; simp [ProbDist.bernoulli]
  have hbddT : BddAbove { v : ℝ | ∃ (kW kU kV : ℕ) (P : ProbDist (Fin kW × Fin kU × Fin kV × Bool)),
      (P.map (fun t => t.2.2.2)).pmf true = p ∧ v = martonWeightedFunc T α P } := by
    refine ⟨binaryEntropy p, ?_⟩
    rintro v ⟨kW, kU, kV, P, hpm, rfl⟩
    calc martonWeightedFunc T α P ≤ T.mutualInfo (P.map (fun t => t.2.2.2)) :=
          martonWeightedFunc_le_joint_mutualInfo T hα0 hα1 P
      _ ≤ binaryEntropy ((P.map (fun t => t.2.2.2)).pmf true) := dmc_mutualInfo_le_binaryEntropy T _
      _ = binaryEntropy p := by rw [hpm]
  have hbddC : BddAbove { v : ℝ | ∃ (kW kU kV : ℕ) (P : ProbDist (Fin kW × Fin kU × Fin kV × Bool)),
      (P.map (fun t => t.2.2.2)).pmf true = p ∧ v = martonWeightedFunc C α P } := by
    refine ⟨binaryEntropy p, ?_⟩
    rintro v ⟨kW, kU, kV, P, hpm, rfl⟩
    calc martonWeightedFunc C α P ≤ C.mutualInfo (P.map (fun t => t.2.2.2)) :=
          martonWeightedFunc_le_joint_mutualInfo C hα0 hα1 P
      _ ≤ binaryEntropy ((P.map (fun t => t.2.2.2)).pmf true) := dmc_mutualInfo_le_binaryEntropy C _
      _ = binaryEntropy p := by rw [hpm]
  refine csSup_le hne ?_
  rintro v ⟨kW, kU, kV, P, hpm, rfl⟩
  rw [martonWeightedFunc_receiverRevealedMix]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (le_csSup hbddT ⟨kW, kU, kV, P, hpm, rfl⟩) h0)
    (mul_le_mul_of_nonneg_left (le_csSup hbddC ⟨kW, kU, kV, P, hpm, rfl⟩) (by linarith))

/-- **Theorem 6(b), direct invocation on `ℓ_C^α`:**
If `f` is concave on `[0, 1]` with superdifferential gap `s > 0` at `p* ∈ (0, 1)` and `p*`
maximizes `λ f + (1 - λ) ℓ_C^α` on `[0, 1]`, then `1 - λ ≥ s / (s + S(p*))`. -/
theorem fixedInputMartonL_nonvanishing_shaping_weight {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BroadcastChannel Bool Y Z) {f : ℝ → ℝ} {α pstar lam s : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hp0 : 0 < pstar) (hp1 : pstar < 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hs : 0 < s)
    (hf_conc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) f)
    (hgap : ∀ g : ℝ, IsSupergradOnUnit f pstar g → s ≤ |g|)
    (hmax : ∀ q ∈ Set.Icc (0 : ℝ) 1,
      lam * f q + (1 - lam) * fixedInputMartonL C α q ≤
      lam * f pstar + (1 - lam) * fixedInputMartonL C α pstar) :
    s / (s + binarySlopeBound pstar) ≤ 1 - lam :=
  nonvanishing_shaping_weight hp0 hp1 hlam0 hlam1 hs hf_conc
    (fixedInputMartonL_concave C hα0 hα1)
    (fun q hq => le_trans (fixedInputMarton_bounds C hα0 hα1 hq.1 hq.2).1
      (fixedInputMarton_bounds C hα0 hα1 hq.1 hq.2).2.1)
    (fun q hq => le_trans (fixedInputMarton_bounds C hα0 hα1 hq.1 hq.2).2.2.1
      (fixedInputMarton_bounds C hα0 hα1 hq.1 hq.2).2.2.2)
    hgap hmax

/-- Theorem 6(b) with the gap defined as the distance to the superdifferential. -/
theorem nonvanishing_shaping_weight_infDist {f φ : ℝ → ℝ} {pstar lam : ℝ}
    (hp0 : 0 < pstar) (hp1 : pstar < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hf_conc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) f)
    (hφ_conc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) φ)
    (hφ_nonneg : ∀ q ∈ Set.Icc (0 : ℝ) 1, 0 ≤ φ q)
    (hφ_le : ∀ q ∈ Set.Icc (0 : ℝ) 1, φ q ≤ binaryEntropy q)
    (hmax : ∀ q ∈ Set.Icc (0 : ℝ) 1,
      lam * f q + (1 - lam) * φ q ≤ lam * f pstar + (1 - lam) * φ pstar) :
    let s := Metric.infDist (0 : ℝ) {g | IsSupergradOnUnit f pstar g}
    0 < s → s / (s + binarySlopeBound pstar) ≤ 1 - lam := by
  intro s hs
  refine nonvanishing_shaping_weight hp0 hp1 hlam0 hlam1 hs hf_conc hφ_conc hφ_nonneg hφ_le ?_ hmax
  intro g hg
  have h := Metric.infDist_le_dist_of_mem (x := (0 : ℝ))
    (show g ∈ {g | IsSupergradOnUnit f pstar g} from hg)
  simpa only [Real.dist_eq, zero_sub, abs_neg] using h

/-- **Theorem 6(c), direct channel-level midpoint optimality:**
For any skew-symmetric binary-input DMBC `T`, `m_T(p) ≤ m_T(1/2)` for all `p ∈ [0, 1]`. -/
theorem fixedInputMartonM_midpoint_optimal {Y Z : Type*} [Fintype Y] [Fintype Z]
    (T : BroadcastChannel Bool Y Z) (e : Y ≃ Z)
    (hskew : ∀ x y z, T.trans (!x) (y, z) = T.trans x (e.symm z, e y)) :
    ∀ p ∈ Set.Icc (0 : ℝ) 1, fixedInputMartonM T p ≤ fixedInputMartonM T (1 / 2) :=
  skew_symmetric_midpoint_optimal (fixedInputMartonM_concave T)
    (fun p hp => fixedInputMartonM_skew_symm T e hskew hp.1 hp.2)

private lemma mutualInfo_pair_left_chain {A W U Y : Type*}
    [Fintype A] [Fintype W] [Fintype U] [Fintype Y]
    (P : ProbDist A) (w : A → W) (u : A → U) (y : A → Y) :
    mutualInfo (P.map (fun a => ((w a, u a), y a))) =
      mutualInfo (P.map (fun a => (w a, y a))) +
        condMutualInfo (P.map (fun a => (u a, y a, w a))) := by
  unfold mutualInfo condMutualInfo
  simp only [probDist_map_pair_fst, probDist_map_pair_snd, Bridge.map_comp_eq,
    Function.comp_def]
  let e : ((W × U) × Y) ≃ (U × Y × W) :=
    { toFun := fun a => (a.1.2, a.2, a.1.1)
      invFun := fun a => ((a.2.2, a.1), a.2.1)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  have hUW : P.map (fun a => (u a, w a)) =
      (P.map (fun a => (w a, u a))).map (Equiv.prodComm W U) := by
    rw [Bridge.map_comp_eq]; rfl
  have hYW : P.map (fun a => (y a, w a)) =
      (P.map (fun a => (w a, y a))).map (Equiv.prodComm W Y) := by
    rw [Bridge.map_comp_eq]; rfl
  have hUYW : P.map (fun a => (u a, y a, w a)) =
      (P.map (fun a => ((w a, u a), y a))).map e := by
    rw [Bridge.map_comp_eq]; rfl
  rw [hUW, hYW, hUYW, Bridge.shannonEntropy_map_equiv (Equiv.prodComm W U),
    Bridge.shannonEntropy_map_equiv (Equiv.prodComm W Y), Bridge.shannonEntropy_map_equiv e]
  ring

/-- The maximum in Theorem 6(c) is attained at the midpoint. -/
theorem fixedInputMartonM_midpoint_isGreatest {Y Z : Type*} [Fintype Y] [Fintype Z]
    (T : BroadcastChannel Bool Y Z) (e : Y ≃ Z)
    (hskew : ∀ x y z, T.trans (!x) (y, z) = T.trans x (e.symm z, e y)) :
    IsGreatest (fixedInputMartonM T '' Set.Icc (0 : ℝ) 1) (fixedInputMartonM T (1 / 2)) := by
  refine ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact fixedInputMartonM_midpoint_optimal T e hskew p hp

/-- The unrestricted one-letter Marton inner bound is upper-bounded by the midpoint's
fixed-input value, so a fixed-input two-letter gain there also beats the unrestricted bound. -/
theorem martonSumRate_le_skew_symmetric_midpoint {Y Z : Type*} [Fintype Y] [Fintype Z]
    (T : BroadcastChannel Bool Y Z) (e : Y ≃ Z)
    (hskew : ∀ x y z, T.trans (!x) (y, z) = T.trans x (e.symm z, e y)) :
    martonSumRate T ≤ fixedInputMartonM T (1 / 2) := by
  have hclosed : IsClosed {q : ℝ × ℝ | q.1 + q.2 ≤ fixedInputMartonM T (1 / 2)} :=
    isClosed_le (continuous_fst.add continuous_snd) continuous_const
  have hregion : martonInnerBound T ⊆ {q : ℝ × ℝ | q.1 + q.2 ≤ fixedInputMartonM T (1 / 2)} := by
    unfold martonInnerBound
    apply closure_minimal _ hclosed
    rintro q ⟨_, _, kW, kU, kV, P, _, _, hsumY, hsumZ⟩
    let J := bcMartonJoint T P
    have hY := mutualInfo_pair_left_chain J (fun z => z.1.1) (fun z => z.1.2.1) (fun z => z.2.1)
    have hZ := mutualInfo_pair_left_chain J (fun z => z.1.1) (fun z => z.1.2.2.1) (fun z => z.2.2)
    change q.1 + q.2 ≤ mutualInfo (J.map (fun z => ((z.1.1, z.1.2.1), z.2.1))) +
      condMutualInfo (J.map (fun z => (z.1.2.2.1, z.2.2, z.1.1))) -
      condMutualInfo (P.map (fun t => (t.2.1, t.2.2.1, t.1))) at hsumY
    change q.1 + q.2 ≤ condMutualInfo (J.map (fun z => (z.1.2.1, z.2.1, z.1.1))) +
      mutualInfo (J.map (fun z => ((z.1.1, z.1.2.2.1), z.2.2))) -
      condMutualInfo (P.map (fun t => (t.2.1, t.2.2.1, t.1))) at hsumZ
    rw [hY] at hsumY
    rw [hZ] at hsumZ
    have hsum : q.1 + q.2 ≤ min (martonWeightedFunc T 1 P) (martonWeightedFunc T 0 P) := by
      unfold martonWeightedFunc
      norm_num only [sub_self, sub_zero, one_mul, zero_mul, add_zero, zero_add]
      exact le_min hsumY (by linarith only [hsumZ])
    let P_X := P.map (fun t => t.2.2.2)
    have hp : P_X.pmf true ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨P_X.nonneg true, ?_⟩
      have hs : P_X.pmf true + P_X.pmf false = 1 := by
        rw [← Fintype.sum_bool]
        exact P_X.sum_one
      linarith [P_X.nonneg false]
    have hbound : BddAbove {v : ℝ | ∃ (kW kU kV : ℕ)
        (Q : ProbDist (Fin kW × Fin kU × Fin kV × Bool)),
        (Q.map (fun t => t.2.2.2)).pmf true = P_X.pmf true ∧
          v = min (martonWeightedFunc T 1 Q) (martonWeightedFunc T 0 Q)} := by
      refine ⟨binaryEntropy (P_X.pmf true), ?_⟩
      rintro v ⟨kW', kU', kV', Q, hQ, rfl⟩
      calc
        min (martonWeightedFunc T 1 Q) (martonWeightedFunc T 0 Q) ≤
            martonWeightedFunc T 1 Q := min_le_left _ _
        _ ≤ T.mutualInfo (Q.map (fun t => t.2.2.2)) :=
          martonWeightedFunc_le_joint_mutualInfo T zero_le_one le_rfl Q
        _ ≤ binaryEntropy ((Q.map (fun t => t.2.2.2)).pmf true) := dmc_mutualInfo_le_binaryEntropy T _
        _ = binaryEntropy (P_X.pmf true) := by rw [hQ]
    exact hsum.trans ((le_csSup hbound ⟨kW, kU, kV, P, rfl, rfl⟩).trans
      (fixedInputMartonM_midpoint_optimal T e hskew (P_X.pmf true) hp))
  unfold martonSumRate
  refine Real.sSup_le ?_ ?_
  · rintro _ ⟨q, hq, rfl⟩
    exact hregion hq
  · exact (fixedInputMarton_bounds T zero_le_one le_rfl (by norm_num) (by norm_num)).1

/-- A two-letter Marton rate beating twice the fixed-input midpoint value of a skew-symmetric
channel also beats twice the unrestricted one-letter Marton sum rate. -/
theorem martonTwoLetterGain_of_skew_symmetric_midpoint {Y Z : Type*} [Fintype Y] [Fintype Z]
    (T : BroadcastChannel Bool Y Z) (e : Y ≃ Z)
    (hskew : ∀ x y z, T.trans (!x) (y, z) = T.trans x (e.symm z, e y))
    {p : ℝ × ℝ} (hp : p ∈ martonInnerBound (bcPower T 2))
    (hgain : 2 * fixedInputMartonM T (1 / 2) < p.1 + p.2) :
    2 * martonSumRate T < martonSumRate (bcPower T 2) := by
  have hbdd : BddAbove {s : ℝ | ∃ q ∈ martonInnerBound (bcPower T 2), s = q.1 + q.2} := by
    refine ⟨(bcPower T 2).capacity, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact BsscSumRateWindow.bcCapacityRegion_subset_sum_le _
      (Bridge.martonInnerBound_subset_bcCapacityRegion _ hq)
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (martonSumRate_le_skew_symmetric_midpoint T e hskew) (by norm_num))
    (hgain.trans_le (le_csSup hbdd ⟨p, hp, rfl⟩))

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.martonWeightedFunc_isLeast,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fixedInputMartonL_concave,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fixedInputMartonM_concave,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fixedInputMarton_bounds,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fixedInputMarton_supergrad_slope_bound,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fixedInputMartonL_receiverRevealedMix_le,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.nonvanishing_shaping_weight_infDist,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fixedInputMartonL_nonvanishing_shaping_weight,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fixedInputMartonM_skew_symm,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fixedInputMartonM_midpoint_isGreatest,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.martonTwoLetterGain_of_skew_symmetric_midpoint] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
