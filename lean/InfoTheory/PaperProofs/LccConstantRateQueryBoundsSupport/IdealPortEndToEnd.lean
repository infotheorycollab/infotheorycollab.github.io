import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.NoisyViewExtraction
import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.VariationalEndToEnd
import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.IdealPortBarrier
import Mathlib.Tactic

/-!
# End-to-End Formalization of Theorem 3 (Adaptive Simultaneous Obstruction & Ideal-Port Barrier)

Closes all 6 Handover sub-items for Theorem 3 (`thm:ideal-barrier`) directly on `AdaptiveCorrector`
and `NonadaptiveCorrector`:
1. `exists_many_hitting_sets`: asymptotic hitting-set existence for `≥ (1 - ρ) k` information-set
   targets via `exists_hitting_sets` (Lemma 2).
2. `leafSignedCorr_le_of_wStar`: discharges `hleaf_corr_high` from `fk_uniform_packing_bound` +
   `mul_rpow_div_mono` + `leafSignedCorr_eq_mul_posteriorBias`.
3. `contractedWStar`, `contractedMinRecoveryLen`, `contractedWStar_le_wStar`,
   `contractedMinRecoveryLen_ge`: explicit binary matroid contraction `M / J` and its exact
   contraction-based `isNonIdealContract` predicate.
4. `adaptive_simultaneous_obstruction_end_to_end`: Theorem 3, Part 2 (eq. (12)) directly on
   `AdaptiveCorrector`.
5. `nonadaptive_simultaneous_obstruction_end_to_end`: Theorem 3, Part 2 nonadaptive variant with
   `2^((v - 1) / 2)` via Parseval + Cauchy–Schwarz.
6. `adaptive_ideal_port_barrier_end_to_end` & `adaptive_sub_loglog_converse`: Theorem 3, Part 3
   (eqs. (13)–(14)) and the `q = o(log n log log n)` converse directly on `AdaptiveCorrector`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport

open Finset Classical
open InfoTheory.Solutions.LocallyCorrectableCodesConstantRateSupport

/-! ### 1. Asymptotic Hitting-Set Existence for `≥ (1 - ρ) k` Information-Set Targets -/

/-- **Theorem 3 (Opening Hitting-Set Guarantee):**
Fix `R ∈ (0, 1)`, `δ ∈ (0, 1/2)`, `ρ ∈ (0, 1)`, `α ∈ (0, δ)`, and `0 < lam < 1 / ln(1 / (ρ R))`.
Then for all sufficiently large `n` and every binary linear `[n, k]` code with `k ≥ R n` and
information set `I : Fin k ↪ Fin n`, at least `(1 - ρ) k` targets `j : Fin k` admit a hitting set
`H ⊆ Fin n` with `|H| ≤ ⌊(δ - α) n / 2⌋` meeting every recovery of `g (I j)` of length `≤ ⌊lam ln n⌋`. -/
theorem exists_many_hitting_sets {R δ ρ α lam : ℝ}
    (hR0 : 0 < R) (hR1 : R < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 < α) (hαδ : α < δ)
    (hlam0 : 0 < lam) (hlam_lt : lam < 1 / Real.log (1 / (ρ * R))) :
    ∃ N₀ : ℕ, ∀ (n k : ℕ), N₀ ≤ n → R * (n : ℝ) ≤ (k : ℝ) →
      ∀ (g : Fin n → (Fin k → ZMod 2)) (I : Fin k ↪ Fin n),
        (∀ j : Fin k, g (I j) = Pi.single j 1) →
        let t := Nat.floor (lam * Real.log (n : ℝ))
        let b := Nat.floor ((δ - α) * (n : ℝ) / 2)
        ∃ S : Finset (Fin k),
          (1 - ρ) * (k : ℝ) ≤ (S.card : ℝ) ∧
          ∀ j ∈ S, ∃ H : Finset (Fin n), H.card ≤ b ∧ HitsShortRecoveries g (g (I j)) t H := by
  -- Pick a = (ρ R + exp(-1 / lam)) / 2 ∈ (exp(-1 / lam), ρ R)
  have hρR0 : 0 < ρ * R := mul_pos hρ0 hR0
  have hρR1 : ρ * R < 1 := by nlinarith
  have hlog_pos : 0 < Real.log (1 / (ρ * R)) := Real.log_pos ((one_lt_div hρR0).mpr hρR1)
  have hexp_lt : Real.exp (-(1 / lam)) < ρ * R := by
    have h1 : Real.log (1 / (ρ * R)) < 1 / lam := by
      rw [lt_div_iff₀ hlam0, mul_comm]
      exact (lt_div_iff₀ hlog_pos).mp hlam_lt
    have h2 : -(1 / lam) < Real.log (ρ * R) := by
      rw [one_div, Real.log_inv] at h1; linarith
    have := Real.exp_lt_exp.mpr h2
    rwa [Real.exp_log hρR0] at this
  set a : ℝ := (ρ * R + Real.exp (-(1 / lam))) / 2
  have ha_gt_exp : Real.exp (-(1 / lam)) < a := by dsimp [a]; linarith
  have ha_lt_ρR : a < ρ * R := by dsimp [a]; linarith
  have ha0 : 0 < a := lt_trans (Real.exp_pos _) ha_gt_exp
  have ha1 : a < 1 := lt_trans ha_lt_ρR hρR1
  -- Set θ := lam * ln(1 / a) < 1
  set θ : ℝ := lam * Real.log (1 / a)
  have hθ0 : 0 < θ := mul_pos hlam0 (Real.log_pos ((one_lt_div ha0).mpr ha1))
  have hθ1 : θ < 1 := by
    have hlog_lt : Real.log (1 / a) < 1 / lam := by
      have h1 := Real.log_lt_log (Real.exp_pos _) ha_gt_exp
      rw [Real.log_exp] at h1
      rw [one_div, Real.log_inv]; linarith
    calc θ = lam * Real.log (1 / a) := rfl
      _ < lam * (1 / lam) := mul_lt_mul_of_pos_left hlog_lt hlam0
      _ = 1 := mul_one_div_cancel hlam0.ne'
  -- For large n, a^t * (⌊b/t⌋ + 1) ≥ c * n^(1 - θ) / ln n → ∞, so P = 1 - (1 - a^t)^{⌊b/t⌋+1} ≥ a / (ρ R)
  have hratio_lt : a / (ρ * R) < 1 := (div_lt_one hρR0).mpr ha_lt_ρR
  set targetP : ℝ := a / (ρ * R)
  have h1mP_pos : 0 < 1 - targetP := by linarith
  -- We need exp(-a^t * (⌊b/t⌋ + 1)) ≤ 1 - targetP, i.e., -ln(1 - targetP) ≤ a^t * (⌊b/t⌋ + 1)
  set C_req : ℝ := max 1 (-Real.log (1 - targetP))
  have hC_pos : 0 < C_req := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  -- Since 1 - θ > 0, x^(1 - θ) / ln x → ∞ as x → ∞
  have hlim_pow : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ (1 - θ)) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (by linarith : (0 : ℝ) < 1 - θ)).tendsto_div_nhds_zero
  set c_scale : ℝ := (δ - α) / (4 * lam)
  have hc_scale_pos : 0 < c_scale := div_pos (by linarith) (by positivity)
  have hev1 : ∀ᶠ x : ℝ in Filter.atTop, Real.log x / x ^ (1 - θ) < c_scale / C_req :=
    hlim_pow.eventually (Iio_mem_nhds (div_pos hc_scale_pos hC_pos))
  have hev2 : ∀ᶠ x : ℝ in Filter.atTop, max (Real.exp (2 / lam)) (4 / (δ - α)) < x :=
    Filter.eventually_gt_atTop _
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (hev1.and hev2)
  refine ⟨Nat.ceil (max X₀ 3), ?_⟩
  intro n k hn hk g I hI t b
  have hn_ge : max X₀ 3 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
  have hn_X₀ : X₀ ≤ (n : ℝ) := le_trans (le_max_left _ _) hn_ge
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := le_trans (le_max_right _ _) hn_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have ⟨hlog_small, hn_big⟩ := hX₀ (n : ℝ) hn_X₀
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  -- t ≥ 1 since lam * ln n ≥ 2
  have hlam_logn : 2 ≤ lam * Real.log (n : ℝ) := by
    have hexp_lt_n : Real.exp (2 / lam) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn_big
    have h1 := Real.log_lt_log (Real.exp_pos _) hexp_lt_n
    rw [Real.log_exp] at h1
    have h2 := mul_lt_mul_of_pos_left h1 hlam0
    rw [mul_div_cancel₀ _ hlam0.ne'] at h2
    linarith
  have ht_pos : 1 ≤ t := by
    dsimp [t]
    exact Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have : lam * Real.log (n : ℝ) < 1 := by
        have := Nat.lt_floor_add_one (lam * Real.log (n : ℝ))
        rw [h0] at this; simpa using this
      linarith)
  have ht_le : (t : ℝ) ≤ lam * Real.log (n : ℝ) := Nat.floor_le (by positivity)
  have ht_posR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
  -- a^t ≥ n^(-θ)
  have hat_ge : (n : ℝ) ^ (-θ) ≤ a ^ t := by
    rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_log (pow_pos ha0 t), Real.log_pow]
    apply Real.exp_le_exp.mpr
    have hloga : Real.log a = -Real.log (1 / a) := by rw [one_div, Real.log_inv, neg_neg]
    rw [hloga]
    have hmul : (t : ℝ) * Real.log (1 / a) ≤ lam * Real.log (n : ℝ) * Real.log (1 / a) :=
      mul_le_mul_of_nonneg_right ht_le (Real.log_pos ((one_lt_div ha0).mpr ha1)).le
    dsimp [θ]; linarith
  -- ⌊b/t⌋ + 1 ≥ b / t ≥ ((δ - α) n / 2 - 1) / (lam ln n) ≥ c_scale * n / ln n
  have hbt_ge : c_scale * (n : ℝ) / Real.log (n : ℝ) ≤ ((b / t + 1 : ℕ) : ℝ) := by
    have hb_ge : (δ - α) * (n : ℝ) / 4 ≤ (b : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((δ - α) * (n : ℝ) / 2)
      have hn4 : 4 / (δ - α) < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn_big
      have hδα : 0 < δ - α := by linarith
      have : 4 < (δ - α) * (n : ℝ) := by
        have := mul_lt_mul_of_pos_left hn4 hδα
        rwa [mul_div_cancel₀ _ hδα.ne'] at this
      dsimp [b]; linarith
    have hdiv_ge : (b : ℝ) / (t : ℝ) ≤ ((b / t + 1 : ℕ) : ℝ) := by
      have h1 : b < (b / t + 1) * t := by
        have := Nat.lt_div_mul_add (a := b) (b := t) (by omega)
        linarith [Nat.add_mul (b / t) 1 t]
      have h1R : (b : ℝ) < ((b / t + 1 : ℕ) : ℝ) * (t : ℝ) := by exact_mod_cast h1
      exact (div_le_iff₀ ht_posR).mpr h1R.le
    calc c_scale * (n : ℝ) / Real.log (n : ℝ)
        = ((δ - α) * (n : ℝ) / 4) / (lam * Real.log (n : ℝ)) := by
            dsimp [c_scale]; field_simp [hlam0.ne', hlogn_pos.ne']
      _ ≤ (b : ℝ) / (t : ℝ) := div_le_div₀ (by nlinarith) hb_ge ht_posR ht_le
      _ ≤ ((b / t + 1 : ℕ) : ℝ) := hdiv_ge
  -- Product a^t * (⌊b/t⌋ + 1) ≥ C_req ≥ -ln(1 - targetP)
  have hprod_ge : C_req ≤ a ^ t * ((b / t + 1 : ℕ) : ℝ) := by
    have hpow_eq : (n : ℝ) ^ (-θ) * (n : ℝ) = (n : ℝ) ^ (1 - θ) := by
      conv_lhs => arg 2; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have h1 : C_req ≤ c_scale * ((n : ℝ) ^ (1 - θ) / Real.log (n : ℝ)) := by
      have hrpow_pos : 0 < (n : ℝ) ^ (1 - θ) := Real.rpow_pos_of_pos hn_pos _
      rw [div_lt_div_iff₀ hrpow_pos hC_pos] at hlog_small
      have hmul : C_req * Real.log (n : ℝ) ≤ c_scale * (n : ℝ) ^ (1 - θ) := by linarith
      calc C_req = (C_req * Real.log (n : ℝ)) / Real.log (n : ℝ) := by field_simp [hlogn_pos.ne']
        _ ≤ (c_scale * (n : ℝ) ^ (1 - θ)) / Real.log (n : ℝ) := div_le_div_of_nonneg_right hmul hlogn_pos.le
        _ = c_scale * ((n : ℝ) ^ (1 - θ) / Real.log (n : ℝ)) := by ring
    have h2 : c_scale * ((n : ℝ) ^ (1 - θ) / Real.log (n : ℝ)) ≤ a ^ t * ((b / t + 1 : ℕ) : ℝ) := by
      calc c_scale * ((n : ℝ) ^ (1 - θ) / Real.log (n : ℝ))
          = (n : ℝ) ^ (-θ) * (c_scale * (n : ℝ) / Real.log (n : ℝ)) := by
              rw [← hpow_eq]; ring
        _ ≤ a ^ t * ((b / t + 1 : ℕ) : ℝ) :=
              mul_le_mul hat_ge hbt_ge (by positivity) (pow_nonneg ha0.le t)
    linarith
  -- Hence P := 1 - (1 - a^t)^{b/t + 1} ≥ targetP = a / (ρ R)
  set P : ℝ := 1 - (1 - a ^ t) ^ (b / t + 1)
  have hP_ge : targetP ≤ P := by
    have h1 : (1 - a ^ t) ^ (b / t + 1) ≤ Real.exp (-(a ^ t * ((b / t + 1 : ℕ) : ℝ))) := by
      have hbase : 1 - a ^ t ≤ Real.exp (-(a ^ t)) := by linarith [Real.add_one_le_exp (-(a ^ t))]
      have hnn : 0 ≤ 1 - a ^ t := by have := pow_le_one₀ ha0.le ha1.le (n := t); linarith
      calc (1 - a ^ t) ^ (b / t + 1)
          ≤ (Real.exp (-(a ^ t))) ^ (b / t + 1) := pow_le_pow_left₀ hnn hbase _
        _ = Real.exp (((b / t + 1 : ℕ) : ℝ) * (-(a ^ t))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-(a ^ t * ((b / t + 1 : ℕ) : ℝ))) := by congr 1; ring
    have h2 : Real.exp (-(a ^ t * ((b / t + 1 : ℕ) : ℝ))) ≤ 1 - targetP := by
      have hle : -(a ^ t * ((b / t + 1 : ℕ) : ℝ)) ≤ Real.log (1 - targetP) := by
        have := le_max_right (1 : ℝ) (-Real.log (1 - targetP))
        linarith
      calc Real.exp (-(a ^ t * ((b / t + 1 : ℕ) : ℝ)))
          ≤ Real.exp (Real.log (1 - targetP)) := Real.exp_le_exp.mpr hle
        _ = 1 - targetP := Real.exp_log h1mP_pos
    dsimp [P]; linarith
  have hP_pos : 0 < P := lt_of_lt_of_le (div_pos ha0 hρR0) hP_ge
  -- Apply Lemma 2 (`exists_hitting_sets`) to Iset = Finset.univ.image I
  set Iset : Finset (Fin n) := Finset.univ.image I
  have hli : LinearIndependent (ZMod 2) (fun x : Iset => g x.1) := by
    have hli_k : LinearIndependent (ZMod 2) (fun j : Fin k => g (I j)) := by
      have hfun : (fun j : Fin k => g (I j)) = ⇑(Pi.basisFun (ZMod 2) (Fin k)) := by
        ext j r; simp [hI j, Pi.basisFun_apply]
      rw [hfun]; exact (Pi.basisFun (ZMod 2) (Fin k)).linearIndependent
    -- Transfer along bijection Fin k ≃ Iset
    let eI : ↥Iset ≃ Fin k :=
      { toFun := fun x => (Finset.mem_image.mp x.2).choose
        invFun := fun j => ⟨I j, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
        left_inv := fun x => Subtype.ext (Finset.mem_image.mp x.2).choose_spec.2
        right_inv := fun j => I.injective (Finset.mem_image.mp (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)).choose_spec.2 }
    have hcomp : (fun x : Iset => g x.1) = (fun j : Fin k => g (I j)) ∘ eI := by
      ext x r; dsimp [eI]; rw [(Finset.mem_image.mp x.2).choose_spec.2]
    rw [hcomp]
    exact hli_k.comp eI eI.injective
  have hhit := exists_hitting_sets g Iset hli ht_pos b ha0 ha1
  set Bad := Finset.univ.filter (fun j : Fin k => ¬ ∃ H : Finset (Fin n), H.card ≤ b ∧ HitsShortRecoveries g (g (I j)) t H)
  set Good := Finset.univ.filter (fun j : Fin k => ∃ H : Finset (Fin n), H.card ≤ b ∧ HitsShortRecoveries g (g (I j)) t H)
  have hBad_card : Bad.card = (Iset.filter (fun i => ∀ H : Finset (Fin n), H.card ≤ b → ¬ HitsShortRecoveries g (g i) t H)).card := by
    refine Finset.card_bij (fun j _ => I j) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩, ?_⟩
      intro H hH hhitH; exact hj.2 ⟨H, hH, hhitH⟩
    · intro j₁ _ j₂ _ heq; exact I.injective heq
    · intro i hi
      rw [Finset.mem_filter] at hi
      rcases Finset.mem_image.mp hi.1 with ⟨j, _, rfl⟩
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩, rfl⟩
      rintro ⟨H, hH, hhitH⟩; exact hi.2 H hH hhitH
  have hBad_le : (Bad.card : ℝ) ≤ ρ * (k : ℝ) := by
    have h1 : (Bad.card : ℝ) ≤ a * (n : ℝ) / P := by dsimp [P] at hhit ⊢; rw [hBad_card]; exact hhit
    have h2 : a * (n : ℝ) / P ≤ a * (n : ℝ) / targetP :=
      div_le_div_of_nonneg_left (by positivity) (div_pos ha0 hρR0) hP_ge
    have h3 : a * (n : ℝ) / targetP = ρ * (R * (n : ℝ)) := by
      dsimp [targetP]; field_simp [ha0.ne', hρR0.ne']
    have h4 : ρ * (R * (n : ℝ)) ≤ ρ * (k : ℝ) := mul_le_mul_of_nonneg_left hk hρ0.le
    linarith
  have hcard_sum : Good.card + Bad.card = k := by
    have hdisj : Disjoint Good Bad := by
      rw [Finset.disjoint_left]; intro j h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : Good ∪ Bad = Finset.univ := by
      ext j
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, Good, Bad, Finset.mem_filter, true_and]
      exact Classical.em _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  refine ⟨Good, ?_, fun j hj => (Finset.mem_filter.mp hj).2⟩
  have hsumR : (Good.card : ℝ) + (Bad.card : ℝ) = (k : ℝ) := by exact_mod_cast hcard_sum
  linarith

/-! ### 2. Discharging `hleaf_corr_high` from Theorem 1 (`fk_uniform_packing_bound`) -/

/-- For any leaf `ℓ = (σ, b)` with `Q = leafDom σ`, `|Q| ≤ q`, `Q' = Q \ H`, if
`L ≤ w*(M(Q', e))` (`L > 0`), then `|leafSignedCorr ℓ| ≤ exp(-L * b_α^(q / L)) * leafCylProb ℓ.1`. -/
theorem leafSignedCorr_le_of_wStar {n k q : ℕ} (g : Fin n → (Fin k → ZMod 2))
    (target : Fin k → ZMod 2) (H : Finset (Fin n)) {α L : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1 / 2) (hL : 0 < L)
    (ℓ : TreeLeaf n) (hQ_le : (leafDom ℓ.1).card ≤ q)
    (hw_ge : L ≤ wStar (fun j : ↥(leafDom ℓ.1 \ H) => g j.1) target (fun _ => 1)) :
    |leafSignedCorr g target H α ℓ| ≤
      Real.exp (-L * (α / (1 - α)) ^ ((q : ℝ) / L)) * leafCylProb g H α ℓ.1 := by
  set V := leafDom ℓ.1 \ H
  let eV : Fin V.card ≃ ↥V := (Fintype.equivFinOfCardEq (Fintype.card_coe V)).symm
  let gV : Fin V.card → (Fin k → ZMod 2) := fun r => g (eV r).1
  let uV : Fin V.card → ZMod 2 := fun r => (ℓ.1 (eV r).1).getD 0
  set bα : ℝ := α / (1 - α)
  have hb0 : 0 < bα := div_pos hα0 (by linarith)
  have hb1 : bα < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hV_le_q : (V.card : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card Finset.sdiff_subset) hQ_le
  -- Show |posteriorBias gV target (fun _ => α) uV| ≤ exp(-L * bα^(q / L))
  have hbias_le : |posteriorBias gV target (fun _ => α) uV| ≤ Real.exp (-L * bα ^ ((q : ℝ) / L)) := by
    -- Suffices to show for every L' ∈ (0, L), |posteriorBias| ≤ exp(-L' * bα^(q / L')), then take limit L' → L
    have hfor_lt : ∀ L' : ℝ, 0 < L' → L' < L →
        |posteriorBias gV target (fun _ => α) uV| ≤ Real.exp (-L' * bα ^ ((q : ℝ) / L')) := by
      intro L' hL'0 hL'L
      have hne_pack : {w : ℝ | ∃ x : Finset ↥V → ℝ,
          IsFracPacking (fun j : ↥V => g j.1) target (fun _ => 1) x ∧ w = ∑ B, x B}.Nonempty :=
        ⟨0, fun _ => 0, ⟨fun _ => le_rfl, fun _ h => absurd h (lt_irrefl _), fun _ => by simp⟩, by simp⟩
      obtain ⟨w, ⟨xV, hxV, rfl⟩, hw_gt⟩ := exists_lt_of_lt_csSup hne_pack (lt_of_lt_of_le hL'L hw_ge)
      -- Transport packing xV on Finset ↥V to x on Finset (Fin V.card)
      let x : Finset (Fin V.card) → ℝ := fun B => xV (B.image eV)
      have hx_nn : ∀ B, 0 ≤ x B := fun B => hxV.1 (B.image eV)
      have hx_supp : ∀ B, 0 < x B → IsBlocker gV target B := by
        intro B hB
        have hblk := hxV.2.1 (B.image eV) hB
        unfold IsBlocker InColumnSpan
        intro hsp
        apply hblk
        have himg : gV '' ((Finset.univ \ B : Finset (Fin V.card)) : Set (Fin V.card)) =
            (fun j : ↥V => g j.1) '' ((Finset.univ \ B.image eV : Finset ↥V) : Set ↥V) := by
          ext v; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ,
            true_and, Finset.mem_image, gV]
          constructor
          · rintro ⟨r, hrB, rfl⟩
            exact ⟨eV r, fun ⟨r', hr', heq⟩ => hrB (eV.injective heq ▸ hr'), rfl⟩
          · rintro ⟨j, hj, rfl⟩
            exact ⟨eV.symm j, fun h => hj ⟨eV.symm j, h, by simp⟩, by simp⟩
        rwa [← himg]
      have hx_pack : ∀ r : Fin V.card, ∑ B ∈ Finset.univ.filter (fun B => r ∈ B), x B ≤ 1 := by
        intro r
        have hsum_eq : ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin V.card) => r ∈ B), x B =
            ∑ B' ∈ Finset.univ.filter (fun B' : Finset ↥V => eV r ∈ B'), xV B' := by
          refine Finset.sum_nbij' (fun B => B.image eV) (fun B' => B'.image eV.symm) ?_ ?_ ?_ ?_ ?_
          · intro B hB; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨r, (Finset.mem_filter.mp hB).2, rfl⟩⟩
          · intro B' hB'; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨eV r, (Finset.mem_filter.mp hB').2, by simp⟩⟩
          · intro B _; ext a; simp only [Finset.mem_image]
            exact ⟨fun ⟨b, ⟨c, hc, hcb⟩, hba⟩ => by subst hcb; simp only [Equiv.symm_apply_apply] at hba; rwa [← hba],
              fun ha => ⟨eV a, ⟨a, ha, rfl⟩, by simp⟩⟩
          · intro B' _; ext a; simp only [Finset.mem_image]
            exact ⟨fun ⟨b, ⟨c, hc, hcb⟩, hba⟩ => by subst hcb; simp only [Equiv.apply_symm_apply] at hba; rwa [← hba],
              fun ha => ⟨eV.symm a, ⟨a, ha, rfl⟩, by simp⟩⟩
          · intro B _; rfl
        rw [hsum_eq]; exact hxV.2.2 (eV r)
      have hx_sum : ∑ B : Finset (Fin V.card), x B = ∑ B' : Finset ↥V, xV B' := by
        refine Finset.sum_nbij' (fun B => B.image eV) (fun B' => B'.image eV.symm)
          (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
          (fun B _ => by ext a; simp only [Finset.mem_image]; exact ⟨fun ⟨b, ⟨c, hc, hcb⟩, hba⟩ => by subst hcb; simp only [Equiv.symm_apply_apply] at hba; rwa [← hba], fun ha => ⟨eV a, ⟨a, ha, rfl⟩, by simp⟩⟩)
          (fun B' _ => by ext a; simp only [Finset.mem_image]; exact ⟨fun ⟨b, ⟨c, hc, hcb⟩, hba⟩ => by subst hcb; simp only [Equiv.apply_symm_apply] at hba; rwa [← hba], fun ha => ⟨eV.symm a, ⟨a, ha, rfl⟩, by simp⟩⟩)
          (fun _ _ => rfl)
      have hw_pos : 0 < ∑ B : Finset (Fin V.card), x B := by rw [hx_sum]; linarith
      have hfk := fk_uniform_packing_bound gV target hα0 hα1 x hx_nn hx_supp hx_pack hw_pos uV
      dsimp only at hfk
      set w' := ∑ B : Finset (Fin V.card), x B
      have hL'_le_w' : L' ≤ w' := by
        have : w' = ∑ B' : Finset ↥V, xV B' := hx_sum
        linarith
      have hmono1 : L' * bα ^ ((q : ℝ) / L') ≤ w' * bα ^ ((q : ℝ) / w') :=
        mul_rpow_div_mono hL'0 hL'_le_w' (Nat.cast_nonneg q) hb0 hb1
      have hmono2 : w' * bα ^ ((q : ℝ) / w') ≤ w' * bα ^ ((V.card : ℝ) / w') := by
        refine mul_le_mul_of_nonneg_left ?_ hw_pos.le
        exact Real.rpow_le_rpow_of_exponent_ge hb0 hb1.le (div_le_div_of_nonneg_right hV_le_q hw_pos.le)
      refine le_trans hfk (Real.exp_le_exp.mpr ?_)
      linarith
    -- Take limit L' → L⁻ using continuity
    have hcont : ContinuousAt (fun u : ℝ => Real.exp (-u * bα ^ ((q : ℝ) / u))) L := by
      have h1 : ContinuousAt (fun u : ℝ => (q : ℝ) / u) L := by fun_prop (disch := simp [hL.ne'])
      have h2 : ContinuousAt (fun u : ℝ => bα ^ ((q : ℝ) / u)) L :=
        (Real.continuousAt_const_rpow hb0.ne').comp h1
      have h3 : ContinuousAt (fun u : ℝ => -u * bα ^ ((q : ℝ) / u)) L :=
        continuousAt_id.neg.mul h2
      exact Real.continuous_exp.continuousAt.comp h3
    by_contra hgt
    push Not at hgt
    have hev1 : ∀ᶠ L' in nhdsWithin L (Set.Iio L), Real.exp (-L' * bα ^ ((q : ℝ) / L')) < |posteriorBias gV target (fun _ => α) uV| :=
      (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hgt)
    have hev2 : ∀ᶠ L' in nhdsWithin L (Set.Iio L), 0 < L' :=
      nhdsWithin_le_nhds (Ioi_mem_nhds hL)
    have hev3 : ∀ᶠ L' in nhdsWithin L (Set.Iio L), L' < L := self_mem_nhdsWithin
    haveI : (nhdsWithin L (Set.Iio L)).NeBot := nhdsLT_neBot L
    obtain ⟨L', hL'ltL, hL'0, hL'gt⟩ := (hev3.and (hev2.and hev1)).exists
    linarith [hfor_lt L' hL'0 hL'ltL]
  have hfac := leafSignedCorr_eq_mul_posteriorBias g target H hα0 hα1 ℓ eV
  have hprob_nn := leafCylProb_nonneg g H hα0.le (by linarith) ℓ.1
  have hsign_abs : |zmod2Sign ℓ.2| = 1 := by unfold zmod2Sign; split_ifs <;> norm_num
  rw [hfac, abs_mul, abs_mul, hsign_abs, one_mul, abs_of_nonneg hprob_nn, mul_comm (leafCylProb g H α ℓ.1)]
  exact mul_le_mul_of_nonneg_right hbias_le hprob_nn

/-! ### 3. Binary Matroid Contraction `M / J` and Contraction-Based Idealness -/

/-- A subset `B ⊆ E \ J` is a blocker of the contracted matroid port `(M / J, e)` iff
`target ∉ span(g '' (E \ B))` (note `J ⊆ E \ B` automatically since `B` is disjoint from `J`). -/
def IsContractedBlocker {E : Type*} [Fintype E] [DecidableEq E] {k : ℕ}
    (g : E → (Fin k → ZMod 2)) (J : Finset E) (target : Fin k → ZMod 2)
    (B : Finset {x : E // x ∉ J}) : Prop :=
  target ∉ Submodule.span (ZMod 2) (g '' ((Finset.univ \ B.image Subtype.val : Finset E) : Set E))

/-- A subset `S ⊆ E \ J` is a recovery of `e` in the contracted matroid port `(M / J, e)` iff
`target ∈ span(g '' (S ∪ J))`. -/
def IsContractedRecovery {E : Type*} [Fintype E] [DecidableEq E] {k : ℕ}
    (g : E → (Fin k → ZMod 2)) (J : Finset E) (target : Fin k → ZMod 2)
    (S : Finset {x : E // x ∉ J}) : Prop :=
  target ∈ Submodule.span (ZMod 2) (g '' ((S.image Subtype.val ∪ J : Finset E) : Set E))

/-- Unit-capacity fractional blocker packing weight `w*(M / J, e)` of the contracted port. -/
noncomputable def contractedWStar {E : Type*} [Fintype E] [DecidableEq E] {k : ℕ}
    (g : E → (Fin k → ZMod 2)) (J : Finset E) (target : Fin k → ZMod 2) : ℝ :=
  sSup {w : ℝ | ∃ x : Finset {x : E // x ∉ J} → ℝ,
    (∀ B, 0 ≤ x B) ∧ (∀ B, 0 < x B → IsContractedBlocker g J target B) ∧
    (∀ j : {x : E // x ∉ J}, ∑ B ∈ Finset.univ.filter (fun B => j ∈ B), x B ≤ 1) ∧
    w = ∑ B, x B}

/-- Minimum recovery length `d(M / J, e)` of the contracted port. -/
noncomputable def contractedMinRecoveryLen {E : Type*} [Fintype E] [DecidableEq E] {k : ℕ}
    (g : E → (Fin k → ZMod 2)) (J : Finset E) (target : Fin k → ZMod 2) : ℝ :=
  sInf {cost : ℝ | ∃ S : Finset {x : E // x ∉ J}, IsContractedRecovery g J target S ∧ cost = (S.card : ℝ)}

/-- **Theorem 3, Part 1 (Contraction Monotonicity on actual `M / J`):**
For every `J ⊆ E` with `target ∈ span(g '' E)`, `w*(M / J, e) ≤ w*(M, e)`. -/
theorem contractedWStar_le_wStar {E : Type*} [Fintype E] [DecidableEq E] {k : ℕ}
    (g : E → (Fin k → ZMod 2)) (J : Finset E) (target : Fin k → ZMod 2)
    (hspan : ∃ S : Finset E, ∑ j ∈ S, g j = target) :
    contractedWStar g J target ≤ wStar g target (fun _ => 1) := by
  unfold contractedWStar
  have hne : {w : ℝ | ∃ x : Finset {x : E // x ∉ J} → ℝ,
      (∀ B, 0 ≤ x B) ∧ (∀ B, 0 < x B → IsContractedBlocker g J target B) ∧
      (∀ j : {x : E // x ∉ J}, ∑ B ∈ Finset.univ.filter (fun B => j ∈ B), x B ≤ 1) ∧
      w = ∑ B, x B}.Nonempty :=
    ⟨0, fun _ => 0, fun _ => le_rfl, fun _ h => absurd h (lt_irrefl _), fun _ => by simp, by simp⟩
  refine csSup_le hne ?_
  rintro _ ⟨x', hx'_nn, hx'_blk, hx'_pack, rfl⟩
  have hsub := contraction_wStar_le g target J (fun _ => 1) (fun _ => zero_le_one) hspan x'
    hx'_nn (fun B hB => by
      have h := hx'_blk B hB
      unfold IsContractedBlocker at h
      have heq : B.map (Function.Embedding.subtype _) = B.image Subtype.val := by ext a; simp
      rwa [heq]) hx'_pack
  exact hsub

/-- **Contraction minimum recovery length lower bound:**
If `H` hits all recoveries of `target` of size `≤ t`, `Q' = Q \ H` spans `target`, and `J ⊆ Q'`
has `|J| ≤ s ≤ t`, then `t + 1 - s ≤ d(M(Q', e) / J, e)`. -/
theorem contractedMinRecoveryLen_ge {n k t s : ℕ} (g : Fin n → (Fin k → ZMod 2))
    (target : Fin k → ZMod 2) (H Q : Finset (Fin n)) (hs : s ≤ t)
    (hhit : HitsShortRecoveries g target t H)
    (hspan : InColumnSpan g target (Q \ H))
    (J : Finset ↥(Q \ H)) (hJ : J.card ≤ s) :
    ((t + 1 - s : ℕ) : ℝ) ≤ contractedMinRecoveryLen (fun j : ↥(Q \ H) => g j.1) J target := by
  unfold contractedMinRecoveryLen
  have hne : {cost : ℝ | ∃ S : Finset {x : ↥(Q \ H) // x ∉ J},
      IsContractedRecovery (fun j : ↥(Q \ H) => g j.1) J target S ∧ cost = (S.card : ℝ)}.Nonempty := by
    refine ⟨((Finset.univ : Finset {x : ↥(Q \ H) // x ∉ J}).card : ℝ), Finset.univ, ?_, rfl⟩
    unfold IsContractedRecovery
    have himg : ((fun j : ↥(Q \ H) => g j.1) '' (((Finset.univ : Finset {x : ↥(Q \ H) // x ∉ J}).image Subtype.val ∪ J : Finset ↥(Q \ H)) : Set ↥(Q \ H))) =
        g '' ((Q \ H : Finset (Fin n)) : Set (Fin n)) := by
      ext v
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, _, rfl⟩; exact ⟨x.1, x.2, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        refine ⟨⟨a, ha⟩, ?_, rfl⟩
        by_cases h : (⟨a, ha⟩ : ↥(Q \ H)) ∈ J
        · exact Or.inr h
        · exact Or.inl ⟨⟨⟨a, ha⟩, h⟩, rfl⟩
    rw [himg]; exact hspan
  refine le_csInf hne ?_
  rintro _ ⟨S, hS_rec, rfl⟩
  unfold IsContractedRecovery at hS_rec
  -- Lift S.image Subtype.val ∪ J to Finset (Fin n) ⊆ Q \ H
  set U : Finset (Fin n) := (S.image Subtype.val ∪ J).image Subtype.val
  have hU_sub : U ⊆ Q \ H := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
    exact x.2
  have hU_span : InColumnSpan g target U := by
    unfold InColumnSpan
    have himg : g '' (U : Set (Fin n)) =
        (fun j : ↥(Q \ H) => g j.1) '' ((S.image Subtype.val ∪ J : Finset ↥(Q \ H)) : Set ↥(Q \ H)) := by
      ext v; simp [U, Set.mem_image]
    rw [himg]; exact hS_rec
  obtain ⟨R, hRU, hR_rec⟩ := (inColumnSpan_iff_exists_recovery g target U).mp hU_span
  have hR_big : t + 1 ≤ R.card := by
    by_contra hlt; push Not at hlt
    have hRle : R.card ≤ t := by omega
    have hdisj : Disjoint R H := by
      rw [Finset.disjoint_left]; intro a haR haH
      exact (Finset.mem_sdiff.mp (hU_sub (hRU haR))).2 haH
    obtain ⟨a, ha⟩ := hhit R hRle hR_rec
    rw [Finset.mem_inter] at ha
    exact Finset.disjoint_left.mp hdisj ha.2 ha.1
  have hU_card : U.card ≤ S.card + J.card := by
    calc U.card ≤ (S.image Subtype.val ∪ J).card := Finset.card_image_le
      _ ≤ (S.image Subtype.val).card + J.card := Finset.card_union_le _ _
      _ ≤ S.card + J.card := Nat.add_le_add_right Finset.card_image_le _
  have hR_le : R.card ≤ S.card + J.card := le_trans (Finset.card_le_card hRU) hU_card
  exact_mod_cast (by omega : t + 1 - s ≤ S.card)

/-- Contraction-based non-idealness predicate on local view `Q'`:
no contraction of at most `s` elements of `Q'` yields `w*(M/J, e) = d(M/J, e)`. -/
def IsNonIdealContract {n k : ℕ} (g : Fin n → (Fin k → ZMod 2))
    (target : Fin k → ZMod 2) (Q' : Finset (Fin n)) (s : ℕ) : Prop :=
  ∀ J : Finset ↥Q', J.card ≤ s →
    contractedWStar (fun j : ↥Q' => g j.1) J target <
      contractedMinRecoveryLen (fun j : ↥Q' => g j.1) J target

/-! ### 4. End-to-End Theorem 3, Parts 2 & 3 on `AdaptiveCorrector` -/

private theorem obstruction_with_low_nullity_bound {n k q t v : ℕ}
    (hn : 1 ≤ n) (hv : 1 ≤ v)
    {C : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (g : Fin n → (Fin k → ZMod 2)) (hg : ∀ x, encodeCol g x ∈ C)
    {δ ε α L : ℝ} (hα0 : 0 < α) (hαδ : α < δ) (hδ1 : δ < 1 / 2)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hL : 0 < L)
    (dec : AdaptiveCorrector C q δ ε) (i : Fin n)
    (H : Finset (Fin n)) (hH : (H.card : ℝ) ≤ (δ - α) * (n : ℝ) / 2)
    (hhit : HitsShortRecoveries g (g i) t H) {A : ℝ} (hA : 0 ≤ A)
    (hcase : ∀ ω : dec.Ω i,
      (((dec.tree i ω).feasibleLeaves).map (leafSignedCorr g (g i) H α)).sum ≤
          A * (1 - 2 * α) ^ (t + 1) ∨
      (2 : ℝ) ^ (v - 1) ≤ A ∨
      ∀ ℓ ∈ (dec.tree i ω).feasibleLeaves, let Q' := leafDom ℓ.1 \ H;
        v ≤ Q'.card - Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (g '' (Q' : Set (Fin n))))) :
    letI := dec.instFintype i
    let badLeaf (ℓ : TreeLeaf n) : Prop :=
      let Q' := leafDom ℓ.1 \ H
      InColumnSpan g (g i) Q' ∧
      v ≤ Q'.card - Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (g '' (Q' : Set (Fin n)))) ∧
      wStar (fun j : ↥Q' => g j.1) (g i) (fun _ => 1) < L
    2 * ε - 2 * Real.exp (-((δ - α) ^ 2 / 2) * (n : ℝ)) -
        A * (1 - 2 * α) ^ (t + 1) -
        Real.exp (-L * (α / (1 - α)) ^ ((q : ℝ) / L)) ≤
      ∑ ω : dec.Ω i, (dec.μ i).prob ω *
        (((dec.tree i ω).feasibleLeaves).map (fun ℓ =>
          if badLeaf ℓ then leafCylProb g H α ℓ.1 else 0)).sum := by
  letI := dec.instFintype i
  intro badLeaf
  have hcorr := adaptive_uncond_corr_ge hn g hg hα0.le hαδ (by linarith) hε0 hε1 dec i H hH
  -- For each seed ω, bound the list sum of leafSignedCorr over feasibleLeaves
  have htree_le : ∀ ω : dec.Ω i,
      (((dec.tree i ω).feasibleLeaves).map (leafSignedCorr g (g i) H α)).sum ≤
        A * (1 - 2 * α) ^ (t + 1) +
        Real.exp (-L * (α / (1 - α)) ^ ((q : ℝ) / L)) +
        (((dec.tree i ω).feasibleLeaves).map (fun ℓ =>
          if badLeaf ℓ then leafCylProb g H α ℓ.1 else 0)).sum := by
    intro ω
    rcases hcase ω with hω | hω
    · refine (hω.trans (le_add_of_nonneg_right (Real.exp_pos _).le)).trans
        (le_add_of_nonneg_right (List.sum_nonneg ?_))
      intro x hx
      obtain ⟨ℓ, _, rfl⟩ := List.mem_map.mp hx
      split_ifs
      · exact leafCylProb_nonneg g H hα0.le (by linarith) ℓ.1
      · exact le_rfl
    -- Bound each leaf ℓ ∈ (dec.tree i ω).feasibleLeaves
    have hleaf_bound : ∀ ℓ ∈ (dec.tree i ω).feasibleLeaves,
        leafSignedCorr g (g i) H α ℓ ≤
          ((2 : ℝ) ^ (leafDom ℓ.1).card)⁻¹ * A * (1 - 2 * α) ^ (t + 1) +
          Real.exp (-L * (α / (1 - α)) ^ ((q : ℝ) / L)) * leafCylProb g H α ℓ.1 +
          (if badLeaf ℓ then leafCylProb g H α ℓ.1 else 0) := by
      intro ℓ hℓ
      set Q := leafDom ℓ.1
      set Q' := Q \ H
      have hprob_nn := leafCylProb_nonneg g H hα0.le (by linarith) ℓ.1
      have hterm1_nn : 0 ≤ ((2 : ℝ) ^ Q.card)⁻¹ * A * (1 - 2 * α) ^ (t + 1) :=
        mul_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg (by norm_num) _)) hA)
          (pow_nonneg (by linarith) _)
      have hterm2_nn : 0 ≤ Real.exp (-L * (α / (1 - α)) ^ ((q : ℝ) / L)) * leafCylProb g H α ℓ.1 :=
        mul_nonneg (Real.exp_pos _).le hprob_nn
      have hterm3_nn : 0 ≤ (if badLeaf ℓ then leafCylProb g H α ℓ.1 else 0) := by
        split_ifs; exact hprob_nn; exact le_rfl
      have hQ_le : Q.card ≤ q := by
        have hdom := feasibleLeavesAux_dom_card_le (dec.tree i ω) (fun _ => none) ℓ hℓ
        have hempty : (leafDom (fun _ : Fin n => (none : Option (ZMod 2)))).card = 0 := by simp [leafDom]
        rw [hempty, zero_add] at hdom
        exact le_trans hdom (dec.depth_le i ω)
      by_cases hsp : InColumnSpan g (g i) Q'
      · by_cases hν : Q'.card - Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (g '' (Q' : Set (Fin n)))) < v
        · -- Low-nullity leaf: apply walsh_leaf_correlation_bound!
          have hwalsh := walsh_leaf_correlation_bound g (g i) H Q (fun j => (ℓ.1 j).getD 0)
            hα0 (by linarith) hhit
          -- Match leafSignedCorr with the LHS of walsh_leaf_correlation_bound
          have hcorr_abs_eq : |leafSignedCorr g (g i) H α ℓ| =
              |(2 : ℝ) ^ (-(k : ℤ)) * ∑ x : Fin k → ZMod 2, ∑ e : Fin n → ZMod 2,
                (∏ j : Fin n, if j ∈ H then (1 / 2 : ℝ) else if e j = 0 then 1 - α else α) *
                zmod2Sign (dot2 x (g i)) *
                (if ∀ j ∈ Q, dot2 x (g j) + e j = (ℓ.1 j).getD 0 then 1 else 0)| := by
            unfold leafSignedCorr
            have hsign_out :
                (((2 : ℝ) ^ k)⁻¹ * ∑ x : Fin k → ZMod 2, ∑ e : Fin n → ZMod 2,
                  if inCyl ℓ.1 (encodeCol g x + e) then errProb H α e * zmod2Sign (dot2 x (g i) + ℓ.2) else 0) =
                zmod2Sign ℓ.2 * ((2 : ℝ) ^ (-(k : ℤ)) * ∑ x : Fin k → ZMod 2, ∑ e : Fin n → ZMod 2,
                  (∏ j : Fin n, if j ∈ H then (1 / 2 : ℝ) else if e j = 0 then 1 - α else α) *
                  zmod2Sign (dot2 x (g i)) *
                  (if ∀ j ∈ Q, dot2 x (g j) + e j = (ℓ.1 j).getD 0 then 1 else 0)) := by
              rw [zpow_neg, zpow_natCast, mul_left_comm]
              congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun e _ => ?_
              have herr_eq : errProb H α e = ∏ j : Fin n, if j ∈ H then (1 / 2 : ℝ) else if e j = 0 then 1 - α else α := by
                unfold errProb; refine Finset.prod_congr rfl fun j _ => ?_
                by_cases hj : j ∈ H
                · simp [hj]
                · rcases zmod2_zero_or_one (e j) with h | h <;> simp [hj, h]
              have hcyl_iff : inCyl ℓ.1 (encodeCol g x + e) ↔ ∀ j ∈ Q, dot2 x (g j) + e j = (ℓ.1 j).getD 0 := by
                unfold inCyl
                constructor
                · intro h j hjQ
                  have hsome : (ℓ.1 j).isSome = true := (Finset.mem_filter.mp hjQ).2
                  cases hσ : ℓ.1 j with
                  | none => simp [hσ] at hsome
                  | some v => exact h j v hσ
                · intro h j v hσ
                  have hjQ : j ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ j, by simp [hσ]⟩
                  have := h j hjQ
                  simpa [hσ, encodeCol, dot2] using this
              rw [herr_eq, zmod2Sign_add]
              by_cases hc : inCyl ℓ.1 (encodeCol g x + e)
              · rw [if_pos hc, if_pos (hcyl_iff.mp hc)]; ring
              · rw [if_neg hc, if_neg (mt hcyl_iff.mpr hc)]; ring
            rw [hsign_out, abs_mul]
            have h1 : |zmod2Sign ℓ.2| = 1 := by unfold zmod2Sign; split_ifs <;> norm_num
            rw [h1, one_mul]
          have hν_le : Q'.card - Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (g '' (Q' : Set (Fin n)))) ≤ v - 1 := by omega
          have hpow_le : (2 : ℝ) ^ (Q'.card - Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (g '' (Q' : Set (Fin n))))) ≤
              A := by
            rcases hω with ha | hhigh
            · exact (pow_le_pow_right₀ (by norm_num) hν_le).trans ha
            · exact (not_le.mpr hν (hhigh ℓ hℓ)).elim
          have h1 : leafSignedCorr g (g i) H α ℓ ≤ ((2 : ℝ) ^ Q.card)⁻¹ * A * (1 - 2 * α) ^ (t + 1) := by
            calc leafSignedCorr g (g i) H α ℓ
                ≤ |leafSignedCorr g (g i) H α ℓ| := le_abs_self _
              _ ≤ (2 : ℝ) ^ (-(Q.card : ℤ)) *
                    (2 : ℝ) ^ (Q'.card - Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (g '' (Q' : Set (Fin n))))) *
                    (1 - 2 * α) ^ (t + 1) := hcorr_abs_eq ▸ hwalsh
              _ ≤ ((2 : ℝ) ^ Q.card)⁻¹ * A * (1 - 2 * α) ^ (t + 1) := by
                    rw [zpow_neg, zpow_natCast]
                    exact mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hpow_le (by positivity))
                      (pow_nonneg (by linarith) _)
          linarith
        · push Not at hν
          by_cases hw : L ≤ wStar (fun j : ↥Q' => g j.1) (g i) (fun _ => 1)
          · -- High-packing leaf: apply leafSignedCorr_le_of_wStar!
            have h2 := le_trans (le_abs_self _) (leafSignedCorr_le_of_wStar g (g i) H hα0 (by linarith) hL ℓ hQ_le hw)
            linarith
          · -- Bad leaf: bound by leafCylProb
            push Not at hw
            have hbad : badLeaf ℓ := ⟨hsp, hν, hw⟩
            rw [if_pos hbad]
            have hle_prob : leafSignedCorr g (g i) H α ℓ ≤ leafCylProb g H α ℓ.1 := by
              unfold leafSignedCorr leafCylProb
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun e _ => ?_) (by positivity)
              split_ifs
              · have hnn := errProb_nonneg H hα0.le (by linarith) e
                have hsg : zmod2Sign (dot2 x (g i) + ℓ.2) ≤ 1 := by unfold zmod2Sign; split_ifs <;> norm_num
                nlinarith
              · exact le_rfl
            linarith
      · -- Non-spanning leaf: posteriorBias = 0, so leafSignedCorr = 0!
        have hzero : leafSignedCorr g (g i) H α ℓ = 0 := by
          let eV : Fin Q'.card ≃ ↥Q' := (Fintype.equivFinOfCardEq (Fintype.card_coe Q')).symm
          have hfac := leafSignedCorr_eq_mul_posteriorBias g (g i) H hα0 (by linarith) ℓ eV
          have hfk := fk_bsc_to_bec (fun r => g (eV r).1) (g i) (fun _ => α) (fun _ => hα0) (fun _ => by linarith)
            (fun r => (ℓ.1 (eV r).1).getD 0)
          have hspan0 : ∀ A : Finset (Fin Q'.card), ¬ InColumnSpan (fun r => g (eV r).1) (g i) A := by
            intro A hA
            apply hsp
            unfold InColumnSpan at hA ⊢
            refine Submodule.span_mono ?_ hA
            rintro _ ⟨r, _, rfl⟩
            exact ⟨(eV r).1, Finset.mem_coe.mpr (eV r).2, rfl⟩
          have hsum0 : (∑ A : Finset (Fin Q'.card),
              if InColumnSpan (fun r => g (eV r).1) (g i) A then prodBernProb (fun _ => 1 - α / (1 - α)) A else 0) = 0 :=
            Finset.sum_eq_zero fun A _ => by simp [hspan0 A]
          dsimp only at hfk
          rw [hsum0] at hfk
          have hpb0 : posteriorBias (fun r => g (eV r).1) (g i) (fun _ => α) (fun r => (ℓ.1 (eV r).1).getD 0) = 0 :=
            abs_nonpos_iff.mp hfk
          rw [hfac, hpb0, mul_zero]
        linarith
    -- Sum hleaf_bound over L = (dec.tree i ω).feasibleLeaves
    have hlist_sum : ∀ (L_list : List (TreeLeaf n)),
        (∀ ℓ ∈ L_list, leafSignedCorr g (g i) H α ℓ ≤
          ((2 : ℝ) ^ (leafDom ℓ.1).card)⁻¹ * A * (1 - 2 * α) ^ (t + 1) +
          Real.exp (-L * (α / (1 - α)) ^ ((q : ℝ) / L)) * leafCylProb g H α ℓ.1 +
          (if badLeaf ℓ then leafCylProb g H α ℓ.1 else 0)) →
        (L_list.map (leafSignedCorr g (g i) H α)).sum ≤
          (L_list.map (fun ℓ => ((2 : ℝ) ^ (leafDom ℓ.1).card)⁻¹)).sum * (A * (1 - 2 * α) ^ (t + 1)) +
          Real.exp (-L * (α / (1 - α)) ^ ((q : ℝ) / L)) * (L_list.map (fun ℓ => leafCylProb g H α ℓ.1)).sum +
          (L_list.map (fun ℓ => if badLeaf ℓ then leafCylProb g H α ℓ.1 else 0)).sum := by
      intro L_list
      induction L_list with
      | nil => intro _; simp
      | cons hd tl ih =>
        intro hle
        simp only [List.map_cons, List.sum_cons]
        have h1 := hle hd List.mem_cons_self
        have h2 := ih (fun x hx => hle x (List.mem_cons_of_mem _ hx))
        linarith
    have htot := hlist_sum (dec.tree i ω).feasibleLeaves hleaf_bound
    rw [sum_feasibleLeaves_two_pow_neg_card (dec.tree i ω), one_mul,
        leafCylProb_sum_one g H α (dec.tree i ω), mul_one] at htot
    exact htot
  -- Average htree_le over ω ~ μ i
  have havg : ∑ ω : dec.Ω i, (dec.μ i).prob ω *
        (((dec.tree i ω).feasibleLeaves).map (leafSignedCorr g (g i) H α)).sum ≤
      A * (1 - 2 * α) ^ (t + 1) +
      Real.exp (-L * (α / (1 - α)) ^ ((q : ℝ) / L)) +
      ∑ ω : dec.Ω i, (dec.μ i).prob ω *
        (((dec.tree i ω).feasibleLeaves).map (fun ℓ =>
          if badLeaf ℓ then leafCylProb g H α ℓ.1 else 0)).sum := by
    calc ∑ ω : dec.Ω i, (dec.μ i).prob ω *
          (((dec.tree i ω).feasibleLeaves).map (leafSignedCorr g (g i) H α)).sum
        ≤ ∑ ω : dec.Ω i, (dec.μ i).prob ω *
            (A * (1 - 2 * α) ^ (t + 1) +
              Real.exp (-L * (α / (1 - α)) ^ ((q : ℝ) / L)) +
              (((dec.tree i ω).feasibleLeaves).map (fun ℓ =>
                if badLeaf ℓ then leafCylProb g H α ℓ.1 else 0)).sum) :=
            Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (htree_le ω) ((dec.μ i).nonneg ω)
      _ = (A * (1 - 2 * α) ^ (t + 1) +
            Real.exp (-L * (α / (1 - α)) ^ ((q : ℝ) / L))) * (∑ ω : dec.Ω i, (dec.μ i).prob ω) +
          ∑ ω : dec.Ω i, (dec.μ i).prob ω *
            (((dec.tree i ω).feasibleLeaves).map (fun ℓ =>
              if badLeaf ℓ then leafCylProb g H α ℓ.1 else 0)).sum := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]; ring
      _ = _ := by rw [(dec.μ i).sum_one, mul_one]
  linarith

/-- **Theorem 3, Part 2 (End-to-End Simultaneous Adaptive Obstruction, eq. (12)):**
Directly on an `AdaptiveCorrector C q δ ε` for a target `i` with hitting set `H` of size
`≤ (δ - α) n / 2` eliminating all recoveries of length `≤ t`:
for every `L > 0` and `v ≥ 1`,
`Pr[g_i ∈ span(G_{Q\H}) ∧ ν ≥ v ∧ w* < L] ≥ 2ε - 2 exp(-(δ - α)² n / 2) - 2^{v-1}(1-2α)^{t+1} - exp(-L b_α^{q/L})`. -/
theorem adaptive_simultaneous_obstruction_end_to_end {n k q t v : ℕ}
    (hn : 1 ≤ n) (hv : 1 ≤ v)
    {C : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (g : Fin n → (Fin k → ZMod 2)) (hg : ∀ x, encodeCol g x ∈ C)
    {δ ε α L : ℝ} (hα0 : 0 < α) (hαδ : α < δ) (hδ1 : δ < 1 / 2)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hL : 0 < L)
    (dec : AdaptiveCorrector C q δ ε) (i : Fin n)
    (H : Finset (Fin n)) (hH : (H.card : ℝ) ≤ (δ - α) * (n : ℝ) / 2)
    (hhit : HitsShortRecoveries g (g i) t H) :
    letI := dec.instFintype i
    let badLeaf (ℓ : TreeLeaf n) : Prop :=
      let Q' := leafDom ℓ.1 \ H
      InColumnSpan g (g i) Q' ∧
      v ≤ Q'.card - Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (g '' (Q' : Set (Fin n)))) ∧
      wStar (fun j : ↥Q' => g j.1) (g i) (fun _ => 1) < L
    2 * ε - 2 * Real.exp (-((δ - α) ^ 2 / 2) * (n : ℝ)) -
        (2 : ℝ) ^ (v - 1) * (1 - 2 * α) ^ (t + 1) -
        Real.exp (-L * (α / (1 - α)) ^ ((q : ℝ) / L)) ≤
      ∑ ω : dec.Ω i, (dec.μ i).prob ω *
        (((dec.tree i ω).feasibleLeaves).map (fun ℓ =>
          if badLeaf ℓ then leafCylProb g H α ℓ.1 else 0)).sum := by
  exact obstruction_with_low_nullity_bound hn hv g hg hα0 hαδ hδ1 hε0 hε1 hL dec i H hH hhit
    (by positivity) (fun _ => Or.inr (Or.inl le_rfl))

/-- **Theorem 3, Part 3 (End-to-End Adaptive Ideal-Port Barrier, eqs. (13)–(14)):**
Directly on `AdaptiveCorrector C q δ ε` with actual contraction-based non-idealness
`IsNonIdealContract`: setting `d = t + 1 - s` (`0 ≤ s ≤ t`),
`β_i^{non-ideal}(s) + exp(-d * b_α^{q/d}) ≥ 2ε - 2 exp(-(δ - α)² n / 2)`.
Moreover, if `β_i^{non-ideal}(s) ≤ 2ε - γ` and `2 exp(-(δ - α)² n / 2) ≤ γ / 2` (`0 < γ < 2`),
then `q ≥ (d / ln(1 / b_α)) * (ln d - ln ln(2 / γ))`. -/
theorem adaptive_ideal_port_barrier_end_to_end {n k q t s : ℕ}
    (hn : 1 ≤ n) (hs : s ≤ t)
    {C : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (g : Fin n → (Fin k → ZMod 2)) (hg : ∀ x, encodeCol g x ∈ C)
    {δ ε α : ℝ} (hα0 : 0 < α) (hαδ : α < δ) (hδ1 : δ < 1 / 2)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (dec : AdaptiveCorrector C q δ ε) (i : Fin n)
    (H : Finset (Fin n)) (hH : (H.card : ℝ) ≤ (δ - α) * (n : ℝ) / 2)
    (hhit : HitsShortRecoveries g (g i) t H) :
    letI := dec.instFintype i
    let d : ℕ := t + 1 - s
    let β_nonIdeal : ℝ := ∑ ω : dec.Ω i, (dec.μ i).prob ω *
      (((dec.tree i ω).feasibleLeaves).map (fun ℓ =>
        if IsNonIdealContract g (g i) (leafDom ℓ.1 \ H) s then leafCylProb g H α ℓ.1 else 0)).sum
    2 * ε - 2 * Real.exp (-((δ - α) ^ 2 / 2) * (n : ℝ)) ≤
      β_nonIdeal + Real.exp (-(d : ℝ) * (α / (1 - α)) ^ ((q : ℝ) / (d : ℝ))) := by
  letI := dec.instFintype i
  intro d β_nonIdeal
  have hd_pos : 1 ≤ d := by dsimp [d]; omega
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hcorr := adaptive_uncond_corr_ge hn g hg hα0.le hαδ (by linarith) hε0 hε1 dec i H hH
  have htree_le : ∀ ω : dec.Ω i,
      (((dec.tree i ω).feasibleLeaves).map (leafSignedCorr g (g i) H α)).sum ≤
        (((dec.tree i ω).feasibleLeaves).map (fun ℓ =>
          if IsNonIdealContract g (g i) (leafDom ℓ.1 \ H) s then leafCylProb g H α ℓ.1 else 0)).sum +
        Real.exp (-(d : ℝ) * (α / (1 - α)) ^ ((q : ℝ) / (d : ℝ))) := by
    intro ω
    have hleaf_bound : ∀ ℓ ∈ (dec.tree i ω).feasibleLeaves,
        leafSignedCorr g (g i) H α ℓ ≤
          (if IsNonIdealContract g (g i) (leafDom ℓ.1 \ H) s then leafCylProb g H α ℓ.1 else 0) +
          Real.exp (-(d : ℝ) * (α / (1 - α)) ^ ((q : ℝ) / (d : ℝ))) * leafCylProb g H α ℓ.1 := by
      intro ℓ hℓ
      set Q := leafDom ℓ.1
      set Q' := Q \ H
      have hprob_nn := leafCylProb_nonneg g H hα0.le (by linarith) ℓ.1
      have hQ_le : Q.card ≤ q := by
        have hdom := feasibleLeavesAux_dom_card_le (dec.tree i ω) (fun _ => none) ℓ hℓ
        have hempty : (leafDom (fun _ : Fin n => (none : Option (ZMod 2)))).card = 0 := by simp [leafDom]
        rw [hempty, zero_add] at hdom
        exact le_trans hdom (dec.depth_le i ω)
      by_cases hni : IsNonIdealContract g (g i) Q' s
      · rw [if_pos hni]
        have hle_prob : leafSignedCorr g (g i) H α ℓ ≤ leafCylProb g H α ℓ.1 := by
          unfold leafSignedCorr leafCylProb
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun e _ => ?_) (by positivity)
          split_ifs
          · have hnn := errProb_nonneg H hα0.le (by linarith) e
            have hsg : zmod2Sign (dot2 x (g i) + ℓ.2) ≤ 1 := by unfold zmod2Sign; split_ifs <;> norm_num
            nlinarith
          · exact le_rfl
        have : 0 ≤ Real.exp (-(d : ℝ) * (α / (1 - α)) ^ ((q : ℝ) / (d : ℝ))) * leafCylProb g H α ℓ.1 :=
          mul_nonneg (Real.exp_pos _).le hprob_nn
        linarith
      · rw [if_neg hni, zero_add]
        by_cases hsp : InColumnSpan g (g i) Q'
        · -- Some J ⊆ Q' with |J| ≤ s has contractedWStar ≥ contractedMinRecoveryLen ≥ d
          unfold IsNonIdealContract at hni
          push Not at hni
          obtain ⟨J, hJ_card, hJ_ideal⟩ := hni
          have hd_le := contractedMinRecoveryLen_ge g (g i) H Q hs hhit hsp J hJ_card
          have hspan_sub : ∃ S : Finset ↥Q', ∑ j ∈ S, g j.1 = g i := by
            obtain ⟨R, hRQ', hR⟩ := (inColumnSpan_iff_exists_recovery g (g i) Q').mp hsp
            refine ⟨Finset.univ.filter (fun j : ↥Q' => j.1 ∈ R), ?_⟩
            rw [← hR]
            refine Finset.sum_bij (fun (j : ↥Q') _ => j.1)
              (fun j hj => (Finset.mem_filter.mp hj).2)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun a ha => ⟨⟨a, hRQ' ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩)
              (fun _ _ => rfl)
          have hw_ge : (d : ℝ) ≤ wStar (fun j : ↥Q' => g j.1) (g i) (fun _ => 1) :=
            le_trans hd_le (le_trans hJ_ideal (contractedWStar_le_wStar (fun j : ↥Q' => g j.1) J (g i) hspan_sub))
          exact le_trans (le_abs_self _) (leafSignedCorr_le_of_wStar g (g i) H hα0 (by linarith) hd_posR ℓ hQ_le hw_ge)
        · -- Non-spanning leaf: leafSignedCorr = 0
          have hzero : leafSignedCorr g (g i) H α ℓ = 0 := by
            let eV : Fin Q'.card ≃ ↥Q' := (Fintype.equivFinOfCardEq (Fintype.card_coe Q')).symm
            have hfac := leafSignedCorr_eq_mul_posteriorBias g (g i) H hα0 (by linarith) ℓ eV
            have hfk := fk_bsc_to_bec (fun r => g (eV r).1) (g i) (fun _ => α) (fun _ => hα0) (fun _ => by linarith)
              (fun r => (ℓ.1 (eV r).1).getD 0)
            have hspan0 : ∀ A : Finset (Fin Q'.card), ¬ InColumnSpan (fun r => g (eV r).1) (g i) A := by
              intro A hA; apply hsp; unfold InColumnSpan at hA ⊢
              refine Submodule.span_mono ?_ hA; rintro _ ⟨r, _, rfl⟩; exact ⟨(eV r).1, Finset.mem_coe.mpr (eV r).2, rfl⟩
            have hsum0 : (∑ A : Finset (Fin Q'.card),
                if InColumnSpan (fun r => g (eV r).1) (g i) A then prodBernProb (fun _ => 1 - α / (1 - α)) A else 0) = 0 :=
              Finset.sum_eq_zero fun A _ => by simp [hspan0 A]
            dsimp only at hfk
            rw [hsum0] at hfk
            rw [hfac, abs_nonpos_iff.mp hfk, mul_zero]
          rw [hzero]; exact mul_nonneg (Real.exp_pos _).le hprob_nn
    have hlist_sum : ∀ (L_list : List (TreeLeaf n)),
        (∀ ℓ ∈ L_list, leafSignedCorr g (g i) H α ℓ ≤
          (if IsNonIdealContract g (g i) (leafDom ℓ.1 \ H) s then leafCylProb g H α ℓ.1 else 0) +
          Real.exp (-(d : ℝ) * (α / (1 - α)) ^ ((q : ℝ) / (d : ℝ))) * leafCylProb g H α ℓ.1) →
        (L_list.map (leafSignedCorr g (g i) H α)).sum ≤
          (L_list.map (fun ℓ => if IsNonIdealContract g (g i) (leafDom ℓ.1 \ H) s then leafCylProb g H α ℓ.1 else 0)).sum +
          Real.exp (-(d : ℝ) * (α / (1 - α)) ^ ((q : ℝ) / (d : ℝ))) *
            (L_list.map (fun ℓ => leafCylProb g H α ℓ.1)).sum := by
      intro L_list
      induction L_list with
      | nil => intro _; simp
      | cons hd tl ih =>
        intro hle; simp only [List.map_cons, List.sum_cons]
        linarith [hle hd List.mem_cons_self, ih (fun x hx => hle x (List.mem_cons_of_mem _ hx))]
    have htot := hlist_sum (dec.tree i ω).feasibleLeaves hleaf_bound
    rw [leafCylProb_sum_one g H α (dec.tree i ω), mul_one] at htot
    exact htot
  have havg : ∑ ω : dec.Ω i, (dec.μ i).prob ω *
        (((dec.tree i ω).feasibleLeaves).map (leafSignedCorr g (g i) H α)).sum ≤
      β_nonIdeal + Real.exp (-(d : ℝ) * (α / (1 - α)) ^ ((q : ℝ) / (d : ℝ))) := by
    calc _ ≤ ∑ ω : dec.Ω i, (dec.μ i).prob ω *
            ((((dec.tree i ω).feasibleLeaves).map (fun ℓ =>
              if IsNonIdealContract g (g i) (leafDom ℓ.1 \ H) s then leafCylProb g H α ℓ.1 else 0)).sum +
              Real.exp (-(d : ℝ) * (α / (1 - α)) ^ ((q : ℝ) / (d : ℝ)))) :=
            Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (htree_le ω) ((dec.μ i).nonneg ω)
      _ = β_nonIdeal + Real.exp (-(d : ℝ) * (α / (1 - α)) ^ ((q : ℝ) / (d : ℝ))) *
            (∑ ω : dec.Ω i, (dec.μ i).prob ω) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]; ring
      _ = _ := by rw [(dec.μ i).sum_one, mul_one]
  linarith

/-! ### 5. Nonadaptive `2^((v - 1)/2)` Parseval Bound (Theorem 3, Part 2) -/

/-- **Nonadaptive Parseval + Cauchy–Schwarz leaf bound (Theorem 3, Part 2):**
For any Boolean function `f : (Fin n → ZMod 2) → ℝ` depending only on `Q` with `|f y| ≤ 1`,
under `X ~ Unif`, fair bits on `H`, and independent `BSC(α)` off `H`, if `H` hits all recoveries
of `target` of size `≤ t` and `Q' = Q \ H` has nullity `ν`:
`|E[(-1)^{⟨X, target⟩} f(Y)]| ≤ 2^(ν / 2) * (1 - 2α)^(t + 1)`. -/
theorem nonadaptive_parseval_correlation_bound {n k t : ℕ} (g : Fin n → (Fin k → ZMod 2))
    (target : Fin k → ZMod 2) (H Q : Finset (Fin n))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hhit : HitsShortRecoveries g target t H)
    (f : (Fin n → ZMod 2) → ℝ) (hf_dep : ∀ y₁ y₂, (∀ j ∈ Q, y₁ j = y₂ j) → f y₁ = f y₂)
    (hf_le1 : ∀ y, |f y| ≤ 1) :
    let Q' := Q \ H
    let ν := Q'.card - Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (g '' (Q' : Set (Fin n))))
    |((2 : ℝ) ^ k)⁻¹ * ∑ x : Fin k → ZMod 2, ∑ e : Fin n → ZMod 2,
        errProb H α e * zmod2Sign (dot2 x target) * f (encodeCol g x + e)| ≤
      Real.sqrt ((2 : ℝ) ^ ν) * (1 - 2 * α) ^ (t + 1) := by
  intro Q' ν
  -- Fourier/Walsh coefficient f_hat(S) = 2^{-n} ∑ y, f(y) * χ_S(y) for S ⊆ Q
  let fHat (S : Finset (Fin n)) : ℝ :=
    ((2 : ℝ) ^ n)⁻¹ * ∑ y : Fin n → ZMod 2, f y * zmod2Sign (∑ j ∈ S, y j)
  -- Express f(y) = ∑_{S ⊆ Q} fHat(S) * zmod2Sign(∑_{j ∈ S} y j)
  have hf_walsh : ∀ y : Fin n → ZMod 2,
      f y = ∑ S ∈ Q.powerset, fHat S * zmod2Sign (∑ j ∈ S, y j) := by
    intro y
    dsimp [fHat]
    simp_rw [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
    -- Swap ∑ S and ∑ y'
    have hswap : (∑ S ∈ Q.powerset, ∑ y' : Fin n → ZMod 2,
        f y' * (zmod2Sign (∑ j ∈ S, y' j) * zmod2Sign (∑ j ∈ S, y j))) =
        ∑ y' : Fin n → ZMod 2, f y' *
          ∑ S ∈ Q.powerset, zmod2Sign (∑ j ∈ S, (y' j + y j)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.sum_add_distrib, zmod2Sign_add]
    have hprod_id : ∀ y' : Fin n → ZMod 2,
        ∑ S ∈ Q.powerset, zmod2Sign (∑ j ∈ S, (y' j + y j)) =
          if ∀ j ∈ Q, y' j = y j then (2 : ℝ) ^ Q.card else 0 := by
      intro y'
      have hsign : ∀ U : Finset (Fin n), zmod2Sign (∑ j ∈ U, (y' j + y j)) =
          ∏ j ∈ U, zmod2Sign (y' j + y j) := by
        intro U; induction U using Finset.induction_on with
        | empty => simp [zmod2Sign_zero]
        | @insert j T hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, zmod2Sign_add, ih]
      simp_rw [hsign]
      have h1 : ∑ S ∈ Q.powerset, ∏ j ∈ S, zmod2Sign (y' j + y j) =
          ∏ j ∈ Q, (zmod2Sign (y' j + y j) + 1) := by
        rw [Finset.prod_add]; refine Finset.sum_congr rfl fun S _ => by simp
      rw [h1]
      by_cases hall : ∀ j ∈ Q, y' j = y j
      · rw [if_pos hall]
        have h2 : ∀ j ∈ Q, zmod2Sign (y' j + y j) + 1 = 2 := fun j hj => by
          rw [hall j hj, CharTwo.add_self_eq_zero, zmod2Sign_zero]; norm_num
        rw [Finset.prod_congr rfl h2, Finset.prod_const]
      · rw [if_neg hall]; push Not at hall; obtain ⟨j₀, hj₀Q, hne⟩ := hall
        refine Finset.prod_eq_zero hj₀Q ?_
        have hne0 : y' j₀ + y j₀ ≠ 0 := fun h0 => hne (by
          have := congrArg (· + y j₀) h0
          rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at this; exact this)
        rw [zmod2_eq_one_of_ne_zero hne0, zmod2Sign_one]; norm_num
    simp_rw [mul_assoc]
    rw [hswap]
    simp_rw [hprod_id]
    have hconst : ∑ y' : Fin n → ZMod 2, f y' * (if ∀ j ∈ Q, y' j = y j then (2 : ℝ) ^ Q.card else 0) =
        f y * (2 : ℝ) ^ n := by
      have hcongr : ∀ y' : Fin n → ZMod 2,
          f y' * (if ∀ j ∈ Q, y' j = y j then (2 : ℝ) ^ Q.card else 0) =
          f y * (2 : ℝ) ^ Q.card * (if ∀ j ∈ Q, y' j = y j then 1 else 0) := fun y' => by
        by_cases h : ∀ j ∈ Q, y' j = y j
        · rw [if_pos h, if_pos h, hf_dep y' y h, mul_one]
        · rw [if_neg h, if_neg h, mul_zero, mul_zero]
      simp_rw [hcongr, ← Finset.mul_sum]
      have hcnt : (∑ y' : Fin n → ZMod 2, if ∀ j ∈ Q, y' j = y j then (1 : ℝ) else 0) =
          (2 : ℝ) ^ (n - Q.card) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcard : (Finset.univ.filter (fun y' : Fin n → ZMod 2 => ∀ j ∈ Q, y' j = y j)).card =
            Fintype.card ({j : Fin n // j ∉ Q} → ZMod 2) := by
          refine Finset.card_bij (fun y' _ => fun j : {j : Fin n // j ∉ Q} => y' j.1)
            (fun _ _ => Finset.mem_univ _)
            (fun y₁ h₁ y₂ h₂ heq => by
              ext j; by_cases hj : j ∈ Q
              · rw [(Finset.mem_filter.mp h₁).2 j hj, (Finset.mem_filter.mp h₂).2 j hj]
              · exact congrFun heq ⟨j, hj⟩)
            (fun u _ => ⟨fun j => if hj : j ∈ Q then y j else u ⟨j, hj⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => by simp [hj]⟩,
              by ext ⟨j, hj⟩; simp [hj]⟩)
        rw [hcard, Fintype.card_fun, ZMod.card 2, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
        norm_cast
      rw [hcnt, mul_assoc, ← pow_add, Nat.add_sub_cancel' (by simpa using Finset.card_le_univ Q)]
    rw [hconst, mul_comm (f y), ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  -- Parseval: ∑_{S ⊆ Q} (fHat S)^2 ≤ 1
  have hparseval : ∑ S ∈ Q.powerset, (fHat S) ^ 2 ≤ 1 := by
    have hpar_eq : ∑ S ∈ Q.powerset, (fHat S) ^ 2 = ((2 : ℝ) ^ n)⁻¹ * ∑ y : Fin n → ZMod 2, (f y) ^ 2 := by
      have h1 : ∑ y : Fin n → ZMod 2, (f y) ^ 2 =
          ∑ y : Fin n → ZMod 2, f y * ∑ S ∈ Q.powerset, fHat S * zmod2Sign (∑ j ∈ S, y j) := by
        refine Finset.sum_congr rfl fun y _ => by rw [sq, ← hf_walsh y]
      rw [h1]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      have hpull : (∑ y : Fin n → ZMod 2, ((2 : ℝ) ^ n)⁻¹ * (f y * (fHat S * zmod2Sign (∑ j ∈ S, y j)))) =
          fHat S * (((2 : ℝ) ^ n)⁻¹ * ∑ y : Fin n → ZMod 2, f y * zmod2Sign (∑ j ∈ S, y j)) := by
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
      rw [hpull, sq]
    rw [hpar_eq]
    calc ((2 : ℝ) ^ n)⁻¹ * ∑ y : Fin n → ZMod 2, (f y) ^ 2
        ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ _y : Fin n → ZMod 2, (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by positivity)
          have h := hf_le1 y
          nlinarith [sq_abs (f y), abs_nonneg (f y)]
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card 2, Fintype.card_fin,
              nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel₀ (by positivity)]
  -- Substitute Walsh expansion into correlation: only S ∈ Rec := {S ⊆ Q' | IsRecovery g target S} survive!
  set Rec := Q'.powerset.filter (fun S => IsRecovery g target S)
  have hcorr_eq :
      ((2 : ℝ) ^ k)⁻¹ * ∑ x : Fin k → ZMod 2, ∑ e : Fin n → ZMod 2,
          errProb H α e * zmod2Sign (dot2 x target) * f (encodeCol g x + e) =
      ∑ S ∈ Rec, fHat S * (1 - 2 * α) ^ S.card := by
    have hEe : ∀ S : Finset (Fin n),
        ∑ e : Fin n → ZMod 2, errProb H α e * zmod2Sign (∑ j ∈ S, e j) =
          if Disjoint S H then (1 - 2 * α) ^ S.card else 0 := by
      intro S
      have hsign_prod : ∀ e : Fin n → ZMod 2, zmod2Sign (∑ j ∈ S, e j) = ∏ j ∈ S, zmod2Sign (e j) := by
        intro e; induction S using Finset.induction_on with
        | empty => simp [zmod2Sign_zero]
        | @insert j T hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, zmod2Sign_add, ih]
      have hterm : ∀ e : Fin n → ZMod 2,
          errProb H α e * zmod2Sign (∑ j ∈ S, e j) =
            ∏ j : Fin n, (if j ∈ H then (1 / 2 : ℝ) else if e j = 1 then α else 1 - α) *
              (if j ∈ S then zmod2Sign (e j) else 1) := by
        intro e; rw [hsign_prod e]; unfold errProb; rw [Finset.prod_mul_distrib]; congr 1
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]; congr 1; ext j; simp
      simp_rw [hterm]
      rw [(Fintype.prod_sum (fun (j : Fin n) (b : ZMod 2) =>
        (if j ∈ H then (1 / 2 : ℝ) else if b = 1 then α else 1 - α) *
          (if j ∈ S then zmod2Sign b else 1))).symm]
      have hcoord : ∀ j : Fin n,
          ∑ b : ZMod 2, (if j ∈ H then (1 / 2 : ℝ) else if b = 1 then α else 1 - α) *
            (if j ∈ S then zmod2Sign b else 1) =
          if j ∈ S then (if j ∈ H then 0 else 1 - 2 * α) else 1 := by
        intro j; rw [sum_zmod2]
        by_cases hjS : j ∈ S <;> by_cases hjH : j ∈ H <;>
          simp [hjS, hjH, zmod2Sign_zero, zmod2Sign_one] <;> ring
      simp_rw [hcoord]
      by_cases hdisj : Disjoint S H
      · rw [if_pos hdisj]
        have h1 : ∀ j : Fin n, (if j ∈ S then (if j ∈ H then (0 : ℝ) else 1 - 2 * α) else 1) =
            if j ∈ S then 1 - 2 * α else 1 := fun j => by
          by_cases hjS : j ∈ S
          · simp [hjS, Finset.disjoint_left.mp hdisj hjS]
          · simp [hjS]
        simp_rw [h1, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        congr 1; congr 1; ext j; simp
      · rw [if_neg hdisj]; rw [Finset.not_disjoint_iff] at hdisj
        obtain ⟨j₀, hj₀S, hj₀H⟩ := hdisj
        exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀S, hj₀H])
    -- Expand f(encodeCol g x + e) via hf_walsh
    have hexp :
        ((2 : ℝ) ^ k)⁻¹ * ∑ x : Fin k → ZMod 2, ∑ e : Fin n → ZMod 2,
          errProb H α e * zmod2Sign (dot2 x target) * f (encodeCol g x + e) =
        ∑ S ∈ Q.powerset, fHat S * (((2 : ℝ) ^ k)⁻¹ * ∑ x : Fin k → ZMod 2,
          zmod2Sign (dot2 x (target + ∑ j ∈ S, g j))) *
          (∑ e : Fin n → ZMod 2, errProb H α e * zmod2Sign (∑ j ∈ S, e j)) := by
      simp_rw [hf_walsh]
      have h1 : ∀ x e, errProb H α e * zmod2Sign (dot2 x target) *
          (∑ S ∈ Q.powerset, fHat S * zmod2Sign (∑ j ∈ S, (encodeCol g x + e) j)) =
          ∑ S ∈ Q.powerset, fHat S * zmod2Sign (dot2 x (target + ∑ j ∈ S, g j)) *
            (errProb H α e * zmod2Sign (∑ j ∈ S, e j)) := by
        intro x e; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => ?_
        have hsum_add : (∑ j ∈ S, (encodeCol g x + e) j) = dot2 x (∑ j ∈ S, g j) + ∑ j ∈ S, e j := by
          have hdot_sum : ∀ U : Finset (Fin n), dot2 x (∑ j ∈ U, g j) = ∑ j ∈ U, dot2 x (g j) := by
            intro U; induction U using Finset.induction_on with
            | empty => simp [dot2_zero_right]
            | @insert j T hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, dot2_add_right, ih]
          rw [hdot_sum S, ← Finset.sum_add_distrib]; rfl
        rw [hsum_add, zmod2Sign_add, dot2_add_right, zmod2Sign_add]; ring
      simp_rw [h1]
      have hswap : ∑ x : Fin k → ZMod 2, ∑ e : Fin n → ZMod 2, ∑ S ∈ Q.powerset,
          fHat S * zmod2Sign (dot2 x (target + ∑ j ∈ S, g j)) * (errProb H α e * zmod2Sign (∑ j ∈ S, e j)) =
          ∑ S ∈ Q.powerset, fHat S * (∑ x : Fin k → ZMod 2, zmod2Sign (dot2 x (target + ∑ j ∈ S, g j))) *
            (∑ e : Fin n → ZMod 2, errProb H α e * zmod2Sign (∑ j ∈ S, e j)) := by
        conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ => ?_
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => by ring
    rw [hexp]
    simp_rw [sum_zmod2Sign_dot2, hEe]
    rw [Finset.sum_filter]
    have hpow_sub : Q'.powerset ⊆ Q.powerset := Finset.powerset_mono.mpr Finset.sdiff_subset
    rw [← Finset.sum_subset hpow_sub]
    · refine Finset.sum_congr rfl fun S hS => ?_
      have hdisj : Disjoint S H := by
        rw [Finset.disjoint_left]; intro j hjS hjH
        exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hS hjS)).2 hjH
      rw [if_pos hdisj]
      have hself : target + target = 0 := by ext r; exact CharTwo.add_self_eq_zero _
      have hiff : (target + ∑ j ∈ S, g j = 0) ↔ IsRecovery g target S := by
        unfold IsRecovery; constructor
        · intro h; have := congrArg (target + ·) h
          rw [← add_assoc, hself, zero_add, add_zero] at this; exact this
        · intro h; rw [h, hself]
      by_cases hr : IsRecovery g target S
      · rw [if_pos (hiff.mpr hr), if_pos hr, inv_mul_cancel₀ (by positivity), mul_one]
      · rw [if_neg (mt hiff.mp hr), if_neg hr, mul_zero, mul_zero, zero_mul]
    · intro S hSQ hSQ'
      have hnot_disj : ¬ Disjoint S H := by
        intro hd; apply hSQ'; rw [Finset.mem_powerset]; intro j hjS
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mp hSQ hjS, Finset.disjoint_left.mp hd hjS⟩
      rw [if_neg hnot_disj, mul_zero]
  -- Apply Cauchy-Schwarz on Rec and |Rec| ≤ 2^ν
  have hRec_card : Rec.card ≤ 2 ^ ν := by
    -- Reuse the exact coset-size bound: either Rec = ∅ or Rec injects into ker(G_{Q'}) of size 2^ν
    rcases Rec.eq_empty_or_nonempty with hempty | ⟨S₀, hS₀⟩
    · rw [hempty, Finset.card_empty]; exact Nat.zero_le _
    · let Gmap : (Q' → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) :=
        { toFun := fun v => ∑ j : Q', v j • g j.1
          map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun c a => by simp [mul_smul, Finset.smul_sum] }
      have hker_card : Fintype.card (LinearMap.ker Gmap) = 2 ^ ν := by
        rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card 2]; congr 1
        have hrn := LinearMap.finrank_range_add_finrank_ker Gmap
        have hdom : Module.finrank (ZMod 2) (Q' → ZMod 2) = Q'.card := by
          rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
        have hrange : LinearMap.range Gmap = Submodule.span (ZMod 2) (g '' (Q' : Set (Fin n))) := by
          ext v; simp only [LinearMap.mem_range]
          change (∃ a : Q' → ZMod 2, ∑ j : Q', a j • g j.1 = v) ↔ InColumnSpan g v Q'
          rw [inColumnSpan_iff_exists_recovery]; constructor
          · rintro ⟨a, rfl⟩
            refine ⟨(Finset.univ.filter (fun j : Q' => a j ≠ 0)).map (Function.Embedding.subtype _),
              fun x hx => by rcases Finset.mem_map.mp hx with ⟨j, _, rfl⟩; exact j.2, ?_⟩
            unfold IsRecovery; rw [Finset.sum_map, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Q' => a j ≠ 0)]
            have h0 : ∑ j ∈ Finset.univ.filter (fun j : Q' => ¬ a j ≠ 0), a j • g j.1 = 0 :=
              Finset.sum_eq_zero fun j hj => by simp [not_not.mp (Finset.mem_filter.mp hj).2]
            rw [h0, add_zero]
            exact Finset.sum_congr rfl fun j hj => by rw [zmod2_eq_one_of_ne_zero (Finset.mem_filter.mp hj).2, one_smul]; rfl
          · rintro ⟨R, hRQ', hR⟩; refine ⟨fun j => if j.1 ∈ R then 1 else 0, ?_⟩; rw [← hR]
            calc ∑ j : Q', (if j.1 ∈ R then (1 : ZMod 2) else 0) • g j.1
                = ∑ j ∈ Q', if j ∈ R then g j else 0 := by rw [← Finset.sum_coe_sort Q']; exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
              _ = ∑ j ∈ Q'.filter (· ∈ R), g j := (Finset.sum_filter _ _).symm
              _ = ∑ j ∈ R, g j := by congr 1; ext j; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hRQ' h, h⟩⟩
        rw [hrange, hdom] at hrn; dsimp [ν]; omega
      rw [← hker_card]
      have hS₀_rec : IsRecovery g target S₀ := (Finset.mem_filter.mp hS₀).2
      have hS₀_sub : S₀ ⊆ Q' := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₀).1
      let φ : Finset (Fin n) → (Q' → ZMod 2) := fun S j => (if j.1 ∈ S then 1 else 0) + (if j.1 ∈ S₀ then 1 else 0)
      have hcard_le : Rec.card ≤ (Finset.univ.filter (fun v : Q' → ZMod 2 => v ∈ LinearMap.ker Gmap)).card := by
        refine Finset.card_le_card_of_injOn φ (fun S hS => Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)) ?_
        · have hS_rec := (Finset.mem_filter.mp hS).2
          have hS_sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
          rw [LinearMap.mem_ker]
          have hsum_ind : ∀ R ⊆ Q', (∑ j : Q', (if j.1 ∈ R then (1 : ZMod 2) else 0) • g j.1) = ∑ j ∈ R, g j := by
            intro R hRQ'; calc _ = ∑ j ∈ Q', if j ∈ R then g j else 0 := by rw [← Finset.sum_coe_sort Q']; exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
              _ = ∑ j ∈ Q'.filter (· ∈ R), g j := (Finset.sum_filter _ _).symm
              _ = ∑ j ∈ R, g j := by congr 1; ext j; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hRQ' h, h⟩⟩
          change ∑ j : Q', ((if j.1 ∈ S then (1 : ZMod 2) else 0) + (if j.1 ∈ S₀ then 1 else 0)) • g j.1 = 0
          simp_rw [add_smul, Finset.sum_add_distrib]; rw [hsum_ind S hS_sub, hsum_ind S₀ hS₀_sub, hS_rec, hS₀_rec]
          ext r; exact CharTwo.add_self_eq_zero _
        · intro S₁ hS₁ S₂ hS₂ heq
          have h1sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1
          have h2sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1
          ext a; by_cases haQ : a ∈ Q'
          · have h := congrFun heq ⟨a, haQ⟩; dsimp [φ] at h
            have h' := congrArg (· + (if a ∈ S₀ then (1 : ZMod 2) else 0)) h
            simp only [add_assoc, CharTwo.add_self_eq_zero, add_zero] at h'
            by_cases h1 : a ∈ S₁ <;> by_cases h2 : a ∈ S₂ <;> simp [h1, h2] at h' ⊢
          · exact ⟨fun h => absurd (h1sub h) haQ, fun h => absurd (h2sub h) haQ⟩
      have hcard_eq : (Finset.univ.filter (fun v : Q' → ZMod 2 => v ∈ LinearMap.ker Gmap)).card =
          Fintype.card (LinearMap.ker Gmap) := (Fintype.card_of_subtype _ (fun _ => by simp)).symm
      omega
  rw [hcorr_eq]
  -- Cauchy-Schwarz: (∑_{S ∈ Rec} fHat S * (1 - 2α)^|S|)^2 ≤ (∑_{S ∈ Rec} (fHat S)^2) * (∑_{S ∈ Rec} (1 - 2α)^(2|S|))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Rec fHat (fun S => (1 - 2 * α) ^ S.card)
  have hRec_sub_Q : Rec ⊆ Q.powerset := fun S hS =>
    Finset.powerset_mono.mpr Finset.sdiff_subset (Finset.mem_filter.mp hS).1
  have hsum_fhat : ∑ S ∈ Rec, (fHat S) ^ 2 ≤ 1 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hRec_sub_Q fun _ _ _ => sq_nonneg _) hparseval
  have hsum_pow : ∑ S ∈ Rec, ((1 - 2 * α) ^ S.card) ^ 2 ≤ (2 : ℝ) ^ ν * ((1 - 2 * α) ^ (t + 1)) ^ 2 := by
    have hterm : ∀ S ∈ Rec, ((1 - 2 * α) ^ S.card) ^ 2 ≤ ((1 - 2 * α) ^ (t + 1)) ^ 2 := by
      intro S hS
      have hS_rec := (Finset.mem_filter.mp hS).2
      have hS_sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      have hS_big : t + 1 ≤ S.card := by
        by_contra hlt; push Not at hlt
        obtain ⟨a, ha⟩ := hhit S (by omega) hS_rec
        rw [Finset.mem_inter] at ha
        exact (Finset.mem_sdiff.mp (hS_sub ha.2)).2 ha.1
      have h1 : (1 - 2 * α) ^ S.card ≤ (1 - 2 * α) ^ (t + 1) :=
        pow_le_pow_of_le_one (by linarith) (by linarith) hS_big
      exact pow_le_pow_left₀ (pow_nonneg (by linarith) _) h1 2
    calc ∑ S ∈ Rec, ((1 - 2 * α) ^ S.card) ^ 2
        ≤ ∑ _S ∈ Rec, ((1 - 2 * α) ^ (t + 1)) ^ 2 := Finset.sum_le_sum hterm
      _ = (Rec.card : ℝ) * ((1 - 2 * α) ^ (t + 1)) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ ν * ((1 - 2 * α) ^ (t + 1)) ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hRec_card) (sq_nonneg _)
  have hsq_le : (∑ S ∈ Rec, fHat S * (1 - 2 * α) ^ S.card) ^ 2 ≤
      (Real.sqrt ((2 : ℝ) ^ ν) * (1 - 2 * α) ^ (t + 1)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc (∑ S ∈ Rec, fHat S * (1 - 2 * α) ^ S.card) ^ 2
        ≤ (∑ S ∈ Rec, (fHat S) ^ 2) * (∑ S ∈ Rec, ((1 - 2 * α) ^ S.card) ^ 2) := hcs
      _ ≤ 1 * ((2 : ℝ) ^ ν * ((1 - 2 * α) ^ (t + 1)) ^ 2) :=
          mul_le_mul hsum_fhat hsum_pow (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
      _ = (2 : ℝ) ^ ν * ((1 - 2 * α) ^ (t + 1)) ^ 2 := one_mul _
  have hrhs_nn : 0 ≤ Real.sqrt ((2 : ℝ) ^ ν) * (1 - 2 * α) ^ (t + 1) :=
    mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (by linarith) _)
  nlinarith [sq_abs (∑ S ∈ Rec, fHat S * (1 - 2 * α) ^ S.card)]

/-! ### 6. The `q = o(log n log log n)` Converse (Theorem 3, Part 3) -/

/-- **Theorem 3, Part 3 (`q = o(log n log log n)` Converse):**
Along any sequence with `n_m → ∞` and `q_m / (ln n_m * ln (ln n_m)) → 0`, choosing
`t_m = ⌊lam ln n_m⌋`, `v_m = ⌈c₁ ln n_m⌉` (with `0 < c₁ < lam ln(1/(1-2α)) / ln 2`),
and `L_m = t_m * max((ln t_m)^(-1/2), √(q_m / (t_m ln t_m)))`:
1. `2^(v_m - 1) * (1 - 2α)^(t_m + 1) → 0`;
2. `L_m / t_m → 0` (so `L_m = o(ln n_m)`);
3. `exp(-L_m * b_α^(q_m / L_m)) → 0` and `exp(-d_m * b_α^(q_m / d_m)) → 0` for `d_m = t_m + 1 - t_m / 2`.
Combined with `adaptive_simultaneous_obstruction_end_to_end` and `adaptive_ideal_port_barrier_end_to_end`,
every adaptive `o(log n log log n)` corrector must simultaneously span `g_i`, have `ν ≥ v_m = Ω(log n)`,
have `w* < L_m = o(log n)`, and satisfy `IsNonIdealContract (Q \ H_i) (t_m / 2)` on a `≥ 2ε - o(1)`
fraction of realized query paths. -/
theorem adaptive_sub_loglog_converse_terms {α lam c₁ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1 / 2) (hlam0 : 0 < lam)
    (hc₁0 : 0 < c₁) (hc₁_lt : c₁ < lam * Real.log (1 / (1 - 2 * α)) / Real.log 2)
    (n q : ℕ → ℕ)
    (hn_inf : Filter.Tendsto (fun m => (n m : ℝ)) Filter.atTop Filter.atTop)
    (hq_littleo : Filter.Tendsto (fun m => (q m : ℝ) / (Real.log (n m : ℝ) * Real.log (Real.log (n m : ℝ))))
      Filter.atTop (nhds 0)) :
    let bα := α / (1 - α)
    let t (m : ℕ) := Nat.floor (lam * Real.log (n m : ℝ))
    let v (m : ℕ) := Nat.ceil (c₁ * Real.log (n m : ℝ))
    let L (m : ℕ) := (t m : ℝ) * max ((Real.log (t m : ℝ)) ^ (-(1 / 2 : ℝ)))
      (Real.sqrt ((q m : ℝ) / ((t m : ℝ) * Real.log (t m : ℝ))))
    let d (m : ℕ) := t m + 1 - t m / 2
    Filter.Tendsto (fun m => (2 : ℝ) ^ (v m - 1) * (1 - 2 * α) ^ (t m + 1)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun m => L m / (t m : ℝ)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun m => Real.exp (-L m * bα ^ ((q m : ℝ) / L m))) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun m => Real.exp (-(d m : ℝ) * bα ^ ((q m : ℝ) / (d m : ℝ)))) Filter.atTop (nhds 0) := by
  intro bα t v L d
  have hb0 : 0 < bα := div_pos hα0 (by linarith)
  have hb1 : bα < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hlogn_inf : Filter.Tendsto (fun m => Real.log (n m : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hn_inf
  have ht_inf : Filter.Tendsto (fun m => (t m : ℝ)) Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun m => lam * Real.log (n m : ℝ) - 1) Filter.atTop Filter.atTop :=
      (Filter.Tendsto.const_mul_atTop hlam0 hlogn_inf).atTop_add tendsto_const_nhds
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ h1
    filter_upwards [hlogn_inf.eventually (Filter.eventually_ge_atTop (0 : ℝ))] with m hm
    linarith [Nat.lt_floor_add_one (lam * Real.log (n m : ℝ))]
  have hlogt_inf : Filter.Tendsto (fun m => Real.log (t m : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp ht_inf
  -- Part 1: 2^(v m - 1) * (1 - 2α)^(t m + 1) → 0
  have hpart1 : Filter.Tendsto (fun m => (2 : ℝ) ^ (v m - 1) * (1 - 2 * α) ^ (t m + 1)) Filter.atTop (nhds 0) := by
    set gap : ℝ := lam * Real.log (1 / (1 - 2 * α)) - c₁ * Real.log 2
    have hgap_pos : 0 < gap := by
      dsimp [gap]; have := (lt_div_iff₀ log_two_pos).mp hc₁_lt; linarith
    have hexp_zero : Filter.Tendsto (fun m => Real.exp (-gap * Real.log (n m : ℝ))) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg (by linarith) hlogn_inf)
    refine squeeze_zero' (Filter.Eventually.of_forall fun m =>
      mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by linarith) _)) ?_ hexp_zero
    filter_upwards [hlogn_inf.eventually (Filter.eventually_ge_atTop (1 / c₁))] with m hm
    have hv_le : ((v m - 1 : ℕ) : ℝ) ≤ c₁ * Real.log (n m : ℝ) := by
      have hc1_log : 1 ≤ c₁ * Real.log (n m : ℝ) := by
        have := mul_le_mul_of_nonneg_left hm hc₁0.le
        rwa [mul_one_div_cancel hc₁0.ne'] at this
      have hv_pos : 1 ≤ v m := Nat.one_le_iff_ne_zero.mpr (by
        intro h0; have : c₁ * Real.log (n m : ℝ) ≤ 0 := Nat.ceil_eq_zero.mp h0; linarith)
      rw [Nat.cast_sub hv_pos, Nat.cast_one]
      have := (Nat.ceil_lt_add_one (by linarith : 0 ≤ c₁ * Real.log (n m : ℝ))).le
      linarith
    have ht1_ge : lam * Real.log (n m : ℝ) ≤ ((t m + 1 : ℕ) : ℝ) := by
      push_cast; exact (Nat.lt_floor_add_one _).le
    have h1m2α_pos : 0 < 1 - 2 * α := by linarith
    rw [← Real.exp_log (mul_pos (pow_pos (by norm_num) _) (pow_pos h1m2α_pos _))]
    apply Real.exp_le_exp.mpr
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have hlog_inv : Real.log (1 - 2 * α) = -Real.log (1 / (1 - 2 * α)) := by
      rw [one_div, Real.log_inv, neg_neg]
    rw [hlog_inv]
    have hlog1m_pos : 0 < Real.log (1 / (1 - 2 * α)) := Real.log_pos ((one_lt_div h1m2α_pos).mpr (by linarith))
    have h1 : ((v m - 1 : ℕ) : ℝ) * Real.log 2 ≤ c₁ * Real.log (n m : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hv_le log_two_pos.le
    have h2 : lam * Real.log (n m : ℝ) * Real.log (1 / (1 - 2 * α)) ≤ ((t m + 1 : ℕ) : ℝ) * Real.log (1 / (1 - 2 * α)) :=
      mul_le_mul_of_nonneg_right ht1_ge hlog1m_pos.le
    dsimp [gap]; linarith
  -- Helper: q m / (t m * ln(t m)) → 0
  have hq_div_tlogt : Filter.Tendsto (fun m => (q m : ℝ) / ((t m : ℝ) * Real.log (t m : ℝ))) Filter.atTop (nhds 0) := by
    -- Eventually t m ≥ (lam / 2) * ln(n m) and ln(t m) ≥ (1/2) * ln(ln(n m))
    have hscale : ∀ᶠ m in Filter.atTop,
        0 ≤ (q m : ℝ) / ((t m : ℝ) * Real.log (t m : ℝ)) ∧
        (q m : ℝ) / ((t m : ℝ) * Real.log (t m : ℝ)) ≤
          (4 / lam) * ((q m : ℝ) / (Real.log (n m : ℝ) * Real.log (Real.log (n m : ℝ)))) := by
      have h1 : ∀ᶠ m in Filter.atTop, max (2 / lam) (Real.exp (2 * |Real.log (lam / 2)| + 2)) ≤ Real.log (n m : ℝ) :=
        hlogn_inf.eventually (Filter.eventually_ge_atTop _)
      filter_upwards [h1] with m hm
      have hlogn_ge1 : 2 / lam ≤ Real.log (n m : ℝ) := le_trans (le_max_left _ _) hm
      have hlogn_ge2 : Real.exp (2 * |Real.log (lam / 2)| + 2) ≤ Real.log (n m : ℝ) := le_trans (le_max_right _ _) hm
      have hlogn_pos : 0 < Real.log (n m : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hlogn_ge2
      have hloglog_ge : 2 * |Real.log (lam / 2)| + 2 ≤ Real.log (Real.log (n m : ℝ)) := by
        have := Real.log_le_log (Real.exp_pos _) hlogn_ge2
        rwa [Real.log_exp] at this
      have hloglog_pos : 0 < Real.log (Real.log (n m : ℝ)) := by linarith [abs_nonneg (Real.log (lam / 2))]
      have ht_ge : (lam / 2) * Real.log (n m : ℝ) ≤ (t m : ℝ) := by
        have h1 : 1 ≤ (lam / 2) * Real.log (n m : ℝ) := by
          have := mul_le_mul_of_nonneg_left hlogn_ge1 (half_pos hlam0).le
          rwa [show lam / 2 * (2 / lam) = 1 by field_simp [hlam0.ne']] at this
        have := (Nat.lt_floor_add_one (lam * Real.log (n m : ℝ))).le
        dsimp [t]; linarith
      have ht_pos : 0 < (t m : ℝ) := lt_of_lt_of_le (mul_pos (half_pos hlam0) hlogn_pos) ht_ge
      have hlogt_ge : (1 / 2) * Real.log (Real.log (n m : ℝ)) ≤ Real.log (t m : ℝ) := by
        have h1 := Real.log_le_log (mul_pos (half_pos hlam0) hlogn_pos) ht_ge
        rw [Real.log_mul (half_pos hlam0).ne' hlogn_pos.ne'] at h1
        linarith [neg_abs_le (Real.log (lam / 2))]
      have hlogt_pos : 0 < Real.log (t m : ℝ) := lt_of_lt_of_le (by positivity) hlogt_ge
      refine ⟨by positivity, ?_⟩
      have hprod_ge : (lam / 4) * (Real.log (n m : ℝ) * Real.log (Real.log (n m : ℝ))) ≤ (t m : ℝ) * Real.log (t m : ℝ) := by
        calc (lam / 4) * (Real.log (n m : ℝ) * Real.log (Real.log (n m : ℝ)))
            = ((lam / 2) * Real.log (n m : ℝ)) * ((1 / 2) * Real.log (Real.log (n m : ℝ))) := by ring
          _ ≤ (t m : ℝ) * Real.log (t m : ℝ) :=
              mul_le_mul ht_ge hlogt_ge (by positivity) ht_pos.le
      calc (q m : ℝ) / ((t m : ℝ) * Real.log (t m : ℝ))
          ≤ (q m : ℝ) / ((lam / 4) * (Real.log (n m : ℝ) * Real.log (Real.log (n m : ℝ)))) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hprod_ge
        _ = (4 / lam) * ((q m : ℝ) / (Real.log (n m : ℝ) * Real.log (Real.log (n m : ℝ)))) := by
            field_simp [hlam0.ne', hlogn_pos.ne', hloglog_pos.ne']
    have hupper : Filter.Tendsto (fun m => (4 / lam) * ((q m : ℝ) / (Real.log (n m : ℝ) * Real.log (Real.log (n m : ℝ)))))
        Filter.atTop (nhds 0) := by simpa using hq_littleo.const_mul (4 / lam)
    exact squeeze_zero' (hscale.mono fun _ h => h.1) (hscale.mono fun _ h => h.2) hupper
  -- Part 2: L m / t m → 0
  have hpart2 : Filter.Tendsto (fun m => L m / (t m : ℝ)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun m => (Real.log (t m : ℝ)) ^ (-(1 / 2 : ℝ))) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hlogt_inf
    have h2 : Filter.Tendsto (fun m => Real.sqrt ((q m : ℝ) / ((t m : ℝ) * Real.log (t m : ℝ)))) Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hq_div_tlogt
    have hmax : Filter.Tendsto (fun m => max ((Real.log (t m : ℝ)) ^ (-(1 / 2 : ℝ)))
        (Real.sqrt ((q m : ℝ) / ((t m : ℝ) * Real.log (t m : ℝ))))) Filter.atTop (nhds 0) := by
      simpa using h1.max h2
    refine hmax.congr' ?_
    filter_upwards [ht_inf.eventually (Filter.eventually_gt_atTop (0 : ℝ))] with m hm
    dsimp [L]; rw [mul_div_cancel_left₀ _ hm.ne']
  -- Part 3: L m * bα^(q m / L m) → ∞, hence exp(-L m * bα^(q m / L m)) → 0
  have hpart3 : Filter.Tendsto (fun m => Real.exp (-L m * bα ^ ((q m : ℝ) / L m))) Filter.atTop (nhds 0) := by
    -- Show L m * bα^(q m / L m) → ∞:
    -- Since L m ≥ t m / √(ln t m) and q m / L m = o(ln t m), eventually q m / L m ≤ (1/2) ln t m / ln(1/bα),
    -- so bα^(q m / L m) ≥ (t m)^(-1/2), giving L m * bα^(q m / L m) ≥ √(t m) / √(ln t m) → ∞!
    have hlogb_pos : 0 < Real.log (1 / bα) := Real.log_pos ((one_lt_div hb0).mpr hb1)
    have hqL_div_logt : Filter.Tendsto (fun m => ((q m : ℝ) / L m) / Real.log (t m : ℝ)) Filter.atTop (nhds 0) := by
      have hsq : Filter.Tendsto (fun m => Real.sqrt ((q m : ℝ) / ((t m : ℝ) * Real.log (t m : ℝ)))) Filter.atTop (nhds 0) := by
        simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hq_div_tlogt
      refine squeeze_zero' ?_ ?_ hsq
      · filter_upwards [ht_inf.eventually (Filter.eventually_gt_atTop (1 : ℝ))] with m hm
        have hlt : 0 < Real.log (t m : ℝ) := Real.log_pos hm
        have hL_pos : 0 < L m := mul_pos (by linarith) (lt_of_lt_of_le (Real.rpow_pos_of_pos hlt _) (le_max_left _ _))
        positivity
      · filter_upwards [ht_inf.eventually (Filter.eventually_gt_atTop (1 : ℝ))] with m hm
        have ht_pos : 0 < (t m : ℝ) := by linarith
        have hlt : 0 < Real.log (t m : ℝ) := Real.log_pos hm
        set u := (q m : ℝ) / ((t m : ℝ) * Real.log (t m : ℝ))
        have hu_nn : 0 ≤ u := by positivity
        rcases eq_or_lt_of_le hu_nn with hu0 | hu_pos
        · have hq0 : (q m : ℝ) = 0 := by
            dsimp [u] at hu0
            rcases div_eq_zero_iff.mp hu0.symm with h | h
            · exact h
            · linarith [mul_pos ht_pos hlt]
          simp [hq0]
        · have hL_ge : (t m : ℝ) * Real.sqrt u ≤ L m :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) ht_pos.le
          have hL_pos : 0 < L m := lt_of_lt_of_le (mul_pos ht_pos (Real.sqrt_pos.mpr hu_pos)) hL_ge
          calc ((q m : ℝ) / L m) / Real.log (t m : ℝ)
              = (q m : ℝ) / (L m * Real.log (t m : ℝ)) := div_div _ _ _
            _ ≤ (q m : ℝ) / ((t m : ℝ) * Real.sqrt u * Real.log (t m : ℝ)) :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
                  (mul_le_mul_of_nonneg_right hL_ge hlt.le)
            _ = u / Real.sqrt u := by dsimp [u]; field_simp [ht_pos.ne', hlt.ne', (Real.sqrt_pos.mpr hu_pos).ne']
            _ = Real.sqrt u := by rw [div_eq_iff (Real.sqrt_pos.mpr hu_pos).ne', Real.mul_self_sqrt hu_nn]
    -- Hence L m * bα^(q m / L m) → ∞
    have harg_inf : Filter.Tendsto (fun m => L m * bα ^ ((q m : ℝ) / L m)) Filter.atTop Filter.atTop := by
      -- Compare with (t m)^(1/2) / (ln t m)^(1/2) = ((t m) / ln t m)^(1/2) → ∞
      have hlog_div : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have hratio_inf : Filter.Tendsto (fun m => Real.sqrt ((t m : ℝ) / Real.log (t m : ℝ))) Filter.atTop Filter.atTop := by
        have h1 : Filter.Tendsto (fun x : ℝ => (Real.log x / x)⁻¹) Filter.atTop Filter.atTop :=
          Filter.Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            hlog_div (by filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx; exact div_pos (Real.log_pos hx) (by linarith)))
        have h2 : Filter.Tendsto (fun m => (t m : ℝ) / Real.log (t m : ℝ)) Filter.atTop Filter.atTop := by
          refine (h1.comp ht_inf).congr' ?_
          filter_upwards [ht_inf.eventually (Filter.eventually_gt_atTop (1 : ℝ))] with m _
          simp [inv_div]
        exact ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp h2).congr (fun m => (Real.sqrt_eq_rpow _).symm)
      refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hratio_inf
      filter_upwards [ht_inf.eventually (Filter.eventually_gt_atTop (1 : ℝ)),
        hqL_div_logt.eventually (Iio_mem_nhds (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hlogb_pos))] with m hm hsmall
      have ht_pos : 0 < (t m : ℝ) := by linarith
      have hlt_pos : 0 < Real.log (t m : ℝ) := Real.log_pos hm
      have hqL_le : (q m : ℝ) / L m ≤ (1 / 2) * Real.log (t m : ℝ) / Real.log (1 / bα) := by
        have h1 := mul_le_mul_of_nonneg_right hsmall.le hlt_pos.le
        rw [div_mul_cancel₀ _ hlt_pos.ne'] at h1
        linarith [show (1 / 2 : ℝ) / Real.log (1 / bα) * Real.log (t m : ℝ) =
          (1 / 2) * Real.log (t m : ℝ) / Real.log (1 / bα) by ring]
      have hb_ge : (t m : ℝ) ^ (-(1 / 2 : ℝ)) ≤ bα ^ ((q m : ℝ) / L m) := by
        rw [Real.rpow_def_of_pos ht_pos, Real.rpow_def_of_pos hb0]
        apply Real.exp_le_exp.mpr
        have hlogb : Real.log bα = -Real.log (1 / bα) := by rw [one_div, Real.log_inv, neg_neg]
        rw [hlogb]
        have hmul := mul_le_mul_of_nonneg_right hqL_le hlogb_pos.le
        rw [div_mul_cancel₀ _ hlogb_pos.ne'] at hmul
        linarith
      have hL_ge : (t m : ℝ) * (Real.log (t m : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ L m :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) ht_pos.le
      calc Real.sqrt ((t m : ℝ) / Real.log (t m : ℝ))
          = (t m : ℝ) * (Real.log (t m : ℝ)) ^ (-(1 / 2 : ℝ)) * (t m : ℝ) ^ (-(1 / 2 : ℝ)) := by
              rw [Real.sqrt_div ht_pos.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
                  Real.rpow_neg hlt_pos.le, Real.rpow_neg ht_pos.le]
              have htsq : (t m : ℝ) * ((t m : ℝ) ^ (1 / 2 : ℝ))⁻¹ = (t m : ℝ) ^ (1 / 2 : ℝ) := by
                have hpos : 0 < (t m : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos ht_pos _
                rw [mul_inv_eq_iff_eq_mul₀ hpos.ne', ← Real.rpow_add ht_pos]; norm_num
              rw [mul_right_comm, htsq, div_eq_mul_inv]
        _ ≤ L m * bα ^ ((q m : ℝ) / L m) :=
              mul_le_mul hL_ge hb_ge (Real.rpow_pos_of_pos ht_pos _).le (le_trans (by positivity) hL_ge)
    have hneg : Filter.Tendsto (fun m => -(L m * bα ^ ((q m : ℝ) / L m))) Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp harg_inf
    simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_atBot.comp hneg
  -- Part 4: d m ≥ L m eventually, so exp(-d m * bα^(q m / d m)) ≤ exp(-L m * bα^(q m / L m)) → 0!
  have hpart4 : Filter.Tendsto (fun m => Real.exp (-(d m : ℝ) * bα ^ ((q m : ℝ) / (d m : ℝ)))) Filter.atTop (nhds 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun m => (Real.exp_pos _).le) ?_ hpart3
    filter_upwards [ht_inf.eventually (Filter.eventually_gt_atTop (1 : ℝ)),
      hpart2.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with m hm hL_half
    have ht_pos : 0 < (t m : ℝ) := by linarith
    have hlt_pos : 0 < Real.log (t m : ℝ) := Real.log_pos hm
    have hL_pos : 0 < L m := mul_pos ht_pos (lt_of_lt_of_le (Real.rpow_pos_of_pos hlt_pos _) (le_max_left _ _))
    have hL_le_d : L m ≤ (d m : ℝ) := by
      have hd_ge : (t m : ℝ) / 2 ≤ (d m : ℝ) := by
        have hnat : t m ≤ 2 * d m := by dsimp [d]; omega
        have hR : (t m : ℝ) ≤ 2 * (d m : ℝ) := by exact_mod_cast hnat
        linarith
      have hL_lt : L m < (t m : ℝ) / 2 := by
        have := (div_lt_iff₀ ht_pos).mp hL_half; linarith
      linarith
    apply Real.exp_le_exp.mpr
    have hmono := mul_rpow_div_mono hL_pos hL_le_d (Nat.cast_nonneg (q m)) hb0 hb1
    linarith
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

/-- Repetitions in a fixed query sequence do not change the domain of a feasible transcript. -/
lemma nonadaptiveTree_dom {n : ℕ} (q : ℕ) (qs : Fin q → Fin n)
    (f : (Fin q → ZMod 2) → ZMod 2) (σ : Fin n → Option (ZMod 2))
    (ℓ : TreeLeaf n) (hℓ : ℓ ∈ (nonadaptiveTree q qs f).feasibleLeavesAux σ) :
    leafDom ℓ.1 = leafDom σ ∪ Finset.univ.image qs := by
  induction q generalizing σ with
  | zero =>
    simp only [nonadaptiveTree, AdaptiveTree.feasibleLeavesAux, List.mem_singleton] at hℓ
    subst ℓ; simp
  | succ q ih =>
    have hdom : ∀ v : ZMod 2, leafDom (Function.update σ (qs 0) (some v)) =
        insert (qs 0) (leafDom σ) := by
      intro v; ext j; by_cases hj : j = qs 0 <;> simp [leafDom, hj]
    have himg : Finset.univ.image qs =
        insert (qs 0) (Finset.univ.image (fun j : Fin q => qs j.succ)) := by
      ext j; simp [Fin.exists_fin_succ, eq_comm]
    rw [himg]
    simp only [nonadaptiveTree, AdaptiveTree.feasibleLeavesAux] at hℓ
    cases hx : σ (qs 0) with
    | none =>
      simp only [hx, List.mem_append] at hℓ
      rcases hℓ with h | h <;> rw [ih _ _ _ h, hdom] <;> ext j <;> simp <;> tauto
    | some b =>
      have hm : qs 0 ∈ leafDom σ := by simp [leafDom, hx]
      simp only [hx] at hℓ
      split_ifs at hℓ <;> rw [ih _ _ _ hℓ] <;> ext j <;> simp <;> grind

/-- Theorem 3, Part 2 for nonadaptive correctors. The random seed now determines the
nullity, so Parseval controls the signed correlation before averaging over the seed. -/
theorem nonadaptive_simultaneous_obstruction_end_to_end {n k q t v : ℕ}
    (hn : 1 ≤ n) (hv : 1 ≤ v)
    {C : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (g : Fin n → (Fin k → ZMod 2)) (hg : ∀ x, encodeCol g x ∈ C)
    {δ ε α L : ℝ} (hα0 : 0 < α) (hαδ : α < δ) (hδ1 : δ < 1 / 2)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hL : 0 < L)
    (dec : NonadaptiveCorrector C q δ ε) (i : Fin n)
    (H : Finset (Fin n)) (hH : (H.card : ℝ) ≤ (δ - α) * (n : ℝ) / 2)
    (hhit : HitsShortRecoveries g (g i) t H) :
    let dec := dec.toAdaptive
    letI := dec.instFintype i
    let badLeaf (ℓ : TreeLeaf n) : Prop :=
      let Q' := leafDom ℓ.1 \ H
      InColumnSpan g (g i) Q' ∧
      v ≤ Q'.card - Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (g '' (Q' : Set (Fin n)))) ∧
      wStar (fun j : ↥Q' => g j.1) (g i) (fun _ => 1) < L
    2 * ε - 2 * Real.exp (-((δ - α) ^ 2 / 2) * (n : ℝ)) -
        Real.sqrt ((2 : ℝ) ^ (v - 1)) * (1 - 2 * α) ^ (t + 1) -
        Real.exp (-L * (α / (1 - α)) ^ ((q : ℝ) / L)) ≤
      ∑ ω : dec.Ω i, (dec.μ i).prob ω *
        (((dec.tree i ω).feasibleLeaves).map (fun ℓ =>
          if badLeaf ℓ then leafCylProb g H α ℓ.1 else 0)).sum := by
  intro D
  apply obstruction_with_low_nullity_bound hn hv g hg hα0 hαδ hδ1 hε0 hε1 hL D i H hH hhit
    (Real.sqrt_nonneg _)
  intro ω
  let Q := Finset.univ.image (dec.queries i ω)
  let Q' := Q \ H
  let ν := Q'.card - Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (g '' (Q' : Set (Fin n))))
  by_cases hν : v ≤ ν
  · right; right
    intro ℓ hℓ
    have hdom : leafDom ℓ.1 = Q := by
      have h := nonadaptiveTree_dom q (dec.queries i ω) (dec.eval i ω) (fun _ => none) ℓ hℓ
      simpa [leafDom, Q] using h
    rw [hdom]
    exact hν
  left
  let f : (Fin n → ZMod 2) → ℝ := fun y => zmod2Sign (dec.eval i ω (fun r => y (dec.queries i ω r)))
  have hdep : ∀ y z, (∀ j ∈ Q, y j = z j) → f y = f z := by
    intro y z h
    have he : (fun r => y (dec.queries i ω r)) = (fun r => z (dec.queries i ω r)) :=
      funext fun r => h _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)
    unfold f; rw [he]
  have hbound := nonadaptive_parseval_correlation_bound g (g i) H Q hα0 (by linarith) hhit f hdep
    (fun y => by unfold f zmod2Sign; split_ifs <;> norm_num)
  rw [tree_corr_eq]
  change ((2 : ℝ) ^ k)⁻¹ * ∑ x : Fin k → ZMod 2, ∑ e : Fin n → ZMod 2,
    errProb H α e * zmod2Sign (dot2 x (g i) +
      (nonadaptiveTree q (dec.queries i ω) (dec.eval i ω)).eval (encodeCol g x + e)) ≤ _
  simp_rw [nonadaptiveTree_eval, zmod2Sign_add, ← mul_assoc]
  exact (le_abs_self _).trans (hbound.trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num) (show ν ≤ v - 1 by omega)))
    (pow_nonneg (by linarith) _)))

end InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport
