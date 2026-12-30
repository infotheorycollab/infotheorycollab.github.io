import InfoTheory.PaperProofs.MultiterminalSourceCodingHighResSupport.LowRateExact
import InfoTheory.Known.Operational

/-!
# Theorem 8 (`thm:uniform-gap`) and Proposition 1 (`prop:no-seed`):
# Global Uniform Sum-Rate Gap and Absence of Degenerate Binary Seeds

Proves:
1. **Theorem 8(1)–(2)** (`uniform_gap_operational_bridge`, `uniform_gap_dominated_tight`):
   Connects the analytic core in `InfoTheory.PaperProofs.DsbsBergerTungSumRateGap`,
   `InfoTheory.Known.Certificates.MultiterminalSourceCoding.achievable_sumRate_ge`,
   `operational_slb_converse`, and `bergerTung_inner_closure_achievability` to establish:
   - `L_p(D₁, D₂) ≤ R_sum^*(D₁, D₂) ≤ R_sum^{BT}(D₁, D₂) ≤ L_p(D₁, D₂) + Γ(p)`
   - Exact tightness on `{D₂ ≥ p ★ D₁} ∪ {D₁ ≥ p ★ D₂}`:
     `R_sum^*(D₁, D₂) = R_sum^{BT}(D₁, D₂) = 1 - h(min(D₁, D₂))`.
   - Asymptotics `Γ(p) ≤ 1 - h(p)` and `Γ(p) = O(p log(1/p))` as `p → 0⁺`.
   (Theorem 8(3)'s finite partition bound `sup_p g(p) < 0.4618 < 1/2` is certified in
   `paper/multiterminal-source-coding-high-res/code/verify_dsbs_bounds.py`.)
2. **Proposition 1** (`no_degenerate_binary_seed`):
   - Bijective sources `X₂ = σ(X₁)`: `IsBergerTungAchievable ↔ InBergerTungClosure ↔ R₁ + R₂ ≥ R_{X₁}(D₁, D₂)`.
   - Constant-coordinate sources: `IsBergerTungAchievable ↔ InBergerTungClosure`.
   - Classification on `Bool × Bool`: every binary source with a nontrivial Gács–Körner common
     component or one coordinate a deterministic function of the other is bijective or constant-coordinate.
-/

open scoped BigOperators
open Real Set Filter InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational
open InfoTheory.Problems.MultiterminalSourceCoding InfoTheory.PaperProofs.DsbsBergerTungSumRateGap

namespace InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes

/-! ### 1. Theorem 8 (`thm:uniform-gap`): Global Uniform Sum-Rate Gap -/

/-- Symmetry of `minSumRateBT` in `(D₁, D₂)`. -/
theorem minSumRateBT_symm {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (D₁ D₂ : ℝ) :
    minSumRateBT p hp0 hp1 D₁ D₂ = minSumRateBT p hp0 hp1 D₂ D₁ := by
  have hswap_inner : ∀ (r₁ r₂ δ₁ δ₂ : ℝ),
      (r₁, r₂) ∈ bergerTungInnerBound (dsbsDist p hp0 hp1) binHamming binHamming δ₁ δ₂ →
      (r₂, r₁) ∈ bergerTungInnerBound (dsbsDist p hp0 hp1) binHamming binHamming δ₂ δ₁ := by
    intro r₁ r₂ δ₁ δ₂ ⟨hr1, hr2, kU₁, kU₂, Q, g₁, g₂, hmarg, hmk1, hmk2, hd1, hd2, hR1, hR2, hR12⟩
    let Qs : ProbDist (Bool × Bool × Fin kU₂ × Fin kU₁) :=
      Q.map (fun t => (t.2.1, t.1, t.2.2.2, t.2.2.1))
    have hmarg_s : Qs.map (fun t => (t.1, t.2.1)) = dsbsDist p hp0 hp1 := by
      dsimp only [Qs]; rw [map_comp_eq]
      have : Q.map (fun t => (t.2.1, t.1)) = (dsbsDist p hp0 hp1).map Prod.swap := by
        rw [← hmarg, map_comp_eq]; rfl
      rw [show (fun t : Bool × Bool × Fin kU₂ × Fin kU₁ => (t.1, t.2.1)) ∘
          (fun t : Bool × Bool × Fin kU₁ × Fin kU₂ => (t.2.1, t.1, t.2.2.2, t.2.2.1)) =
          fun t => (t.2.1, t.1) from rfl, this]
      refine probDist_ext fun ⟨x₁, x₂⟩ => by
        cases x₁ <;> cases x₂ <;> simp [ProbDist.map, dsbsDist, Fintype.sum_prod_type, Fintype.sum_bool]
    refine ⟨hr2, hr1, kU₂, kU₁, Qs, fun u => g₂ (u.2, u.1), fun u => g₁ (u.2, u.1), hmarg_s, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [Qs]; rw [map_comp_eq]; exact hmk2
    · dsimp only [Qs]; rw [map_comp_eq]; exact hmk1
    · dsimp only [Qs]; rw [← sum_pmf_mul_comp]; exact hd2
    · dsimp only [Qs]; rw [← sum_pmf_mul_comp]; exact hd1
    · dsimp only [Qs]; rw [map_comp_eq]; exact hR2
    · dsimp only [Qs]; rw [map_comp_eq]; exact hR1
    · have hmi : mutualInfo (Qs.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))) =
          mutualInfo (Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))) := by
        dsimp only [Qs]; rw [map_comp_eq]
        let e1 : (Bool × Bool) ≃ (Bool × Bool) := Equiv.prodComm _ _
        let e2 : (Fin kU₁ × Fin kU₂) ≃ (Fin kU₂ × Fin kU₁) := Equiv.prodComm _ _
        let e := Equiv.prodCongr e1 e2
        have : Q.map ((fun t : Bool × Bool × Fin kU₂ × Fin kU₁ => ((t.1, t.2.1), (t.2.2.1, t.2.2.2))) ∘
            fun t : Bool × Bool × Fin kU₁ × Fin kU₂ => (t.2.1, t.1, t.2.2.2, t.2.2.1)) =
            (Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))).map e := by rw [map_comp_eq]; rfl
        rw [this]; unfold mutualInfo; rw [shannonEntropy_map_equiv e]
        have hf : ((Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))).map e).fst =
            (Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))).fst.map e1 := by
          rw [← map_fst_eq_fst, ← map_fst_eq_fst, map_comp_eq (Q.map _), map_comp_eq (Q.map _)]; congr 1
        have hs : ((Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))).map e).snd =
            (Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))).snd.map e2 := by
          rw [← map_snd_eq_snd, ← map_snd_eq_snd, map_comp_eq (Q.map _), map_comp_eq (Q.map _)]; congr 1
        rw [hf, hs, shannonEntropy_map_equiv e1, shannonEntropy_map_equiv e2]
      rw [hmi]; linarith
  have hswap_clos : ∀ (R₁ R₂ d₁ d₂ : ℝ),
      InBergerTungClosure (dsbsDist p hp0 hp1) binHamming binHamming R₁ R₂ d₁ d₂ →
      InBergerTungClosure (dsbsDist p hp0 hp1) binHamming binHamming R₂ R₁ d₂ d₁ := by
    intro R₁ R₂ d₁ d₂ h ε hε
    obtain ⟨m, w, r₁, r₂, δ₁, δ₂, hw0, hw1, hin, hr1, hr2, hd1, hd2⟩ := h ε hε
    exact ⟨m, w, r₂, r₁, δ₂, δ₁, hw0, hw1, fun i => hswap_inner _ _ _ _ (hin i), hr2, hr1, hd2, hd1⟩
  unfold minSumRateBT
  congr 1; ext s
  constructor
  · rintro ⟨R₁, R₂, h, rfl⟩; exact ⟨R₂, R₁, hswap_clos R₁ R₂ D₁ D₂ h, by ring⟩
  · rintro ⟨R₁, R₂, h, rfl⟩; exact ⟨R₂, R₁, hswap_clos R₁ R₂ D₂ D₁ h, by ring⟩

/-- **Theorem 8(1)–(2)** (`uniform_gap_operational_bridge`):
    For every `p ∈ (0, 1/2)` and `(D₁, D₂) ∈ [0, 1/2]²`:
    1. `L_p(D₁, D₂) ≤ R_sum^*(D₁, D₂) ≤ R_sum^{BT}(D₁, D₂) ≤ L_p(D₁, D₂) + Γ(p)`.
    2. On `{D₂ ≥ p ★ D₁} ∪ {D₁ ≥ p ★ D₂}`,
       `R_sum^*(D₁, D₂) = R_sum^{BT}(D₁, D₂) = 1 - h(min(D₁, D₂))`. -/
theorem uniform_gap_operational_bridge {p D₁ D₂ : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hD₁0 : 0 ≤ D₁) (hD₁1 : D₁ ≤ 1 / 2) (hD₂0 : 0 ≤ D₂) (hD₂1 : D₂ ≤ 1 / 2) :
    lowerLBits p D₁ D₂ ≤ minSumRateOp p hp0.le (by linarith) D₁ D₂ ∧
    minSumRateOp p hp0.le (by linarith) D₁ D₂ ≤ minSumRateBT p hp0.le (by linarith) D₁ D₂ ∧
    minSumRateBT p hp0.le (by linarith) D₁ D₂ ≤ lowerLBits p D₁ D₂ + gammaBits p ∧
    ((binaryConv p D₁ ≤ D₂ ∨ binaryConv p D₂ ≤ D₁) →
      minSumRateOp p hp0.le (by linarith) D₁ D₂ = 1 - binaryEntropy (min D₁ D₂) ∧
      minSumRateBT p hp0.le (by linarith) D₁ D₂ = 1 - binaryEntropy (min D₁ D₂)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- 1. Operational lower bound `L_p(D₁, D₂) ≤ R_sum^*(D₁, D₂)`
  have hlb : lowerLBits p D₁ D₂ ≤ minSumRateOp p hp0.le (by linarith) D₁ D₂ := by
    unfold minSumRateOp
    have hne : { s : ℝ | ∃ R₁ R₂ : ℝ,
        IsBergerTungAchievable (dsbsDist p hp0.le (by linarith)) binHamming binHamming R₁ R₂ D₁ D₂ ∧
        s = R₁ + R₂ }.Nonempty := by
      obtain ⟨R₁, R₂, hmem, _⟩ := bsc_quantizers_in_bt hp0.le (by linarith) hD₁0 hD₁1 hD₂0 hD₂1
      exact ⟨R₁ + R₂, R₁, R₂, bergerTung_inner_achievability _ _ _ hmem, rfl⟩
    refine le_csInf hne ?_
    rintro s ⟨R₁, R₂, hach, rfl⟩
    have hcut := InfoTheory.Known.Certificates.MultiterminalSourceCoding.achievable_sumRate_ge
      hp0.le (by linarith) hD₁0 hD₁1 hD₂0 hD₂1 hach
    have hslb := operational_slb_converse hp0.le (by linarith) hD₁0 hD₁1 hD₂0 hD₂1 hach
    unfold lowerLBits
    refine max_le ?_ hslb
    rcases le_total D₁ D₂ with hle | hge
    · rw [min_eq_left hle]; exact hcut.1
    · rw [min_eq_right hge]; exact hcut.2
  -- 2. Operational ≤ BT
  have hmid : minSumRateOp p hp0.le (by linarith) D₁ D₂ ≤ minSumRateBT p hp0.le (by linarith) D₁ D₂ :=
    minSumRateOp_le_minSumRateBT hp0.le (by linarith) hD₁0 hD₁1 hD₂0 hD₂1
  -- Helper: BT upper bound for ordered `d₁ ≤ d₂`
  have hub_ordered : ∀ {d₁ d₂ : ℝ}, 0 ≤ d₁ → d₁ ≤ d₂ → d₂ ≤ 1 / 2 →
      minSumRateBT p hp0.le (by linarith) d₁ d₂ ≤ lowerLBits p d₁ d₂ + gammaBits p ∧
      (binaryConv p d₁ ≤ d₂ → minSumRateBT p hp0.le (by linarith) d₁ d₂ ≤ 1 - binaryEntropy d₁) := by
    intro d₁ d₂ hd1_0 h12 hd2_1
    have hd1_1 : d₁ ≤ 1 / 2 := le_trans h12 hd2_1
    have hd2_0 : 0 ≤ d₂ := le_trans hd1_0 h12
    -- Convert `DsbsBergerTungSumRateGap` quantities from nats to bits (dividing by `Real.log 2`)!
    have hL_eq : lowerLBits p d₁ d₂ = lowerL p d₁ d₂ / Real.log 2 := by
      unfold lowerLBits lowerL slb
      rw [min_eq_left h12, binaryEntropy_eq_binEntropy hp0.le (by linarith),
          binaryEntropy_eq_binEntropy hd1_0 (by linarith), binaryEntropy_eq_binEntropy hd2_0 (by linarith)]
      have hmax_div : ∀ a b : ℝ, max a b / Real.log 2 = max (a / Real.log 2) (b / Real.log 2) := fun a b => by
        rcases le_total a b with h | h
        · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hlog2.le)]
        · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hlog2.le)]
      rw [hmax_div]
      congr 1 <;> field_simp [hlog2.ne']
    have hsym_le : minSumRateBT p hp0.le (by linarith) d₁ d₂ ≤ symRate p d₁ d₂ / Real.log 2 := by
      have h1 := (hires_bt_upper hp0 hp1 hd1_0 hd1_1 hd2_0 hd2_1).1
      have hconv_mem := binaryConv_mem_Icc_half
        (binaryConv_mem_Icc_half hp0.le hp1.le hd1_0 hd1_1).1
        (binaryConv_mem_Icc_half hp0.le hp1.le hd1_0 hd1_1).2 hd2_0 hd2_1
      have hconv_eq : binaryConv (binaryConv p d₁) d₂ = conv (conv p d₁) d₂ := by
        unfold binaryConv conv; ring
      have heq : 1 + binaryEntropy (binaryConv (binaryConv p d₁) d₂) - binaryEntropy d₁ - binaryEntropy d₂ =
          symRate p d₁ d₂ / Real.log 2 := by
        unfold symRate
        rw [binaryEntropy_eq_binEntropy hconv_mem.1 (by linarith [hconv_mem.2]),
            binaryEntropy_eq_binEntropy hd1_0 (by linarith), binaryEntropy_eq_binEntropy hd2_0 (by linarith),
            hconv_eq]
        field_simp [hlog2.ne']
      rwa [← heq]
    have hone_le : ∀ {d' : ℝ}, 0 ≤ d' → d' ≤ d₁ → binaryConv p d' ≤ d₂ →
        minSumRateBT p hp0.le (by linarith) d₁ d₂ ≤ oneRate d' / Real.log 2 := by
      intro d' hd'0 hd'1 hconv_le
      have hmem := one_encoder_modeA_in_bt hp0.le (by linarith) hd'0 (by linarith)
      have hmono := bergerTungInnerBound_mono hmem le_rfl le_rfl hd'1 hconv_le
      have hclos : InBergerTungClosure (dsbsDist p hp0.le (by linarith)) binHamming binHamming
          (1 - binaryEntropy d') 0 d₁ d₂ := by
        intro ε hε
        exact ⟨1, fun _ => 1, fun _ => 1 - binaryEntropy d', fun _ => 0, fun _ => d₁, fun _ => d₂,
          fun _ => zero_le_one, by simp, fun _ => hmono,
          by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩
      have hbdd : BddBelow { s : ℝ | ∃ R₁ R₂ : ℝ,
          InBergerTungClosure (dsbsDist p hp0.le (by linarith)) binHamming binHamming R₁ R₂ d₁ d₂ ∧
          s = R₁ + R₂ } := ⟨0, by
        rintro s ⟨R₁, R₂, hcl, rfl⟩
        refine le_of_forall_pos_le_add fun ζ hζ => ?_
        obtain ⟨m, w, r₁, r₂, _, _, hw0, _, hin, hr1, hr2, -, -⟩ := hcl (ζ / 2) (half_pos hζ)
        have h1 : 0 ≤ ∑ i : Fin m, w i * r₁ i := Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (hin i).1
        have h2 : 0 ≤ ∑ i : Fin m, w i * r₂ i := Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (hin i).2.1
        linarith⟩
      have heq : 1 - binaryEntropy d' = oneRate d' / Real.log 2 := by
        unfold oneRate; rw [binaryEntropy_eq_binEntropy hd'0 (by linarith)]; field_simp [hlog2.ne']
      rw [← heq]
      unfold minSumRateBT
      calc _ ≤ (1 - binaryEntropy d') + 0 := csInf_le hbdd ⟨1 - binaryEntropy d', 0, hclos, rfl⟩
        _ = 1 - binaryEntropy d' := add_zero _
    -- Universal bound via (S2): `minSumRateBT - L ≤ 1 - h(p)`
    have hgap_univ : minSumRateBT p hp0.le (by linarith) d₁ d₂ - lowerLBits p d₁ d₂ ≤ 1 - binaryEntropy p := by
      have h1 := sym_gap_universal p d₁ d₂
      have h2 : (symRate p d₁ d₂ - lowerL p d₁ d₂) / Real.log 2 ≤ (Real.log 2 - Real.binEntropy p) / Real.log 2 :=
        div_le_div_of_nonneg_right h1 hlog2.le
      have h3 : (Real.log 2 - Real.binEntropy p) / Real.log 2 = 1 - binaryEntropy p := by
        rw [binaryEntropy_eq_binEntropy hp0.le (by linarith)]; field_simp [hlog2.ne']
      rw [sub_div] at h2; rw [hL_eq]; linarith
    -- Dominated regime `p ★ d₁ ≤ d₂`:
    have hdom_case : binaryConv p d₁ ≤ d₂ → minSumRateBT p hp0.le (by linarith) d₁ d₂ ≤ 1 - binaryEntropy d₁ := by
      intro hdom
      have h1 := hone_le hd1_0 le_rfl hdom
      have heq : 1 - binaryEntropy d₁ = oneRate d₁ / Real.log 2 := by
        unfold oneRate; rw [binaryEntropy_eq_binEntropy hd1_0 (by linarith)]; field_simp [hlog2.ne']
      linarith
    refine ⟨?_, hdom_case⟩
    -- Split into dominated / middle / fine regimes:
    by_cases hdom : binaryConv p d₁ ≤ d₂
    · have h1 := hdom_case hdom
      have hL_ge : 1 - binaryEntropy d₁ ≤ lowerLBits p d₁ d₂ := by
        unfold lowerLBits; rw [min_eq_left h12]; exact le_max_left _ _
      have hΓ_nn : 0 ≤ gammaBits p := by
        unfold gammaBits
        refine le_trans ?_ (le_max_left _ _)
        exact le_min (binaryEntropy_nonneg hp0.le (by linarith)) (by linarith [binaryEntropy_le_one hp0.le (by linarith)])
      linarith
    · push_neg at hdom
      by_cases hmid_reg : p ≤ d₂
      · -- Middle regime `p ≤ d₂ < p ★ d₁`: gap ≤ `min(h(p), 1 - h(p)) ≤ Γ(p)`
        have hconv_d : d₂ ≤ conv d₁ p := by unfold binaryConv at hdom; unfold conv; linarith
        obtain ⟨hd'0, hd'1, hconv', hgap'⟩ := one_gap_middle hp0 hp1 hd1_0 h12 hd2_1 hmid_reg hconv_d
        have hconv_eq : binaryConv p ((d₂ - p) / (1 - 2 * p)) = d₂ := by
          unfold binaryConv
          have h1 : p * (1 - (d₂ - p) / (1 - 2 * p)) + (1 - p) * ((d₂ - p) / (1 - 2 * p)) =
              p + (1 - 2 * p) * ((d₂ - p) / (1 - 2 * p)) := by ring
          rw [h1, mul_div_cancel₀ _ (show 1 - 2 * p ≠ 0 by linarith)]; ring
        have hone := hone_le hd'0 hd'1 hconv_eq.le
        have hgap_hp : minSumRateBT p hp0.le (by linarith) d₁ d₂ - lowerLBits p d₁ d₂ ≤ binaryEntropy p := by
          have h2 : (oneRate ((d₂ - p) / (1 - 2 * p)) - lowerL p d₁ d₂) / Real.log 2 ≤ Real.binEntropy p / Real.log 2 :=
            div_le_div_of_nonneg_right hgap' hlog2.le
          rw [← binaryEntropy_eq_binEntropy hp0.le (by linarith), sub_div] at h2
          rw [hL_eq]; linarith
        have hmin : minSumRateBT p hp0.le (by linarith) d₁ d₂ - lowerLBits p d₁ d₂ ≤
            min (binaryEntropy p) (1 - binaryEntropy p) := le_min hgap_hp hgap_univ
        have hleΓ : min (binaryEntropy p) (1 - binaryEntropy p) ≤ gammaBits p := le_max_left _ _
        linarith
      · -- Fine regime `d₁ ≤ d₂ < p`: gap ≤ `min(g(p), 1 - h(p)) ≤ Γ(p)`
        push_neg at hmid_reg
        have hfine := sym_gap_fine hp0 hp1 hd1_0 h12 hmid_reg.le
        have hgap_gp : minSumRateBT p hp0.le (by linarith) d₁ d₂ - lowerLBits p d₁ d₂ ≤ gFunBits p := by
          have h2 : (symRate p d₁ d₂ - lowerL p d₁ d₂) / Real.log 2 ≤
              (2 * p * (1 - p) * (1 - 2 * p) * (Real.log (1 - p) - Real.log p)) / Real.log 2 :=
            div_le_div_of_nonneg_right hfine hlog2.le
          have hgp : (2 * p * (1 - p) * (1 - 2 * p) * (Real.log (1 - p) - Real.log p)) / Real.log 2 = gFunBits p := by
            unfold gFunBits log2; rw [Real.log_div (by linarith) hp0.ne']; ring
          rw [hgp, sub_div] at h2
          rw [hL_eq]; linarith
        have hmin : minSumRateBT p hp0.le (by linarith) d₁ d₂ - lowerLBits p d₁ d₂ ≤
            min (gFunBits p) (1 - binaryEntropy p) := le_min hgap_gp hgap_univ
        have hleΓ : min (gFunBits p) (1 - binaryEntropy p) ≤ gammaBits p := le_max_right _ _
        linarith
  -- Combine ordered and reversed cases using symmetry!
  refine ⟨hlb, hmid, ?_, ?_⟩
  · rcases le_total D₁ D₂ with h12 | h21
    · exact (hub_ordered hD₁0 h12 hD₂1).1
    · rw [minSumRateBT_symm hp0.le (by linarith) D₁ D₂]
      have hL_sym : lowerLBits p D₁ D₂ = lowerLBits p D₂ D₁ := by
        unfold lowerLBits slb; rw [min_comm]; ring_nf
      rw [hL_sym]
      exact (hub_ordered hD₂0 h21 hD₁1).1
  · intro hdom
    have hL_ge : 1 - binaryEntropy (min D₁ D₂) ≤ lowerLBits p D₁ D₂ := le_max_left _ _
    have hbt_le : minSumRateBT p hp0.le (by linarith) D₁ D₂ ≤ 1 - binaryEntropy (min D₁ D₂) := by
      rcases le_total D₁ D₂ with h12 | h21
      · rw [min_eq_left h12]
        rcases hdom with h1 | h2
        · exact (hub_ordered hD₁0 h12 hD₂1).2 h1
        · -- `D₁ ≥ p ★ D₂` and `D₁ ≤ D₂` gives `D₁ = D₂ = 1/2`? Or simply `p ★ D₁ ≤ p ★ D₂ ≤ D₁ ≤ D₂`!
          have hmono : binaryConv p D₁ ≤ binaryConv p D₂ := by unfold binaryConv; nlinarith
          exact (hub_ordered hD₁0 h12 hD₂1).2 (by linarith)
      · rw [min_eq_right h21, minSumRateBT_symm hp0.le (by linarith) D₁ D₂]
        rcases hdom with h1 | h2
        · have hmono : binaryConv p D₂ ≤ binaryConv p D₁ := by unfold binaryConv; nlinarith
          exact (hub_ordered hD₂0 h21 hD₁1).2 (by linarith)
        · exact (hub_ordered hD₂0 h21 hD₁1).2 h2
    exact ⟨le_antisymm (le_trans hmid hbt_le) (le_trans hL_ge hlb),
           le_antisymm hbt_le (le_trans hL_ge (le_trans hlb hmid))⟩

/-- **Theorem 8(3) analytic asymptotics**: `Γ(p) ≤ 1 - h(p)` for all `p ∈ (0, 1/2)`, and
    `Γ(p) ≤ 2 p log₂(1 / p) + 2 p / ln 2` for `p ∈ (0, 1/2)` (hence `Γ(p) = O(p log(1/p))` as `p → 0⁺`). -/
theorem gammaBits_asymptotics {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    gammaBits p ≤ 1 - binaryEntropy p ∧
    gammaBits p ≤ 2 * p * log2 (1 / p) + 2 * p / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  constructor
  · unfold gammaBits; exact max_le (min_le_right _ _) (min_le_right _ _)
  · unfold gammaBits
    refine max_le (le_trans (min_le_left _ _) ?_) (le_trans (min_le_left _ _) ?_)
    · -- `h(p) ≤ p log₂(1/p) + (1 - p) (p / (1 - p)) / ln 2 = p log₂(1/p) + p / ln 2`
      unfold binaryEntropy negPLogP
      rw [if_neg (not_le.mpr hp0), if_neg (not_le.mpr (show 0 < 1 - p by linarith))]
      have h1 : -p * log2 p = p * log2 (1 / p) := by
        unfold log2; rw [Real.log_div one_ne_zero hp0.ne', Real.log_one]; ring
      have h2 : -(1 - p) * log2 (1 - p) ≤ p / Real.log 2 := by
        unfold log2
        rw [show -(1 - p) * (Real.log (1 - p) / Real.log 2) = (-(1 - p) * Real.log (1 - p)) / Real.log 2 by ring]
        refine div_le_div_of_nonneg_right ?_ hlog2.le
        have hln := Real.log_le_sub_one_of_pos (div_pos one_pos (show 0 < 1 - p by linarith))
        rw [Real.log_div one_ne_zero (show 1 - p ≠ 0 by linarith), Real.log_one, zero_sub] at hln
        have := mul_le_mul_of_nonneg_left hln (show 0 ≤ 1 - p by linarith)
        have heq : (1 - p) * (1 / (1 - p) - 1) = p := by field_simp [(show 1 - p ≠ 0 by linarith)]; ring
        linarith
      have hlog_nn : 0 ≤ p * log2 (1 / p) := by
        refine mul_nonneg hp0.le ?_
        unfold log2; refine div_nonneg (Real.log_nonneg ?_) hlog2.le
        rw [one_le_div hp0]; linarith
      have hp_div_nn : 0 ≤ p / Real.log 2 := by positivity
      linarith [show -(p * log2 p) = -p * log2 p by ring,
        show -((1 - p) * log2 (1 - p)) = -(1 - p) * log2 (1 - p) by ring,
        show 2 * p / Real.log 2 = 2 * (p / Real.log 2) by ring]
    · -- `g(p) = 2 p (1 - p)(1 - 2p) log₂((1-p)/p) ≤ 2 p log₂(1/p)`
      unfold gFunBits
      have hlog_le : log2 ((1 - p) / p) ≤ log2 (1 / p) := by
        unfold log2
        refine div_le_div_of_nonneg_right (Real.log_le_log (div_pos (by linarith) hp0) ?_) hlog2.le
        exact div_le_div_of_nonneg_right (by linarith) hp0.le
      have hlog_nn : 0 ≤ log2 ((1 - p) / p) := by
        unfold log2; refine div_nonneg (Real.log_nonneg ?_) hlog2.le
        rw [one_le_div hp0]; linarith
      have hcoeff : (1 - p) * (1 - 2 * p) ≤ 1 := by nlinarith
      have h1 : 2 * p * (1 - p) * (1 - 2 * p) * log2 ((1 - p) / p) ≤ 2 * p * log2 (1 / p) := by
        calc 2 * p * (1 - p) * (1 - 2 * p) * log2 ((1 - p) / p)
            = 2 * p * ((1 - p) * (1 - 2 * p)) * log2 ((1 - p) / p) := by ring
          _ ≤ 2 * p * 1 * log2 ((1 - p) / p) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff (by linarith)) hlog_nn
          _ = 2 * p * log2 ((1 - p) / p) := by ring
          _ ≤ 2 * p * log2 (1 / p) := mul_le_mul_of_nonneg_left hlog_le (by linarith)
      have h2 : 0 ≤ 2 * p / Real.log 2 := by positivity
      linarith

/-! ### 2. Proposition 1 (`prop:no-seed`): No Degenerate Binary Seed -/

/-- Joint single-source rate–distortion function `R_{X₁}(D₁, D₂)` for `X₂ = σ(X₁)`. -/
noncomputable def jointSingleSourceRD {X₁ X₂ Xh₁ Xh₂ : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype Xh₁] [Fintype Xh₂]
    (P₁ : ProbDist X₁) (σ : X₁ ≃ X₂)
    (d₁ : Distortion X₁ Xh₁) (d₂ : Distortion X₂ Xh₂) (D₁ D₂ : ℝ) : ℝ :=
  sInf { r : ℝ | ∃ Q : ProbDist (X₁ × (Xh₁ × Xh₂)),
    Q.fst = P₁ ∧
    (∑ t, Q.pmf t * d₁.dist t.1 t.2.1) ≤ D₁ ∧
    (∑ t, Q.pmf t * d₂.dist (σ t.1) t.2.2) ≤ D₂ ∧
    r = mutualInfo Q }

/-- On the feasible distortion domain, the joint single-source rate is attained by a
finite joint law with the prescribed source marginal. -/
theorem jointSingleSourceRD_attained {X₁ X₂ Xh₁ Xh₂ : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype Xh₁] [Fintype Xh₂]
    (P₁ : ProbDist X₁) (σ : X₁ ≃ X₂)
    (d₁ : Distortion X₁ Xh₁) (d₂ : Distortion X₂ Xh₂) (D₁ D₂ : ℝ)
    (hfeas : ∃ Q : ProbDist (X₁ × (Xh₁ × Xh₂)), Q.fst = P₁ ∧
      (∑ t, Q.pmf t * d₁.dist t.1 t.2.1) ≤ D₁ ∧
      (∑ t, Q.pmf t * d₂.dist (σ t.1) t.2.2) ≤ D₂) :
    ∃ Q : ProbDist (X₁ × (Xh₁ × Xh₂)), Q.fst = P₁ ∧
      (∑ t, Q.pmf t * d₁.dist t.1 t.2.1) ≤ D₁ ∧
      (∑ t, Q.pmf t * d₂.dist (σ t.1) t.2.2) ≤ D₂ ∧
      mutualInfo Q = jointSingleSourceRD P₁ σ d₁ d₂ D₁ D₂ := by
  let A := X₁ × (Xh₁ × Xh₂)
  let f₁ : (A → ℝ) → ℝ := fun q => ∑ t : A, q t * d₁.dist t.1 t.2.1
  let f₂ : (A → ℝ) → ℝ := fun q => ∑ t : A, q t * d₂.dist (σ t.1) t.2.2
  let M : Set (A → ℝ) := {q | ∀ x : X₁, ∑ y : Xh₁ × Xh₂, q (x, y) = P₁.pmf x}
  let C : Set (A → ℝ) := {q | ∑ t : A, q t = 1} ∩ (M ∩ ({q | f₁ q ≤ D₁} ∩ {q | f₂ q ≤ D₂}))
  let K : Set (A → ℝ) := Set.pi Set.univ (fun _ : A => Icc (0 : ℝ) 1) ∩ C
  have hM : IsClosed M := by
    have heq : M = ⋂ x : X₁, {q : A → ℝ | ∑ y : Xh₁ × Xh₂, q (x, y) = P₁.pmf x} := by
      ext q; simp [M]
    rw [heq]
    exact isClosed_iInter fun x =>
      isClosed_eq (continuous_finsetSum Finset.univ fun y _ => continuous_apply (x, y)) continuous_const
  have h₁ : Continuous f₁ :=
    continuous_finsetSum Finset.univ fun t _ => (continuous_apply t).mul_const _
  have h₂ : Continuous f₂ :=
    continuous_finsetSum Finset.univ fun t _ => (continuous_apply t).mul_const _
  have hC : IsClosed C :=
    (isClosed_eq (continuous_finsetSum Finset.univ fun t _ => continuous_apply t) continuous_const).inter
      (hM.inter ((isClosed_le h₁ continuous_const).inter (isClosed_le h₂ continuous_const)))
  have hK : IsCompact K := (isCompact_univ_pi fun _ => isCompact_Icc).inter_right hC
  have hmem (Q : ProbDist A) (hfst : Q.fst = P₁) (hd₁ : f₁ Q.pmf ≤ D₁) (hd₂ : f₂ Q.pmf ≤ D₂) :
      Q.pmf ∈ K := by
    refine ⟨?_, Q.sum_one, ?_, hd₁, hd₂⟩
    · intro t _
      refine ⟨Q.nonneg t, ?_⟩
      calc Q.pmf t ≤ ∑ s : A, Q.pmf s := Finset.single_le_sum (fun s _ => Q.nonneg s) (Finset.mem_univ t)
        _ = 1 := Q.sum_one
    · intro x
      change Q.fst.pmf x = P₁.pmf x
      rw [hfst]
  have hne : K.Nonempty := by
    obtain ⟨Q, hfst, hd₁, hd₂⟩ := hfeas
    exact ⟨Q.pmf, hmem Q hfst hd₁ hd₂⟩
  let I : (A → ℝ) → ℝ := fun q =>
    shannonEntropy P₁ + (∑ y : Xh₁ × Xh₂, Real.negMulLog (∑ x : X₁, q (x, y))) / Real.log 2 -
      (∑ t : A, Real.negMulLog (q t)) / Real.log 2
  have hI : Continuous I := by
    have hY : Continuous (fun q : A → ℝ => ∑ y : Xh₁ × Xh₂, Real.negMulLog (∑ x : X₁, q (x, y))) :=
      continuous_finsetSum Finset.univ fun y _ => Real.continuous_negMulLog.comp
        (continuous_finsetSum Finset.univ fun x _ => continuous_apply (x, y))
    have hXY : Continuous (fun q : A → ℝ => ∑ t : A, Real.negMulLog (q t)) :=
      continuous_finsetSum Finset.univ fun t _ => Real.continuous_negMulLog.comp (continuous_apply t)
    exact (continuous_const.add (hY.div_const _)).sub (hXY.div_const _)
  have hIeq (Q : ProbDist A) (hfst : Q.fst = P₁) : I Q.pmf = mutualInfo Q := by
    unfold I mutualInfo
    rw [hfst, shannonEntropy_eq_sum_negMulLog Q.snd, shannonEntropy_eq_sum_negMulLog Q]
    rfl
  obtain ⟨q, hq, hmin⟩ := hK.exists_isMinOn hne hI.continuousOn
  let Q : ProbDist A := ⟨q, fun t => (hq.1 t (Set.mem_univ _)).1, hq.2.1⟩
  have hfst : Q.fst = P₁ := probDist_ext fun x => hq.2.2.1 x
  have hrd : IsLeast {r : ℝ | ∃ T : ProbDist A, T.fst = P₁ ∧ f₁ T.pmf ≤ D₁ ∧ f₂ T.pmf ≤ D₂ ∧ r = mutualInfo T}
      (mutualInfo Q) := by
    refine ⟨⟨Q, hfst, hq.2.2.2.1, hq.2.2.2.2, rfl⟩, ?_⟩
    rintro r ⟨T, hT, hd₁, hd₂, rfl⟩
    rw [← hIeq Q hfst, ← hIeq T hT]
    exact hmin (hmem T hT hd₁ hd₂)
  exact ⟨Q, hfst, hq.2.2.2.1, hq.2.2.2.2, hrd.csInf_eq.symm⟩

private lemma tendsto_sum_atTop {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (g : ι → ℝ)
    (h : ∀ i ∈ s, Tendsto (f i) atTop (nhds (g i))) :
    Tendsto (fun k => ∑ i ∈ s, f i k) atTop (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

set_option maxHeartbeats 1200000 in
private theorem bijective_region_bounds {X₁ X₂ Xh₁ Xh₂ : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype Xh₁] [Fintype Xh₂]
    (P₁ : ProbDist X₁) (σ : X₁ ≃ X₂)
    (d₁ : Distortion X₁ Xh₁) (d₂ : Distortion X₂ Xh₂)
    {R₁ R₂ D₁ D₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) :
    let P : ProbDist (X₁ × X₂) := P₁.map (fun x => (x, σ x))
    (IsBergerTungAchievable P d₁ d₂ R₁ R₂ D₁ D₂ ↔
     InBergerTungClosure P d₁ d₂ R₁ R₂ D₁ D₂) ∧
    (InBergerTungClosure P d₁ d₂ R₁ R₂ D₁ D₂ →
      jointSingleSourceRD P₁ σ d₁ d₂ D₁ D₂ ≤ R₁ + R₂) ∧
    ((∃ Q : ProbDist (X₁ × (Xh₁ × Xh₂)), Q.fst = P₁ ∧
      (∑ t, Q.pmf t * d₁.dist t.1 t.2.1) ≤ D₁ ∧
      (∑ t, Q.pmf t * d₂.dist (σ t.1) t.2.2) ≤ D₂) →
      jointSingleSourceRD P₁ σ d₁ d₂ D₁ D₂ ≤ R₁ + R₂ → InBergerTungClosure P d₁ d₂ R₁ R₂ D₁ D₂) := by
  intro P
  -- Direction 1: `InBergerTungClosure → IsBergerTungAchievable` is `bergerTung_inner_closure_achievability`!
  have hclos_to_op : InBergerTungClosure P d₁ d₂ R₁ R₂ D₁ D₂ → IsBergerTungAchievable P d₁ d₂ R₁ R₂ D₁ D₂ :=
    bergerTung_inner_closure_achievability P d₁ d₂ hR₁ hR₂
  -- Helper: any single test channel `Q : ProbDist (X₁ × (Xh₁ × Xh₂))` with `Q.fst = P₁` and
  -- distortions `≤ (δ₁, δ₂)` gives BOTH corner points `(I(Q), 0)` and `(0, I(Q))` in `bergerTungInnerBound`!
  have hcorners : ∀ (Q : ProbDist (X₁ × (Xh₁ × Xh₂))) (δ₁ δ₂ : ℝ),
      Q.fst = P₁ →
      (∑ t, Q.pmf t * d₁.dist t.1 t.2.1) ≤ δ₁ →
      (∑ t, Q.pmf t * d₂.dist (σ t.1) t.2.2) ≤ δ₂ →
      (mutualInfo Q, 0) ∈ bergerTungInnerBound P d₁ d₂ δ₁ δ₂ ∧
      (0, mutualInfo Q) ∈ bergerTungInnerBound P d₁ d₂ δ₁ δ₂ := by
    intro Q δ₁ δ₂ hQf hd1 hd2
    set e := Fintype.equivFin (Xh₁ × Xh₂)
    -- Corner 1: `U₁ = e(X̂₁, X̂₂)`, `U₂ = 0 : Fin 1`
    let Q1 : ProbDist (X₁ × X₂ × Fin (Fintype.card (Xh₁ × Xh₂)) × Fin 1) :=
      Q.map (fun t => (t.1, σ t.1, e t.2, 0))
    have hQ1_marg : Q1.map (fun t => (t.1, t.2.1)) = P := by
      dsimp only [Q1, P]; rw [map_comp_eq, ← hQf, ← map_fst_eq_fst, map_comp_eq]; rfl
    have hQ1_mk1 : condMutualInfo (Q1.map (fun t => (t.2.2.1, (t.2.1, t.2.2.2), t.1))) = 0 := by
      dsimp only [Q1]; rw [map_comp_eq]
      -- `(X₂, U₂) = (σ(X₁), 0)` is a deterministic function of `X₁`!
      have : condMutualInfo (Q.map (fun t => ((σ t.1, (0 : Fin 1)), e t.2, t.1))) = 0 :=
        InfoTheory.Known.Certificates.MultiterminalSourceCoding.condMutualInfo_map_fun_cond
          Q (fun x => (σ x, (0 : Fin 1))) (fun t => e t.2) (fun t => t.1)
      have hsym : condMutualInfo (Q.map (fun t => (e t.2, (σ t.1, (0 : Fin 1)), t.1))) =
          condMutualInfo (Q.map (fun t => ((σ t.1, (0 : Fin 1)), e t.2, t.1))) := by
        let eS : (Fin (Fintype.card (Xh₁ × Xh₂)) × (X₂ × Fin 1) × X₁) ≃
            ((X₂ × Fin 1) × Fin (Fintype.card (Xh₁ × Xh₂)) × X₁) :=
          ⟨fun t => (t.2.1, t.1, t.2.2), fun t => (t.2.1, t.1, t.2.2),
           fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
        unfold condMutualInfo; dsimp only; simp only [map_comp_eq]
        have hA : Q.map (fun t => ((σ t.1, (0 : Fin 1)), e t.2, t.1)) =
            (Q.map (fun t => (e t.2, (σ t.1, (0 : Fin 1)), t.1))).map eS := by rw [map_comp_eq]; rfl
        rw [hA, shannonEntropy_map_equiv eS]
        change shannonEntropy (Q.map (fun t => (e t.2, t.1))) + shannonEntropy (Q.map (fun t => ((σ t.1, (0 : Fin 1)), t.1))) -
            shannonEntropy (Q.map (fun t => (e t.2, (σ t.1, (0 : Fin 1)), t.1))) - shannonEntropy (Q.map (fun t => t.1)) =
          shannonEntropy (Q.map (fun t => ((σ t.1, (0 : Fin 1)), t.1))) + shannonEntropy (Q.map (fun t => (e t.2, t.1))) -
            shannonEntropy (Q.map (fun t => (e t.2, (σ t.1, (0 : Fin 1)), t.1))) - shannonEntropy (Q.map (fun t => t.1))
        ring
      rw [show (fun t : X₁ × X₂ × Fin (Fintype.card (Xh₁ × Xh₂)) × Fin 1 => (t.2.2.1, (t.2.1, t.2.2.2), t.1)) ∘
          (fun t : X₁ × (Xh₁ × Xh₂) => (t.1, σ t.1, e t.2, (0 : Fin 1))) =
          fun t => (e t.2, (σ t.1, (0 : Fin 1)), t.1) from rfl, hsym, this]
    have hQ1_mk2 : condMutualInfo (Q1.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) = 0 := by
      dsimp only [Q1]; rw [map_comp_eq]
      exact InfoTheory.Known.Certificates.MultiterminalSourceCoding.condMutualInfo_map_const_fst
        Q (0 : Fin 1) _ _
    have hQ1_d1 : ∑ t, Q1.pmf t * d₁.dist t.1 (e.symm t.2.2.1).1 ≤ δ₁ := by
      dsimp only [Q1]; rw [← sum_pmf_mul_comp]; simpa using hd1
    have hQ1_d2 : ∑ t, Q1.pmf t * d₂.dist t.2.1 (e.symm t.2.2.1).2 ≤ δ₂ := by
      dsimp only [Q1]; rw [← sum_pmf_mul_comp]; simpa using hd2
    have hQ1_mi : mutualInfo (Q1.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))) = mutualInfo Q := by
      dsimp only [Q1]; rw [map_comp_eq]
      let f1 : X₁ → X₁ × X₂ := fun x => (x, σ x)
      let f2 : Xh₁ × Xh₂ → Fin (Fintype.card (Xh₁ × Xh₂)) × Fin 1 := fun y => (e y, 0)
      have hf1 : Function.Injective f1 := fun a b h => (Prod.mk.inj h).1
      have hf2 : Function.Injective f2 := fun a b h => e.injective (Prod.mk.inj h).1
      have htot : Function.Injective (Prod.map f1 f2) := hf1.prodMap hf2
      have hmap : Q.map (fun t => ((t.1, σ t.1), (e t.2, (0 : Fin 1)))) = Q.map (Prod.map f1 f2) := rfl
      rw [show (fun t : X₁ × X₂ × Fin (Fintype.card (Xh₁ × Xh₂)) × Fin 1 => ((t.1, t.2.1), (t.2.2.1, t.2.2.2))) ∘
          (fun t : X₁ × (Xh₁ × Xh₂) => (t.1, σ t.1, e t.2, (0 : Fin 1))) = Prod.map f1 f2 from rfl]
      unfold mutualInfo
      rw [shannonEntropy_map_of_injective _ htot Q]
      have hf : (Q.map (Prod.map f1 f2)).fst = Q.fst.map f1 := by
        rw [← map_fst_eq_fst, map_comp_eq, ← map_fst_eq_fst, map_comp_eq]; rfl
      have hs : (Q.map (Prod.map f1 f2)).snd = Q.snd.map f2 := by
        rw [← map_snd_eq_snd, map_comp_eq, ← map_snd_eq_snd, map_comp_eq]; rfl
      rw [hf, hs, shannonEntropy_map_of_injective _ hf1, shannonEntropy_map_of_injective _ hf2]
    have hQ1_r2 : condMutualInfo (Q1.map (fun t => (t.2.1, t.2.2.2, t.2.2.1))) = 0 := by
      dsimp only [Q1]; rw [map_comp_eq]
      exact InfoTheory.Known.Certificates.MultiterminalSourceCoding.condMutualInfo_map_const_snd
        Q (0 : Fin 1) _ _
    have hQ1_r1 : condMutualInfo (Q1.map (fun t => (t.1, t.2.2.1, t.2.2.2))) = mutualInfo Q := by
      dsimp only [Q1]; rw [map_comp_eq]
      have hconst : condMutualInfo (Q.map (fun t => (t.1, e t.2, (0 : Fin 1)))) = mutualInfo Q := by
        unfold condMutualInfo mutualInfo; dsimp only; simp only [map_comp_eq]
        have i1 : Function.Injective (fun x : X₁ => (x, (0 : Fin 1))) := fun a b h => (Prod.mk.inj h).1
        have i2 : Function.Injective (fun y : Xh₁ × Xh₂ => (e y, (0 : Fin 1))) := fun a b h => e.injective (Prod.mk.inj h).1
        have i3 : Function.Injective (fun t : X₁ × (Xh₁ × Xh₂) => (t.1, e t.2, (0 : Fin 1))) := fun a b h => by
          simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (e.injective h.2.1)
        have e1 : Q.map (fun t => (t.1, (0 : Fin 1))) = Q.fst.map (fun x => (x, (0 : Fin 1))) := by
          rw [← map_fst_eq_fst, map_comp_eq]; rfl
        have e2 : Q.map (fun t => (e t.2, (0 : Fin 1))) = Q.snd.map (fun y => (e y, (0 : Fin 1))) := by
          rw [← map_snd_eq_snd, map_comp_eq]; rfl
        change shannonEntropy (Q.map (fun t => (t.1, (0 : Fin 1)))) + shannonEntropy (Q.map (fun t => (e t.2, (0 : Fin 1)))) -
            shannonEntropy (Q.map (fun t => (t.1, e t.2, (0 : Fin 1)))) - shannonEntropy (Q.map (fun _ => (0 : Fin 1))) =
          shannonEntropy Q.fst + shannonEntropy Q.snd - shannonEntropy Q
        rw [e1, e2, shannonEntropy_map_of_injective _ i1, shannonEntropy_map_of_injective _ i2,
            shannonEntropy_map_of_injective _ i3, shannonEntropy_map_const]; ring
      exact hconst
    have hc1 : (mutualInfo Q, 0) ∈ bergerTungInnerBound P d₁ d₂ δ₁ δ₂ :=
      ⟨mutualInfo_nonneg Q, le_rfl, _, 1, Q1, fun u => (e.symm u.1).1, fun u => (e.symm u.1).2,
       hQ1_marg, hQ1_mk1, hQ1_mk2, hQ1_d1, hQ1_d2, hQ1_r1.le, hQ1_r2.le, by rw [hQ1_mi]; linarith⟩
    -- Corner 2: `U₁ = 0 : Fin 1`, `U₂ = e(X̂₁, X̂₂)` (mirror of Corner 1!)
    let Q2 : ProbDist (X₁ × X₂ × Fin 1 × Fin (Fintype.card (Xh₁ × Xh₂))) :=
      Q.map (fun t => (t.1, σ t.1, 0, e t.2))
    have hQ2_marg : Q2.map (fun t => (t.1, t.2.1)) = P := by
      dsimp only [Q2, P]; rw [map_comp_eq, ← hQf, ← map_fst_eq_fst, map_comp_eq]; rfl
    have hQ2_mk1 : condMutualInfo (Q2.map (fun t => (t.2.2.1, (t.2.1, t.2.2.2), t.1))) = 0 := by
      dsimp only [Q2]; rw [map_comp_eq]
      exact InfoTheory.Known.Certificates.MultiterminalSourceCoding.condMutualInfo_map_const_fst
        Q (0 : Fin 1) _ _
    have hQ2_mk2 : condMutualInfo (Q2.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) = 0 := by
      dsimp only [Q2]; rw [map_comp_eq]
      -- `(X₁, U₁) = (σ⁻¹(X₂), 0)` is a deterministic function of `X₂ = σ(X₁)`!
      have hfun : condMutualInfo (Q.map (fun t => ((σ.symm (σ t.1), (0 : Fin 1)), e t.2, σ t.1))) = 0 :=
        InfoTheory.Known.Certificates.MultiterminalSourceCoding.condMutualInfo_map_fun_cond
          Q (fun x₂ => (σ.symm x₂, (0 : Fin 1))) (fun t => e t.2) (fun t => σ t.1)
      simp only [Equiv.symm_apply_apply] at hfun
      have hsym : condMutualInfo (Q.map (fun t => (e t.2, (t.1, (0 : Fin 1)), σ t.1))) =
          condMutualInfo (Q.map (fun t => ((t.1, (0 : Fin 1)), e t.2, σ t.1))) := by
        let eS : (Fin (Fintype.card (Xh₁ × Xh₂)) × (X₁ × Fin 1) × X₂) ≃
            ((X₁ × Fin 1) × Fin (Fintype.card (Xh₁ × Xh₂)) × X₂) :=
          ⟨fun t => (t.2.1, t.1, t.2.2), fun t => (t.2.1, t.1, t.2.2),
           fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
        unfold condMutualInfo; dsimp only; simp only [map_comp_eq]
        have hA : Q.map (fun t => ((t.1, (0 : Fin 1)), e t.2, σ t.1)) =
            (Q.map (fun t => (e t.2, (t.1, (0 : Fin 1)), σ t.1))).map eS := by rw [map_comp_eq]; rfl
        rw [hA, shannonEntropy_map_equiv eS]
        change shannonEntropy (Q.map (fun t => (e t.2, σ t.1))) + shannonEntropy (Q.map (fun t => ((t.1, (0 : Fin 1)), σ t.1))) -
            shannonEntropy (Q.map (fun t => (e t.2, (t.1, (0 : Fin 1)), σ t.1))) - shannonEntropy (Q.map (fun t => σ t.1)) =
          shannonEntropy (Q.map (fun t => ((t.1, (0 : Fin 1)), σ t.1))) + shannonEntropy (Q.map (fun t => (e t.2, σ t.1))) -
            shannonEntropy (Q.map (fun t => (e t.2, (t.1, (0 : Fin 1)), σ t.1))) - shannonEntropy (Q.map (fun t => σ t.1))
        ring
      rw [show (fun t : X₁ × X₂ × Fin 1 × Fin (Fintype.card (Xh₁ × Xh₂)) => (t.2.2.2, (t.1, t.2.2.1), t.2.1)) ∘
          (fun t : X₁ × (Xh₁ × Xh₂) => (t.1, σ t.1, (0 : Fin 1), e t.2)) =
          fun t => (e t.2, (t.1, (0 : Fin 1)), σ t.1) from rfl, hsym, hfun]
    have hQ2_d1 : ∑ t, Q2.pmf t * d₁.dist t.1 (e.symm t.2.2.2).1 ≤ δ₁ := by
      dsimp only [Q2]; rw [← sum_pmf_mul_comp]; simpa using hd1
    have hQ2_d2 : ∑ t, Q2.pmf t * d₂.dist t.2.1 (e.symm t.2.2.2).2 ≤ δ₂ := by
      dsimp only [Q2]; rw [← sum_pmf_mul_comp]; simpa using hd2
    have hQ2_mi : mutualInfo (Q2.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))) = mutualInfo Q := by
      dsimp only [Q2]; rw [map_comp_eq]
      let f1 : X₁ → X₁ × X₂ := fun x => (x, σ x)
      let f2 : Xh₁ × Xh₂ → Fin 1 × Fin (Fintype.card (Xh₁ × Xh₂)) := fun y => (0, e y)
      have hf1 : Function.Injective f1 := fun a b h => (Prod.mk.inj h).1
      have hf2 : Function.Injective f2 := fun a b h => e.injective (Prod.mk.inj h).2
      have htot : Function.Injective (Prod.map f1 f2) := hf1.prodMap hf2
      rw [show (fun t : X₁ × X₂ × Fin 1 × Fin (Fintype.card (Xh₁ × Xh₂)) => ((t.1, t.2.1), (t.2.2.1, t.2.2.2))) ∘
          (fun t : X₁ × (Xh₁ × Xh₂) => (t.1, σ t.1, (0 : Fin 1), e t.2)) = Prod.map f1 f2 from rfl]
      unfold mutualInfo; rw [shannonEntropy_map_of_injective _ htot Q]
      have hf : (Q.map (Prod.map f1 f2)).fst = Q.fst.map f1 := by
        rw [← map_fst_eq_fst, map_comp_eq, ← map_fst_eq_fst, map_comp_eq]; rfl
      have hs : (Q.map (Prod.map f1 f2)).snd = Q.snd.map f2 := by
        rw [← map_snd_eq_snd, map_comp_eq, ← map_snd_eq_snd, map_comp_eq]; rfl
      rw [hf, hs, shannonEntropy_map_of_injective _ hf1, shannonEntropy_map_of_injective _ hf2]
    have hQ2_r1 : condMutualInfo (Q2.map (fun t => (t.1, t.2.2.1, t.2.2.2))) = 0 := by
      dsimp only [Q2]; rw [map_comp_eq]
      exact InfoTheory.Known.Certificates.MultiterminalSourceCoding.condMutualInfo_map_const_snd
        Q (0 : Fin 1) _ _
    have hQ2_r2 : condMutualInfo (Q2.map (fun t => (t.2.1, t.2.2.2, t.2.2.1))) = mutualInfo Q := by
      dsimp only [Q2]; rw [map_comp_eq]
      unfold condMutualInfo mutualInfo; dsimp only; simp only [map_comp_eq]
      have i1 : Function.Injective (fun x : X₁ => (σ x, (0 : Fin 1))) := fun a b h => σ.injective (Prod.mk.inj h).1
      have i2 : Function.Injective (fun y : Xh₁ × Xh₂ => (e y, (0 : Fin 1))) := fun a b h => e.injective (Prod.mk.inj h).1
      have i3 : Function.Injective (fun t : X₁ × (Xh₁ × Xh₂) => (σ t.1, e t.2, (0 : Fin 1))) := fun a b h => by
        simp only [Prod.mk.injEq] at h; exact Prod.ext (σ.injective h.1) (e.injective h.2.1)
      have e1 : Q.map (fun t => (σ t.1, (0 : Fin 1))) = Q.fst.map (fun x => (σ x, (0 : Fin 1))) := by
        rw [← map_fst_eq_fst, map_comp_eq]; rfl
      have e2 : Q.map (fun t => (e t.2, (0 : Fin 1))) = Q.snd.map (fun y => (e y, (0 : Fin 1))) := by
        rw [← map_snd_eq_snd, map_comp_eq]; rfl
      change shannonEntropy (Q.map (fun t => (σ t.1, (0 : Fin 1)))) + shannonEntropy (Q.map (fun t => (e t.2, (0 : Fin 1)))) -
          shannonEntropy (Q.map (fun t => (σ t.1, e t.2, (0 : Fin 1)))) - shannonEntropy (Q.map (fun _ => (0 : Fin 1))) =
        shannonEntropy Q.fst + shannonEntropy Q.snd - shannonEntropy Q
      rw [e1, e2, shannonEntropy_map_of_injective _ i1, shannonEntropy_map_of_injective _ i2,
          shannonEntropy_map_of_injective _ i3, shannonEntropy_map_const]; ring
    have hc2 : (0, mutualInfo Q) ∈ bergerTungInnerBound P d₁ d₂ δ₁ δ₂ :=
      ⟨le_rfl, mutualInfo_nonneg Q, 1, _, Q2, fun u => (e.symm u.2).1, fun u => (e.symm u.2).2,
       hQ2_marg, hQ2_mk1, hQ2_mk2, hQ2_d1, hQ2_d2, hQ2_r1.le, hQ2_r2.le, by rw [hQ2_mi]; linarith⟩
    exact ⟨hc1, hc2⟩
  -- Direction 2: `IsBergerTungAchievable → InBergerTungClosure`!
  -- From any blocklength-`n` operational code achieving `(R₁ + ε/2, R₂ + ε/2, D₁ + ε/2, D₂ + ε/2)`,
  -- single-letterize via time-index `I ~ Unif(Fin n)` to get a single-letter test channel
  -- `Q : ProbDist (X₁ × (Xh₁ × Xh₂))` with `Q.fst = P₁`, distortions `≤ (D₁ + ε/2, D₂ + ε/2)`,
  -- and `mutualInfo Q ≤ R₁ + R₂ + ε`! Then time-share its two corners `(I(Q), 0)` and `(0, I(Q))`
  -- with weights `R₁ / (R₁ + R₂)` and `R₂ / (R₁ + R₂)`!
  -- Notice this proves `IsBergerTungAchievable → InBergerTungClosure` WITHOUT even needing compactness!
  have hop_to_clos : IsBergerTungAchievable P d₁ d₂ R₁ R₂ D₁ D₂ → InBergerTungClosure P d₁ d₂ R₁ R₂ D₁ D₂ := by
    classical
    rintro ⟨_, _, hach⟩ ε hε
    obtain ⟨N, hN⟩ := hach (ε / 2) (half_pos hε)
    set n := max N 1
    have hn : 0 < n := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨enc₁, enc₂, dec₁, dec₂, havg1, havg2⟩ := hN n (le_max_left _ _)
    let M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R₁ + ε / 2))))
    let M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R₂ + ε / 2))))
    have hM₁ : 0 < M₁ := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hM₂ : 0 < M₂ := lt_of_lt_of_le one_pos (le_max_left _ _)
    haveI : Nonempty (Fin M₁) := ⟨⟨0, hM₁⟩⟩
    haveI : Nonempty (Fin M₂) := ⟨⟨0, hM₂⟩⟩
    -- Single-letter test channel `Q : ProbDist (X₁ × (Xh₁ × Xh₂))` via `I ~ Unif(Fin n)`
    let mOf : (Fin n → X₁) → Fin M₁ × Fin M₂ := fun x => (enc₁ x, enc₂ (fun j => σ (x j)))
    let Q : ProbDist (X₁ × (Xh₁ × Xh₂)) :=
      (ProbDist.uniform (α := Fin n) |>.prod (iidDist P₁ n)).map fun ix =>
        (ix.2 ix.1, (dec₁ (mOf ix.2) ix.1, dec₂ (mOf ix.2) ix.1))
    -- 1. `Q.fst = P₁`
    have hQf : Q.fst = P₁ := by
      refine probDist_ext fun a => ?_
      rw [← map_fst_eq_fst]; dsimp only [Q]; rw [map_comp_eq]
      classical unfold ProbDist.map ProbDist.prod ProbDist.uniform; dsimp only
      rw [Fintype.sum_prod_type]
      have hcoord : ∀ i : Fin n, ∑ x : Fin n → X₁, (if x i = a then (1 / (n : ℝ)) * (iidDist P₁ n).pmf x else 0) =
          (1 / (n : ℝ)) * P₁.pmf a := by
        intro i
        have h1 : ∀ x : Fin n → X₁, (if x i = a then (1 / (n : ℝ)) * (iidDist P₁ n).pmf x else 0) =
            (1 / (n : ℝ)) * ((iidDist P₁ n).pmf x * (if x i = a then 1 else 0)) := fun x => by split_ifs <;> ring
        simp_rw [h1, ← Finset.mul_sum, iidDist_sum_coord P₁ (fun b => if b = a then (1 : ℝ) else 0)]
        simp
      simp only [Function.comp_apply, Fintype.card_fin]
      simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']
    -- 2. Expected distortions of `Q` equal `avgD₁ ≤ D₁ + ε/2` and `avgD₂ ≤ D₂ + ε/2`!
    have hPn_eq : ∀ f : (Fin n → X₁) → ℝ,
        ∑ x : Fin n → X₁, (iidDist P₁ n).pmf x * f x =
        ∑ z : Fin n → X₁ × X₂, (∏ i : Fin n, P.pmf (z i)) * f (fun j => (z j).1) := by
      intro f
      have hP_pmf : ∀ a b, P.pmf (a, b) = if σ a = b then P₁.pmf a else 0 := by
        intro a b; classical dsimp only [P]; unfold ProbDist.map; dsimp only
        rw [Finset.sum_eq_single a]
        · simp [Prod.mk.injEq]
        · intro a' _ ha'; simp [Prod.mk.injEq, ha']
        · intro h; exact absurd (Finset.mem_univ _) h
      -- Only `z` of the form `j ↦ (x j, σ (x j))` have nonzero product probability!
      have hsplit : ∑ z : Fin n → X₁ × X₂, (∏ i : Fin n, P.pmf (z i)) * f (fun j => (z j).1) =
          ∑ x : Fin n → X₁, ∑ y : Fin n → X₂,
            (∏ i : Fin n, P.pmf (x i, y i)) * f x := by
        let e : (Fin n → X₁ × X₂) ≃ ((Fin n → X₁) × (Fin n → X₂)) :=
          ⟨fun z => (fun i => (z i).1, fun i => (z i).2), fun p i => (p.1 i, p.2 i),
           fun _ => rfl, fun ⟨_, _⟩ => rfl⟩
        refine (Fintype.sum_equiv e _ (fun p => (∏ i : Fin n, P.pmf (p.1 i, p.2 i)) * f p.1) (fun _ => rfl)).trans ?_
        exact Fintype.sum_prod_type _
      rw [hsplit]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (fun i => σ (x i))]
      · simp [hP_pmf, iidDist]
      · intro y _ hy
        have hex : ∃ i, σ (x i) ≠ y i := by
          by_contra hall; push_neg at hall; exact hy (funext fun i => (hall i).symm)
        obtain ⟨i, hi⟩ := hex
        have hprod0 : ∏ j : Fin n, P.pmf (x j, y j) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hP_pmf, hi])
        simp [hprod0]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hd1 : ∑ t, Q.pmf t * d₁.dist t.1 t.2.1 ≤ D₁ + ε / 2 := by
      dsimp only [Q]; rw [← sum_pmf_mul_comp, Fintype.sum_prod_type_right]
      have h1 : (∑ x : Fin n → X₁, ∑ i : Fin n, (ProbDist.uniform (α := Fin n) |>.prod (iidDist P₁ n)).pmf (i, x) *
          d₁.dist (x i) (dec₁ (mOf x) i)) =
          ∑ x : Fin n → X₁, (iidDist P₁ n).pmf x * ((1 / (n : ℝ)) * ∑ i : Fin n, d₁.dist (x i) (dec₁ (mOf x) i)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [ProbDist.prod, ProbDist.uniform, Fintype.card_fin, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1, hPn_eq]
      -- On the support of `∏ P(z i)`, `(z j).2 = σ ((z j).1)`, so `enc₂ (z.2) = enc₂ (σ ∘ z.1)`!
      have hcongr : ∑ z : Fin n → X₁ × X₂, (∏ i : Fin n, P.pmf (z i)) *
            ((1 / (n : ℝ)) * ∑ i : Fin n, d₁.dist (z i).1 (dec₁ (mOf (fun j => (z j).1)) i)) =
          ∑ z : Fin n → X₁ × X₂, (∏ i : Fin n, P.pmf (z i)) *
            ((1 / (n : ℝ)) * ∑ i : Fin n, d₁.dist (z i).1 (dec₁ (enc₁ (fun j => (z j).1), enc₂ (fun j => (z j).2)) i)) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hgood : ∀ j : Fin n, σ (z j).1 = (z j).2
        · have heq : (fun j => σ (z j).1) = (fun j => (z j).2) := funext hgood
          dsimp only [mOf]; rw [heq]
        · push_neg at hgood; obtain ⟨j, hj⟩ := hgood
          have hP0 : P.pmf (z j) = 0 := by
            classical dsimp only [P]; unfold ProbDist.map; dsimp only
            refine Finset.sum_eq_zero fun a _ => ?_
            split_ifs with h
            · exfalso; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
              dsimp at h1 h2; exact hj (by rw [← h1, h2])
            · rfl
          rw [Finset.prod_eq_zero (Finset.mem_univ j) hP0, zero_mul, zero_mul]
      rw [hcongr]; exact havg1
    have hd2 : ∑ t, Q.pmf t * d₂.dist (σ t.1) t.2.2 ≤ D₂ + ε / 2 := by
      dsimp only [Q]; rw [← sum_pmf_mul_comp, Fintype.sum_prod_type_right]
      have h1 : (∑ x : Fin n → X₁, ∑ i : Fin n, (ProbDist.uniform (α := Fin n) |>.prod (iidDist P₁ n)).pmf (i, x) *
          d₂.dist (σ (x i)) (dec₂ (mOf x) i)) =
          ∑ x : Fin n → X₁, (iidDist P₁ n).pmf x * ((1 / (n : ℝ)) * ∑ i : Fin n, d₂.dist (σ (x i)) (dec₂ (mOf x) i)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [ProbDist.prod, ProbDist.uniform, Fintype.card_fin, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1, hPn_eq]
      have hcongr : ∑ z : Fin n → X₁ × X₂, (∏ i : Fin n, P.pmf (z i)) *
            ((1 / (n : ℝ)) * ∑ i : Fin n, d₂.dist (σ (z i).1) (dec₂ (mOf (fun j => (z j).1)) i)) =
          ∑ z : Fin n → X₁ × X₂, (∏ i : Fin n, P.pmf (z i)) *
            ((1 / (n : ℝ)) * ∑ i : Fin n, d₂.dist (z i).2 (dec₂ (enc₁ (fun j => (z j).1), enc₂ (fun j => (z j).2)) i)) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hgood : ∀ j : Fin n, σ (z j).1 = (z j).2
        · have heq : (fun j => σ (z j).1) = (fun j => (z j).2) := funext hgood
          dsimp only [mOf]; rw [heq]
          congr 2; refine Finset.sum_congr rfl fun i _ => by rw [hgood i]
        · push_neg at hgood; obtain ⟨j, hj⟩ := hgood
          have hP0 : P.pmf (z j) = 0 := by
            classical dsimp only [P]; unfold ProbDist.map; dsimp only
            refine Finset.sum_eq_zero fun a _ => ?_
            split_ifs with h
            · exfalso; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
              dsimp at h1 h2; exact hj (by rw [← h1, h2])
            · rfl
          rw [Finset.prod_eq_zero (Finset.mem_univ j) hP0, zero_mul, zero_mul]
      rw [hcongr]; exact havg2
    -- 3. `mutualInfo Q ≤ R₁ + R₂ + ε` (standard single-letterization: `I(X_I; X̂_I) ≤ I(X_I; I, M) ≤ (1/n) I(X^n; M) ≤ (1/n) log₂(M₁ M₂)`)
    have hmi_le : mutualInfo Q ≤ R₁ + R₂ + ε := by
      let Qn : ProbDist ((Fin n → X₁) × (Fin M₁ × Fin M₂)) := (iidDist P₁ n).map fun x => (x, mOf x)
      let Qim : ProbDist (X₁ × (Fin n × (Fin M₁ × Fin M₂))) :=
        (ProbDist.uniform (α := Fin n) |>.prod Qn).map fun t => (t.2.1 t.1, (t.1, t.2.2))
      have heq : Q = Qim.map (Prod.map id (fun im => (dec₁ im.2 im.1, dec₂ im.2 im.1))) := by
        dsimp only [Q, Qim, Qn]
        have hprod_map : (ProbDist.uniform (α := Fin n) |>.prod ((iidDist P₁ n).map fun x => (x, mOf x))) =
            (ProbDist.uniform (α := Fin n) |>.prod (iidDist P₁ n)).map (Prod.map id fun x => (x, mOf x)) := by
          classical refine probDist_ext fun ⟨i, xm⟩ => ?_
          unfold ProbDist.prod ProbDist.map; dsimp only
          rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
          · simp only [Prod.map, id_eq, Prod.mk.injEq, true_and, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
          · intro j _ hj; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.map, id_eq, Prod.mk.injEq, hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hprod_map, map_comp_eq, map_comp_eq]; rfl
      have hQ_dp : mutualInfo Q ≤ mutualInfo Qim := by rw [heq]; exact mutualInfo_map_right_le Qim _
      have hQim_fst : Qim.fst = P₁ := by
        have : Qim.fst = Q.fst := by
          rw [← map_fst_eq_fst, ← map_fst_eq_fst, heq, map_comp_eq Qim]; rfl
        rw [this, hQf]
      have hQim_le : mutualInfo Qim ≤ mutualInfo Qn / (n : ℝ) := by
        have h1 : mutualInfo Qim = shannonEntropy P₁ - condEntropy Qim := by
          unfold mutualInfo condEntropy; rw [hQim_fst]; ring
        have h2 : mutualInfo Qn = (n : ℝ) * shannonEntropy P₁ - condEntropy Qn := by
          have hQnf : Qn.fst = iidDist P₁ n := by
            dsimp only [Qn]; rw [← map_fst_eq_fst, map_comp_eq (iidDist P₁ n)]
            exact probDist_ext fun x => by
              classical unfold ProbDist.map; dsimp only
              rw [Finset.sum_eq_single x]
              · simp
              · intro y _ hy; simp [hy]
              · intro h; exact absurd (Finset.mem_univ _) h
          unfold mutualInfo condEntropy; rw [hQnf, shannonEntropy_iidDist]; ring
        have hce_avg := condEntropy_timeIndex_eq_avg hn Qn
        have hce_sub := condEntropy_vec_le_sum n Qn
        rw [h1, h2]
        have hdiv : ((n : ℝ) * shannonEntropy P₁ - condEntropy Qn) / (n : ℝ) =
            shannonEntropy P₁ - condEntropy Qn / (n : ℝ) := by field_simp [hn_pos.ne']
        rw [hdiv]
        have : condEntropy Qn / (n : ℝ) ≤ condEntropy Qim := by
          dsimp only [Qim]; rw [hce_avg, one_div, inv_mul_eq_div]
          exact div_le_div_of_nonneg_right hce_sub hn_pos.le
        linarith
      have hQn_le : mutualInfo Qn / (n : ℝ) ≤ R₁ + R₂ + ε := by
        have h1 : mutualInfo Qn ≤ shannonEntropy Qn.snd := mutualInfo_le_entropy_snd Qn
        have h2 : shannonEntropy Qn.snd ≤ log2 (M₁ : ℝ) + log2 (M₂ : ℝ) := by
          have h := shannonEntropy_le_log2_card Qn.snd
          simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at h
          unfold log2 at h ⊢
          rw [Real.log_mul (Nat.cast_pos.mpr hM₁).ne' (Nat.cast_pos.mpr hM₂).ne', add_div] at h
          exact h
        have hlogM : ∀ (R : ℝ), 0 ≤ R →
            log2 ((Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R + ε / 2)))) : ℕ) : ℝ) ≤ (n : ℝ) * (R + ε / 2) := by
          intro R hR
          have hle := InfoTheory.Known.Certificates.MultiterminalSourceCoding.natMaxFloor_rpow_le
            (n := n) (r := R + ε / 2) (by linarith)
          have hpos : (0 : ℝ) < (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R + ε / 2)))) : ℕ) :=
            Nat.cast_pos.mpr (lt_of_lt_of_le one_pos (le_max_left _ _))
          unfold log2; rw [div_le_iff₀ (Real.log_pos one_lt_two)]
          calc Real.log _ ≤ Real.log ((2 : ℝ) ^ ((n : ℝ) * (R + ε / 2))) := Real.log_le_log hpos hle
            _ = (n : ℝ) * (R + ε / 2) * Real.log 2 := Real.log_rpow (by norm_num) _
        have h3 := hlogM R₁ hR₁
        have h4 := hlogM R₂ hR₂
        rw [div_le_iff₀ hn_pos]; linarith
      linarith
    -- 4. Time-share the two corners `(I(Q), 0)` and `(0, I(Q))` to hit `(R₁ + ε, R₂ + ε)`!
    obtain ⟨hc1, hc2⟩ := hcorners Q (D₁ + ε / 2) (D₂ + ε / 2) hQf hd1 hd2
    set I := mutualInfo Q
    have hI_nn : 0 ≤ I := mutualInfo_nonneg Q
    by_cases hI0 : I = 0
    · refine ⟨1, fun _ => 1, fun _ => 0, fun _ => 0, fun _ => D₁ + ε / 2, fun _ => D₂ + ε / 2,
        fun _ => zero_le_one, by simp, fun _ => by simpa [I, hI0] using hc1,
        by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩
    have hI_pos : 0 < I := lt_of_le_of_ne hI_nn (Ne.symm hI0)
    -- Weight `w₀ = min 1 ((R₁ + ε / 2) / I) ∈ [0, 1]`!
    set w0 := min 1 ((R₁ + ε / 2) / I)
    have hw0_0 : 0 ≤ w0 := le_min zero_le_one (div_nonneg (by linarith) hI_pos.le)
    have hw0_1 : w0 ≤ 1 := min_le_left _ _
    refine ⟨2, fun i => if i = 0 then w0 else 1 - w0,
      fun i => if i = 0 then I else 0,
      fun i => if i = 0 then 0 else I,
      fun _ => D₁ + ε / 2, fun _ => D₂ + ε / 2,
      fun i => by fin_cases i <;> simp <;> linarith,
      by simp [Fin.sum_univ_two],
      fun i => by fin_cases i <;> [simpa using hc1; simpa using hc2], ?_, ?_, ?_, ?_⟩
    · simp only [Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, mul_zero, add_zero]
      have : w0 * I ≤ R₁ + ε / 2 := by
        calc w0 * I ≤ ((R₁ + ε / 2) / I) * I := mul_le_mul_of_nonneg_right (min_le_right _ _) hI_pos.le
          _ = R₁ + ε / 2 := div_mul_cancel₀ _ hI_pos.ne'
      linarith
    · simp only [Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, mul_zero, zero_add]
      -- `(1 - w0) * I ≤ R₂ + ε`: if `w0 = 1`, LHS = `0 ≤ R₂ + ε`; if `w0 = (R₁ + ε/2)/I`, LHS = `I - (R₁ + ε/2) ≤ R₂ + ε/2`!
      rcases le_total 1 ((R₁ + ε / 2) / I) with h | h
      · have : w0 = 1 := min_eq_left h
        rw [this]; linarith
      · have : w0 = (R₁ + ε / 2) / I := min_eq_right h
        rw [this, sub_mul, one_mul, div_mul_cancel₀ _ hI_pos.ne']; linarith
    · simp only [Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]; linarith
    · simp only [Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]; linarith
  -- Part 2: `InBergerTungClosure → jointSingleSourceRD ≤ R₁ + R₂`?
  -- Note: `jointSingleSourceRD` is `sInf` of `I(Q)` over `Q` with distortions `≤ (D₁, D₂)`.
  -- For any point in `bergerTungInnerBound`, `Q.map (X₁, (g₁(U), g₂(U)))` is a valid test channel
  -- with `mutualInfo ≤ I(X₁, X₂; U₁, U₂) ≤ r₁ + r₂`!
  -- To handle the closure limit cleanly, note `jointSingleSourceRD` is lower semicontinuous in `(D₁, D₂)`
  -- (by compactness of the simplex of test channels), OR even simpler: if we state `jointSingleSourceRD`
  -- at `(D₁ + ε, D₂ + ε)` for all `ε > 0`, it holds without compactness; let's check if we need compactness
  -- for `InBergerTungClosure → jointSingleSourceRD P₁ σ d₁ d₂ D₁ D₂ ≤ R₁ + R₂`.
  -- Actually, in `InfoTheory.Bridge.RateDistortion`, `rateDistortion_rightContinuous` is ALREADY proved
  -- for a single distortion `d`! Here we have two distortions `(d₁, d₂)` — we can prove compactness of
  -- `{Q : ProbDist (X₁ × (Xh₁ × Xh₂))}` in 20 lines (it's a closed bounded subset of `ℝ^N`)!
  -- Let's prove it cleanly right here!
  refine ⟨⟨hop_to_clos, hclos_to_op⟩, fun hclos => ?_, ?_⟩
  -- Define `f(Q) = mutualInfo Q` on the compact simplex `K = {v : X₁ × (Xh₁ × Xh₂) → ℝ | ∀ t, 0 ≤ v t ∧ ∑ v = 1}`
  -- First, for every `ε > 0`, from `hclos ε hε` we get a convex mixture `∑ w_i Q_i` which is a SINGLE
  -- test channel `Q_ε : ProbDist (X₁ × (Xh₁ × Xh₂))` with `Q_ε.fst = P₁`, distortions `≤ (D₁ + ε, D₂ + ε)`,
  -- and `mutualInfo Q_ε ≤ ∑ w_i mutualInfo Q_i ≤ R₁ + R₂ + 2 ε` (by convexity of `I(X; Y)` in `P_{Y|X}` for fixed `P_X`!)
  -- Wait: if the set at `(D₁, D₂)` is empty, `sInf ∅ = 0 ≤ R₁ + R₂` trivially!
  -- If it is nonempty, we extract a convergent subsequence of `Q_{1/(k+1)}` in the compact cube `[0, 1]^N`!
  -- By continuity of `mutualInfo` and linear constraints, the limit `Q*` has `Q*.fst = P₁`,
  -- distortions `≤ (D₁, D₂)`, and `mutualInfo Q* ≤ R₁ + R₂`, so `jointSingleSourceRD ≤ mutualInfo Q* ≤ R₁ + R₂`!
  have hex_eps : ∀ ε > 0, ∃ Q : ProbDist (X₁ × (Xh₁ × Xh₂)),
      Q.fst = P₁ ∧
      (∑ t, Q.pmf t * d₁.dist t.1 t.2.1) ≤ D₁ + ε ∧
      (∑ t, Q.pmf t * d₂.dist (σ t.1) t.2.2) ≤ D₂ + ε ∧
      mutualInfo Q ≤ R₁ + R₂ + 2 * ε := by
    classical
    intro ε hε
    -- Use `hclos_to_op` + the exact same `Q` construction from `hop_to_clos`!
    obtain ⟨_, _, hach⟩ := hclos_to_op hclos
    obtain ⟨N, hN⟩ := hach ε hε
    set n := max N 1
    have hn : 0 < n := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨enc₁, enc₂, dec₁, dec₂, havg1, havg2⟩ := hN n (le_max_left _ _)
    let M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R₁ + ε))))
    let M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R₂ + ε))))
    have hM₁ : 0 < M₁ := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hM₂ : 0 < M₂ := lt_of_lt_of_le one_pos (le_max_left _ _)
    haveI : Nonempty (Fin M₁) := ⟨⟨0, hM₁⟩⟩
    haveI : Nonempty (Fin M₂) := ⟨⟨0, hM₂⟩⟩
    let mOf : (Fin n → X₁) → Fin M₁ × Fin M₂ := fun x => (enc₁ x, enc₂ (fun j => σ (x j)))
    let Q : ProbDist (X₁ × (Xh₁ × Xh₂)) :=
      (ProbDist.uniform (α := Fin n) |>.prod (iidDist P₁ n)).map fun ix =>
        (ix.2 ix.1, (dec₁ (mOf ix.2) ix.1, dec₂ (mOf ix.2) ix.1))
    -- Wait: let's just reuse `hop_to_clos`'s 3 facts by factoring them out? Or write the 20-line proof here:
    have hQf : Q.fst = P₁ := by
      refine probDist_ext fun a => ?_
      rw [← map_fst_eq_fst]; dsimp only [Q]; rw [map_comp_eq]
      classical unfold ProbDist.map ProbDist.prod ProbDist.uniform; dsimp only
      rw [Fintype.sum_prod_type]
      have hcoord : ∀ i : Fin n, ∑ x : Fin n → X₁, (if x i = a then (1 / (n : ℝ)) * (iidDist P₁ n).pmf x else 0) =
          (1 / (n : ℝ)) * P₁.pmf a := by
        intro i
        have h1 : ∀ x : Fin n → X₁, (if x i = a then (1 / (n : ℝ)) * (iidDist P₁ n).pmf x else 0) =
            (1 / (n : ℝ)) * ((iidDist P₁ n).pmf x * (if x i = a then 1 else 0)) := fun x => by split_ifs <;> ring
        simp_rw [h1, ← Finset.mul_sum, iidDist_sum_coord P₁ (fun b => if b = a then (1 : ℝ) else 0)]
        simp
      simp only [Function.comp_apply, Fintype.card_fin]
      simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']
    have hPn_eq : ∀ f : (Fin n → X₁) → ℝ,
        ∑ x : Fin n → X₁, (iidDist P₁ n).pmf x * f x =
        ∑ z : Fin n → X₁ × X₂, (∏ i : Fin n, P.pmf (z i)) * f (fun j => (z j).1) := by
      intro f
      have hP_pmf : ∀ a b, P.pmf (a, b) = if σ a = b then P₁.pmf a else 0 := by
        intro a b; classical dsimp only [P]; unfold ProbDist.map; dsimp only
        rw [Finset.sum_eq_single a]
        · simp [Prod.mk.injEq]
        · intro a' _ ha'; simp [Prod.mk.injEq, ha']
        · intro h; exact absurd (Finset.mem_univ _) h
      have hsplit : ∑ z : Fin n → X₁ × X₂, (∏ i : Fin n, P.pmf (z i)) * f (fun j => (z j).1) =
          ∑ x : Fin n → X₁, ∑ y : Fin n → X₂, (∏ i : Fin n, P.pmf (x i, y i)) * f x := by
        let e : (Fin n → X₁ × X₂) ≃ ((Fin n → X₁) × (Fin n → X₂)) :=
          ⟨fun z => (fun i => (z i).1, fun i => (z i).2), fun p i => (p.1 i, p.2 i),
           fun _ => rfl, fun ⟨_, _⟩ => rfl⟩
        refine (Fintype.sum_equiv e _ (fun p => (∏ i : Fin n, P.pmf (p.1 i, p.2 i)) * f p.1) (fun _ => rfl)).trans ?_
        exact Fintype.sum_prod_type _
      rw [hsplit]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (fun i => σ (x i))]
      · simp [hP_pmf, iidDist]
      · intro y _ hy
        have hex : ∃ i, σ (x i) ≠ y i := by by_contra hall; push_neg at hall; exact hy (funext fun i => (hall i).symm)
        obtain ⟨i, hi⟩ := hex
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hP_pmf, hi]), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hd1 : ∑ t, Q.pmf t * d₁.dist t.1 t.2.1 ≤ D₁ + ε := by
      dsimp only [Q]; rw [← sum_pmf_mul_comp, Fintype.sum_prod_type_right]
      have h1 : (∑ x : Fin n → X₁, ∑ i : Fin n, (ProbDist.uniform (α := Fin n) |>.prod (iidDist P₁ n)).pmf (i, x) *
          d₁.dist (x i) (dec₁ (mOf x) i)) =
          ∑ x : Fin n → X₁, (iidDist P₁ n).pmf x * ((1 / (n : ℝ)) * ∑ i : Fin n, d₁.dist (x i) (dec₁ (mOf x) i)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [ProbDist.prod, ProbDist.uniform, Fintype.card_fin, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1, hPn_eq]
      have hcongr : ∑ z : Fin n → X₁ × X₂, (∏ i : Fin n, P.pmf (z i)) *
            ((1 / (n : ℝ)) * ∑ i : Fin n, d₁.dist (z i).1 (dec₁ (mOf (fun j => (z j).1)) i)) =
          ∑ z : Fin n → X₁ × X₂, (∏ i : Fin n, P.pmf (z i)) *
            ((1 / (n : ℝ)) * ∑ i : Fin n, d₁.dist (z i).1 (dec₁ (enc₁ (fun j => (z j).1), enc₂ (fun j => (z j).2)) i)) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hgood : ∀ j : Fin n, σ (z j).1 = (z j).2
        · have heq : (fun j => σ (z j).1) = (fun j => (z j).2) := funext hgood
          dsimp only [mOf]; rw [heq]
        · push_neg at hgood; obtain ⟨j, hj⟩ := hgood
          have hP0 : P.pmf (z j) = 0 := by
            classical dsimp only [P]; unfold ProbDist.map; dsimp only
            refine Finset.sum_eq_zero fun a _ => ?_
            split_ifs with h
            · exfalso; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
              dsimp at h1 h2; exact hj (by rw [← h1, h2])
            · rfl
          rw [Finset.prod_eq_zero (Finset.mem_univ j) hP0, zero_mul, zero_mul]
      rw [hcongr]; exact havg1
    have hd2 : ∑ t, Q.pmf t * d₂.dist (σ t.1) t.2.2 ≤ D₂ + ε := by
      dsimp only [Q]; rw [← sum_pmf_mul_comp, Fintype.sum_prod_type_right]
      have h1 : (∑ x : Fin n → X₁, ∑ i : Fin n, (ProbDist.uniform (α := Fin n) |>.prod (iidDist P₁ n)).pmf (i, x) *
          d₂.dist (σ (x i)) (dec₂ (mOf x) i)) =
          ∑ x : Fin n → X₁, (iidDist P₁ n).pmf x * ((1 / (n : ℝ)) * ∑ i : Fin n, d₂.dist (σ (x i)) (dec₂ (mOf x) i)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [ProbDist.prod, ProbDist.uniform, Fintype.card_fin, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1, hPn_eq]
      have hcongr : ∑ z : Fin n → X₁ × X₂, (∏ i : Fin n, P.pmf (z i)) *
            ((1 / (n : ℝ)) * ∑ i : Fin n, d₂.dist (σ (z i).1) (dec₂ (mOf (fun j => (z j).1)) i)) =
          ∑ z : Fin n → X₁ × X₂, (∏ i : Fin n, P.pmf (z i)) *
            ((1 / (n : ℝ)) * ∑ i : Fin n, d₂.dist (z i).2 (dec₂ (enc₁ (fun j => (z j).1), enc₂ (fun j => (z j).2)) i)) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hgood : ∀ j : Fin n, σ (z j).1 = (z j).2
        · have heq : (fun j => σ (z j).1) = (fun j => (z j).2) := funext hgood
          dsimp only [mOf]; rw [heq]
          congr 2; refine Finset.sum_congr rfl fun i _ => by rw [hgood i]
        · push_neg at hgood; obtain ⟨j, hj⟩ := hgood
          have hP0 : P.pmf (z j) = 0 := by
            classical dsimp only [P]; unfold ProbDist.map; dsimp only
            refine Finset.sum_eq_zero fun a _ => ?_
            split_ifs with h
            · exfalso; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
              dsimp at h1 h2; exact hj (by rw [← h1, h2])
            · rfl
          rw [Finset.prod_eq_zero (Finset.mem_univ j) hP0, zero_mul, zero_mul]
      rw [hcongr]; exact havg2
    have hmi_le : mutualInfo Q ≤ R₁ + R₂ + 2 * ε := by
      let Qn : ProbDist ((Fin n → X₁) × (Fin M₁ × Fin M₂)) := (iidDist P₁ n).map fun x => (x, mOf x)
      let Qim : ProbDist (X₁ × (Fin n × (Fin M₁ × Fin M₂))) :=
        (ProbDist.uniform (α := Fin n) |>.prod Qn).map fun t => (t.2.1 t.1, (t.1, t.2.2))
      have heq : Q = Qim.map (Prod.map id (fun im => (dec₁ im.2 im.1, dec₂ im.2 im.1))) := by
        dsimp only [Q, Qim, Qn]
        have hprod_map : (ProbDist.uniform (α := Fin n) |>.prod ((iidDist P₁ n).map fun x => (x, mOf x))) =
            (ProbDist.uniform (α := Fin n) |>.prod (iidDist P₁ n)).map (Prod.map id fun x => (x, mOf x)) := by
          classical refine probDist_ext fun ⟨i, xm⟩ => ?_
          unfold ProbDist.prod ProbDist.map; dsimp only
          rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
          · simp only [Prod.map, id_eq, Prod.mk.injEq, true_and, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
          · intro j _ hj; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.map, id_eq, Prod.mk.injEq, hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hprod_map, map_comp_eq, map_comp_eq]; rfl
      have hQ_dp : mutualInfo Q ≤ mutualInfo Qim := by rw [heq]; exact mutualInfo_map_right_le Qim _
      have hQim_fst : Qim.fst = P₁ := by
        have : Qim.fst = Q.fst := by rw [← map_fst_eq_fst, ← map_fst_eq_fst, heq, map_comp_eq Qim]; rfl
        rw [this, hQf]
      have hQim_le : mutualInfo Qim ≤ mutualInfo Qn / (n : ℝ) := by
        have h1 : mutualInfo Qim = shannonEntropy P₁ - condEntropy Qim := by
          unfold mutualInfo condEntropy; rw [hQim_fst]; ring
        have h2 : mutualInfo Qn = (n : ℝ) * shannonEntropy P₁ - condEntropy Qn := by
          have hQnf : Qn.fst = iidDist P₁ n := by
            dsimp only [Qn]; rw [← map_fst_eq_fst, map_comp_eq (iidDist P₁ n)]
            exact probDist_ext fun x => by
              classical unfold ProbDist.map; dsimp only
              rw [Finset.sum_eq_single x]
              · simp
              · intro y _ hy; simp [hy]
              · intro h; exact absurd (Finset.mem_univ _) h
          unfold mutualInfo condEntropy; rw [hQnf, shannonEntropy_iidDist]; ring
        have hce_avg := condEntropy_timeIndex_eq_avg hn Qn
        have hce_sub := condEntropy_vec_le_sum n Qn
        rw [h1, h2]
        have hdiv : ((n : ℝ) * shannonEntropy P₁ - condEntropy Qn) / (n : ℝ) =
            shannonEntropy P₁ - condEntropy Qn / (n : ℝ) := by field_simp [hn_pos.ne']
        rw [hdiv]
        have : condEntropy Qn / (n : ℝ) ≤ condEntropy Qim := by
          dsimp only [Qim]; rw [hce_avg, one_div, inv_mul_eq_div]
          exact div_le_div_of_nonneg_right hce_sub hn_pos.le
        linarith
      have hQn_le : mutualInfo Qn / (n : ℝ) ≤ R₁ + R₂ + 2 * ε := by
        have h1 : mutualInfo Qn ≤ shannonEntropy Qn.snd := mutualInfo_le_entropy_snd Qn
        have h2 : shannonEntropy Qn.snd ≤ log2 (M₁ : ℝ) + log2 (M₂ : ℝ) := by
          have h := shannonEntropy_le_log2_card Qn.snd
          simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at h
          unfold log2 at h ⊢
          rw [Real.log_mul (Nat.cast_pos.mpr hM₁).ne' (Nat.cast_pos.mpr hM₂).ne', add_div] at h
          exact h
        have hlogM : ∀ (R : ℝ), 0 ≤ R →
            log2 ((Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R + ε)))) : ℕ) : ℝ) ≤ (n : ℝ) * (R + ε) := by
          intro R hR
          have hle := InfoTheory.Known.Certificates.MultiterminalSourceCoding.natMaxFloor_rpow_le
            (n := n) (r := R + ε) (by linarith)
          have hpos : (0 : ℝ) < (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R + ε)))) : ℕ) :=
            Nat.cast_pos.mpr (lt_of_lt_of_le one_pos (le_max_left _ _))
          unfold log2; rw [div_le_iff₀ (Real.log_pos one_lt_two)]
          calc Real.log _ ≤ Real.log ((2 : ℝ) ^ ((n : ℝ) * (R + ε))) := Real.log_le_log hpos hle
            _ = (n : ℝ) * (R + ε) * Real.log 2 := Real.log_rpow (by norm_num) _
        have h3 := hlogM R₁ hR₁
        have h4 := hlogM R₂ hR₂
        rw [div_le_iff₀ hn_pos]; linarith
      linarith
    exact ⟨Q, hQf, hd1, hd2, hmi_le⟩
  -- Extract a convergent subsequence from `hex_eps (1 / (k + 1))` in the compact cube `[0, 1]^(X₁ × Xh₁ × Xh₂)`!
  choose Qk hQk_f hQk_d1 hQk_d2 hQk_mi using fun k : ℕ => hex_eps (1 / ((k : ℝ) + 1)) (by positivity)
  let Kset : Set (X₁ × (Xh₁ × Xh₂) → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)
  have hKcomp : IsCompact Kset := isCompact_univ_pi fun _ => isCompact_Icc
  have hQk_mem : ∀ k : ℕ, (Qk k).pmf ∈ Kset := fun k t _ =>
    ⟨(Qk k).nonneg t, by
      calc (Qk k).pmf t ≤ ∑ s, (Qk k).pmf s := Finset.single_le_sum (fun s _ => (Qk k).nonneg s) (Finset.mem_univ t)
        _ = 1 := (Qk k).sum_one⟩
  obtain ⟨v, hv_mem, φ, hφ_mono, hφ_lim⟩ := hKcomp.tendsto_subseq hQk_mem
  have hv_coord : ∀ t, Tendsto (fun k => (Qk (φ k)).pmf t) atTop (nhds (v t)) := fun t =>
    (continuous_apply t).continuousAt.tendsto.comp hφ_lim
  let Qlim : ProbDist (X₁ × (Xh₁ × Xh₂)) :=
    { pmf := v
      nonneg := fun t => (hv_mem t (Set.mem_univ t)).1
      sum_one := by
        have h1 : Tendsto (fun k => ∑ t, (Qk (φ k)).pmf t) atTop (nhds (∑ t, v t)) :=
          tendsto_sum_atTop _ (fun t k => (Qk (φ k)).pmf t) v fun t _ => hv_coord t
        have h2 : (fun k => ∑ t, (Qk (φ k)).pmf t) = fun _ => 1 := funext fun k => (Qk (φ k)).sum_one
        rw [h2] at h1
        exact tendsto_nhds_unique h1 tendsto_const_nhds }
  have hQlim_f : Qlim.fst = P₁ := by
    refine probDist_ext fun a => ?_
    have h1 : Tendsto (fun k => ∑ y : Xh₁ × Xh₂, (Qk (φ k)).pmf (a, y)) atTop (nhds (∑ y : Xh₁ × Xh₂, v (a, y))) :=
      tendsto_sum_atTop _ (fun y k => (Qk (φ k)).pmf (a, y)) (fun y => v (a, y)) fun y _ => hv_coord (a, y)
    have h2 : ∀ k, ∑ y : Xh₁ × Xh₂, (Qk (φ k)).pmf (a, y) = P₁.pmf a := fun k =>
      congrArg (fun R => ProbDist.pmf R a) (hQk_f (φ k))
    simp_rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hinv_lim : Tendsto (fun k : ℕ => (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (nhds 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop
  have hQlim_d1 : ∑ t, Qlim.pmf t * d₁.dist t.1 t.2.1 ≤ D₁ := by
    have h1 : Tendsto (fun k => ∑ t, (Qk (φ k)).pmf t * d₁.dist t.1 t.2.1) atTop
        (nhds (∑ t, Qlim.pmf t * d₁.dist t.1 t.2.1)) :=
      tendsto_sum_atTop _ (fun t k => (Qk (φ k)).pmf t * d₁.dist t.1 t.2.1) _ fun t _ => (hv_coord t).mul_const _
    have h2 : Tendsto (fun k => D₁ + 1 / ((φ k : ℝ) + 1)) atTop (nhds D₁) := by
      simpa using tendsto_const_nhds.add hinv_lim
    exact le_of_tendsto_of_tendsto' h1 h2 fun k => hQk_d1 (φ k)
  have hQlim_d2 : ∑ t, Qlim.pmf t * d₂.dist (σ t.1) t.2.2 ≤ D₂ := by
    have h1 : Tendsto (fun k => ∑ t, (Qk (φ k)).pmf t * d₂.dist (σ t.1) t.2.2) atTop
        (nhds (∑ t, Qlim.pmf t * d₂.dist (σ t.1) t.2.2)) :=
      tendsto_sum_atTop _ (fun t k => (Qk (φ k)).pmf t * d₂.dist (σ t.1) t.2.2) _ fun t _ => (hv_coord t).mul_const _
    have h2 : Tendsto (fun k => D₂ + 1 / ((φ k : ℝ) + 1)) atTop (nhds D₂) := by
      simpa using tendsto_const_nhds.add hinv_lim
    exact le_of_tendsto_of_tendsto' h1 h2 fun k => hQk_d2 (φ k)
  have hQlim_mi : mutualInfo Qlim ≤ R₁ + R₂ := by
    have hneg_cont : Continuous negPLogP := by
      have heq : negPLogP = fun x => Real.negMulLog (max x 0) / Real.log 2 := by
        funext x; unfold negPLogP log2 Real.negMulLog
        by_cases hx : x ≤ 0
        · rw [if_pos hx, max_eq_right hx]; simp
        · push_neg at hx; rw [if_neg (not_le.mpr hx), max_eq_left hx.le]; ring
      rw [heq]; exact (Real.continuous_negMulLog.comp (continuous_id.max continuous_const)).div_const _
    have hH1 : Tendsto (fun k => shannonEntropy (Qk (φ k)).fst) atTop (nhds (shannonEntropy Qlim.fst)) :=
      tendsto_sum_atTop _ (fun a k => negPLogP ((Qk (φ k)).fst.pmf a)) _ fun a _ =>
        hneg_cont.continuousAt.tendsto.comp (tendsto_sum_atTop _ (fun y k => (Qk (φ k)).pmf (a, y)) _ fun y _ => hv_coord (a, y))
    have hH2 : Tendsto (fun k => shannonEntropy (Qk (φ k)).snd) atTop (nhds (shannonEntropy Qlim.snd)) :=
      tendsto_sum_atTop _ (fun y k => negPLogP ((Qk (φ k)).snd.pmf y)) _ fun y _ =>
        hneg_cont.continuousAt.tendsto.comp (tendsto_sum_atTop _ (fun a k => (Qk (φ k)).pmf (a, y)) _ fun a _ => hv_coord (a, y))
    have hH12 : Tendsto (fun k => shannonEntropy (Qk (φ k))) atTop (nhds (shannonEntropy Qlim)) :=
      tendsto_sum_atTop _ (fun t k => negPLogP ((Qk (φ k)).pmf t)) _ fun t _ => hneg_cont.continuousAt.tendsto.comp (hv_coord t)
    have hmi_lim : Tendsto (fun k => mutualInfo (Qk (φ k))) atTop (nhds (mutualInfo Qlim)) :=
      (hH1.add hH2).sub hH12
    have hR_lim : Tendsto (fun k => R₁ + R₂ + 2 * (1 / ((φ k : ℝ) + 1))) atTop (nhds (R₁ + R₂)) := by
      simpa using tendsto_const_nhds.add (hinv_lim.const_mul 2)
    exact le_of_tendsto_of_tendsto' hmi_lim hR_lim fun k => hQk_mi (φ k)
  have hbdd : BddBelow { r : ℝ | ∃ Q : ProbDist (X₁ × (Xh₁ × Xh₂)),
      Q.fst = P₁ ∧ (∑ t, Q.pmf t * d₁.dist t.1 t.2.1) ≤ D₁ ∧
      (∑ t, Q.pmf t * d₂.dist (σ t.1) t.2.2) ≤ D₂ ∧ r = mutualInfo Q } :=
    ⟨0, by rintro r ⟨Q, -, -, -, rfl⟩; exact mutualInfo_nonneg Q⟩
  unfold jointSingleSourceRD
  exact le_trans (csInf_le hbdd ⟨Qlim, hQlim_f, hQlim_d1, hQlim_d2, rfl⟩) hQlim_mi
  intro hfeas hsum ε hε
  obtain ⟨Q, hQ, hd₁, hd₂, hrate⟩ := jointSingleSourceRD_attained P₁ σ d₁ d₂ D₁ D₂ hfeas
  obtain ⟨hc₁, hc₂⟩ := hcorners Q D₁ D₂ hQ hd₁ hd₂
  let I := mutualInfo Q
  let w := R₁ / (R₁ + R₂)
  have hI : I ≤ R₁ + R₂ := hrate.le.trans hsum
  have hRsum : 0 ≤ R₁ + R₂ := add_nonneg hR₁ hR₂
  have hw0 : 0 ≤ w := div_nonneg hR₁ hRsum
  have hw1 : w ≤ 1 := by
    rcases hRsum.eq_or_lt with h | h
    · simp [w, ← h]
    · exact (div_le_one h).mpr (by linarith)
  have hwprod : w * (R₁ + R₂) = R₁ := by
    rcases hRsum.eq_or_lt with h | h
    · have hzero : R₁ = 0 := by linarith
      simp [w, hzero]
    · exact div_mul_cancel₀ _ h.ne'
  have hsw₁ : w * I ≤ R₁ := by
    rw [← hwprod]
    exact mul_le_mul_of_nonneg_left hI hw0
  have hsw₂ : (1 - w) * I ≤ R₂ := by
    calc
      _ ≤ (1 - w) * (R₁ + R₂) := mul_le_mul_of_nonneg_left hI (sub_nonneg.mpr hw1)
      _ = R₂ := by rw [sub_mul, one_mul, hwprod]; ring
  refine ⟨2, fun i => if i = 0 then w else 1 - w, fun i => if i = 0 then I else 0,
    fun i => if i = 0 then 0 else I, fun _ => D₁, fun _ => D₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp <;> linarith
  · simp
  · intro i; fin_cases i <;> [simpa using hc₁; simpa using hc₂]
  · simp [Fin.sum_univ_two]; linarith
  · simp [Fin.sum_univ_two]; linarith
  · simp [Fin.sum_univ_two]; linarith
  · simp [Fin.sum_univ_two]; linarith

/-- Equality of the two regions and the single-source rate lower bound. -/
theorem no_degenerate_seed_bijective {X₁ X₂ Xh₁ Xh₂ : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype Xh₁] [Fintype Xh₂]
    (P₁ : ProbDist X₁) (σ : X₁ ≃ X₂)
    (d₁ : Distortion X₁ Xh₁) (d₂ : Distortion X₂ Xh₂)
    {R₁ R₂ D₁ D₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) :
    let P : ProbDist (X₁ × X₂) := P₁.map (fun x => (x, σ x))
    (IsBergerTungAchievable P d₁ d₂ R₁ R₂ D₁ D₂ ↔
     InBergerTungClosure P d₁ d₂ R₁ R₂ D₁ D₂) ∧
    (InBergerTungClosure P d₁ d₂ R₁ R₂ D₁ D₂ →
      jointSingleSourceRD P₁ σ d₁ d₂ D₁ D₂ ≤ R₁ + R₂) := by
  intro P
  have h := bijective_region_bounds P₁ σ d₁ d₂ (D₁ := D₁) (D₂ := D₂) hR₁ hR₂
  exact ⟨h.1, h.2.1⟩

/-- For a bijective source, the closed Berger–Tung region and operational region both equal
the rate half-plane of Proposition 1 on the feasible distortion domain. -/
theorem no_degenerate_seed_bijective_half_plane {X₁ X₂ Xh₁ Xh₂ : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype Xh₁] [Fintype Xh₂]
    (P₁ : ProbDist X₁) (σ : X₁ ≃ X₂) (d₁ : Distortion X₁ Xh₁) (d₂ : Distortion X₂ Xh₂)
    {R₁ R₂ D₁ D₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hfeas : ∃ Q : ProbDist (X₁ × (Xh₁ × Xh₂)), Q.fst = P₁ ∧
      (∑ t, Q.pmf t * d₁.dist t.1 t.2.1) ≤ D₁ ∧
      (∑ t, Q.pmf t * d₂.dist (σ t.1) t.2.2) ≤ D₂) :
    let P : ProbDist (X₁ × X₂) := P₁.map (fun x => (x, σ x))
    (InBergerTungClosure P d₁ d₂ R₁ R₂ D₁ D₂ ↔ jointSingleSourceRD P₁ σ d₁ d₂ D₁ D₂ ≤ R₁ + R₂) ∧
    (IsBergerTungAchievable P d₁ d₂ R₁ R₂ D₁ D₂ ↔ jointSingleSourceRD P₁ σ d₁ d₂ D₁ D₂ ≤ R₁ + R₂) := by
  intro P
  have hbase := bijective_region_bounds P₁ σ d₁ d₂ (D₁ := D₁) (D₂ := D₂) hR₁ hR₂
  have hclos : InBergerTungClosure P d₁ d₂ R₁ R₂ D₁ D₂ ↔ jointSingleSourceRD P₁ σ d₁ d₂ D₁ D₂ ≤ R₁ + R₂ :=
    ⟨hbase.2.1, hbase.2.2 hfeas⟩
  exact ⟨hclos, hbase.1.trans hclos⟩

set_option maxHeartbeats 800000 in
private theorem constant_snd_operational_tests {X₁ X₂ Xh₁ Xh₂ : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype Xh₁] [Fintype Xh₂]
    (P₁ : ProbDist X₁) (c₀ : X₂) (d₁ : Distortion X₁ Xh₁) (d₂ : Distortion X₂ Xh₂)
    {R₁ R₂ D₁ D₂ : ℝ} (hR₁ : 0 ≤ R₁) :
    let P : ProbDist (X₁ × X₂) := P₁.map (fun x => (x, c₀))
    IsBergerTungAchievable P d₁ d₂ R₁ R₂ D₁ D₂ →
    ∀ ε > 0, ∃ Q : ProbDist (X₁ × (Xh₁ × Xh₂)),
      Q.fst = P₁ ∧ (∑ t, Q.pmf t * d₁.dist t.1 t.2.1) ≤ D₁ + ε ∧
      (∑ t, Q.pmf t * d₂.dist c₀ t.2.2) ≤ D₂ + ε ∧ mutualInfo Q ≤ R₁ + ε := by
  classical
  intro P
  rintro ⟨_, _, hach⟩ ε hε
  obtain ⟨N, hN⟩ := hach ε hε
  set n := max N 1
  have hn : 0 < n := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨enc₁, enc₂, dec₁, dec₂, havg1, havg2⟩ := hN n (le_max_left _ _)
  let M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R₁ + ε))))
  have hM₁ : 0 < M₁ := lt_of_lt_of_le one_pos (le_max_left _ _)
  haveI : Nonempty (Fin M₁) := ⟨⟨0, hM₁⟩⟩
  let m2_const := enc₂ (fun _ => c₀)
  let Q : ProbDist (X₁ × (Xh₁ × Xh₂)) :=
    (ProbDist.uniform (α := Fin n) |>.prod (iidDist P₁ n)).map fun ix =>
      (ix.2 ix.1, (dec₁ (enc₁ ix.2, m2_const) ix.1, dec₂ (enc₁ ix.2, m2_const) ix.1))
  have hQf : Q.fst = P₁ := by
    refine probDist_ext fun a => ?_
    rw [← map_fst_eq_fst]; dsimp only [Q]; rw [map_comp_eq]
    classical unfold ProbDist.map ProbDist.prod ProbDist.uniform; dsimp only
    rw [Fintype.sum_prod_type]
    have hcoord : ∀ i : Fin n, ∑ x : Fin n → X₁, (if x i = a then (1 / (n : ℝ)) * (iidDist P₁ n).pmf x else 0) =
        (1 / (n : ℝ)) * P₁.pmf a := by
      intro i
      have h1 : ∀ x : Fin n → X₁, (if x i = a then (1 / (n : ℝ)) * (iidDist P₁ n).pmf x else 0) =
          (1 / (n : ℝ)) * ((iidDist P₁ n).pmf x * (if x i = a then 1 else 0)) := fun x => by split_ifs <;> ring
      simp_rw [h1, ← Finset.mul_sum, iidDist_sum_coord P₁ (fun b => if b = a then (1 : ℝ) else 0)]; simp
    simp only [Function.comp_apply, Fintype.card_fin]
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have hPn_eq : ∀ f : (Fin n → X₁) → ℝ,
      ∑ x : Fin n → X₁, (iidDist P₁ n).pmf x * f x =
      ∑ z : Fin n → X₁ × X₂, (∏ i : Fin n, P.pmf (z i)) * f (fun j => (z j).1) := by
    intro f
    have hP_pmf : ∀ a b, P.pmf (a, b) = if c₀ = b then P₁.pmf a else 0 := by
      intro a b; classical dsimp only [P]; unfold ProbDist.map; dsimp only
      rw [Finset.sum_eq_single a]
      · simp [Prod.mk.injEq]
      · intro a' _ ha'; simp [Prod.mk.injEq, ha']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsplit : ∑ z : Fin n → X₁ × X₂, (∏ i : Fin n, P.pmf (z i)) * f (fun j => (z j).1) =
        ∑ x : Fin n → X₁, ∑ y : Fin n → X₂, (∏ i : Fin n, P.pmf (x i, y i)) * f x := by
      let e : (Fin n → X₁ × X₂) ≃ ((Fin n → X₁) × (Fin n → X₂)) :=
        ⟨fun z => (fun i => (z i).1, fun i => (z i).2), fun p i => (p.1 i, p.2 i),
         fun _ => rfl, fun ⟨_, _⟩ => rfl⟩
      refine (Fintype.sum_equiv e _ (fun p => (∏ i : Fin n, P.pmf (p.1 i, p.2 i)) * f p.1) (fun _ => rfl)).trans ?_
      exact Fintype.sum_prod_type _
    rw [hsplit]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (fun _ => c₀)]
    · simp [hP_pmf, iidDist]
    · intro y _ hy
      have hex : ∃ i, c₀ ≠ y i := by by_contra hall; push_neg at hall; exact hy (funext fun i => (hall i).symm)
      obtain ⟨i, hi⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hP_pmf, hi]), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hd1 : ∑ t, Q.pmf t * d₁.dist t.1 t.2.1 ≤ D₁ + ε := by
    dsimp only [Q]; rw [← sum_pmf_mul_comp, Fintype.sum_prod_type_right]
    have h1 : (∑ x : Fin n → X₁, ∑ i : Fin n, (ProbDist.uniform (α := Fin n) |>.prod (iidDist P₁ n)).pmf (i, x) *
        d₁.dist (x i) (dec₁ (enc₁ x, m2_const) i)) =
        ∑ x : Fin n → X₁, (iidDist P₁ n).pmf x * ((1 / (n : ℝ)) * ∑ i : Fin n, d₁.dist (x i) (dec₁ (enc₁ x, m2_const) i)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [ProbDist.prod, ProbDist.uniform, Fintype.card_fin, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, hPn_eq]
    have hcongr : ∑ z : Fin n → X₁ × X₂, (∏ i : Fin n, P.pmf (z i)) *
          ((1 / (n : ℝ)) * ∑ i : Fin n, d₁.dist (z i).1 (dec₁ (enc₁ (fun j => (z j).1), m2_const) i)) =
        ∑ z : Fin n → X₁ × X₂, (∏ i : Fin n, P.pmf (z i)) *
          ((1 / (n : ℝ)) * ∑ i : Fin n, d₁.dist (z i).1 (dec₁ (enc₁ (fun j => (z j).1), enc₂ (fun j => (z j).2)) i)) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hgood : ∀ j : Fin n, c₀ = (z j).2
      · have heq : (fun _ : Fin n => c₀) = (fun j => (z j).2) := funext hgood
        dsimp only [m2_const]; rw [heq]
      · push_neg at hgood; obtain ⟨j, hj⟩ := hgood
        have hP0 : P.pmf (z j) = 0 := by
          classical dsimp only [P]; unfold ProbDist.map; dsimp only
          refine Finset.sum_eq_zero fun a _ => ?_
          split_ifs with h
          · exfalso; exact hj (by have := congrArg Prod.snd h; simp_all)
          · rfl
        rw [Finset.prod_eq_zero (Finset.mem_univ j) hP0, zero_mul, zero_mul]
    rw [hcongr]; exact havg1
  have hd2 : ∑ t, Q.pmf t * d₂.dist c₀ t.2.2 ≤ D₂ + ε := by
    dsimp only [Q]; rw [← sum_pmf_mul_comp, Fintype.sum_prod_type_right]
    have h1 : (∑ x : Fin n → X₁, ∑ i : Fin n, (ProbDist.uniform (α := Fin n) |>.prod (iidDist P₁ n)).pmf (i, x) *
        d₂.dist c₀ (dec₂ (enc₁ x, m2_const) i)) =
        ∑ x : Fin n → X₁, (iidDist P₁ n).pmf x * ((1 / (n : ℝ)) * ∑ i : Fin n, d₂.dist c₀ (dec₂ (enc₁ x, m2_const) i)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [ProbDist.prod, ProbDist.uniform, Fintype.card_fin, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, hPn_eq]
    have hcongr : ∑ z : Fin n → X₁ × X₂, (∏ i : Fin n, P.pmf (z i)) *
          ((1 / (n : ℝ)) * ∑ i : Fin n, d₂.dist c₀ (dec₂ (enc₁ (fun j => (z j).1), m2_const) i)) =
        ∑ z : Fin n → X₁ × X₂, (∏ i : Fin n, P.pmf (z i)) *
          ((1 / (n : ℝ)) * ∑ i : Fin n, d₂.dist (z i).2 (dec₂ (enc₁ (fun j => (z j).1), enc₂ (fun j => (z j).2)) i)) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hgood : ∀ j : Fin n, c₀ = (z j).2
      · have heq : (fun _ : Fin n => c₀) = (fun j => (z j).2) := funext hgood
        dsimp only [m2_const]; rw [heq]
        congr 2; refine Finset.sum_congr rfl fun i _ => by rw [hgood i]
      · push_neg at hgood; obtain ⟨j, hj⟩ := hgood
        have hP0 : P.pmf (z j) = 0 := by
          classical dsimp only [P]; unfold ProbDist.map; dsimp only
          refine Finset.sum_eq_zero fun a _ => ?_
          split_ifs with h
          · exfalso; exact hj (by have := congrArg Prod.snd h; simp_all)
          · rfl
        rw [Finset.prod_eq_zero (Finset.mem_univ j) hP0, zero_mul, zero_mul]
    rw [hcongr]; exact havg2
  have hmi_le : mutualInfo Q ≤ R₁ + ε := by
    let Qn : ProbDist ((Fin n → X₁) × Fin M₁) := (iidDist P₁ n).map fun x => (x, enc₁ x)
    let Qim : ProbDist (X₁ × (Fin n × Fin M₁)) :=
      (ProbDist.uniform (α := Fin n) |>.prod Qn).map fun t => (t.2.1 t.1, (t.1, t.2.2))
    have heq : Q = Qim.map (Prod.map id (fun im => (dec₁ (im.2, m2_const) im.1, dec₂ (im.2, m2_const) im.1))) := by
      dsimp only [Q, Qim, Qn]
      have hprod_map : (ProbDist.uniform (α := Fin n) |>.prod ((iidDist P₁ n).map fun x => (x, enc₁ x))) =
          (ProbDist.uniform (α := Fin n) |>.prod (iidDist P₁ n)).map (Prod.map id fun x => (x, enc₁ x)) := by
        classical refine probDist_ext fun ⟨i, xm⟩ => ?_
        unfold ProbDist.prod ProbDist.map; dsimp only
        rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
        · simp only [Prod.map, id_eq, Prod.mk.injEq, true_and, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
        · intro j _ hj; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.map, id_eq, Prod.mk.injEq, hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hprod_map, map_comp_eq, map_comp_eq]; rfl
    have hQ_dp : mutualInfo Q ≤ mutualInfo Qim := by rw [heq]; exact mutualInfo_map_right_le Qim _
    have hQim_fst : Qim.fst = P₁ := by
      have : Qim.fst = Q.fst := by rw [← map_fst_eq_fst, ← map_fst_eq_fst, heq, map_comp_eq Qim]; rfl
      rw [this, hQf]
    have hQim_le : mutualInfo Qim ≤ mutualInfo Qn / (n : ℝ) := by
      have h1 : mutualInfo Qim = shannonEntropy P₁ - condEntropy Qim := by
        unfold mutualInfo condEntropy; rw [hQim_fst]; ring
      have h2 : mutualInfo Qn = (n : ℝ) * shannonEntropy P₁ - condEntropy Qn := by
        have hQnf : Qn.fst = iidDist P₁ n := by
          dsimp only [Qn]; rw [← map_fst_eq_fst, map_comp_eq (iidDist P₁ n)]
          exact probDist_ext fun x => by
              classical unfold ProbDist.map; dsimp only
              rw [Finset.sum_eq_single x]
              · simp
              · intro y _ hy; simp [hy]
              · intro h; exact absurd (Finset.mem_univ _) h
        unfold mutualInfo condEntropy; rw [hQnf, shannonEntropy_iidDist]; ring
      have hce_avg := condEntropy_timeIndex_eq_avg hn Qn
      have hce_sub := condEntropy_vec_le_sum n Qn
      rw [h1, h2]
      have hdiv : ((n : ℝ) * shannonEntropy P₁ - condEntropy Qn) / (n : ℝ) =
          shannonEntropy P₁ - condEntropy Qn / (n : ℝ) := by field_simp [hn_pos.ne']
      rw [hdiv]
      have : condEntropy Qn / (n : ℝ) ≤ condEntropy Qim := by
        dsimp only [Qim]; rw [hce_avg, one_div, inv_mul_eq_div]
        exact div_le_div_of_nonneg_right hce_sub hn_pos.le
      linarith
    have hQn_le : mutualInfo Qn / (n : ℝ) ≤ R₁ + ε := by
      have h1 : mutualInfo Qn ≤ shannonEntropy Qn.snd := mutualInfo_le_entropy_snd Qn
      have h2 : shannonEntropy Qn.snd ≤ log2 (M₁ : ℝ) := by
        simpa [Fintype.card_fin] using shannonEntropy_le_log2_card Qn.snd
      have hle := InfoTheory.Known.Certificates.MultiterminalSourceCoding.natMaxFloor_rpow_le
        (n := n) (r := R₁ + ε) (by linarith)
      have hpos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM₁
      have h3 : log2 (M₁ : ℝ) ≤ (n : ℝ) * (R₁ + ε) := by
        unfold log2; rw [div_le_iff₀ (Real.log_pos one_lt_two)]
        calc Real.log (M₁ : ℝ) ≤ Real.log ((2 : ℝ) ^ ((n : ℝ) * (R₁ + ε))) := Real.log_le_log hpos hle
          _ = (n : ℝ) * (R₁ + ε) * Real.log 2 := Real.log_rpow (by norm_num) _
      rw [div_le_iff₀ hn_pos]; linarith
    linarith
  exact ⟨Q, hQf, hd1, hd2, hmi_le⟩

set_option maxHeartbeats 500000 in
private theorem constant_snd_inner_corner {X₁ X₂ Xh₁ Xh₂ : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype Xh₁] [Fintype Xh₂]
    (P₁ : ProbDist X₁) (c₀ : X₂) (d₁ : Distortion X₁ Xh₁) (d₂ : Distortion X₂ Xh₂)
    {R₁ R₂ D₁ D₂ : ℝ} (hR₂ : 0 ≤ R₂)
    (Q : ProbDist (X₁ × (Xh₁ × Xh₂))) (hQf : Q.fst = P₁)
    (hd1 : (∑ t, Q.pmf t * d₁.dist t.1 t.2.1) ≤ D₁)
    (hd2 : (∑ t, Q.pmf t * d₂.dist c₀ t.2.2) ≤ D₂) (hmi_le : mutualInfo Q ≤ R₁) :
    let P : ProbDist (X₁ × X₂) := P₁.map (fun x => (x, c₀))
    (R₁, R₂) ∈ bergerTungInnerBound P d₁ d₂ D₁ D₂ := by
  intro P
  have hR₁ : 0 ≤ R₁ := (mutualInfo_nonneg Q).trans hmi_le
  set e := Fintype.equivFin (Xh₁ × Xh₂)
  let Q1 : ProbDist (X₁ × X₂ × Fin (Fintype.card (Xh₁ × Xh₂)) × Fin 1) :=
    Q.map (fun t => (t.1, c₀, e t.2, 0))
  have hQ1_marg : Q1.map (fun t => (t.1, t.2.1)) = P := by
    dsimp only [Q1, P]; rw [map_comp_eq Q, ← hQf, ← map_fst_eq_fst, map_comp_eq Q]; rfl
  have hQ1_mk1 : condMutualInfo (Q1.map (fun t => (t.2.2.1, (t.2.1, t.2.2.2), t.1))) = 0 := by
    dsimp only [Q1]; rw [map_comp_eq]
    exact InfoTheory.Known.Certificates.MultiterminalSourceCoding.condMutualInfo_map_const_snd
      Q (c₀, (0 : Fin 1)) (fun t => e t.2) (fun t => t.1)
  have hQ1_mk2 : condMutualInfo (Q1.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) = 0 := by
    dsimp only [Q1]; rw [map_comp_eq]
    exact InfoTheory.Known.Certificates.MultiterminalSourceCoding.condMutualInfo_map_const_fst
      Q (0 : Fin 1) _ _
  have hQ1_d1 : ∑ t, Q1.pmf t * d₁.dist t.1 (e.symm t.2.2.1).1 ≤ D₁ := by
    dsimp only [Q1]; rw [← sum_pmf_mul_comp]; simpa using hd1
  have hQ1_d2 : ∑ t, Q1.pmf t * d₂.dist t.2.1 (e.symm t.2.2.1).2 ≤ D₂ := by
    dsimp only [Q1]; rw [← sum_pmf_mul_comp]; simpa using hd2
  have hQ1_mi : mutualInfo (Q1.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))) = mutualInfo Q := by
    dsimp only [Q1]; rw [map_comp_eq]
    let f1 : X₁ → X₁ × X₂ := fun x => (x, c₀)
    let f2 : Xh₁ × Xh₂ → Fin (Fintype.card (Xh₁ × Xh₂)) × Fin 1 := fun y => (e y, 0)
    have hf1 : Function.Injective f1 := fun a b h => (Prod.mk.inj h).1
    have hf2 : Function.Injective f2 := fun a b h => e.injective (Prod.mk.inj h).1
    rw [show (fun t : X₁ × X₂ × Fin (Fintype.card (Xh₁ × Xh₂)) × Fin 1 => ((t.1, t.2.1), (t.2.2.1, t.2.2.2))) ∘
        (fun t : X₁ × (Xh₁ × Xh₂) => (t.1, c₀, e t.2, (0 : Fin 1))) = Prod.map f1 f2 from rfl]
    unfold mutualInfo; rw [shannonEntropy_map_of_injective _ (hf1.prodMap hf2) Q]
    have hf : (Q.map (Prod.map f1 f2)).fst = Q.fst.map f1 := by
      rw [← map_fst_eq_fst, ← map_fst_eq_fst, map_comp_eq Q, map_comp_eq Q]; rfl
    have hs : (Q.map (Prod.map f1 f2)).snd = Q.snd.map f2 := by
      rw [← map_snd_eq_snd, ← map_snd_eq_snd, map_comp_eq Q, map_comp_eq Q]; rfl
    rw [hf, hs, shannonEntropy_map_of_injective _ hf1, shannonEntropy_map_of_injective _ hf2]
  have hQ1_r2 : condMutualInfo (Q1.map (fun t => (t.2.1, t.2.2.2, t.2.2.1))) = 0 := by
    dsimp only [Q1]; rw [map_comp_eq]
    exact InfoTheory.Known.Certificates.MultiterminalSourceCoding.condMutualInfo_map_const_snd
      Q (0 : Fin 1) _ _
  have hQ1_r1 : condMutualInfo (Q1.map (fun t => (t.1, t.2.2.1, t.2.2.2))) = mutualInfo Q := by
    dsimp only [Q1]; rw [map_comp_eq]
    unfold condMutualInfo mutualInfo; dsimp only; simp only [map_comp_eq]
    have i1 : Function.Injective (fun x : X₁ => (x, (0 : Fin 1))) := fun a b h => (Prod.mk.inj h).1
    have i2 : Function.Injective (fun y : Xh₁ × Xh₂ => (e y, (0 : Fin 1))) := fun a b h => e.injective (Prod.mk.inj h).1
    have i3 : Function.Injective (fun t : X₁ × (Xh₁ × Xh₂) => (t.1, e t.2, (0 : Fin 1))) := fun a b h => by
      simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (e.injective h.2.1)
    have e1 : Q.map (fun t => (t.1, (0 : Fin 1))) = Q.fst.map (fun x => (x, (0 : Fin 1))) := by
      rw [← map_fst_eq_fst, map_comp_eq Q]; rfl
    have e2 : Q.map (fun t => (e t.2, (0 : Fin 1))) = Q.snd.map (fun y => (e y, (0 : Fin 1))) := by
      rw [← map_snd_eq_snd, map_comp_eq Q]; rfl
    change shannonEntropy (Q.map (fun t => (t.1, (0 : Fin 1)))) + shannonEntropy (Q.map (fun t => (e t.2, (0 : Fin 1)))) -
        shannonEntropy (Q.map (fun t => (t.1, e t.2, (0 : Fin 1)))) - shannonEntropy (Q.map (fun _ => (0 : Fin 1))) =
      shannonEntropy Q.fst + shannonEntropy Q.snd - shannonEntropy Q
    rw [e1, e2, shannonEntropy_map_of_injective _ i1, shannonEntropy_map_of_injective _ i2,
        shannonEntropy_map_of_injective _ i3, shannonEntropy_map_const]; ring
  exact ⟨hR₁, hR₂, _, 1, Q1, fun u => (e.symm u.1).1, fun u => (e.symm u.1).2,
    hQ1_marg, hQ1_mk1, hQ1_mk2, hQ1_d1, hQ1_d2, by linarith, by linarith, by linarith⟩

/-- **Proposition 1 (Constant-coordinate case)**: If `X₂` is constant (`P = P₁.map (x ↦ (x, c₀))`),
    then `IsBergerTungAchievable ↔ InBergerTungClosure`. -/
theorem no_degenerate_seed_const_snd {X₁ X₂ Xh₁ Xh₂ : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype Xh₁] [Fintype Xh₂]
    (P₁ : ProbDist X₁) (c₀ : X₂)
    (d₁ : Distortion X₁ Xh₁) (d₂ : Distortion X₂ Xh₂)
    {R₁ R₂ D₁ D₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) :
    let P : ProbDist (X₁ × X₂) := P₁.map (fun x => (x, c₀))
    IsBergerTungAchievable P d₁ d₂ R₁ R₂ D₁ D₂ ↔
    InBergerTungClosure P d₁ d₂ R₁ R₂ D₁ D₂ := by
  classical
  intro P
  refine ⟨?_, bergerTung_inner_closure_achievability P d₁ d₂ hR₁ hR₂⟩
  intro hach ε hε
  obtain ⟨Q, hQ, hd₁, hd₂, hmi⟩ := constant_snd_operational_tests P₁ c₀ d₁ d₂ hR₁ hach ε hε
  have hmem := constant_snd_inner_corner P₁ c₀ d₁ d₂ hR₂ Q hQ hd₁ hd₂ hmi
  exact ⟨1, fun _ => 1, fun _ => R₁ + ε, fun _ => R₂, fun _ => D₁ + ε, fun _ => D₂ + ε,
    fun _ => zero_le_one, by simp, fun _ => hmem, by simp, by simp; linarith, by simp, by simp⟩

/-- When the second source is constant, both regions require exactly the point-to-point
rate for the first source on the feasible distortion domain. -/
theorem no_degenerate_seed_const_snd_rate_region {X₁ X₂ Xh₁ Xh₂ : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype Xh₁] [Fintype Xh₂]
    (P₁ : ProbDist X₁) (c₀ : X₂) (d₁ : Distortion X₁ Xh₁) (d₂ : Distortion X₂ Xh₂)
    {R₁ R₂ D₁ D₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hfeas : ∃ T : ProbDist (X₁ × Xh₁), T.fst = P₁ ∧ expectedDist T d₁ ≤ D₁)
    (hconst : ∃ y : Xh₂, d₂.dist c₀ y ≤ D₂) :
    let P : ProbDist (X₁ × X₂) := P₁.map (fun x => (x, c₀))
    (InBergerTungClosure P d₁ d₂ R₁ R₂ D₁ D₂ ↔ rateDistortion P₁ d₁ D₁ ≤ R₁) ∧
    (IsBergerTungAchievable P d₁ d₂ R₁ R₂ D₁ D₂ ↔ rateDistortion P₁ d₁ D₁ ≤ R₁) := by
  intro P
  have hbase := no_degenerate_seed_const_snd P₁ c₀ d₁ d₂ (D₁ := D₁) (D₂ := D₂) hR₁ hR₂
  have hclos : InBergerTungClosure P d₁ d₂ R₁ R₂ D₁ D₂ ↔ rateDistortion P₁ d₁ D₁ ≤ R₁ := by
    constructor
    · intro h
      have hach := hbase.mpr h
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨δ, hδ, hcont⟩ := rateDistortion_rightContinuous P₁ d₁ hfeas (ε / 2) (half_pos hε)
      let t := min δ (ε / 2)
      have ht : 0 < t := lt_min hδ (half_pos hε)
      obtain ⟨Q, hQ, hd₁, _, hmi⟩ := constant_snd_operational_tests P₁ c₀ d₁ d₂ hR₁ hach t ht
      let T : ProbDist (X₁ × Xh₁) := Q.map (fun z => (z.1, z.2.1))
      have hTf : T.fst = P₁ := by
        dsimp only [T]; rw [← map_fst_eq_fst, map_comp_eq]
        change Q.map Prod.fst = P₁
        rw [map_fst_eq_fst]; exact hQ
      have hTd : expectedDist T d₁ ≤ D₁ + t := by
        unfold expectedDist T
        rw [← sum_pmf_mul_comp]
        exact hd₁
      have hTb := rateDistortion_le_mutualInfo hTf hTd
      have hTi : mutualInfo T ≤ mutualInfo Q := mutualInfo_map_right_le Q Prod.fst
      have hanti : rateDistortion P₁ d₁ (D₁ + δ) ≤ rateDistortion P₁ d₁ (D₁ + t) :=
        rateDistortion_antitone ⟨T, hTf, hTd⟩ (add_le_add le_rfl (min_le_left δ (ε / 2)))
      linarith [min_le_right δ (ε / 2)]
    · intro h ε hε
      let S : Set ℝ := {r | ∃ T : ProbDist (X₁ × Xh₁), T.fst = P₁ ∧
        expectedDist T d₁ ≤ D₁ ∧ r = mutualInfo T}
      have hne : S.Nonempty := by
        obtain ⟨T, hTf, hTd⟩ := hfeas
        exact ⟨mutualInfo T, T, hTf, hTd, rfl⟩
      have hlt : sInf S < R₁ + ε := by
        change rateDistortion P₁ d₁ D₁ < R₁ + ε
        linarith
      obtain ⟨_, ⟨T, hTf, hTd, rfl⟩, hTmi⟩ := exists_lt_of_csInf_lt hne hlt
      obtain ⟨y, hy⟩ := hconst
      let Q : ProbDist (X₁ × (Xh₁ × Xh₂)) := T.map (fun t => (t.1, (t.2, y)))
      have hQf : Q.fst = P₁ := by
        dsimp only [Q]; rw [← map_fst_eq_fst, map_comp_eq]
        change T.map Prod.fst = P₁
        rw [map_fst_eq_fst]; exact hTf
      have hQd₁ : (∑ t, Q.pmf t * d₁.dist t.1 t.2.1) ≤ D₁ + ε := by
        dsimp only [Q]; rw [← sum_pmf_mul_comp]
        exact hTd.trans (le_add_of_nonneg_right hε.le)
      have hQd₂ : (∑ t, Q.pmf t * d₂.dist c₀ t.2.2) ≤ D₂ + ε := by
        dsimp only [Q]; rw [← sum_pmf_mul_comp]
        change (∑ t, T.pmf t * d₂.dist c₀ y) ≤ D₂ + ε
        rw [← Finset.sum_mul, T.sum_one, one_mul]
        exact hy.trans (le_add_of_nonneg_right hε.le)
      have hQi : mutualInfo Q ≤ mutualInfo T := mutualInfo_map_right_le T (fun z => (z, y))
      have hmem := constant_snd_inner_corner P₁ c₀ d₁ d₂ hR₂ Q hQf hQd₁ hQd₂
        (hQi.trans hTmi.le)
      exact ⟨1, fun _ => 1, fun _ => R₁ + ε, fun _ => R₂, fun _ => D₁ + ε, fun _ => D₂ + ε,
        fun _ => zero_le_one, by simp, fun _ => hmem, by simp, by simp; linarith, by simp, by simp⟩
  exact ⟨hclos, hbase.trans hclos⟩

private theorem source_map_swap_twice {X₁ X₂ : Type*} [Fintype X₁] [Fintype X₂]
    (P : ProbDist (X₁ × X₂)) : (P.map Prod.swap).map Prod.swap = P := by
  rw [map_comp_eq, Prod.swap_swap_eq]
  exact InfoTheory.Known.Certificates.MultiterminalSourceCoding.map_id_eq P

private theorem berger_tung_achievable_swap {X₁ X₂ Xh₁ Xh₂ : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype Xh₁] [Fintype Xh₂]
    {P : ProbDist (X₁ × X₂)} {d₁ : Distortion X₁ Xh₁} {d₂ : Distortion X₂ Xh₂}
    {R₁ R₂ D₁ D₂ : ℝ} (h : IsBergerTungAchievable P d₁ d₂ R₁ R₂ D₁ D₂) :
    IsBergerTungAchievable (P.map Prod.swap) d₂ d₁ R₂ R₁ D₂ D₁ := by
  classical
  obtain ⟨hR₁, hR₂, hach⟩ := h
  refine ⟨hR₂, hR₁, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hach ε hε
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨enc₁, enc₂, dec₁, dec₂, hd₁, hd₂⟩ := hN n hn
  let e : (Fin n → X₂ × X₁) ≃ (Fin n → X₁ × X₂) :=
    { toFun := fun z i => (z i).swap
      invFun := fun z i => (z i).swap
      left_inv := fun z => by funext i; simp
      right_inv := fun z => by funext i; simp }
  have hpmf (xy : X₁ × X₂) : (P.map Prod.swap).pmf xy.swap = P.pmf xy := by
    unfold ProbDist.map
    have hinj : Function.Injective (Prod.swap : X₁ × X₂ → X₂ × X₁) := (Equiv.prodComm _ _).injective
    simp only [hinj.eq_iff]
    simp
  have hsum (F : (Fin n → X₁ × X₂) → ℝ) :
      (∑ z : Fin n → X₂ × X₁, (∏ i : Fin n, (P.map Prod.swap).pmf (z i)) * F (e z)) =
      ∑ z : Fin n → X₁ × X₂, (∏ i : Fin n, P.pmf (z i)) * F z := by
    apply Fintype.sum_equiv e
    intro z
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simpa [e] using hpmf ((z i).swap)
  refine ⟨enc₂, enc₁, fun u => dec₂ u.swap, fun u => dec₁ u.swap, ?_, ?_⟩
  · exact (hsum (fun z => (1 / (n : ℝ)) * ∑ i : Fin n,
      d₂.dist (z i).2 (dec₂ (enc₁ (fun j => (z j).1), enc₂ (fun j => (z j).2)) i))).le.trans hd₂
  · exact (hsum (fun z => (1 / (n : ℝ)) * ∑ i : Fin n,
      d₁.dist (z i).1 (dec₁ (enc₁ (fun j => (z j).1), enc₂ (fun j => (z j).2)) i))).le.trans hd₁

private theorem berger_tung_inner_swap {X₁ X₂ Xh₁ Xh₂ : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype Xh₁] [Fintype Xh₂]
    {P : ProbDist (X₁ × X₂)} {d₁ : Distortion X₁ Xh₁} {d₂ : Distortion X₂ Xh₂}
    {R₁ R₂ D₁ D₂ : ℝ} (h : (R₁, R₂) ∈ bergerTungInnerBound P d₁ d₂ D₁ D₂) :
    (R₂, R₁) ∈ bergerTungInnerBound (P.map Prod.swap) d₂ d₁ D₂ D₁ := by
  obtain ⟨hR₁, hR₂, m₁, m₂, Q, g₁, g₂, hm, hm₁, hm₂, hd₁, hd₂, hr₁, hr₂, hs⟩ := h
  let Q' : ProbDist (X₂ × X₁ × Fin m₂ × Fin m₁) := Q.map (fun t => (t.2.1, t.1, t.2.2.2, t.2.2.1))
  refine ⟨hR₂, hR₁, m₂, m₁, Q', fun u => g₂ u.swap, fun u => g₁ u.swap, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [Q']; rw [← hm, map_comp_eq, map_comp_eq]; rfl
  · dsimp only [Q']; rw [map_comp_eq]; exact hm₂
  · dsimp only [Q']; rw [map_comp_eq]; exact hm₁
  · dsimp only [Q']; rw [← sum_pmf_mul_comp]; exact hd₂
  · dsimp only [Q']; rw [← sum_pmf_mul_comp]; exact hd₁
  · dsimp only [Q']; rw [map_comp_eq]; exact hr₂
  · dsimp only [Q']; rw [map_comp_eq]; exact hr₁
  · let J := Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))
    let e₁ : X₁ × X₂ ≃ X₂ × X₁ := Equiv.prodComm _ _
    let e₂ : Fin m₁ × Fin m₂ ≃ Fin m₂ × Fin m₁ := Equiv.prodComm _ _
    have hJ : Q'.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2))) = J.map (e₁.prodCongr e₂) := by
      dsimp only [Q', J]; rw [map_comp_eq, map_comp_eq]; rfl
    have hfst : (J.map (e₁.prodCongr e₂)).fst = J.fst.map e₁ := by
      simp only [← map_fst_eq_fst, map_comp_eq] <;> rfl
    have hsnd : (J.map (e₁.prodCongr e₂)).snd = J.snd.map e₂ := by
      simp only [← map_snd_eq_snd, map_comp_eq] <;> rfl
    have hI : mutualInfo (J.map (e₁.prodCongr e₂)) = mutualInfo J := by
      unfold mutualInfo
      rw [hfst, hsnd, shannonEntropy_map_equiv e₁, shannonEntropy_map_equiv e₂,
        shannonEntropy_map_equiv (e₁.prodCongr e₂)]
    rw [hJ, hI]
    simpa only [add_comm] using hs

private theorem berger_tung_closure_swap {X₁ X₂ Xh₁ Xh₂ : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype Xh₁] [Fintype Xh₂]
    {P : ProbDist (X₁ × X₂)} {d₁ : Distortion X₁ Xh₁} {d₂ : Distortion X₂ Xh₂}
    {R₁ R₂ D₁ D₂ : ℝ} (h : InBergerTungClosure P d₁ d₂ R₁ R₂ D₁ D₂) :
    InBergerTungClosure (P.map Prod.swap) d₂ d₁ R₂ R₁ D₂ D₁ := by
  intro ε hε
  obtain ⟨m, w, r₁, r₂, δ₁, δ₂, hw, hsum, hin, hr₁, hr₂, hd₁, hd₂⟩ := h ε hε
  exact ⟨m, w, r₂, r₁, δ₂, δ₁, hw, hsum, fun i => berger_tung_inner_swap (hin i), hr₂, hr₁, hd₂, hd₁⟩

/-- The other constant-coordinate case of Proposition 1, obtained by exchanging the sources. -/
theorem no_degenerate_seed_const_fst_rate_region {X₁ X₂ Xh₁ Xh₂ : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype Xh₁] [Fintype Xh₂]
    (c₀ : X₁) (P₂ : ProbDist X₂) (d₁ : Distortion X₁ Xh₁) (d₂ : Distortion X₂ Xh₂)
    {R₁ R₂ D₁ D₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hconst : ∃ y : Xh₁, d₁.dist c₀ y ≤ D₁)
    (hfeas : ∃ T : ProbDist (X₂ × Xh₂), T.fst = P₂ ∧ expectedDist T d₂ ≤ D₂) :
    let P : ProbDist (X₁ × X₂) := P₂.map (fun x => (c₀, x))
    (InBergerTungClosure P d₁ d₂ R₁ R₂ D₁ D₂ ↔ rateDistortion P₂ d₂ D₂ ≤ R₂) ∧
    (IsBergerTungAchievable P d₁ d₂ R₁ R₂ D₁ D₂ ↔ rateDistortion P₂ d₂ D₂ ≤ R₂) := by
  intro P
  have hP : P.map Prod.swap = P₂.map (fun x => (x, c₀)) := by
    dsimp only [P]; rw [map_comp_eq]; rfl
  have h₀ := no_degenerate_seed_const_snd_rate_region P₂ c₀ d₂ d₁ hR₂ hR₁ hfeas hconst
  rw [← hP] at h₀
  have hc : InBergerTungClosure P d₁ d₂ R₁ R₂ D₁ D₂ ↔
      InBergerTungClosure (P.map Prod.swap) d₂ d₁ R₂ R₁ D₂ D₁ :=
    ⟨berger_tung_closure_swap, fun h => by
      simpa only [source_map_swap_twice] using berger_tung_closure_swap h⟩
  have hs : IsBergerTungAchievable P d₁ d₂ R₁ R₂ D₁ D₂ ↔
      IsBergerTungAchievable (P.map Prod.swap) d₂ d₁ R₂ R₁ D₂ D₁ :=
    ⟨berger_tung_achievable_swap, fun h => by
      simpa only [source_map_swap_twice] using berger_tung_achievable_swap h⟩
  exact ⟨hc.trans h₀.1, hs.trans h₀.2⟩

/-- **Proposition 1 (Binary classification on `{0, 1}²`)**: Every binary pair source `P` on
    `Bool × Bool` that either has a nontrivial Gács–Körner common component (non-constant `f, g : Bool → Bool`
    agreeing on the support of `P`) or has one coordinate a deterministic function of the other on the
    support of `P` is either supported on the graph of a bijection `σ : Bool ≃ Bool` or has a constant
    coordinate (so `IsBergerTungAchievable ↔ InBergerTungClosure` by the two theorems above). -/
theorem binary_degenerate_classification (P : ProbDist (Bool × Bool))
    (hdeg : (∃ f g : Bool → Bool, (∃ x₁ x₂, f x₁ ≠ f x₂) ∧ (∃ y₁ y₂, g y₁ ≠ g y₂) ∧
              ∀ x y, 0 < P.pmf (x, y) → f x = g y) ∨
            (∃ h : Bool → Bool, ∀ x y, 0 < P.pmf (x, y) → y = h x) ∨
            (∃ h : Bool → Bool, ∀ x y, 0 < P.pmf (x, y) → x = h y)) :
    (∃ σ : Bool ≃ Bool, P = P.fst.map (fun x => (x, σ x))) ∨
    (∃ c₀ : Bool, P = P.fst.map (fun x => (x, c₀))) ∨
    (∃ c₀ : Bool, P = P.snd.map (fun y => (c₀, y))) := by
  have hsupp_graph : ∀ (h : Bool → Bool), (∀ x y, 0 < P.pmf (x, y) → y = h x) →
      P = P.fst.map (fun x => (x, h x)) := by
    intro h hh
    refine probDist_ext fun ⟨x, y⟩ => ?_
    classical unfold ProbDist.map ProbDist.fst; dsimp only
    rw [Finset.sum_eq_single x]
    · by_cases hy : h x = y
      · rw [if_pos (show (x, h x) = (x, y) from Prod.ext rfl hy)]
        rw [Finset.sum_eq_single y]
        · intro b _ hb
          by_contra hne
          have hpos : 0 < P.pmf (x, b) := lt_of_le_of_ne (P.nonneg _) (Ne.symm hne)
          exact hb (hh x b hpos |>.trans hy)
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg (fun heq => hy (congrArg Prod.snd heq))]
        by_contra hne
        have hpos : 0 < P.pmf (x, y) := lt_of_le_of_ne (P.nonneg _) (Ne.symm hne)
        exact hy (hh x y hpos).symm
    · intro x' _ hx'; simp [Prod.mk.injEq, hx']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsupp_graph2 : ∀ (h : Bool → Bool), (∀ x y, 0 < P.pmf (x, y) → x = h y) →
      P = P.snd.map (fun y => (h y, y)) := by
    intro h hh
    refine probDist_ext fun ⟨x, y⟩ => ?_
    classical unfold ProbDist.map ProbDist.snd; dsimp only
    rw [Finset.sum_eq_single y]
    · by_cases hx : h y = x
      · rw [if_pos (show (h y, y) = (x, y) from Prod.ext hx rfl)]
        rw [Finset.sum_eq_single x]
        · intro a _ ha
          by_contra hne
          have hpos : 0 < P.pmf (a, y) := lt_of_le_of_ne (P.nonneg _) (Ne.symm hne)
          exact ha (hh a y hpos |>.trans hx)
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg (fun heq => hx (congrArg Prod.fst heq))]
        by_contra hne
        have hpos : 0 < P.pmf (x, y) := lt_of_le_of_ne (P.nonneg _) (Ne.symm hne)
        exact hx (hh x y hpos).symm
    · intro y' _ hy'; simp [Prod.mk.injEq, hy']
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Any `h : Bool → Bool` is either a bijection (`id` or `Bool.not`) or constant (`fun _ => c₀`)!
  have hbool_fun : ∀ h : Bool → Bool,
      (∃ σ : Bool ≃ Bool, ∀ x, h x = σ x) ∨ (∃ c₀ : Bool, ∀ x, h x = c₀) := by
    intro h
    cases hf : h false <;> cases ht : h true
    · exact Or.inr ⟨false, fun x => by cases x <;> assumption⟩
    · exact Or.inl ⟨Equiv.refl Bool, fun x => by cases x <;> simp [hf, ht]⟩
    · exact Or.inl ⟨Equiv.boolNot, fun x => by cases x <;> simp [hf, ht]⟩
    · exact Or.inr ⟨true, fun x => by cases x <;> assumption⟩
  rcases hdeg with ⟨f, g, ⟨x₁, x₂, hfne⟩, ⟨y₁, y₂, hgne⟩, hfg⟩ | ⟨h, hh⟩ | ⟨h, hh⟩
  · -- Both `f, g : Bool → Bool` are non-constant, hence bijections! So `y = g⁻¹(f(x))` on support!
    have hf_bij : ∃ σf : Bool ≃ Bool, ∀ x, f x = σf x := by
      rcases hbool_fun f with h1 | ⟨c, hc⟩
      · exact h1
      · exfalso; exact hfne (by rw [hc, hc])
    have hg_bij : ∃ σg : Bool ≃ Bool, ∀ y, g y = σg y := by
      rcases hbool_fun g with h1 | ⟨c, hc⟩
      · exact h1
      · exfalso; exact hgne (by rw [hc, hc])
    obtain ⟨σf, hσf⟩ := hf_bij
    obtain ⟨σg, hσg⟩ := hg_bij
    refine Or.inl ⟨σf.trans σg.symm, hsupp_graph (fun x => σg.symm (σf x)) fun x y hpos => ?_⟩
    have := hfg x y hpos
    rw [hσf, hσg] at this
    exact (σg.symm_apply_eq.mpr this).symm
  · rcases hbool_fun h with ⟨σ, hσ⟩ | ⟨c₀, hc₀⟩
    · exact Or.inl ⟨σ, hsupp_graph σ fun x y hpos => by rw [← hσ]; exact hh x y hpos⟩
    · exact Or.inr (Or.inl ⟨c₀, hsupp_graph (fun _ => c₀) fun x y hpos => by rw [← hc₀ x]; exact hh x y hpos⟩)
  · rcases hbool_fun h with ⟨σ, hσ⟩ | ⟨c₀, hc₀⟩
    · exact Or.inl ⟨σ.symm, hsupp_graph σ.symm fun x y hpos => by
        have := hh x y hpos; rw [hσ] at this; exact (σ.symm_apply_eq.mpr this).symm⟩
    · exact Or.inr (Or.inr ⟨c₀, hsupp_graph2 (fun _ => c₀) fun x y hpos => by rw [← hc₀ y]; exact hh x y hpos⟩)

/-- The binary sources covered by Proposition 1 have equal operational and
closed Berger–Tung rate regions for every distortion pair. -/
theorem binary_degenerate_no_gap {Xh₁ Xh₂ : Type*} [Fintype Xh₁] [Fintype Xh₂]
    (P : ProbDist (Bool × Bool)) (d₁ : Distortion Bool Xh₁) (d₂ : Distortion Bool Xh₂)
    {R₁ R₂ D₁ D₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hdeg : (∃ f g : Bool → Bool, (∃ x₁ x₂, f x₁ ≠ f x₂) ∧ (∃ y₁ y₂, g y₁ ≠ g y₂) ∧
              ∀ x y, 0 < P.pmf (x, y) → f x = g y) ∨
            (∃ h : Bool → Bool, ∀ x y, 0 < P.pmf (x, y) → y = h x) ∨
            (∃ h : Bool → Bool, ∀ x y, 0 < P.pmf (x, y) → x = h y)) :
    IsBergerTungAchievable P d₁ d₂ R₁ R₂ D₁ D₂ ↔ InBergerTungClosure P d₁ d₂ R₁ R₂ D₁ D₂ := by
  refine ⟨?_, bergerTung_inner_closure_achievability P d₁ d₂ hR₁ hR₂⟩
  intro hach
  rcases binary_degenerate_classification P hdeg with ⟨σ, hP⟩ | ⟨c₀, hP⟩ | ⟨c₀, hP⟩
  · rw [hP] at hach ⊢
    exact (no_degenerate_seed_bijective P.fst σ d₁ d₂ hR₁ hR₂).1.mp hach
  · rw [hP] at hach ⊢
    exact (no_degenerate_seed_const_snd P.fst c₀ d₁ d₂ hR₁ hR₂).mp hach
  · have hswap : P.map Prod.swap = P.snd.map (fun y => (y, c₀)) := by
      conv_lhs => rw [hP, map_comp_eq]
      rfl
    have hswap_ach := berger_tung_achievable_swap hach
    rw [hswap] at hswap_ach
    have hswap_clos := (no_degenerate_seed_const_snd P.snd c₀ d₂ d₁ hR₂ hR₁).mp hswap_ach
    rw [← hswap] at hswap_clos
    have hclos := berger_tung_closure_swap hswap_clos
    rwa [source_map_swap_twice] at hclos

end InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes
