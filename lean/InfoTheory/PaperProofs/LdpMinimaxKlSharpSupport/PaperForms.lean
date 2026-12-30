import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.CritMain
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.WeakMain
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.CondSym
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.SlopeLimit
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.FourCounter
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.SymDominance
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.TernaryFinal

/-!
# Statements in the form printed in the manuscript

This file collects the clauses that combine several support theorems, and proves the identifications between
equivalent descriptions of the same object (randomized response as a `k`-output channel and as a staircase design;
output splitting as proportional columns and as an explicit splitting map).
-/

open scoped BigOperators ENNReal NNReal Matrix
open Set Filter Topology MeasureTheory

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {k : ℕ}

/-! ### Lemma 1 -/

/-- **Lemma 1** for the actual Gaussian minimax value `V` (`VR`) and `g_d` (`gR`). -/
theorem lemma_one {d : ℕ} :
    (∀ S S' : Matrix (Fin d) (Fin d) ℝ, S.PosDef → S'.PosDef → (S' - S).PosSemidef → VR S ≤ VR S') ∧
    (∀ A A' : Matrix (Fin d) (Fin d) ℝ, A.PosDef → A'.PosDef → (A' - A).PosSemidef → gR A' ≤ gR A) ∧
    (∀ (S : Matrix (Fin d) (Fin d) ℝ) (c : ℝ), S.PosDef → 0 < c →
      VR (c • S) = Real.sqrt c * VR S ∧ gR (c • S) = (Real.sqrt c)⁻¹ * gR S) ∧
    (∀ (S : Matrix (Fin d) (Fin d) ℝ) (π : Equiv.Perm (Fin d)), S.PosDef → VR (S.submatrix π π) = VR S) ∧
    (∀ S : Matrix (Fin d) (Fin d) ℝ, S.PosDef → gaussV S ≠ ∞) ∧
    ContinuousOn (VR : Matrix (Fin d) (Fin d) ℝ → ℝ) {S | S.PosDef} ∧
    ContinuousOn (gR : Matrix (Fin d) (Fin d) ℝ → ℝ) {A | A.PosDef} ∧
    (∀ S : Matrix (Fin d) (Fin d) ℝ, S.PosDef → Monotone (fun T => gaussVT T S) ∧
      Tendsto (fun T => gaussVT T S) atTop (𝓝 (gaussV S)) ∧
      gaussV S = ⨆ (N : ℕ) (θ : Fin N → Cone (Fin d)) (w : Fin N → ℝ≥0) (_ : ∑ j, w j = 1),
        bayes (fun j => gN (θ j).1 S) (fun j => (θ j).1) w) ∧
    (∀ A : Matrix (Fin d) (Fin d) ℝ, A.PosDef →
      V1 * ∑ i, (Real.sqrt (A i i))⁻¹ ≤ gR A ∧ gR A ≤ V1 * ∑ i, Real.sqrt (A⁻¹ i i)) ∧
    gR (1 : Matrix (Fin d) (Fin d) ℝ) = d * V1 ∧ 1 / 8 < Real.log 2 / 4 ∧ Real.log 2 / 4 ≤ V1 ∧ V1 ≤ 2 := by
  refine ⟨fun S S' h h' hle => VR_mono h h' hle, fun A A' h h' hle => gR_antitone h h' hle,
    fun S c h hc => ⟨VR_scale h hc, gR_scale h hc⟩, fun S π h => VR_submatrix h π, fun S h => gaussV_ne_top h,
    VR_continuousOn, gR_continuousOn, fun S h => ⟨gaussVT_mono S, gaussVT_tendsto h, gaussV_eq_iSup_bayes h⟩,
    fun A h => ⟨gR_lower h, gR_upper h⟩, ?_, eighth_lt_log_two_div_four, V1_ge, V1_le_two⟩
  have := gR_one (ι := Fin d)
  rwa [Fintype.card_fin] at this

/-! ### Randomized response -/

/-- `R_n(Q₁)` is the same for the `k`-output channel and for the staircase design `Q₁`. -/
theorem rrRisk_eq (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    rrRisk k ε n = minimaxRisk (stairCh (Real.one_lt_exp_iff.mpr hε) (kRR hk (Real.one_lt_exp_iff.mpr hε))) n := by
  have hE := Real.one_lt_exp_iff.mpr hε
  have hkr : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hden : 0 < Real.exp ε + k - 1 := by linarith
  refine le_antisymm (splitKRR_risk_le hk hε (rrCh k ε) (fun y => Or.inr ⟨y, 1 / (Real.exp ε + k - 1), by positivity, fun x => ?_⟩) n) ?_
  · simp only [rrCh, staircasePattern, Finset.mem_singleton]; ring
  · refine minimaxRisk_le_of_garbling _ _ (fun S y => if S.card = 1 then (if S = {y} then 1 else 0) else (k:ℝ)⁻¹)
      (fun S y => by split_ifs <;> positivity) (fun S => ?_) (fun x y => ?_) n
    · split_ifs with h
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
        simp [Finset.singleton_inj]
      · simp; field_simp
    · rw [Finset.sum_eq_single {y}]
      · show _ * ((kRR hk hE).1 {y} * staircasePattern (Real.exp ε) {y} x) = _
        simp only [kRR, kRRStaircase, Finset.card_singleton, if_true, staircasePattern, Finset.mem_singleton, rrCh]
        rw [show Real.exp ε + ((k:ℝ) - 1) = Real.exp ε + k - 1 by ring]; ring
      · intro S _ hS
        show _ * ((kRR hk hE).1 S * _) = 0
        simp only [kRR, kRRStaircase]
        split_ifs <;> simp
      · simp

lemma rrCh_usedPositive (hk : 1 ≤ k) (ε : ℝ) : UsedPositive (rrCh k ε) := by
  intro y; right; intro x
  have hkr : (1:ℝ) ≤ k := by exact_mod_cast hk
  have := Real.exp_pos ε
  simp only [rrCh]
  refine div_pos (by split_ifs <;> positivity) (by linarith)

/-- `C(Q₁)` is the same for both descriptions. -/
theorem Cgauss_rrCh (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    Cgauss (rrCh k ε) = CU (Real.one_lt_exp_iff.mpr hε) (kRR hk (Real.one_lt_exp_iff.mpr hε)) := by
  have h1 := fixed_channel_limit (by omega : 0 < k) (rrCh k ε) (rrCh_usedPositive (by omega) ε)
  have h2 := fixed_channel_limit (by omega : 0 < k) _ (stair_usedPositive (Real.one_lt_exp_iff.mpr hε) (kRR hk (Real.one_lt_exp_iff.mpr hε)))
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  rw [← rrRisk_eq hk hε n]; rfl

/-- Proportional singleton columns are exactly output splittings of `Q₁`: each output `y` carries a label `i y` and a
share `ρ y`, the shares of the labels of every symbol add to one, and outputs with `ρ y = 0` are the unused labels. -/
theorem isSplitKRR_iff (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) {m : ℕ} (Q : DMC (Fin k) (Fin m)) :
    IsSplitKRR ε Q ↔ ∃ (i : Fin m → Fin k) (ρ : Fin m → ℝ), (∀ y, 0 ≤ ρ y) ∧
      (∀ j, ∑ y, (if i y = j then ρ y else 0) = 1) ∧ ∀ x y, Q.trans x y = ρ y * (rrCh k ε).trans x (i y) := by
  have hE := Real.one_lt_exp_iff.mpr hε
  have hkr : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hden : 0 < Real.exp ε + k - 1 := by linarith
  have hrr : ∀ x j, (rrCh k ε).trans x j = staircasePattern (Real.exp ε) {j} x / (Real.exp ε + k - 1) := fun x j => by
    simp only [rrCh, staircasePattern, Finset.mem_singleton]
  constructor
  · intro h
    have hlab : ∀ y, ∃ (i : Fin k) (c : ℝ), 0 ≤ c ∧ ∀ x, Q.trans x y = c * staircasePattern (Real.exp ε) {i} x := by
      intro y
      rcases h y with h1 | ⟨i, c, hc, h1⟩
      · exact ⟨⟨0, by omega⟩, 0, le_rfl, fun x => by rw [h1 x, zero_mul]⟩
      · exact ⟨i, c, hc.le, h1⟩
    choose i c hc hL using hlab
    have hsum : ∀ x, ∑ j, (∑ y, if i y = j then c y else 0) * staircasePattern (Real.exp ε) {j} x = 1 := by
      intro x
      rw [← Q.sum_one x]
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hL y x, Finset.sum_eq_single (i y) (fun j _ h => by rw [if_neg (Ne.symm h), zero_mul]) (by simp), if_pos rfl]
    have hu := singleton_weights_unique (by omega) hE (fun j => ∑ y, if i y = j then c y else 0) hsum
    refine ⟨i, fun y => c y * (Real.exp ε + k - 1), fun y => mul_nonneg (hc y) hden.le, fun j => ?_, fun x y => ?_⟩
    · have : ∀ y, (if i y = j then c y * (Real.exp ε + k - 1) else 0) = (if i y = j then c y else 0) * (Real.exp ε + k - 1) :=
        fun y => by split_ifs <;> ring
      simp only [this, ← Finset.sum_mul]
      have h2 := hu j
      rw [h2, show Real.exp ε + ((k:ℝ) - 1) = Real.exp ε + k - 1 by ring]; field_simp
    · rw [hL, hrr]; field_simp
  · rintro ⟨i, ρ, hρ, -, h⟩ y
    rcases (hρ y).eq_or_lt with h0 | h0
    · left; intro x; rw [h, ← h0, zero_mul]
    · right
      exact ⟨i y, ρ y / (Real.exp ε + k - 1), by positivity, fun x => by rw [h, hrr]; ring⟩

/-! ### Theorem 1 -/

lemma Cgauss_pos {α : Type*} [Fintype α] (hk : 2 ≤ k) (Q : DMC (Fin k) α) (hQ : UsedPositive Q) : 0 < Cgauss Q := by
  unfold Cgauss
  split_ifs with hid
  · obtain ⟨ℓ, a, hℓ, hpat⟩ := usedPositive_pat hQ
    let j : Fin k := ⟨0, by omega⟩
    have hne : (zeroSet (vertex j).pmf).Nonempty := ⟨⟨1, by omega⟩, mem_zeroSet_vertex.mpr (by simp [j, Fin.ext_iff])⟩
    haveI : Nonempty (zeroSet (vertex j).pmf) := hne.to_subtype
    refine lt_of_lt_of_le ?_ (le_iSup₂ (f := fun (p₀ : ProbDist (Fin k)) (_ : (zeroSet p₀.pmf).Nonempty) =>
      gaussV (covZ Q p₀.pmf (zeroSet p₀.pmf))) (vertex j) hne)
    exact (ENNReal.toReal_pos_iff.mp (VR_pos (covZ_posDef hℓ hpat hid (vertex j) _))).1
  · exact ENNReal.zero_lt_top

/-- **Theorem 1(1).** -/
theorem theorem_one_part1 {α : Type*} [Fintype α] (hk : 2 ≤ k) (Q : DMC (Fin k) α) (hQ : UsedPositive Q) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (Real.sqrt n) * minimaxRisk Q n) atTop (𝓝 (Cgauss Q)) ∧ 0 < Cgauss Q :=
  ⟨fixed_channel_limit (by omega) Q hQ, Cgauss_pos hk Q hQ⟩

/-- **Theorem 1(2).** -/
theorem theorem_one_part2 (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    let hE := Real.one_lt_exp_iff.mpr hε
    (IsCompact {μ | InStaircasePolytope k (Real.exp ε) μ} ∧ ∀ s, 1 ≤ s ∧ s < k → IsCompact {μ | InSingleLayerFace k s (Real.exp ε) μ}) ∧
    LowerSemicontinuous (CU hE : StairDesign k (Real.exp ε) → ℝ≥0∞) ∧
    (∀ μ : StairDesign k (Real.exp ε), Identifying (stairCh hE μ) → ContinuousAt (CU hE) μ) ∧
    Tendsto (fun n : ℕ => ENNReal.ofReal (Real.sqrt n) * ldpRisk k ε n) atTop (𝓝 (Cstar k hE)) ∧
    Tendsto (fun n : ℕ => ENNReal.ofReal (Real.sqrt n) * ssRisk k ε n) atTop (𝓝 (CstarSS k hE)) ∧
    (∃ μ : StairDesign k (Real.exp ε), CU hE μ = Cstar k hE) ∧ 0 < Cstar k hE ∧ Cstar k hE < ⊤ ∧
    (∃ s, (1 ≤ s ∧ s < k) ∧ ∃ μ : StairDesign k (Real.exp ε), InSingleLayerFace k s (Real.exp ε) μ.1 ∧ CU hE μ = CstarSS k hE) ∧
    0 < CstarSS k hE ∧ CstarSS k hE < ⊤ := by
  intro hE
  obtain ⟨a1, a2, a3⟩ := Cstar_attained hk hE
  obtain ⟨b1, b2, b3⟩ := CstarSS_attained hk hE
  exact ⟨⟨staircasePolytope_isCompact (by omega) hE, fun s _ => singleLayerFace_isCompact (by omega) hE⟩, CU_lsc (by omega) hE,
    fun μ hid => CU_continuousAt (by omega) hE hid, ldp_limit (by omega) hε, ss_limit (by omega) hε, a1, a2, a3, b1, b2, b3⟩

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
