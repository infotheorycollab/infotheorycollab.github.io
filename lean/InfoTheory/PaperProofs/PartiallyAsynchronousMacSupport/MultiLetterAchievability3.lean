import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.MultiLetterAchievability2

/-!
# Theorem 1 Achievability (Part 3): Single-Blocklength Interleaved Random Coding

Combines `MultiLetterAchievability.lean` and `MultiLetterAchievability2.lean` to prove
`exists_good_interleaved_code`: given a deterministic sparse pilot draw `ω`, for any blocklength
`n = m * B + r` satisfying the finite exponential-tail inequalities, random interleaved coding
selects a single deterministic codebook `(words₁, words₂)` achieving `asyncMacBlockError ≤ ε`
simultaneously for all delays `(D₁, D₂) ∈ {0, ..., D}²`.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Problems.PartiallyAsynchronousMac

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]

/-- Two-stage interleaved decoder:
    1. Run `pilDec` to recover `(D₁, D₂, χ₁, χ₂)`.
    2. Compute `K = retainedCols hn ω D₁ D₂` and output the unique pair `(m₁, m₂)` matching
       colors `(χ₁, χ₂)` whose column likelihood-ratio products exceed `2^{τ_S}` for all `S`. -/
noncomputable def interleavedFullDecGivenH (W : MACChannel X₁ X₂ Y)
    {m d_m B r n D C M₁ M₂ : ℕ}
    (hm : 0 < m) (hd_m : d_m < m) (hn : n = m * B + r) (hD : D < n) (hwindow : d_m * B ≤ D)
    (hC : 0 < C) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (P₁ : ProbDist (Fin m → X₁)) (P₂ : ProbDist (Fin m → X₂))
    (ω : Fin n → PhasePilotDraw C)
    (words₁ : Fin M₁ → Fin B → Fin m → X₁) (words₂ : Fin M₂ → Fin B → Fin m → X₂)
    (τ : SubsetId → ℝ) (H : PilotHyp D C) (y : Fin (n + D) → Y) : Fin M₁ × Fin M₂ :=
  letI := Classical.decEq (Fin M₁)
  letI := Classical.decEq (Fin M₂)
  let D₁ := H.1.val
  let D₂ := H.2.1.val
  let χ₁ := H.2.2.1
  let χ₂ := H.2.2.2
  let K := retainedCols (d_m := d_m) hn ω D₁ D₂
  let passes : Fin M₁ × Fin M₂ → Prop := fun p =>
    p.1.val % C = χ₁.val ∧ p.2.val % C = χ₂.val ∧
    ∀ S : SubsetId,
      (2 : ℝ) ^ (τ S) <
        ∏ c ∈ K.attach,
          let hc := (Finset.mem_filter.mp c.property).2
          let V_c := shortBlockEffDMC W hd_m P₁ P₂
            (columnDelay D₁ c.val) (columnDelay D₂ c.val)
            ((columnDelay_le_iff c.val).2 hc.1) ((columnDelay_le_iff c.val).2 hc.2.1)
          let z_c : Fin (m + d_m) → Y := fun j => y ⟨j.val * B + c.val.val, by
            have hj : j.val * B + c.val.val < (m + d_m) * B := by
              have h := Nat.mul_le_mul_right B (Nat.succ_le_of_lt j.isLt)
              rw [Nat.succ_mul] at h; have := c.val.isLt; omega
            rw [Nat.add_mul] at hj; omega⟩
          colLikRatio V_c P₁ P₂ S
            (words₁ p.1 (currentColumn D₁ c.val))
            (words₂ p.2 (currentColumn D₂ c.val)) z_c
  if hex : ∃ p : Fin M₁ × Fin M₂, passes p ∧ ∀ p' : Fin M₁ × Fin M₂, passes p' → p' = p then
    Classical.choose hex
  else (⟨0, hM₁⟩, ⟨0, hM₂⟩)

noncomputable def interleavedFullDec (W : MACChannel X₁ X₂ Y)
    {m d_m B r n D C M₁ M₂ : ℕ}
    (hm : 0 < m) (hd_m : d_m < m) (hn : n = m * B + r) (hD : D < n) (hwindow : d_m * B ≤ D)
    (hC : 0 < C) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (P₁ : ProbDist (Fin m → X₁)) (P₂ : ProbDist (Fin m → X₂))
    (a₁ a₁' a₂ : X₁) (b₁ b₂ b₂' : X₂) (ω : Fin n → PhasePilotDraw C)
    (words₁ : Fin M₁ → Fin B → Fin m → X₁) (words₂ : Fin M₂ → Fin B → Fin m → X₂)
    (τ : SubsetId → ℝ) (y : Fin (n + D) → Y) : Fin M₁ × Fin M₂ :=
  interleavedFullDecGivenH W hm hd_m hn hD hwindow hC hM₁ hM₂ P₁ P₂ ω words₁ words₂ τ
    (pilDec W hD hC a₁ a₁' a₂ b₁ b₂ b₂' ω y) y

set_option maxHeartbeats 800000 in
/-- Single-blocklength random-coding theorem for interior rates (`0 < R₁, 0 < R₂`):
    given a deterministic pilot draw `ω` with minimum pairwise distinguishing count `N_min`,
    and finite-blocklength parameters satisfying the error budget `≤ ε`, there exists a single
    deterministic codebook `(words₁, words₂)` whose pilot-overwritten interleaved encoders and
    `interleavedFullDec` achieve `asyncMacBlockError ≤ ε` simultaneously for ALL `D₁, D₂ ≤ D`. -/
theorem exists_good_interleaved_code (hmc : McDiarmid1989Input)
    {X₁ X₂ Y : Type} [Fintype X₁] [Fintype X₂] [Fintype Y]
    [DecidableEq X₁] [DecidableEq X₂] [DecidableEq Y]
    (W : MACChannel X₁ X₂ Y) (x₁₀ : X₁) (x₂₀ : X₂)
    {m d_m B r n D C M₁ M₂ : ℕ}
    (hm : 0 < m) (hd_m : d_m < m) (hn : n = m * B + r) (hD : D < n) (hwindow : d_m * B ≤ D)
    (hB : 0 < B) (hC : 0 < C) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (P₁ : ProbDist (Fin m → X₁)) (P₂ : ProbDist (Fin m → X₂))
    (a₁ a₁' a₂ : X₁) (b₁ b₂ b₂' : X₂)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hb1 : bhattCoeff (macOutDist W a₁ b₁) (macOutDist W a₁' b₁) ≤ γ)
    (hb2 : bhattCoeff (macOutDist W a₂ b₂) (macOutDist W a₂ b₂') ≤ γ)
    (ω : Fin n → PhasePilotDraw C)
    (N_min : ℕ) (hN_min : ∀ H H' : PilotHyp D C, H ≠ H' → N_min ≤ distPilotCount hD.le ω H H')
    (K_min : ℕ) (hK_min_pos : 0 < K_min)
    (hK_min : ∀ D₁ D₂, D₁ ≤ D → D₂ ≤ D → K_min ≤ (retainedCols (d_m := d_m) hn ω D₁ D₂).card)
    (τ : SubsetId → ℝ) {Δ ε : ℝ} (hΔ : 0 ≤ Δ)
    -- Mean margin: `τ S + Δ ≤ K_min * min_e shortJ_S(e)` for each `S`
    (hmean : ∀ S : SubsetId,
      ∀ (e₁ e₂ : ℕ) (he₁ : e₁ ≤ d_m) (he₂ : e₂ ≤ d_m),
        τ S + Δ ≤ (K_min : ℝ) *
          distExpect ((shortBlockEffDMC W hd_m P₁ P₂ e₁ e₂ he₁ he₂).joint (P₁.prod P₂))
            (fun t => colInfoDensity (shortBlockEffDMC W hd_m P₁ P₂ e₁ e₂ he₁ he₂) P₁ P₂ S t.1.1 t.1.2 t.2))
    -- Uniform finite bound `K_bd > 0` on `|colInfoDensity|`
    {K_bd : ℝ} (hK_bd_pos : 0 < K_bd)
    (hK_bd : ∀ (S : SubsetId) (e₁ e₂ : ℕ) (he₁ : e₁ ≤ d_m) (he₂ : e₂ ≤ d_m)
      (u₁ : Fin m → X₁) (u₂ : Fin m → X₂) (z : Fin (m + d_m) → Y),
      |colInfoDensity (shortBlockEffDMC W hd_m P₁ P₂ e₁ e₂ he₁ he₂) P₁ P₂ S u₁ u₂ z| ≤ K_bd)
    -- Total error budget summed over all `(D + 1)²` delay pairs is `≤ ε`!
    (hbudget :
      ((D + 1 : ℝ) ^ 2) * (
        (3 * ((M₁ / C + 1 : ℕ) : ℝ) / (M₁ : ℝ) + 3 * ((M₂ / C + 1 : ℕ) : ℝ) / (M₂ : ℝ)) +
        ((Fintype.card (PilotHyp D C) : ℝ) * γ ^ N_min) +
        3 * Real.exp (-2 * Δ ^ 2 / ((B : ℝ) * (2 * K_bd) ^ 2)) +
        (M₁ : ℝ) * (2 : ℝ) ^ (-(τ .s1)) +
        (M₂ : ℝ) * (2 : ℝ) ^ (-(τ .s2)) +
        (M₁ : ℝ) * (M₂ : ℝ) * (2 : ℝ) ^ (-(τ .s12))) ≤ ε) :
    ∃ (words₁ : Fin M₁ → Fin B → Fin m → X₁) (words₂ : Fin M₂ → Fin B → Fin m → X₂),
      ∀ (D₁ D₂ : ℕ) (hD₁ : D₁ ≤ D) (hD₂ : D₂ ≤ D),
        asyncMacBlockError W hD
          (fun msg => pilotEnc1 a₁ a₁' a₂ ω ⟨msg.val % C, Nat.mod_lt _ hC⟩
            (fun p => interleaveWord (r := r) x₁₀ (words₁ msg) ⟨p.val, by omega⟩))
          (fun msg => pilotEnc2 b₁ b₂ b₂' ω ⟨msg.val % C, Nat.mod_lt _ hC⟩
            (fun p => interleaveWord (r := r) x₂₀ (words₂ msg) ⟨p.val, by omega⟩))
          (interleavedFullDec W hm hd_m hn hD hwindow hC hM₁ hM₂ P₁ P₂ a₁ a₁' a₂ b₁ b₂ b₂' ω words₁ words₂ τ)
          D₁ D₂ hD₁ hD₂ ≤ ε := by
  classical
  let CB1 := Fin M₁ → Fin B → Fin m → X₁
  let CB2 := Fin M₂ → Fin B → Fin m → X₂
  let pCB1 : CB1 → ℝ := fun w₁ => ∏ msg : Fin M₁, ∏ col : Fin B, P₁.pmf (w₁ msg col)
  let pCB2 : CB2 → ℝ := fun w₂ => ∏ msg : Fin M₂, ∏ col : Fin B, P₂.pmf (w₂ msg col)
  have hpCB1_nn : ∀ w₁, 0 ≤ pCB1 w₁ := fun w₁ => Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => P₁.nonneg _
  have hpCB2_nn : ∀ w₂, 0 ≤ pCB2 w₂ := fun w₂ => Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => P₂.nonneg _
  have hpCB1_sum : ∑ w₁ : CB1, pCB1 w₁ = 1 := by
    dsimp only [pCB1]
    rw [← Fintype.prod_sum (fun (_ : Fin M₁) (u : Fin B → Fin m → X₁) => ∏ col : Fin B, P₁.pmf (u col))]
    exact Finset.prod_eq_one fun _ _ => by
      rw [← Fintype.prod_sum (fun (_ : Fin B) (x : Fin m → X₁) => P₁.pmf x)]
      exact Finset.prod_eq_one fun _ _ => P₁.sum_one
  have hpCB2_sum : ∑ w₂ : CB2, pCB2 w₂ = 1 := by
    dsimp only [pCB2]
    rw [← Fintype.prod_sum (fun (_ : Fin M₂) (u : Fin B → Fin m → X₂) => ∏ col : Fin B, P₂.pmf (u col))]
    exact Finset.prod_eq_one fun _ _ => by
      rw [← Fintype.prod_sum (fun (_ : Fin B) (x : Fin m → X₂) => P₂.pmf x)]
      exact Finset.prod_eq_one fun _ _ => P₂.sum_one
  let col₁ : Fin M₁ → Fin C := fun msg => ⟨msg.val % C, Nat.mod_lt _ hC⟩
  let col₂ : Fin M₂ → Fin C := fun msg => ⟨msg.val % C, Nat.mod_lt _ hC⟩
  -- For a fixed delay pair `(D₁, D₂)` (`hD₁, hD₂`), bound `E_{w₁, w₂}[asyncMacBlockError(w₁, w₂, D₁, D₂)]`!
  have hsingle_delay : ∀ (D₁ D₂ : ℕ) (hD₁ : D₁ ≤ D) (hD₂ : D₂ ≤ D),
      ∑ w₁ : CB1, ∑ w₂ : CB2, pCB1 w₁ * pCB2 w₂ *
        asyncMacBlockError W hD
          (fun msg => pilotEnc1 a₁ a₁' a₂ ω (col₁ msg) (fun p => interleaveWord (r := r) x₁₀ (w₁ msg) ⟨p.val, by omega⟩))
          (fun msg => pilotEnc2 b₁ b₂ b₂' ω (col₂ msg) (fun p => interleaveWord (r := r) x₂₀ (w₂ msg) ⟨p.val, by omega⟩))
          (interleavedFullDec W hm hd_m hn hD hwindow hC hM₁ hM₂ P₁ P₂ a₁ a₁' a₂ b₁ b₂ b₂' ω w₁ w₂ τ)
          D₁ D₂ hD₁ hD₂ ≤
      (3 * ((M₁ / C + 1 : ℕ) : ℝ) / (M₁ : ℝ) + 3 * ((M₂ / C + 1 : ℕ) : ℝ) / (M₂ : ℝ)) +
      ((Fintype.card (PilotHyp D C) : ℝ) * γ ^ N_min) +
      3 * Real.exp (-2 * Δ ^ 2 / ((B : ℝ) * (2 * K_bd) ^ 2)) +
      (M₁ : ℝ) * (2 : ℝ) ^ (-(τ .s1)) +
      (M₂ : ℝ) * (2 : ℝ) ^ (-(τ .s2)) +
      (M₁ : ℝ) * (M₂ : ℝ) * (2 : ℝ) ^ (-(τ .s12)) := by
    intro D₁ D₂ hD₁ hD₂
    let K := retainedCols (d_m := d_m) hn ω D₁ D₂
    let k := K.card
    have hk_ge : K_min ≤ k := hK_min D₁ D₂ hD₁ hD₂
    have hk_pos : 0 < k := lt_of_lt_of_le hK_min_pos hk_ge
    have hk_le_B : k ≤ B := by
      calc k ≤ (Finset.univ : Finset (Fin B)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = B := by simp
    let eK : Fin k ≃ K := (Fintype.equivFinOfCardEq (Fintype.card_coe K)).symm
    let colOf : Fin k → Fin B := fun idx => (eK idx).val
    have hcolOf_inj : Function.Injective colOf := fun a b hab => eK.injective (Subtype.ext hab)
    have hcolOf_mem : ∀ idx : Fin k, colOf idx ∈ K := fun idx => (eK idx).property
    let V : Fin k → DMC ((Fin m → X₁) × (Fin m → X₂)) (Fin (m + d_m) → Y) := fun idx =>
      let hc := (Finset.mem_filter.mp (hcolOf_mem idx)).2
      shortBlockEffDMC W hd_m P₁ P₂
        (columnDelay D₁ (colOf idx)) (columnDelay D₂ (colOf idx))
        ((columnDelay_le_iff _).2 hc.1) ((columnDelay_le_iff _).2 hc.2.1)
    let zSlice : (Fin (n + D) → Y) → Fin k → Fin (m + d_m) → Y := fun y idx j =>
      y ⟨j.val * B + (colOf idx).val, by
        have hj : j.val * B + (colOf idx).val < (m + d_m) * B := by
          have h := Nat.mul_le_mul_right B (Nat.succ_le_of_lt j.isLt)
          rw [Nat.succ_mul] at h; have := (colOf idx).isLt; omega
        rw [Nat.add_mul] at hj; omega⟩
    -- Equivalence between product over `K.attach` and product over `Fin k`
    have hprod_K : ∀ (w₁ : CB1) (w₂ : CB2) (m₁ : Fin M₁) (m₂ : Fin M₂) (y : Fin (n + D) → Y) (S : SubsetId),
        (∏ c ∈ K.attach,
          let hc := (Finset.mem_filter.mp c.property).2
          let V_c := shortBlockEffDMC W hd_m P₁ P₂
            (columnDelay D₁ c.val) (columnDelay D₂ c.val)
            ((columnDelay_le_iff c.val).2 hc.1) ((columnDelay_le_iff c.val).2 hc.2.1)
          let z_c : Fin (m + d_m) → Y := fun j => y ⟨j.val * B + c.val.val, by
            have hj : j.val * B + c.val.val < (m + d_m) * B := by
              have h := Nat.mul_le_mul_right B (Nat.succ_le_of_lt j.isLt)
              rw [Nat.succ_mul] at h; have := c.val.isLt; omega
            rw [Nat.add_mul] at hj; omega⟩
          colLikRatio V_c P₁ P₂ S
            (w₁ m₁ (currentColumn D₁ c.val))
            (w₂ m₂ (currentColumn D₂ c.val)) z_c) =
        ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ S
          (w₁ m₁ (currentColumn D₁ (colOf idx)))
          (w₂ m₂ (currentColumn D₂ (colOf idx))) (zSlice y idx) := by
      intro w₁ w₂ m₁ m₂ y S
      refine (Fintype.prod_equiv eK (fun idx => colLikRatio (V idx) P₁ P₂ S
        (w₁ m₁ (currentColumn D₁ (colOf idx))) (w₂ m₂ (currentColumn D₂ (colOf idx))) (zSlice y idx))
        _ (fun _ => rfl)).symm
    -- Now bound the average error for a fixed distinct-color 6-tuple `(m₁p, m₁c, m₁n, m₂p, m₂c, m₂n)`!
    let isDist6 : (Fin M₁ × Fin M₁ × Fin M₁) → (Fin M₂ × Fin M₂ × Fin M₂) → Prop := fun m₁ m₂ =>
      (m₁.1.val % C ≠ m₁.2.1.val % C ∧ m₁.2.1.val % C ≠ m₁.2.2.val % C ∧ m₁.1.val % C ≠ m₁.2.2.val % C) ∧
      (m₂.1.val % C ≠ m₂.2.1.val % C ∧ m₂.2.1.val % C ≠ m₂.2.2.val % C ∧ m₂.1.val % C ≠ m₂.2.2.val % C)
    have hdist_bound : ∀ (m₁ : Fin M₁ × Fin M₁ × Fin M₁) (m₂ : Fin M₂ × Fin M₂ × Fin M₂),
        isDist6 m₁ m₂ →
        ∑ w₁ : CB1, ∑ w₂ : CB2, pCB1 w₁ * pCB2 w₂ *
          ∑ y : Fin (n + D) → Y,
            (if interleavedFullDec W hm hd_m hn hD hwindow hC hM₁ hM₂ P₁ P₂ a₁ a₁' a₂ b₁ b₂ b₂' ω w₁ w₂ τ y ≠ (m₁.2.1, m₂.2.1)
             then (W.power (n + D)).trans
               (fun i => (shiftedSym hD (fun msg => pilotEnc1 a₁ a₁' a₂ ω (col₁ msg) (fun p => interleaveWord (r := r) x₁₀ (w₁ msg) ⟨p.val, by omega⟩))
                            m₁.1 m₁.2.1 m₁.2.2 D₁ hD₁ i,
                          shiftedSym hD (fun msg => pilotEnc2 b₁ b₂ b₂' ω (col₂ msg) (fun p => interleaveWord (r := r) x₂₀ (w₂ msg) ⟨p.val, by omega⟩))
                            m₂.1 m₂.2.1 m₂.2.2 D₂ hD₂ i)) y
             else 0) ≤
        ((Fintype.card (PilotHyp D C) : ℝ) * γ ^ N_min) +
        3 * Real.exp (-2 * Δ ^ 2 / ((B : ℝ) * (2 * K_bd) ^ 2)) +
        (M₁ : ℝ) * (2 : ℝ) ^ (-(τ .s1)) +
        (M₂ : ℝ) * (2 : ℝ) ^ (-(τ .s2)) +
        (M₁ : ℝ) * (M₂ : ℝ) * (2 : ℝ) ^ (-(τ .s12)) := by
      intro m₁ m₂ hdist
      have hm1_ne : m₁.1 ≠ m₁.2.1 ∧ m₁.2.1 ≠ m₁.2.2 ∧ m₁.1 ≠ m₁.2.2 :=
        ⟨fun h => hdist.1.1 (by rw [h]), fun h => hdist.1.2.1 (by rw [h]), fun h => hdist.1.2.2 (by rw [h])⟩
      have hm2_ne : m₂.1 ≠ m₂.2.1 ∧ m₂.2.1 ≠ m₂.2.2 ∧ m₂.1 ≠ m₂.2.2 :=
        ⟨fun h => hdist.2.1 (by rw [h]), fun h => hdist.2.2.1 (by rw [h]), fun h => hdist.2.2.2 (by rw [h])⟩
      let H_true : PilotHyp D C := (⟨D₁, Nat.lt_succ_of_le hD₁⟩, ⟨D₂, Nat.lt_succ_of_le hD₂⟩, col₁ m₁.2.1, col₂ m₂.2.1)
      let xVec : CB1 → CB2 → Fin (n + D) → X₁ × X₂ := fun w₁ w₂ i =>
        (shiftedSym hD (fun msg => pilotEnc1 a₁ a₁' a₂ ω (col₁ msg) (fun p => interleaveWord (r := r) x₁₀ (w₁ msg) ⟨p.val, by omega⟩))
          m₁.1 m₁.2.1 m₁.2.2 D₁ hD₁ i,
         shiftedSym hD (fun msg => pilotEnc2 b₁ b₂ b₂' ω (col₂ msg) (fun p => interleaveWord (r := r) x₂₀ (w₂ msg) ⟨p.val, by omega⟩))
          m₂.1 m₂.2.1 m₂.2.2 D₂ hD₂ i)
      -- Pointwise union bound for `interleavedFullDec ≠ (m₁.2.1, m₂.2.1)`:
      -- (1) pilot error `pilDec y ≠ H_true`
      -- (2) missed hit for some `S ∈ {.s1, .s2, .s12}`
      -- (3) false alarm for some rival `(m₁', m₂') ≠ (m₁.2.1, m₂.2.1)` with matching colors!
      have hpt : ∀ (w₁ : CB1) (w₂ : CB2) (y : Fin (n + D) → Y),
          (if interleavedFullDec W hm hd_m hn hD hwindow hC hM₁ hM₂ P₁ P₂ a₁ a₁' a₂ b₁ b₂ b₂' ω w₁ w₂ τ y ≠ (m₁.2.1, m₂.2.1)
           then (1 : ℝ) else 0) ≤
          (if pilDec W hD hC a₁ a₁' a₂ b₁ b₂ b₂' ω y ≠ H_true then (1 : ℝ) else 0) +
          (∑ S : SubsetId,
            if ¬ ((2 : ℝ) ^ (τ S) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ S
              (w₁ m₁.2.1 (currentColumn D₁ (colOf idx))) (w₂ m₂.2.1 (currentColumn D₂ (colOf idx))) (zSlice y idx))
            then (1 : ℝ) else 0) +
          (∑ m₁' : Fin M₁, if m₁' ≠ m₁.2.1 ∧ m₁'.val % C = m₁.2.1.val % C ∧
              (2 : ℝ) ^ (τ .s1) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s1
                (w₁ m₁' (currentColumn D₁ (colOf idx))) (w₂ m₂.2.1 (currentColumn D₂ (colOf idx))) (zSlice y idx)
            then (1 : ℝ) else 0) +
          (∑ m₂' : Fin M₂, if m₂' ≠ m₂.2.1 ∧ m₂'.val % C = m₂.2.1.val % C ∧
              (2 : ℝ) ^ (τ .s2) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s2
                (w₁ m₁.2.1 (currentColumn D₁ (colOf idx))) (w₂ m₂' (currentColumn D₂ (colOf idx))) (zSlice y idx)
            then (1 : ℝ) else 0) +
          (∑ m₁' : Fin M₁, ∑ m₂' : Fin M₂,
            if m₁' ≠ m₁.2.1 ∧ m₂' ≠ m₂.2.1 ∧ m₁'.val % C = m₁.2.1.val % C ∧ m₂'.val % C = m₂.2.1.val % C ∧
               (2 : ℝ) ^ (τ .s12) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s12
                 (w₁ m₁' (currentColumn D₁ (colOf idx))) (w₂ m₂' (currentColumn D₂ (colOf idx))) (zSlice y idx)
            then (1 : ℝ) else 0) := by
        intro w₁ w₂ y
        have hnn_pil : 0 ≤ (if pilDec W hD hC a₁ a₁' a₂ b₁ b₂ b₂' ω y ≠ H_true then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        have hnn_miss : 0 ≤ ∑ S : SubsetId, if ¬ ((2 : ℝ) ^ (τ S) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ S
            (w₁ m₁.2.1 (currentColumn D₁ (colOf idx))) (w₂ m₂.2.1 (currentColumn D₂ (colOf idx))) (zSlice y idx)) then (1 : ℝ) else 0 :=
          Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        have hnn_fa1 : 0 ≤ ∑ m₁' : Fin M₁, if m₁' ≠ m₁.2.1 ∧ m₁'.val % C = m₁.2.1.val % C ∧
            (2 : ℝ) ^ (τ .s1) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s1
              (w₁ m₁' (currentColumn D₁ (colOf idx))) (w₂ m₂.2.1 (currentColumn D₂ (colOf idx))) (zSlice y idx)
            then (1 : ℝ) else 0 := Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        have hnn_fa2 : 0 ≤ ∑ m₂' : Fin M₂, if m₂' ≠ m₂.2.1 ∧ m₂'.val % C = m₂.2.1.val % C ∧
            (2 : ℝ) ^ (τ .s2) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s2
              (w₁ m₁.2.1 (currentColumn D₁ (colOf idx))) (w₂ m₂' (currentColumn D₂ (colOf idx))) (zSlice y idx)
            then (1 : ℝ) else 0 := Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        have hnn_fa12 : 0 ≤ ∑ m₁' : Fin M₁, ∑ m₂' : Fin M₂,
            if m₁' ≠ m₁.2.1 ∧ m₂' ≠ m₂.2.1 ∧ m₁'.val % C = m₁.2.1.val % C ∧ m₂'.val % C = m₂.2.1.val % C ∧
               (2 : ℝ) ^ (τ .s12) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s12
                 (w₁ m₁' (currentColumn D₁ (colOf idx))) (w₂ m₂' (currentColumn D₂ (colOf idx))) (zSlice y idx)
            then (1 : ℝ) else 0 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        by_cases hdec : interleavedFullDec W hm hd_m hn hD hwindow hC hM₁ hM₂ P₁ P₂ a₁ a₁' a₂ b₁ b₂ b₂' ω w₁ w₂ τ y ≠ (m₁.2.1, m₂.2.1)
        · rw [if_pos hdec]
          by_cases hpil : pilDec W hD hC a₁ a₁' a₂ b₁ b₂ b₂' ω y ≠ H_true
          · rw [if_pos hpil]; linarith
          · push_neg at hpil
            by_cases hmiss : ∃ S : SubsetId, ¬ ((2 : ℝ) ^ (τ S) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ S
                (w₁ m₁.2.1 (currentColumn D₁ (colOf idx))) (w₂ m₂.2.1 (currentColumn D₂ (colOf idx))) (zSlice y idx))
            · obtain ⟨S, hS⟩ := hmiss
              have hge1 : (1 : ℝ) ≤ ∑ S' : SubsetId, if ¬ ((2 : ℝ) ^ (τ S') < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ S'
                  (w₁ m₁.2.1 (currentColumn D₁ (colOf idx))) (w₂ m₂.2.1 (currentColumn D₂ (colOf idx))) (zSlice y idx))
                  then (1 : ℝ) else 0 := by
                have := Finset.single_le_sum (f := fun S' : SubsetId =>
                  if ¬ ((2 : ℝ) ^ (τ S') < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ S'
                    (w₁ m₁.2.1 (currentColumn D₁ (colOf idx))) (w₂ m₂.2.1 (currentColumn D₂ (colOf idx))) (zSlice y idx))
                  then (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ S)
                simpa [hS] using this
              linarith
            · push_neg at hmiss
              -- Pilot succeeded and true pair passed all 3 thresholds; since `interleavedFullDec ≠ (m₁.2.1, m₂.2.1)`,
              -- there must exist a rival `(m₁', m₂') ≠ (m₁.2.1, m₂.2.1)` with matching colors passing all 3 thresholds!
              have hrival : ∃ p' : Fin M₁ × Fin M₂, p' ≠ (m₁.2.1, m₂.2.1) ∧
                  p'.1.val % C = m₁.2.1.val % C ∧ p'.2.val % C = m₂.2.1.val % C ∧
                  ∀ S : SubsetId, (2 : ℝ) ^ (τ S) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ S
                    (w₁ p'.1 (currentColumn D₁ (colOf idx))) (w₂ p'.2 (currentColumn D₂ (colOf idx))) (zSlice y idx) := by
                by_contra hno; push_neg at hno
                apply hdec
                rw [interleavedFullDec, hpil]
                unfold interleavedFullDecGivenH
                dsimp only [H_true, col₁, col₂]
                split_ifs with hex
                · exact (Classical.choose_spec hex).2 (m₁.2.1, m₂.2.1)
                    ⟨rfl, rfl, fun S => by change (2 : ℝ) ^ (τ S) < ∏ c ∈ K.attach, _; rw [hprod_K]; exact hmiss S⟩ |>.symm
                · exfalso; apply hex
                  refine ⟨(m₁.2.1, m₂.2.1), ⟨rfl, rfl, fun S => by change (2 : ℝ) ^ (τ S) < ∏ c ∈ K.attach, _; rw [hprod_K]; exact hmiss S⟩, ?_⟩
                  intro p' ⟨hc1, hc2, hS⟩
                  by_contra hne
                  obtain ⟨S, hle⟩ := hno p' hne hc1 hc2
                  have hS' : (2 : ℝ) ^ (τ S) < ∏ c ∈ K.attach, _ := hS S
                  rw [hprod_K] at hS'; linarith
              obtain ⟨⟨m₁', m₂'⟩, hne, hc1, hc2, hS⟩ := hrival
              by_cases h1 : m₁' = m₁.2.1
              · have h2 : m₂' ≠ m₂.2.1 := fun h2 => hne (Prod.ext h1 h2)
                have hge1 : (1 : ℝ) ≤ ∑ m₂'' : Fin M₂, if m₂'' ≠ m₂.2.1 ∧ m₂''.val % C = m₂.2.1.val % C ∧
                    (2 : ℝ) ^ (τ .s2) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s2
                      (w₁ m₁.2.1 (currentColumn D₁ (colOf idx))) (w₂ m₂'' (currentColumn D₂ (colOf idx))) (zSlice y idx)
                    then (1 : ℝ) else 0 := by
                  have := Finset.single_le_sum (f := fun m₂'' : Fin M₂ =>
                    if m₂'' ≠ m₂.2.1 ∧ m₂''.val % C = m₂.2.1.val % C ∧
                      (2 : ℝ) ^ (τ .s2) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s2
                        (w₁ m₁.2.1 (currentColumn D₁ (colOf idx))) (w₂ m₂'' (currentColumn D₂ (colOf idx))) (zSlice y idx)
                    then (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ m₂')
                  have hs2 := hS .s2; rw [h1] at hs2
                  simpa [h2, hc2, hs2] using this
                linarith
              · by_cases h2 : m₂' = m₂.2.1
                · have hge1 : (1 : ℝ) ≤ ∑ m₁'' : Fin M₁, if m₁'' ≠ m₁.2.1 ∧ m₁''.val % C = m₁.2.1.val % C ∧
                      (2 : ℝ) ^ (τ .s1) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s1
                        (w₁ m₁'' (currentColumn D₁ (colOf idx))) (w₂ m₂.2.1 (currentColumn D₂ (colOf idx))) (zSlice y idx)
                      then (1 : ℝ) else 0 := by
                    have := Finset.single_le_sum (f := fun m₁'' : Fin M₁ =>
                      if m₁'' ≠ m₁.2.1 ∧ m₁''.val % C = m₁.2.1.val % C ∧
                        (2 : ℝ) ^ (τ .s1) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s1
                          (w₁ m₁'' (currentColumn D₁ (colOf idx))) (w₂ m₂.2.1 (currentColumn D₂ (colOf idx))) (zSlice y idx)
                      then (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ m₁')
                    have hs1 := hS .s1; rw [h2] at hs1
                    simpa [h1, hc1, hs1] using this
                  linarith
                · have hge1 : (1 : ℝ) ≤ ∑ m₁'' : Fin M₁, ∑ m₂'' : Fin M₂,
                      if m₁'' ≠ m₁.2.1 ∧ m₂'' ≠ m₂.2.1 ∧ m₁''.val % C = m₁.2.1.val % C ∧ m₂''.val % C = m₂.2.1.val % C ∧
                         (2 : ℝ) ^ (τ .s12) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s12
                           (w₁ m₁'' (currentColumn D₁ (colOf idx))) (w₂ m₂'' (currentColumn D₂ (colOf idx))) (zSlice y idx)
                      then (1 : ℝ) else 0 := by
                    have hin := Finset.single_le_sum (f := fun m₂'' : Fin M₂ =>
                      if m₁' ≠ m₁.2.1 ∧ m₂'' ≠ m₂.2.1 ∧ m₁'.val % C = m₁.2.1.val % C ∧ m₂''.val % C = m₂.2.1.val % C ∧
                         (2 : ℝ) ^ (τ .s12) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s12
                           (w₁ m₁' (currentColumn D₁ (colOf idx))) (w₂ m₂'' (currentColumn D₂ (colOf idx))) (zSlice y idx)
                      then (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ m₂')
                    have hout := Finset.single_le_sum (f := fun m₁'' : Fin M₁ => ∑ m₂'' : Fin M₂,
                      if m₁'' ≠ m₁.2.1 ∧ m₂'' ≠ m₂.2.1 ∧ m₁''.val % C = m₁.2.1.val % C ∧ m₂''.val % C = m₂.2.1.val % C ∧
                         (2 : ℝ) ^ (τ .s12) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s12
                           (w₁ m₁'' (currentColumn D₁ (colOf idx))) (w₂ m₂'' (currentColumn D₂ (colOf idx))) (zSlice y idx)
                      then (1 : ℝ) else 0) (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ m₁')
                    have hs12 := hS .s12
                    rw [if_pos ⟨h1, h2, hc1, hc2, hs12⟩] at hin
                    exact le_trans hin hout
                  linarith
        · rw [if_neg hdec]; linarith
      -- Bound each of the 5 terms averaged over `(w₁, w₂, y)`!
      -- Term 1: Pilot error (`pilDec_error_le`, uniform in `w₁, w₂`)
      have hterm1 : ∑ w₁ : CB1, ∑ w₂ : CB2, pCB1 w₁ * pCB2 w₂ *
          ∑ y : Fin (n + D) → Y, (W.power (n + D)).trans (xVec w₁ w₂) y *
            (if pilDec W hD hC a₁ a₁' a₂ b₁ b₂ b₂' ω y ≠ H_true then (1 : ℝ) else 0) ≤
          (Fintype.card (PilotHyp D C) : ℝ) * γ ^ N_min := by
        have hper : ∀ (w₁ : CB1) (w₂ : CB2),
            ∑ y : Fin (n + D) → Y, (W.power (n + D)).trans (xVec w₁ w₂) y *
              (if pilDec W hD hC a₁ a₁' a₂ b₁ b₂ b₂' ω y ≠ H_true then (1 : ℝ) else 0) ≤
            (Fintype.card (PilotHyp D C) : ℝ) * γ ^ N_min := fun w₁ w₂ => by
          have heq : ∑ y : Fin (n + D) → Y, (W.power (n + D)).trans (xVec w₁ w₂) y *
                (if pilDec W hD hC a₁ a₁' a₂ b₁ b₂ b₂' ω y ≠ H_true then (1 : ℝ) else 0) =
              ∑ y : Fin (n + D) → Y, if pilDec W hD hC a₁ a₁' a₂ b₁ b₂ b₂' ω y ≠ H_true then
                (W.power (n + D)).trans (xVec w₁ w₂) y else 0 :=
            Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
          rw [heq]
          calc _ ≤ ∑ H' : PilotHyp D C, if H' ≠ H_true then γ ^ (distPilotCount hD.le ω H_true H') else 0 :=
                pilDec_error_le W hD hC a₁ a₁' a₂ b₁ b₂ b₂' hγ0 hγ1 hb1 hb2 ω col₁ col₂
                  (fun msg p => interleaveWord (r := r) x₁₀ (w₁ msg) ⟨p.val, by omega⟩)
                  (fun msg p => interleaveWord (r := r) x₂₀ (w₂ msg) ⟨p.val, by omega⟩)
                  m₁.1 m₁.2.1 m₁.2.2 m₂.1 m₂.2.1 m₂.2.2 D₁ D₂ hD₁ hD₂
            _ ≤ ∑ _H' : PilotHyp D C, γ ^ N_min := by
                refine Finset.sum_le_sum fun H' _ => ?_
                split_ifs with hne
                · exact pow_le_pow_of_le_one hγ0 hγ1 (hN_min H_true H' (Ne.symm hne))
                · positivity
            _ = (Fintype.card (PilotHyp D C) : ℝ) * γ ^ N_min := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        calc _ ≤ ∑ w₁ : CB1, ∑ w₂ : CB2, pCB1 w₁ * pCB2 w₂ * ((Fintype.card (PilotHyp D C) : ℝ) * γ ^ N_min) :=
              Finset.sum_le_sum fun w₁ _ => Finset.sum_le_sum fun w₂ _ =>
                mul_le_mul_of_nonneg_left (hper w₁ w₂) (mul_nonneg (hpCB1_nn w₁) (hpCB2_nn w₂))
          _ = (Fintype.card (PilotHyp D C) : ℝ) * γ ^ N_min := by
              simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hpCB2_sum, mul_one, hpCB1_sum, one_mul]
      -- Term 2: Missed-hit bound for each `S ∈ SubsetId` via `mac_power_inj_marginal` + `iid_inj_marginal` + `multiCol_missed_hit_le`!
      have hterm2 : ∀ S : SubsetId,
          ∑ w₁ : CB1, ∑ w₂ : CB2, pCB1 w₁ * pCB2 w₂ *
            ∑ y : Fin (n + D) → Y, (W.power (n + D)).trans (xVec w₁ w₂) y *
              (if ¬ ((2 : ℝ) ^ (τ S) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ S
                (w₁ m₁.2.1 (currentColumn D₁ (colOf idx))) (w₂ m₂.2.1 (currentColumn D₂ (colOf idx))) (zSlice y idx))
               then (1 : ℝ) else 0) ≤
          Real.exp (-2 * Δ ^ 2 / ((B : ℝ) * (2 * K_bd) ^ 2)) := by
        intro S
        -- Step 2a: Marginalize `W.power (n + D)` onto `φ : Fin k × Fin (m + d_m) → Fin (n + D)`
        let φY : Fin k × Fin (m + d_m) → Fin (n + D) := fun p =>
          ⟨p.2.val * B + (colOf p.1).val, by
            have hj : p.2.val * B + (colOf p.1).val < (m + d_m) * B := by
              have h := Nat.mul_le_mul_right B (Nat.succ_le_of_lt p.2.isLt)
              rw [Nat.succ_mul] at h; have := (colOf p.1).isLt; omega
            rw [Nat.add_mul] at hj; omega⟩
        have hφY_inj : Function.Injective φY := by
          rintro ⟨idx₁, j₁⟩ ⟨idx₂, j₂⟩ h
          have hval : j₁.val * B + (colOf idx₁).val = j₂.val * B + (colOf idx₂).val := congrArg Fin.val h
          have hmod : (colOf idx₁).val = (colOf idx₂).val := by
            have h1 := congrArg (· % B) hval
            rw [Nat.mul_add_mod', Nat.mul_add_mod', Nat.mod_eq_of_lt (colOf idx₁).isLt, Nat.mod_eq_of_lt (colOf idx₂).isLt] at h1
            exact h1
          have hdiv : j₁.val = j₂.val := by
            have h1 := congrArg (· / B) hval
            rw [mul_comm j₁.val B, mul_comm j₂.val B, Nat.mul_add_div hB, Nat.mul_add_div hB,
                Nat.div_eq_of_lt (colOf idx₁).isLt, Nat.div_eq_of_lt (colOf idx₂).isLt] at h1
            omega
          exact Prod.ext (hcolOf_inj (Fin.ext hmod)) (Fin.ext hdiv)
        -- Step 2b: Marginalize `(w₁, w₂)` onto the `3 * k` active columns of each user (`prev`, `curr`, `next`)!
        let φ1 : Fin 3 × Fin k → Fin M₁ × Fin B := fun p =>
          let hc := (Finset.mem_filter.mp (hcolOf_mem p.2)).2
          match p.1 with
          | ⟨0, _⟩ => (m₁.1, ⟨(currentColumn D₁ (colOf p.2)).val + r, hc.2.2.2.1⟩)
          | ⟨1, _⟩ => (m₁.2.1, currentColumn D₁ (colOf p.2))
          | ⟨2, _⟩ => (m₁.2.2, ⟨(currentColumn D₁ (colOf p.2)).val - r, by have := (currentColumn D₁ (colOf p.2)).isLt; omega⟩)
        have hφ1_inj : Function.Injective φ1 := by
          rintro ⟨⟨a, ha⟩, idx₁⟩ ⟨⟨b, hb⟩, idx₂⟩ h
          have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by omega
          have hb' : b = 0 ∨ b = 1 ∨ b = 2 := by omega
          rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
          · have hc : (currentColumn D₁ (colOf idx₁)).val + r = (currentColumn D₁ (colOf idx₂)).val + r :=
              congrArg (fun x : Fin M₁ × Fin B => x.2.val) h
            have heq_c : (currentColumn D₁ (colOf idx₁)).val = (currentColumn D₁ (colOf idx₂)).val := by omega
            exact Prod.ext rfl (hcolOf_inj (currentColumn_injective D₁ (Fin.ext heq_c)))
          · exfalso; exact hm1_ne.1 (congrArg Prod.fst h)
          · exfalso; exact hm1_ne.2.2 (congrArg Prod.fst h)
          · exfalso; exact hm1_ne.1 (congrArg Prod.fst h).symm
          · have hc : currentColumn D₁ (colOf idx₁) = currentColumn D₁ (colOf idx₂) := congrArg Prod.snd h
            exact Prod.ext rfl (hcolOf_inj (currentColumn_injective D₁ hc))
          · exfalso; exact hm1_ne.2.1 (congrArg Prod.fst h)
          · exfalso; exact hm1_ne.2.2 (congrArg Prod.fst h).symm
          · exfalso; exact hm1_ne.2.1 (congrArg Prod.fst h).symm
          · have hc : (currentColumn D₁ (colOf idx₁)).val - r = (currentColumn D₁ (colOf idx₂)).val - r :=
              congrArg (fun x : Fin M₁ × Fin B => x.2.val) h
            have h1 := ((Finset.mem_filter.mp (hcolOf_mem idx₁)).2).2.2.1
            have h2 := ((Finset.mem_filter.mp (hcolOf_mem idx₂)).2).2.2.1
            have heq_c : (currentColumn D₁ (colOf idx₁)).val = (currentColumn D₁ (colOf idx₂)).val := by omega
            exact Prod.ext rfl (hcolOf_inj (currentColumn_injective D₁ (Fin.ext heq_c)))
        let φ2 : Fin 3 × Fin k → Fin M₂ × Fin B := fun p =>
          let hc := (Finset.mem_filter.mp (hcolOf_mem p.2)).2
          match p.1 with
          | ⟨0, _⟩ => (m₂.1, ⟨(currentColumn D₂ (colOf p.2)).val + r, hc.2.2.2.2.2.1⟩)
          | ⟨1, _⟩ => (m₂.2.1, currentColumn D₂ (colOf p.2))
          | ⟨2, _⟩ => (m₂.2.2, ⟨(currentColumn D₂ (colOf p.2)).val - r, by have := (currentColumn D₂ (colOf p.2)).isLt; omega⟩)
        have hφ2_inj : Function.Injective φ2 := by
          rintro ⟨⟨a, ha⟩, idx₁⟩ ⟨⟨b, hb⟩, idx₂⟩ h
          have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by omega
          have hb' : b = 0 ∨ b = 1 ∨ b = 2 := by omega
          rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
          · have hc : (currentColumn D₂ (colOf idx₁)).val + r = (currentColumn D₂ (colOf idx₂)).val + r :=
              congrArg (fun x : Fin M₂ × Fin B => x.2.val) h
            have heq_c : (currentColumn D₂ (colOf idx₁)).val = (currentColumn D₂ (colOf idx₂)).val := by omega
            exact Prod.ext rfl (hcolOf_inj (currentColumn_injective D₂ (Fin.ext heq_c)))
          · exfalso; exact hm2_ne.1 (congrArg Prod.fst h)
          · exfalso; exact hm2_ne.2.2 (congrArg Prod.fst h)
          · exfalso; exact hm2_ne.1 (congrArg Prod.fst h).symm
          · have hc : currentColumn D₂ (colOf idx₁) = currentColumn D₂ (colOf idx₂) := congrArg Prod.snd h
            exact Prod.ext rfl (hcolOf_inj (currentColumn_injective D₂ hc))
          · exfalso; exact hm2_ne.2.1 (congrArg Prod.fst h)
          · exfalso; exact hm2_ne.2.2 (congrArg Prod.fst h).symm
          · exfalso; exact hm2_ne.2.1 (congrArg Prod.fst h).symm
          · have hc : (currentColumn D₂ (colOf idx₁)).val - r = (currentColumn D₂ (colOf idx₂)).val - r :=
              congrArg (fun x : Fin M₂ × Fin B => x.2.val) h
            have h1 := ((Finset.mem_filter.mp (hcolOf_mem idx₁)).2).2.2.2.2.1
            have h2 := ((Finset.mem_filter.mp (hcolOf_mem idx₂)).2).2.2.2.2.1
            have heq_c : (currentColumn D₂ (colOf idx₁)).val = (currentColumn D₂ (colOf idx₂)).val := by omega
            exact Prod.ext rfl (hcolOf_inj (currentColumn_injective D₂ (Fin.ext heq_c)))
        -- Combine channel marginalization + codebook marginalization into exact `piProdDist` of `(V idx).joint (P₁.prod P₂)`!
        have hmiss_eq :
            ∑ w₁ : CB1, ∑ w₂ : CB2, pCB1 w₁ * pCB2 w₂ *
              ∑ y : Fin (n + D) → Y, (W.power (n + D)).trans (xVec w₁ w₂) y *
                (if ¬ ((2 : ℝ) ^ (τ S) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ S
                  (w₁ m₁.2.1 (currentColumn D₁ (colOf idx))) (w₂ m₂.2.1 (currentColumn D₂ (colOf idx))) (zSlice y idx))
                 then (1 : ℝ) else 0) =
            @distProb _ _ (piProdDist (fun idx : Fin k => (V idx).joint (P₁.prod P₂)))
              (fun t => ¬ ((2 : ℝ) ^ (τ S) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ S
                (t idx).1.1 (t idx).1.2 (t idx).2)) (Classical.decPred _) := by
          -- Step 1: Marginalize `y` via `mac_power_inj_marginal` and apply `pilotEnc_interleave_on_retained`!
          have hy_step : ∀ (w₁ : CB1) (w₂ : CB2),
              ∑ y : Fin (n + D) → Y, (W.power (n + D)).trans (xVec w₁ w₂) y *
                (if ¬ ((2 : ℝ) ^ (τ S) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ S
                  (w₁ m₁.2.1 (currentColumn D₁ (colOf idx))) (w₂ m₂.2.1 (currentColumn D₂ (colOf idx))) (zSlice y idx))
                 then (1 : ℝ) else 0) =
              ∑ z : Fin k → Fin (m + d_m) → Y,
                (∏ idx : Fin k, ∏ j : Fin (m + d_m),
                  let hc := (Finset.mem_filter.mp (hcolOf_mem idx)).2
                  W.trans (
                    shiftedSym (M := 3) hd_m (fun lbl =>
                      if lbl = 0 then w₁ m₁.1 ⟨(currentColumn D₁ (colOf idx)).val + r, hc.2.2.2.1⟩
                      else if lbl = 1 then w₁ m₁.2.1 (currentColumn D₁ (colOf idx))
                      else w₁ m₁.2.2 ⟨(currentColumn D₁ (colOf idx)).val - r, by have := (currentColumn D₁ (colOf idx)).isLt; omega⟩)
                      0 1 2 (columnDelay D₁ (colOf idx)) ((columnDelay_le_iff _).2 hc.1) j,
                    shiftedSym (M := 3) hd_m (fun lbl =>
                      if lbl = 0 then w₂ m₂.1 ⟨(currentColumn D₂ (colOf idx)).val + r, hc.2.2.2.2.2.1⟩
                      else if lbl = 1 then w₂ m₂.2.1 (currentColumn D₂ (colOf idx))
                      else w₂ m₂.2.2 ⟨(currentColumn D₂ (colOf idx)).val - r, by have := (currentColumn D₂ (colOf idx)).isLt; omega⟩)
                      0 1 2 (columnDelay D₂ (colOf idx)) ((columnDelay_le_iff _).2 hc.2.1) j) (z idx j)) *
                (if ¬ ((2 : ℝ) ^ (τ S) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ S
                  (w₁ m₁.2.1 (currentColumn D₁ (colOf idx))) (w₂ m₂.2.1 (currentColumn D₂ (colOf idx))) (z idx))
                 then (1 : ℝ) else 0) := fun w₁ w₂ => by
            rw [mac_power_inj_marginal W φY hφY_inj (xVec w₁ w₂)
              (fun y' => if ¬ ((2 : ℝ) ^ (τ S) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ S
                (w₁ m₁.2.1 (currentColumn D₁ (colOf idx))) (w₂ m₂.2.1 (currentColumn D₂ (colOf idx))) (fun j => y' (idx, j)))
                then (1 : ℝ) else 0)]
            let eY : (Fin k × Fin (m + d_m) → Y) ≃ (Fin k → Fin (m + d_m) → Y) := Equiv.curry _ _ _
            rw [Fintype.sum_equiv eY _ (fun z =>
              (∏ idx : Fin k, ∏ j : Fin (m + d_m),
                let hc := (Finset.mem_filter.mp (hcolOf_mem idx)).2
                W.trans (
                  shiftedSym hd_m (fun lbl : Fin 3 =>
                    if lbl = 0 then w₁ m₁.1 ⟨(currentColumn D₁ (colOf idx)).val + r, hc.2.2.2.1⟩
                    else if lbl = 1 then w₁ m₁.2.1 (currentColumn D₁ (colOf idx))
                    else w₁ m₁.2.2 ⟨(currentColumn D₁ (colOf idx)).val - r, by have := (currentColumn D₁ (colOf idx)).isLt; omega⟩)
                    0 1 2 (columnDelay D₁ (colOf idx)) ((columnDelay_le_iff _).2 hc.1) j,
                  shiftedSym hd_m (fun lbl : Fin 3 =>
                    if lbl = 0 then w₂ m₂.1 ⟨(currentColumn D₂ (colOf idx)).val + r, hc.2.2.2.2.2.1⟩
                    else if lbl = 1 then w₂ m₂.2.1 (currentColumn D₂ (colOf idx))
                    else w₂ m₂.2.2 ⟨(currentColumn D₂ (colOf idx)).val - r, by have := (currentColumn D₂ (colOf idx)).isLt; omega⟩)
                    0 1 2 (columnDelay D₂ (colOf idx)) ((columnDelay_le_iff _).2 hc.2.1) j) (z idx j)) *
              (if ¬ ((2 : ℝ) ^ (τ S) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ S
                (w₁ m₁.2.1 (currentColumn D₁ (colOf idx))) (w₂ m₂.2.1 (currentColumn D₂ (colOf idx))) (z idx))
               then (1 : ℝ) else 0)) (fun y' => by
              congr 1
              rw [Fintype.prod_prod_type (f := fun p : Fin k × Fin (m + d_m) => W.trans (xVec w₁ w₂ (φY p)) (y' p))]
              refine Finset.prod_congr rfl fun idx _ => Finset.prod_congr rfl fun j _ => ?_
              have hc := (Finset.mem_filter.mp (hcolOf_mem idx)).2
              congr 1; apply Prod.ext
              · exact pilotEnc_interleave_on_retained hn hd_m hD hwindow a₁ a₁' a₂ x₁₀ ω col₁ w₁
                  m₁.1 m₁.2.1 m₁.2.2 D₁ hD₁ (colOf idx) hc.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.2.2.1 j
              · exact pilotEnc2_interleave_on_retained hn hd_m hD hwindow b₁ b₂ b₂' x₂₀ ω col₂ w₂
                  m₂.1 m₂.2.1 m₂.2.2 D₂ hD₂ (colOf idx) hc.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2.1 hc.2.2.2.2.2.2.2 j)]
          simp_rw [hy_step]
          -- Step 2: Marginalize `w₁` via `iid_inj_marginal P₁ φ1 hφ1_inj` and `w₂` via `iid_inj_marginal P₂ φ2 hφ2_inj`!
          let eCB1 : CB1 ≃ (Fin M₁ × Fin B → Fin m → X₁) := (Equiv.curry _ _ _).symm
          let eCB2 : CB2 ≃ (Fin M₂ × Fin B → Fin m → X₂) := (Equiv.curry _ _ _).symm
          let g_inner : (Fin 3 × Fin k → Fin m → X₁) → (Fin 3 × Fin k → Fin m → X₂) → ℝ := fun v₁ v₂ =>
            ∑ z : Fin k → Fin (m + d_m) → Y,
              (∏ idx : Fin k, ∏ j : Fin (m + d_m),
                let hc := (Finset.mem_filter.mp (hcolOf_mem idx)).2
                W.trans (
                  shiftedSym (M := 3) hd_m (fun lbl =>
                    if lbl = 0 then v₁ (⟨0, by omega⟩, idx) else if lbl = 1 then v₁ (⟨1, by omega⟩, idx) else v₁ (⟨2, by omega⟩, idx))
                    0 1 2 (columnDelay D₁ (colOf idx)) ((columnDelay_le_iff _).2 hc.1) j,
                  shiftedSym (M := 3) hd_m (fun lbl =>
                    if lbl = 0 then v₂ (⟨0, by omega⟩, idx) else if lbl = 1 then v₂ (⟨1, by omega⟩, idx) else v₂ (⟨2, by omega⟩, idx))
                    0 1 2 (columnDelay D₂ (colOf idx)) ((columnDelay_le_iff _).2 hc.2.1) j) (z idx j)) *
              (if ¬ ((2 : ℝ) ^ (τ S) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ S
                (v₁ (⟨1, by omega⟩, idx)) (v₂ (⟨1, by omega⟩, idx)) (z idx))
               then (1 : ℝ) else 0)
          have hsum_w :
              ∑ w₁ : CB1, ∑ w₂ : CB2, pCB1 w₁ * pCB2 w₂ * g_inner (eCB1 w₁ ∘ φ1) (eCB2 w₂ ∘ φ2) =
              ∑ v₁ : Fin 3 × Fin k → Fin m → X₁, ∑ v₂ : Fin 3 × Fin k → Fin m → X₂,
                (∏ p : Fin 3 × Fin k, P₁.pmf (v₁ p)) * (∏ p : Fin 3 × Fin k, P₂.pmf (v₂ p)) * g_inner v₁ v₂ := by
            have hinner : ∀ w₁ : CB1,
                ∑ w₂ : CB2, pCB1 w₁ * pCB2 w₂ * g_inner (eCB1 w₁ ∘ φ1) (eCB2 w₂ ∘ φ2) =
                pCB1 w₁ * ∑ v₂ : Fin 3 × Fin k → Fin m → X₂, (∏ p : Fin 3 × Fin k, P₂.pmf (v₂ p)) * g_inner (eCB1 w₁ ∘ φ1) v₂ := fun w₁ => by
              simp_rw [mul_assoc, ← Finset.mul_sum]
              congr 1
              rw [Fintype.sum_equiv eCB2 _ (fun u₂ => (∏ p : Fin M₂ × Fin B, P₂.pmf (u₂ p)) * g_inner (eCB1 w₁ ∘ φ1) (fun q => u₂ (φ2 q))) (fun w₂ => by
                congr 1; dsimp [pCB2, eCB2]; rw [Fintype.prod_prod_type]; rfl)]
              exact iid_inj_marginal P₂ φ2 hφ2_inj (fun v₂ => g_inner (eCB1 w₁ ∘ φ1) v₂)
            simp_rw [hinner]
            rw [Fintype.sum_equiv eCB1 _ (fun u₁ => (∏ p : Fin M₁ × Fin B, P₁.pmf (u₁ p)) *
              ∑ v₂ : Fin 3 × Fin k → Fin m → X₂, (∏ p : Fin 3 × Fin k, P₂.pmf (v₂ p)) * g_inner (fun q => u₁ (φ1 q)) v₂) (fun w₁ => by
              congr 1; dsimp [pCB1, eCB1]; rw [Fintype.prod_prod_type]; rfl)]
            rw [iid_inj_marginal P₁ φ1 hφ1_inj (fun v₁ => ∑ v₂ : Fin 3 × Fin k → Fin m → X₂, (∏ p : Fin 3 × Fin k, P₂.pmf (v₂ p)) * g_inner v₁ v₂)]
            refine Finset.sum_congr rfl fun v₁ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v₂ _ => by ring
          change ∑ w₁ : CB1, ∑ w₂ : CB2, pCB1 w₁ * pCB2 w₂ * g_inner (eCB1 w₁ ∘ φ1) (eCB2 w₂ ∘ φ2) = _
          rw [hsum_w]
          -- Step 3: Split `v₁, v₂` into `(curr, prev, next)` and sum over `(prev, next)` to obtain `(V idx).trans`!
          let eSplit1 : (Fin 3 × Fin k → Fin m → X₁) ≃
              (Fin k → Fin m → X₁) × (Fin k → (Fin m → X₁) × (Fin m → X₁)) :=
            { toFun := fun v => (fun idx => v (⟨1, by omega⟩, idx), fun idx => (v (⟨0, by omega⟩, idx), v (⟨2, by omega⟩, idx)))
              invFun := fun p q => match q.1 with | ⟨0, _⟩ => (p.2 q.2).1 | ⟨1, _⟩ => p.1 q.2 | ⟨2, _⟩ => (p.2 q.2).2
              left_inv := fun v => by
                funext ⟨⟨a, ha⟩, idx⟩
                have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by omega
                rcases ha' with rfl | rfl | rfl <;> rfl
              right_inv := fun ⟨_, _⟩ => rfl }
          let eSplit2 : (Fin 3 × Fin k → Fin m → X₂) ≃
              (Fin k → Fin m → X₂) × (Fin k → (Fin m → X₂) × (Fin m → X₂)) :=
            { toFun := fun v => (fun idx => v (⟨1, by omega⟩, idx), fun idx => (v (⟨0, by omega⟩, idx), v (⟨2, by omega⟩, idx)))
              invFun := fun p q => match q.1 with | ⟨0, _⟩ => (p.2 q.2).1 | ⟨1, _⟩ => p.1 q.2 | ⟨2, _⟩ => (p.2 q.2).2
              left_inv := fun v => by
                funext ⟨⟨a, ha⟩, idx⟩
                have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by omega
                rcases ha' with rfl | rfl | rfl <;> rfl
              right_inv := fun ⟨_, _⟩ => rfl }
          rw [Fintype.sum_equiv eSplit1 _ (fun p₁ => ∑ p₂ : (Fin k → Fin m → X₂) × (Fin k → (Fin m → X₂) × (Fin m → X₂)),
            (∏ q : Fin 3 × Fin k, P₁.pmf (eSplit1.symm p₁ q)) * (∏ q : Fin 3 × Fin k, P₂.pmf (eSplit2.symm p₂ q)) *
            g_inner (eSplit1.symm p₁) (eSplit2.symm p₂)) (fun v₁ => by
              rw [Fintype.sum_equiv eSplit2 _ (fun p₂ =>
                (∏ q : Fin 3 × Fin k, P₁.pmf (eSplit1.symm (eSplit1 v₁) q)) * (∏ q : Fin 3 × Fin k, P₂.pmf (eSplit2.symm p₂ q)) *
                g_inner (eSplit1.symm (eSplit1 v₁)) (eSplit2.symm p₂)) (fun v₂ => by
                rw [eSplit1.symm_apply_apply v₁, eSplit2.symm_apply_apply v₂])])]
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
          dsimp only [g_inner]
          -- Reorder sums to `∑ u₁, ∑ u₂, ∑ z, (∏ idx, P₁(u₁ idx) P₂(u₂ idx) (V idx).trans (u₁ idx, u₂ idx) (z idx)) * indicator`!
          have hfact : ∀ (u₁ : Fin k → Fin m → X₁) (u₂ : Fin k → Fin m → X₂) (z : Fin k → Fin (m + d_m) → Y),
              ∑ pn₁ : Fin k → (Fin m → X₁) × (Fin m → X₁), ∑ pn₂ : Fin k → (Fin m → X₂) × (Fin m → X₂),
                (∏ idx : Fin k, P₁.pmf (pn₁ idx).1 * P₁.pmf (u₁ idx) * P₁.pmf (pn₁ idx).2) *
                (∏ idx : Fin k, P₂.pmf (pn₂ idx).1 * P₂.pmf (u₂ idx) * P₂.pmf (pn₂ idx).2) *
                (∏ idx : Fin k, ∏ j : Fin (m + d_m),
                  let hc := (Finset.mem_filter.mp (hcolOf_mem idx)).2
                  W.trans (
                    shiftedSym (M := 3) hd_m (fun lbl => if lbl = 0 then (pn₁ idx).1 else if lbl = 1 then u₁ idx else (pn₁ idx).2)
                      0 1 2 (columnDelay D₁ (colOf idx)) ((columnDelay_le_iff _).2 hc.1) j,
                    shiftedSym (M := 3) hd_m (fun lbl => if lbl = 0 then (pn₂ idx).1 else if lbl = 1 then u₂ idx else (pn₂ idx).2)
                      0 1 2 (columnDelay D₂ (colOf idx)) ((columnDelay_le_iff _).2 hc.2.1) j) (z idx j)) =
              ∏ idx : Fin k, ((V idx).joint (P₁.prod P₂)).pmf ((u₁ idx, u₂ idx), z idx) := by
            intro u₁ u₂ z
            rw [← Fintype.sum_prod_type']
            let ePN : ((Fin k → (Fin m → X₁) × (Fin m → X₁)) × (Fin k → (Fin m → X₂) × (Fin m → X₂))) ≃
                (Fin k → ((Fin m → X₁) × (Fin m → X₁)) × ((Fin m → X₂) × (Fin m → X₂))) :=
              { toFun := fun p idx => (p.1 idx, p.2 idx), invFun := fun f => (fun idx => (f idx).1, fun idx => (f idx).2)
                left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun _ => rfl }
            rw [Fintype.sum_equiv ePN _ (fun f => ∏ idx : Fin k,
                (P₁.pmf (f idx).1.1 * P₁.pmf (u₁ idx) * P₁.pmf (f idx).1.2) *
                (P₂.pmf (f idx).2.1 * P₂.pmf (u₂ idx) * P₂.pmf (f idx).2.2) *
                ∏ j : Fin (m + d_m),
                  let hc := (Finset.mem_filter.mp (hcolOf_mem idx)).2
                  W.trans (
                    shiftedSym (M := 3) hd_m (fun lbl => if lbl = 0 then (f idx).1.1 else if lbl = 1 then u₁ idx else (f idx).1.2)
                      0 1 2 (columnDelay D₁ (colOf idx)) ((columnDelay_le_iff _).2 hc.1) j,
                    shiftedSym (M := 3) hd_m (fun lbl => if lbl = 0 then (f idx).2.1 else if lbl = 1 then u₂ idx else (f idx).2.2)
                      0 1 2 (columnDelay D₂ (colOf idx)) ((columnDelay_le_iff _).2 hc.2.1) j) (z idx j))
              (fun p => by dsimp only [ePN, Equiv.coe_fn_mk]; simp only [← Finset.prod_mul_distrib])]
            rw [← Fintype.prod_sum (fun idx (q : ((Fin m → X₁) × (Fin m → X₁)) × ((Fin m → X₂) × (Fin m → X₂))) =>
              (P₁.pmf q.1.1 * P₁.pmf (u₁ idx) * P₁.pmf q.1.2) *
              (P₂.pmf q.2.1 * P₂.pmf (u₂ idx) * P₂.pmf q.2.2) *
              ∏ j : Fin (m + d_m),
                let hc := (Finset.mem_filter.mp (hcolOf_mem idx)).2
                W.trans (
                  shiftedSym (M := 3) hd_m (fun lbl => if lbl = 0 then q.1.1 else if lbl = 1 then u₁ idx else q.1.2)
                    0 1 2 (columnDelay D₁ (colOf idx)) ((columnDelay_le_iff _).2 hc.1) j,
                  shiftedSym (M := 3) hd_m (fun lbl => if lbl = 0 then q.2.1 else if lbl = 1 then u₂ idx else q.2.2)
                    0 1 2 (columnDelay D₂ (colOf idx)) ((columnDelay_le_iff _).2 hc.2.1) j) (z idx j))]
            refine Finset.prod_congr rfl fun idx _ => ?_
            dsimp only [DMC.joint, ProbDist.prod, V, shortBlockEffDMC]
            rw [Fintype.sum_prod_type]
            simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u₁p _ => Finset.sum_congr rfl fun u₁n _ =>
              Finset.sum_congr rfl fun u₂p _ => Finset.sum_congr rfl fun u₂n _ => ?_
            simp only [DMC.power]
            have hss : ∀ {A : Type} (a b c : Fin m → A) (e : ℕ) (he : e ≤ d_m) (j : Fin (m + d_m)),
                shiftedSym (M := 3) hd_m (fun lbl => if lbl = 0 then a else if lbl = 1 then b else c) 0 1 2 e he j =
                shortShiftedSym hd_m a b c e he j := fun _ _ _ _ _ _ => by
              unfold shiftedSym shortShiftedSym; split_ifs <;> simp
            simp_rw [hss]; ring
          -- Match with `distProb` via `Equiv` on `(u₁, u₂, z) ≃ (Fin k → (A × B) × Z)`!
          let eT : ((Fin k → Fin m → X₁) × (Fin k → Fin m → X₂) × (Fin k → Fin (m + d_m) → Y)) ≃
              (Fin k → ((Fin m → X₁) × (Fin m → X₂)) × (Fin (m + d_m) → Y)) :=
            { toFun := fun p idx => ((p.1 idx, p.2.1 idx), p.2.2 idx)
              invFun := fun t => (fun idx => (t idx).1.1, fun idx => (t idx).1.2, fun idx => (t idx).2)
              left_inv := fun ⟨_, _, _⟩ => rfl, right_inv := fun _ => rfl }
          unfold distProb piProdDist
          rw [← Fintype.sum_equiv eT _ _ (fun _ => rfl)]
          rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
          -- Swap `pn₁, pn₂` inside `u₂, z` so `hfact` applies directly!
          refine Finset.sum_congr rfl fun u₁ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u₂ _ => ?_
          -- LHS is `∑ pn₁, ∑ pn₂, A pn₁ * B pn₂ * ∑ z, C pn₁ pn₂ z * ind z`
          have hreord :
              (∑ pn₁ : Fin k → (Fin m → X₁) × (Fin m → X₁),
                ∑ pn₂ : Fin k → (Fin m → X₂) × (Fin m → X₂),
                  (∏ p : Fin 3 × Fin k, P₁.pmf (eSplit1.symm (u₁, pn₁) p)) *
                  (∏ p : Fin 3 × Fin k, P₂.pmf (eSplit2.symm (u₂, pn₂) p)) *
                  ∑ z : Fin k → Fin (m + d_m) → Y,
                    (∏ idx : Fin k, ∏ j : Fin (m + d_m),
                      let hc := (Finset.mem_filter.mp (hcolOf_mem idx)).2
                      W.trans (
                        shiftedSym (M := 3) hd_m (fun lbl =>
                          if lbl = 0 then (pn₁ idx).1 else if lbl = 1 then u₁ idx else (pn₁ idx).2)
                          0 1 2 (columnDelay D₁ (colOf idx)) ((columnDelay_le_iff _).2 hc.1) j,
                        shiftedSym (M := 3) hd_m (fun lbl =>
                          if lbl = 0 then (pn₂ idx).1 else if lbl = 1 then u₂ idx else (pn₂ idx).2)
                          0 1 2 (columnDelay D₂ (colOf idx)) ((columnDelay_le_iff _).2 hc.2.1) j) (z idx j)) *
                    (if ¬ ((2 : ℝ) ^ (τ S) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ S (u₁ idx) (u₂ idx) (z idx))
                     then (1 : ℝ) else 0)) =
              ∑ z : Fin k → Fin (m + d_m) → Y,
                (∑ pn₁ : Fin k → (Fin m → X₁) × (Fin m → X₁),
                  ∑ pn₂ : Fin k → (Fin m → X₂) × (Fin m → X₂),
                    (∏ idx : Fin k, P₁.pmf (pn₁ idx).1 * P₁.pmf (u₁ idx) * P₁.pmf (pn₁ idx).2) *
                    (∏ idx : Fin k, P₂.pmf (pn₂ idx).1 * P₂.pmf (u₂ idx) * P₂.pmf (pn₂ idx).2) *
                    (∏ idx : Fin k, ∏ j : Fin (m + d_m),
                      let hc := (Finset.mem_filter.mp (hcolOf_mem idx)).2
                      W.trans (
                        shiftedSym (M := 3) hd_m (fun lbl =>
                          if lbl = 0 then (pn₁ idx).1 else if lbl = 1 then u₁ idx else (pn₁ idx).2)
                          0 1 2 (columnDelay D₁ (colOf idx)) ((columnDelay_le_iff _).2 hc.1) j,
                        shiftedSym (M := 3) hd_m (fun lbl =>
                          if lbl = 0 then (pn₂ idx).1 else if lbl = 1 then u₂ idx else (pn₂ idx).2)
                          0 1 2 (columnDelay D₂ (colOf idx)) ((columnDelay_le_iff _).2 hc.2.1) j) (z idx j))) *
                (if ¬ ((2 : ℝ) ^ (τ S) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ S (u₁ idx) (u₂ idx) (z idx))
                 then (1 : ℝ) else 0) := by
            have hp1_split : ∀ pn₁ : Fin k → (Fin m → X₁) × (Fin m → X₁),
                (∏ p : Fin 3 × Fin k, P₁.pmf (eSplit1.symm (u₁, pn₁) p)) =
                ∏ idx : Fin k, P₁.pmf (pn₁ idx).1 * P₁.pmf (u₁ idx) * P₁.pmf (pn₁ idx).2 := fun pn₁ => by
              rw [Fintype.prod_prod_type_right]
              refine Finset.prod_congr rfl fun idx _ => ?_
              simp [Fin.prod_univ_three, eSplit1, mul_assoc]
            have hp2_split : ∀ pn₂ : Fin k → (Fin m → X₂) × (Fin m → X₂),
                (∏ p : Fin 3 × Fin k, P₂.pmf (eSplit2.symm (u₂, pn₂) p)) =
                ∏ idx : Fin k, P₂.pmf (pn₂ idx).1 * P₂.pmf (u₂ idx) * P₂.pmf (pn₂ idx).2 := fun pn₂ => by
              rw [Fintype.prod_prod_type_right]
              refine Finset.prod_congr rfl fun idx _ => ?_
              simp [Fin.prod_univ_three, eSplit2, mul_assoc]
            simp_rw [hp1_split, hp2_split, Finset.mul_sum, Finset.sum_mul]
            conv_lhs => arg 2; ext pn₁; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun pn₁ _ => Finset.sum_congr rfl fun pn₂ _ => by ring
          convert hreord using 1
          · refine Finset.sum_congr rfl fun pn₁ _ => Finset.sum_congr rfl fun pn₂ _ => rfl
          · refine Finset.sum_congr rfl fun z _ => ?_
            rw [hfact u₁ u₂ z]
            dsimp only [eT, Equiv.coe_fn_mk]; split_ifs <;> ring
        -- Step 2c: On the support of `piProdDist`, `¬ (2^τ < ∏ colLikRatio) ↔ ∑ colInfoDensity ≤ τ`!
        rw [hmiss_eq]
        have hsupp_le :
            @distProb _ _ (piProdDist (fun idx : Fin k => (V idx).joint (P₁.prod P₂)))
              (fun t => ¬ ((2 : ℝ) ^ (τ S) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ S
                (t idx).1.1 (t idx).1.2 (t idx).2)) (Classical.decPred _) ≤
            @distProb _ _ (piProdDist (fun idx : Fin k => (V idx).joint (P₁.prod P₂)))
              (fun t => ∑ idx : Fin k, colInfoDensity (V idx) P₁ P₂ S (t idx).1.1 (t idx).1.2 (t idx).2 ≤ τ S)
              (Classical.decPred _) := by
          unfold distProb; refine Finset.sum_le_sum fun t _ => ?_
          by_cases hp0 : (piProdDist (fun idx : Fin k => (V idx).joint (P₁.prod P₂))).pmf t = 0
          · simp [hp0]
          · have hpos_all : ∀ idx : Fin k, 0 < colLikRatio (V idx) P₁ P₂ S (t idx).1.1 (t idx).1.2 (t idx).2 := fun idx => by
              apply colLikRatio_pos_of_joint_pos
              have hne : ((V idx).joint (P₁.prod P₂)).pmf (t idx) ≠ 0 := by
                intro h0; apply hp0; exact Finset.prod_eq_zero (Finset.mem_univ idx) h0
              exact lt_of_le_of_ne (((V idx).joint (P₁.prod P₂)).nonneg _) (Ne.symm hne)
            have hiff := prod_colLikRatio_gt_rpow_iff V P₁ P₂ S (fun idx => (t idx).1.1)
              (fun idx => (t idx).1.2) (fun idx => (t idx).2) (τ S) hpos_all
            split_ifs with h1 h2
            · exact le_rfl
            · exfalso; exact h1 (hiff.mpr (not_le.mp h2))
            · exact (piProdDist _).nonneg t
            · exact le_rfl
        -- Step 2d: Apply `multiCol_missed_hit_le`!
        have hmean_k : τ S + Δ ≤ ∑ idx : Fin k, distExpect ((V idx).joint (P₁.prod P₂))
            (fun t => colInfoDensity (V idx) P₁ P₂ S t.1.1 t.1.2 t.2) := by
          have hk_ge_r : (K_min : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
          have hE_nn : ∀ idx : Fin k, 0 ≤ distExpect ((V idx).joint (P₁.prod P₂))
              (fun t => colInfoDensity (V idx) P₁ P₂ S t.1.1 t.1.2 t.2) := fun idx => by
            rw [colInfoDensity_expect_eq]
            cases S with
            | s1 => exact InfoTheory.Bridge.condMutualInfo_nonneg _
            | s2 => exact InfoTheory.Bridge.condMutualInfo_nonneg _
            | s12 => exact InfoTheory.Bridge.mutualInfo_nonneg _
          -- Let `μ_min` be the minimum of `E[colInfoDensity]` over `idx : Fin k` (attained since `0 < k`)!
          obtain ⟨idx0, _, hidx0⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin k))
            (fun idx => distExpect ((V idx).joint (P₁.prod P₂)) (fun t => colInfoDensity (V idx) P₁ P₂ S t.1.1 t.1.2 t.2))
            ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
          have h1 := hmean S
            (columnDelay D₁ (colOf idx0)) (columnDelay D₂ (colOf idx0))
            ((columnDelay_le_iff _).2 (Finset.mem_filter.mp (hcolOf_mem idx0)).2.1)
            ((columnDelay_le_iff _).2 (Finset.mem_filter.mp (hcolOf_mem idx0)).2.2.1)
          calc τ S + Δ ≤ (K_min : ℝ) * distExpect ((V idx0).joint (P₁.prod P₂))
                  (fun t => colInfoDensity (V idx0) P₁ P₂ S t.1.1 t.1.2 t.2) := h1
            _ ≤ (k : ℝ) * distExpect ((V idx0).joint (P₁.prod P₂))
                  (fun t => colInfoDensity (V idx0) P₁ P₂ S t.1.1 t.1.2 t.2) :=
                mul_le_mul_of_nonneg_right hk_ge_r (hE_nn idx0)
            _ = ∑ _idx : Fin k, distExpect ((V idx0).joint (P₁.prod P₂))
                  (fun t => colInfoDensity (V idx0) P₁ P₂ S t.1.1 t.1.2 t.2) := by
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            _ ≤ ∑ idx : Fin k, distExpect ((V idx).joint (P₁.prod P₂))
                  (fun t => colInfoDensity (V idx) P₁ P₂ S t.1.1 t.1.2 t.2) :=
                Finset.sum_le_sum fun idx _ => hidx0 idx (Finset.mem_univ idx)
        exact le_trans hsupp_le (le_trans (multiCol_missed_hit_le hmc hk_pos V P₁ P₂ S hK_bd_pos
          (fun idx u₁ u₂ z => hK_bd S _ _ _ _ u₁ u₂ z) (τ S) Δ hΔ hmean_k) (Real.exp_le_exp.mpr (by
            have hkB : (k : ℝ) ≤ (B : ℝ) := by exact_mod_cast hk_le_B
            have h1 : (k : ℝ) * (2 * K_bd) ^ 2 ≤ (B : ℝ) * (2 * K_bd) ^ 2 :=
              mul_le_mul_of_nonneg_right hkB (by positivity)
            have hpos1 : 0 < (k : ℝ) * (2 * K_bd) ^ 2 := by positivity
            have hpos2 : 0 < (B : ℝ) * (2 * K_bd) ^ 2 := by positivity
            rw [show -2 * Δ ^ 2 / ((k : ℝ) * (2 * K_bd) ^ 2) = -(2 * Δ ^ 2 / ((k : ℝ) * (2 * K_bd) ^ 2)) by ring,
                show -2 * Δ ^ 2 / ((B : ℝ) * (2 * K_bd) ^ 2) = -(2 * Δ ^ 2 / ((B : ℝ) * (2 * K_bd) ^ 2)) by ring]
            exact neg_le_neg (div_le_div_of_nonneg_left (by positivity) hpos1 h1))))
      -- Terms 3, 4, 5: False-alarm bounds via `multiCol_false_alarm_s1`, `_s2`, `_s12`!
      have hterm3 : ∀ m₁' : Fin M₁, m₁' ≠ m₁.2.1 → m₁'.val % C = m₁.2.1.val % C →
          ∑ w₁ : CB1, ∑ w₂ : CB2, pCB1 w₁ * pCB2 w₂ *
            ∑ y : Fin (n + D) → Y, (W.power (n + D)).trans (xVec w₁ w₂) y *
              (if (2 : ℝ) ^ (τ .s1) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s1
                (w₁ m₁' (currentColumn D₁ (colOf idx))) (w₂ m₂.2.1 (currentColumn D₂ (colOf idx))) (zSlice y idx)
               then (1 : ℝ) else 0) ≤ (2 : ℝ) ^ (-(τ .s1)) := by
        intro m₁' hm1'_ne hm1'_col
        -- Since `m₁'.val % C = m₁.2.1.val % C`, `m₁' ∉ {m₁.1, m₁.2.1, m₁.2.2}`, so `xVec w₁ w₂` does NOT depend on `w₁ m₁'`!
        have hm1'_notp : m₁' ≠ m₁.1 := fun h => hdist.1.1 (by rw [← h, hm1'_col])
        have hm1'_notn : m₁' ≠ m₁.2.2 := fun h => hdist.1.2.1 (by rw [← h, hm1'_col])
        -- Split `CB1 ≃ (Fin B → Fin m → X₁) × ({m : Fin M₁ // m ≠ m₁'} → Fin B → Fin m → X₁)`!
        let Rest1 := {m : Fin M₁ // m ≠ m₁'}
        let e1 : CB1 ≃ (Fin B → Fin m → X₁) × (Rest1 → Fin B → Fin m → X₁) :=
          { toFun := fun w₁ => (w₁ m₁', fun r => w₁ r.val)
            invFun := fun p m => if h : m = m₁' then p.1 else p.2 ⟨m, h⟩
            left_inv := fun w₁ => by funext m; dsimp only; split_ifs with h <;> [subst h; skip] <;> rfl
            right_inv := fun ⟨u, r⟩ => by
              apply Prod.ext
              · simp
              · funext s; dsimp only; rw [dif_neg s.property] }
        have hxVec_indep : ∀ (u u' : Fin B → Fin m → X₁) (r : Rest1 → Fin B → Fin m → X₁) (w₂ : CB2),
            xVec (e1.symm (u, r)) w₂ = xVec (e1.symm (u', r)) w₂ := fun u u' r w₂ => by
          funext i; apply Prod.ext
          · dsimp only [xVec]; unfold shiftedSym
            split_ifs <;>
              simp only [e1, Equiv.coe_fn_symm_mk, dif_neg hm1'_notp.symm, dif_neg hm1'_ne.symm, dif_neg hm1'_notn.symm]
          · rfl
        have hpCB1_split : ∀ (u : Fin B → Fin m → X₁) (r : Rest1 → Fin B → Fin m → X₁),
            pCB1 (e1.symm (u, r)) = (∏ col : Fin B, P₁.pmf (u col)) * (∏ s : Rest1, ∏ col : Fin B, P₁.pmf (r s col)) := fun u r => by
          dsimp only [pCB1]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₁')]
          congr 1
          · simp [e1]
          · refine Finset.prod_bij (fun m hm => ⟨m, (Finset.mem_erase.mp hm).1⟩)
              (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun s _ => ⟨s.val, Finset.mem_erase.mpr ⟨s.property, Finset.mem_univ _⟩, rfl⟩)
              (fun m hm => by simp [e1, (Finset.mem_erase.mp hm).1])
        -- Average over `u = w₁ m₁'` inside `(r, w₂, y)` via `iid_inj_marginal` + `multiCol_false_alarm_s1`!
        let u0 : Fin B → Fin m → X₁ := fun _ _ => x₁₀
        rw [Fintype.sum_equiv e1 _ (fun p => ∑ w₂ : CB2, pCB1 (e1.symm p) * pCB2 w₂ *
          ∑ y : Fin (n + D) → Y, (W.power (n + D)).trans (xVec (e1.symm (u0, p.2)) w₂) y *
            (if (2 : ℝ) ^ (τ .s1) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s1
              (p.1 (currentColumn D₁ (colOf idx))) (w₂ m₂.2.1 (currentColumn D₂ (colOf idx))) (zSlice y idx)
             then (1 : ℝ) else 0)) (fun w₁ => by
              refine Finset.sum_congr rfl fun w₂ _ => ?_
              rw [e1.symm_apply_apply w₁, ← hxVec_indep (e1 w₁).1 u0 (e1 w₁).2 w₂, e1.symm_apply_apply w₁]; rfl)]
        rw [Fintype.sum_prod_type_right]
        have hper_r : ∀ r : Rest1 → Fin B → Fin m → X₁,
            ∑ u : Fin B → Fin m → X₁, ∑ w₂ : CB2, pCB1 (e1.symm (u, r)) * pCB2 w₂ *
              ∑ y : Fin (n + D) → Y, (W.power (n + D)).trans (xVec (e1.symm (u0, r)) w₂) y *
                (if (2 : ℝ) ^ (τ .s1) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s1
                  (u (currentColumn D₁ (colOf idx))) (w₂ m₂.2.1 (currentColumn D₂ (colOf idx))) (zSlice y idx)
                 then (1 : ℝ) else 0) ≤
            (∏ s : Rest1, ∏ col : Fin B, P₁.pmf (r s col)) * (2 : ℝ) ^ (-(τ .s1)) := fun r => by
          simp_rw [hpCB1_split]
          rw [Finset.sum_comm]
          have hinner_w2 : ∀ w₂ : CB2,
              ∑ u : Fin B → Fin m → X₁,
                ((∏ col : Fin B, P₁.pmf (u col)) * (∏ s : Rest1, ∏ col : Fin B, P₁.pmf (r s col))) * pCB2 w₂ *
                ∑ y : Fin (n + D) → Y, (W.power (n + D)).trans (xVec (e1.symm (u0, r)) w₂) y *
                  (if (2 : ℝ) ^ (τ .s1) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s1
                    (u (currentColumn D₁ (colOf idx))) (w₂ m₂.2.1 (currentColumn D₂ (colOf idx))) (zSlice y idx)
                   then (1 : ℝ) else 0) ≤
              (∏ s : Rest1, ∏ col : Fin B, P₁.pmf (r s col)) * pCB2 w₂ * (2 : ℝ) ^ (-(τ .s1)) := fun w₂ => by
            have hswap_y :
                ∑ u : Fin B → Fin m → X₁,
                  ((∏ col : Fin B, P₁.pmf (u col)) * (∏ s : Rest1, ∏ col : Fin B, P₁.pmf (r s col))) * pCB2 w₂ *
                  ∑ y : Fin (n + D) → Y, (W.power (n + D)).trans (xVec (e1.symm (u0, r)) w₂) y *
                    (if (2 : ℝ) ^ (τ .s1) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s1
                      (u (currentColumn D₁ (colOf idx))) (w₂ m₂.2.1 (currentColumn D₂ (colOf idx))) (zSlice y idx)
                     then (1 : ℝ) else 0) =
                (∏ s : Rest1, ∏ col : Fin B, P₁.pmf (r s col)) * pCB2 w₂ *
                  ∑ y : Fin (n + D) → Y, (W.power (n + D)).trans (xVec (e1.symm (u0, r)) w₂) y *
                    ∑ u : Fin B → Fin m → X₁, (∏ col : Fin B, P₁.pmf (u col)) *
                      (if (2 : ℝ) ^ (τ .s1) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s1
                        (u (currentColumn D₁ (colOf idx))) (w₂ m₂.2.1 (currentColumn D₂ (colOf idx))) (zSlice y idx)
                       then (1 : ℝ) else 0) := by
              rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun y _ => by ring
            rw [hswap_y]
            have hmarg_u : ∀ y : Fin (n + D) → Y,
                ∑ u : Fin B → Fin m → X₁, (∏ col : Fin B, P₁.pmf (u col)) *
                  (if (2 : ℝ) ^ (τ .s1) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s1
                    (u (currentColumn D₁ (colOf idx))) (w₂ m₂.2.1 (currentColumn D₂ (colOf idx))) (zSlice y idx)
                   then (1 : ℝ) else 0) ≤ (2 : ℝ) ^ (-(τ .s1)) := fun y => by
              rw [iid_inj_marginal P₁ (fun idx : Fin k => currentColumn D₁ (colOf idx))
                (fun a b h => hcolOf_inj (currentColumn_injective D₁ h))
                (fun v => if (2 : ℝ) ^ (τ .s1) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s1
                  (v idx) (w₂ m₂.2.1 (currentColumn D₂ (colOf idx))) (zSlice y idx) then (1 : ℝ) else 0)]
              have heq : ∑ v : Fin k → Fin m → X₁, (∏ idx : Fin k, P₁.pmf (v idx)) *
                  (if (2 : ℝ) ^ (τ .s1) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s1
                    (v idx) (w₂ m₂.2.1 (currentColumn D₂ (colOf idx))) (zSlice y idx) then (1 : ℝ) else 0) =
                  ∑ v : Fin k → Fin m → X₁,
                    if (2 : ℝ) ^ (τ .s1) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s1
                      (v idx) (w₂ m₂.2.1 (currentColumn D₂ (colOf idx))) (zSlice y idx) then ∏ idx : Fin k, P₁.pmf (v idx) else 0 :=
                Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
              rw [heq]
              exact multiCol_false_alarm_s1 V P₁ P₂ (fun idx => w₂ m₂.2.1 (currentColumn D₂ (colOf idx))) (zSlice y) (τ .s1)
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => P₁.nonneg _) (hpCB2_nn w₂))
            calc ∑ y, (W.power (n + D)).trans (xVec (e1.symm (u0, r)) w₂) y * _
                ≤ ∑ y, (W.power (n + D)).trans (xVec (e1.symm (u0, r)) w₂) y * (2 : ℝ) ^ (-(τ .s1)) :=
                  Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hmarg_u y) ((W.power (n + D)).nonneg _ _)
              _ = (2 : ℝ) ^ (-(τ .s1)) := by rw [← Finset.sum_mul, (W.power (n + D)).sum_one, one_mul]
          calc _ ≤ ∑ w₂ : CB2, (∏ s : Rest1, ∏ col : Fin B, P₁.pmf (r s col)) * pCB2 w₂ * (2 : ℝ) ^ (-(τ .s1)) :=
                Finset.sum_le_sum fun w₂ _ => hinner_w2 w₂
            _ = (∏ s : Rest1, ∏ col : Fin B, P₁.pmf (r s col)) * (2 : ℝ) ^ (-(τ .s1)) := by
                simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hpCB2_sum, mul_one]
        calc _ ≤ ∑ r : Rest1 → Fin B → Fin m → X₁, (∏ s : Rest1, ∏ col : Fin B, P₁.pmf (r s col)) * (2 : ℝ) ^ (-(τ .s1)) :=
              Finset.sum_le_sum fun r _ => hper_r r
          _ = (2 : ℝ) ^ (-(τ .s1)) := by
              rw [← Finset.sum_mul, ← Fintype.prod_sum (fun (_ : Rest1) (u : Fin B → Fin m → X₁) => ∏ col : Fin B, P₁.pmf (u col))]
              have h1 : (∏ _s : Rest1, ∑ u : Fin B → Fin m → X₁, ∏ col : Fin B, P₁.pmf (u col)) = 1 :=
                Finset.prod_eq_one fun _ _ => by
                  rw [← Fintype.prod_sum (fun (_ : Fin B) (x : Fin m → X₁) => P₁.pmf x)]
                  exact Finset.prod_eq_one fun _ _ => P₁.sum_one
              rw [h1, one_mul]
      have hterm4 : ∀ m₂' : Fin M₂, m₂' ≠ m₂.2.1 → m₂'.val % C = m₂.2.1.val % C →
          ∑ w₁ : CB1, ∑ w₂ : CB2, pCB1 w₁ * pCB2 w₂ *
            ∑ y : Fin (n + D) → Y, (W.power (n + D)).trans (xVec w₁ w₂) y *
              (if (2 : ℝ) ^ (τ .s2) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s2
                (w₁ m₁.2.1 (currentColumn D₁ (colOf idx))) (w₂ m₂' (currentColumn D₂ (colOf idx))) (zSlice y idx)
               then (1 : ℝ) else 0) ≤ (2 : ℝ) ^ (-(τ .s2)) := by
        intro m₂' hm2'_ne hm2'_col
        have hm2'_notp : m₂' ≠ m₂.1 := fun h => hdist.2.1 (by rw [← h, hm2'_col])
        have hm2'_notn : m₂' ≠ m₂.2.2 := fun h => hdist.2.2.1 (by rw [← h, hm2'_col])
        let Rest2 := {m : Fin M₂ // m ≠ m₂'}
        let e2 : CB2 ≃ (Fin B → Fin m → X₂) × (Rest2 → Fin B → Fin m → X₂) :=
          { toFun := fun w₂ => (w₂ m₂', fun r => w₂ r.val)
            invFun := fun p m => if h : m = m₂' then p.1 else p.2 ⟨m, h⟩
            left_inv := fun w₂ => by funext m; dsimp only; split_ifs with h <;> [subst h; skip] <;> rfl
            right_inv := fun ⟨u, r⟩ => by
              apply Prod.ext
              · simp
              · funext s; dsimp only; rw [dif_neg s.property] }
        have hxVec_indep : ∀ (w₁ : CB1) (u u' : Fin B → Fin m → X₂) (r : Rest2 → Fin B → Fin m → X₂),
            xVec w₁ (e2.symm (u, r)) = xVec w₁ (e2.symm (u', r)) := fun w₁ u u' r => by
          funext i; apply Prod.ext
          · rfl
          · dsimp only [xVec]; unfold shiftedSym
            split_ifs <;>
              simp only [e2, Equiv.coe_fn_symm_mk, dif_neg hm2'_notp.symm, dif_neg hm2'_ne.symm, dif_neg hm2'_notn.symm]
        have hpCB2_split : ∀ (u : Fin B → Fin m → X₂) (r : Rest2 → Fin B → Fin m → X₂),
            pCB2 (e2.symm (u, r)) = (∏ col : Fin B, P₂.pmf (u col)) * (∏ s : Rest2, ∏ col : Fin B, P₂.pmf (r s col)) := fun u r => by
          dsimp only [pCB2]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₂')]
          congr 1
          · simp [e2]
          · refine Finset.prod_bij (fun m hm => ⟨m, (Finset.mem_erase.mp hm).1⟩)
              (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun s _ => ⟨s.val, Finset.mem_erase.mpr ⟨s.property, Finset.mem_univ _⟩, rfl⟩)
              (fun m hm => by simp [e2, (Finset.mem_erase.mp hm).1])
        let u0 : Fin B → Fin m → X₂ := fun _ _ => x₂₀
        have hper_w1 : ∀ w₁ : CB1,
            ∑ w₂ : CB2, pCB1 w₁ * pCB2 w₂ *
              ∑ y : Fin (n + D) → Y, (W.power (n + D)).trans (xVec w₁ w₂) y *
                (if (2 : ℝ) ^ (τ .s2) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s2
                  (w₁ m₁.2.1 (currentColumn D₁ (colOf idx))) (w₂ m₂' (currentColumn D₂ (colOf idx))) (zSlice y idx)
                 then (1 : ℝ) else 0) ≤ pCB1 w₁ * (2 : ℝ) ^ (-(τ .s2)) := fun w₁ => by
          rw [Fintype.sum_equiv e2 _ (fun p => pCB1 w₁ * pCB2 (e2.symm p) *
            ∑ y : Fin (n + D) → Y, (W.power (n + D)).trans (xVec w₁ (e2.symm (u0, p.2))) y *
              (if (2 : ℝ) ^ (τ .s2) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s2
                (w₁ m₁.2.1 (currentColumn D₁ (colOf idx))) (p.1 (currentColumn D₂ (colOf idx))) (zSlice y idx)
               then (1 : ℝ) else 0)) (fun w₂ => by
                rw [e2.symm_apply_apply w₂, ← hxVec_indep w₁ (e2 w₂).1 u0 (e2 w₂).2, e2.symm_apply_apply w₂]; rfl)]
          rw [Fintype.sum_prod_type_right]
          have hper_r : ∀ r : Rest2 → Fin B → Fin m → X₂,
              ∑ u : Fin B → Fin m → X₂, pCB1 w₁ * pCB2 (e2.symm (u, r)) *
                ∑ y : Fin (n + D) → Y, (W.power (n + D)).trans (xVec w₁ (e2.symm (u0, r))) y *
                  (if (2 : ℝ) ^ (τ .s2) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s2
                    (w₁ m₁.2.1 (currentColumn D₁ (colOf idx))) (u (currentColumn D₂ (colOf idx))) (zSlice y idx)
                   then (1 : ℝ) else 0) ≤
              pCB1 w₁ * (∏ s : Rest2, ∏ col : Fin B, P₂.pmf (r s col)) * (2 : ℝ) ^ (-(τ .s2)) := fun r => by
            simp_rw [hpCB2_split]
            have hswap_y :
                ∑ u : Fin B → Fin m → X₂,
                  pCB1 w₁ * ((∏ col : Fin B, P₂.pmf (u col)) * (∏ s : Rest2, ∏ col : Fin B, P₂.pmf (r s col))) *
                  ∑ y : Fin (n + D) → Y, (W.power (n + D)).trans (xVec w₁ (e2.symm (u0, r))) y *
                    (if (2 : ℝ) ^ (τ .s2) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s2
                      (w₁ m₁.2.1 (currentColumn D₁ (colOf idx))) (u (currentColumn D₂ (colOf idx))) (zSlice y idx)
                     then (1 : ℝ) else 0) =
                pCB1 w₁ * (∏ s : Rest2, ∏ col : Fin B, P₂.pmf (r s col)) *
                  ∑ y : Fin (n + D) → Y, (W.power (n + D)).trans (xVec w₁ (e2.symm (u0, r))) y *
                    ∑ u : Fin B → Fin m → X₂, (∏ col : Fin B, P₂.pmf (u col)) *
                      (if (2 : ℝ) ^ (τ .s2) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s2
                        (w₁ m₁.2.1 (currentColumn D₁ (colOf idx))) (u (currentColumn D₂ (colOf idx))) (zSlice y idx)
                       then (1 : ℝ) else 0) := by
              rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun y _ => by ring
            rw [hswap_y]
            have hmarg_u : ∀ y : Fin (n + D) → Y,
                ∑ u : Fin B → Fin m → X₂, (∏ col : Fin B, P₂.pmf (u col)) *
                  (if (2 : ℝ) ^ (τ .s2) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s2
                    (w₁ m₁.2.1 (currentColumn D₁ (colOf idx))) (u (currentColumn D₂ (colOf idx))) (zSlice y idx)
                   then (1 : ℝ) else 0) ≤ (2 : ℝ) ^ (-(τ .s2)) := fun y => by
              rw [iid_inj_marginal P₂ (fun idx : Fin k => currentColumn D₂ (colOf idx))
                (fun a b h => hcolOf_inj (currentColumn_injective D₂ h))
                (fun v => if (2 : ℝ) ^ (τ .s2) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s2
                  (w₁ m₁.2.1 (currentColumn D₁ (colOf idx))) (v idx) (zSlice y idx) then (1 : ℝ) else 0)]
              have heq : ∑ v : Fin k → Fin m → X₂, (∏ idx : Fin k, P₂.pmf (v idx)) *
                  (if (2 : ℝ) ^ (τ .s2) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s2
                    (w₁ m₁.2.1 (currentColumn D₁ (colOf idx))) (v idx) (zSlice y idx) then (1 : ℝ) else 0) =
                  ∑ v : Fin k → Fin m → X₂,
                    if (2 : ℝ) ^ (τ .s2) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s2
                      (w₁ m₁.2.1 (currentColumn D₁ (colOf idx))) (v idx) (zSlice y idx) then ∏ idx : Fin k, P₂.pmf (v idx) else 0 :=
                Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
              rw [heq]
              exact multiCol_false_alarm_s2 V P₁ P₂ (fun idx => w₁ m₁.2.1 (currentColumn D₁ (colOf idx))) (zSlice y) (τ .s2)
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hpCB1_nn w₁) (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => P₂.nonneg _))
            calc ∑ y, (W.power (n + D)).trans (xVec w₁ (e2.symm (u0, r))) y * _
                ≤ ∑ y, (W.power (n + D)).trans (xVec w₁ (e2.symm (u0, r))) y * (2 : ℝ) ^ (-(τ .s2)) :=
                  Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hmarg_u y) ((W.power (n + D)).nonneg _ _)
              _ = (2 : ℝ) ^ (-(τ .s2)) := by rw [← Finset.sum_mul, (W.power (n + D)).sum_one, one_mul]
          calc _ ≤ ∑ r : Rest2 → Fin B → Fin m → X₂, pCB1 w₁ * (∏ s : Rest2, ∏ col : Fin B, P₂.pmf (r s col)) * (2 : ℝ) ^ (-(τ .s2)) :=
                Finset.sum_le_sum fun r _ => hper_r r
            _ = pCB1 w₁ * (2 : ℝ) ^ (-(τ .s2)) := by
                simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
                rw [← Fintype.prod_sum (fun (_ : Rest2) (u : Fin B → Fin m → X₂) => ∏ col : Fin B, P₂.pmf (u col))]
                have h1 : (∏ _s : Rest2, ∑ u : Fin B → Fin m → X₂, ∏ col : Fin B, P₂.pmf (u col)) = 1 :=
                  Finset.prod_eq_one fun _ _ => by
                    rw [← Fintype.prod_sum (fun (_ : Fin B) (x : Fin m → X₂) => P₂.pmf x)]
                    exact Finset.prod_eq_one fun _ _ => P₂.sum_one
                rw [h1, mul_one]
        calc _ ≤ ∑ w₁ : CB1, pCB1 w₁ * (2 : ℝ) ^ (-(τ .s2)) := Finset.sum_le_sum fun w₁ _ => hper_w1 w₁
          _ = (2 : ℝ) ^ (-(τ .s2)) := by rw [← Finset.sum_mul, hpCB1_sum, one_mul]
      have hterm5 : ∀ (m₁' : Fin M₁) (m₂' : Fin M₂),
          m₁' ≠ m₁.2.1 → m₂' ≠ m₂.2.1 → m₁'.val % C = m₁.2.1.val % C → m₂'.val % C = m₂.2.1.val % C →
          ∑ w₁ : CB1, ∑ w₂ : CB2, pCB1 w₁ * pCB2 w₂ *
            ∑ y : Fin (n + D) → Y, (W.power (n + D)).trans (xVec w₁ w₂) y *
              (if (2 : ℝ) ^ (τ .s12) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s12
                (w₁ m₁' (currentColumn D₁ (colOf idx))) (w₂ m₂' (currentColumn D₂ (colOf idx))) (zSlice y idx)
               then (1 : ℝ) else 0) ≤ (2 : ℝ) ^ (-(τ .s12)) := by
        intro m₁' m₂' hm1'_ne hm2'_ne hm1'_col hm2'_col
        have hm1'_notp : m₁' ≠ m₁.1 := fun h => hdist.1.1 (by rw [← h, hm1'_col])
        have hm1'_notn : m₁' ≠ m₁.2.2 := fun h => hdist.1.2.1 (by rw [← h, hm1'_col])
        have hm2'_notp : m₂' ≠ m₂.1 := fun h => hdist.2.1 (by rw [← h, hm2'_col])
        have hm2'_notn : m₂' ≠ m₂.2.2 := fun h => hdist.2.2.1 (by rw [← h, hm2'_col])
        let Rest1 := {m : Fin M₁ // m ≠ m₁'}
        let Rest2 := {m : Fin M₂ // m ≠ m₂'}
        let e1 : CB1 ≃ (Fin B → Fin m → X₁) × (Rest1 → Fin B → Fin m → X₁) :=
          { toFun := fun w₁ => (w₁ m₁', fun r => w₁ r.val)
            invFun := fun p m => if h : m = m₁' then p.1 else p.2 ⟨m, h⟩
            left_inv := fun w₁ => by funext m; dsimp only; split_ifs with h <;> [subst h; skip] <;> rfl
            right_inv := fun ⟨u, r⟩ => by apply Prod.ext <;> [simp; (funext s; dsimp only; rw [dif_neg s.property])] }
        let e2 : CB2 ≃ (Fin B → Fin m → X₂) × (Rest2 → Fin B → Fin m → X₂) :=
          { toFun := fun w₂ => (w₂ m₂', fun r => w₂ r.val)
            invFun := fun p m => if h : m = m₂' then p.1 else p.2 ⟨m, h⟩
            left_inv := fun w₂ => by funext m; dsimp only; split_ifs with h <;> [subst h; skip] <;> rfl
            right_inv := fun ⟨u, r⟩ => by apply Prod.ext <;> [simp; (funext s; dsimp only; rw [dif_neg s.property])] }
        let u10 : Fin B → Fin m → X₁ := fun _ _ => x₁₀
        let u20 : Fin B → Fin m → X₂ := fun _ _ => x₂₀
        have hxVec_indep : ∀ u₁ r₁ u₂ r₂, xVec (e1.symm (u₁, r₁)) (e2.symm (u₂, r₂)) = xVec (e1.symm (u10, r₁)) (e2.symm (u20, r₂)) :=
          fun u₁ r₁ u₂ r₂ => by
            funext i; apply Prod.ext
            · dsimp only [xVec]; unfold shiftedSym; split_ifs <;>
                simp only [e1, Equiv.coe_fn_symm_mk, dif_neg hm1'_notp.symm, dif_neg hm1'_ne.symm, dif_neg hm1'_notn.symm]
            · dsimp only [xVec]; unfold shiftedSym; split_ifs <;>
                simp only [e2, Equiv.coe_fn_symm_mk, dif_neg hm2'_notp.symm, dif_neg hm2'_ne.symm, dif_neg hm2'_notn.symm]
        have hp1 : ∀ u₁ r₁, pCB1 (e1.symm (u₁, r₁)) = (∏ col : Fin B, P₁.pmf (u₁ col)) * (∏ s : Rest1, ∏ col : Fin B, P₁.pmf (r₁ s col)) := by
          intro u₁ r₁; dsimp only [pCB1]; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₁')]
          congr 1
          · simp [e1]
          · refine Finset.prod_bij (fun m hm => ⟨m, (Finset.mem_erase.mp hm).1⟩) (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => congrArg Subtype.val h) (fun s _ => ⟨s.val, Finset.mem_erase.mpr ⟨s.property, Finset.mem_univ _⟩, rfl⟩)
              (fun m hm => by simp [e1, (Finset.mem_erase.mp hm).1])
        have hp2 : ∀ u₂ r₂, pCB2 (e2.symm (u₂, r₂)) = (∏ col : Fin B, P₂.pmf (u₂ col)) * (∏ s : Rest2, ∏ col : Fin B, P₂.pmf (r₂ s col)) := by
          intro u₂ r₂; dsimp only [pCB2]; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₂')]
          congr 1
          · simp [e2]
          · refine Finset.prod_bij (fun m hm => ⟨m, (Finset.mem_erase.mp hm).1⟩) (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => congrArg Subtype.val h) (fun s _ => ⟨s.val, Finset.mem_erase.mpr ⟨s.property, Finset.mem_univ _⟩, rfl⟩)
              (fun m hm => by simp [e2, (Finset.mem_erase.mp hm).1])
        rw [Fintype.sum_equiv e1 _ (fun p₁ => ∑ p₂ : (Fin B → Fin m → X₂) × (Rest2 → Fin B → Fin m → X₂),
            pCB1 (e1.symm p₁) * pCB2 (e2.symm p₂) *
            ∑ y : Fin (n + D) → Y, (W.power (n + D)).trans (xVec (e1.symm (u10, p₁.2)) (e2.symm (u20, p₂.2))) y *
              (if (2 : ℝ) ^ (τ .s12) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s12
                (p₁.1 (currentColumn D₁ (colOf idx))) (p₂.1 (currentColumn D₂ (colOf idx))) (zSlice y idx)
               then (1 : ℝ) else 0)) (fun w₁ => by
          rw [Fintype.sum_equiv e2 _ (fun p₂ =>
            pCB1 (e1.symm (e1 w₁)) * pCB2 (e2.symm p₂) *
            ∑ y : Fin (n + D) → Y, (W.power (n + D)).trans (xVec (e1.symm (u10, (e1 w₁).2)) (e2.symm (u20, p₂.2))) y *
              (if (2 : ℝ) ^ (τ .s12) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s12
                ((e1 w₁).1 (currentColumn D₁ (colOf idx))) (p₂.1 (currentColumn D₂ (colOf idx))) (zSlice y idx)
               then (1 : ℝ) else 0)) (fun w₂ => by
            rw [e1.symm_apply_apply w₁, e2.symm_apply_apply w₂,
                ← hxVec_indep (e1 w₁).1 (e1 w₁).2 (e2 w₂).1 (e2 w₂).2,
                e1.symm_apply_apply w₁, e2.symm_apply_apply w₂]; rfl)])]
        rw [Fintype.sum_prod_type_right]
        simp_rw [Fintype.sum_prod_type_right]
        -- Swap `u₁` and `r₂`, then bound inner `∑ u₁, ∑ u₂` for each `(r₁, r₂, y)` by `multiCol_false_alarm_s12`!
        have hper_r1 : ∀ r₁ : Rest1 → Fin B → Fin m → X₁,
            ∑ u₁ : Fin B → Fin m → X₁, ∑ r₂ : Rest2 → Fin B → Fin m → X₂, ∑ u₂ : Fin B → Fin m → X₂,
              pCB1 (e1.symm (u₁, r₁)) * pCB2 (e2.symm (u₂, r₂)) *
              ∑ y : Fin (n + D) → Y, (W.power (n + D)).trans (xVec (e1.symm (u10, r₁)) (e2.symm (u20, r₂))) y *
                (if (2 : ℝ) ^ (τ .s12) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s12
                  (u₁ (currentColumn D₁ (colOf idx))) (u₂ (currentColumn D₂ (colOf idx))) (zSlice y idx)
                 then (1 : ℝ) else 0) ≤
            (∏ s : Rest1, ∏ col : Fin B, P₁.pmf (r₁ s col)) * (2 : ℝ) ^ (-(τ .s12)) := fun r₁ => by
          rw [Finset.sum_comm]
          have hper_r2 : ∀ r₂ : Rest2 → Fin B → Fin m → X₂,
              ∑ u₁ : Fin B → Fin m → X₁, ∑ u₂ : Fin B → Fin m → X₂,
                pCB1 (e1.symm (u₁, r₁)) * pCB2 (e2.symm (u₂, r₂)) *
                ∑ y : Fin (n + D) → Y, (W.power (n + D)).trans (xVec (e1.symm (u10, r₁)) (e2.symm (u20, r₂))) y *
                  (if (2 : ℝ) ^ (τ .s12) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s12
                    (u₁ (currentColumn D₁ (colOf idx))) (u₂ (currentColumn D₂ (colOf idx))) (zSlice y idx)
                   then (1 : ℝ) else 0) ≤
              (∏ s : Rest1, ∏ col : Fin B, P₁.pmf (r₁ s col)) *
              (∏ s : Rest2, ∏ col : Fin B, P₂.pmf (r₂ s col)) * (2 : ℝ) ^ (-(τ .s12)) := fun r₂ => by
            simp_rw [hp1, hp2]
            have hswap_y :
                ∑ u₁ : Fin B → Fin m → X₁, ∑ u₂ : Fin B → Fin m → X₂,
                  ((∏ col : Fin B, P₁.pmf (u₁ col)) * (∏ s : Rest1, ∏ col : Fin B, P₁.pmf (r₁ s col))) *
                  ((∏ col : Fin B, P₂.pmf (u₂ col)) * (∏ s : Rest2, ∏ col : Fin B, P₂.pmf (r₂ s col))) *
                  ∑ y : Fin (n + D) → Y, (W.power (n + D)).trans (xVec (e1.symm (u10, r₁)) (e2.symm (u20, r₂))) y *
                    (if (2 : ℝ) ^ (τ .s12) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s12
                      (u₁ (currentColumn D₁ (colOf idx))) (u₂ (currentColumn D₂ (colOf idx))) (zSlice y idx)
                     then (1 : ℝ) else 0) =
                (∏ s : Rest1, ∏ col : Fin B, P₁.pmf (r₁ s col)) *
                (∏ s : Rest2, ∏ col : Fin B, P₂.pmf (r₂ s col)) *
                  ∑ y : Fin (n + D) → Y, (W.power (n + D)).trans (xVec (e1.symm (u10, r₁)) (e2.symm (u20, r₂))) y *
                    ∑ u₁ : Fin B → Fin m → X₁, (∏ col : Fin B, P₁.pmf (u₁ col)) *
                      ∑ u₂ : Fin B → Fin m → X₂, (∏ col : Fin B, P₂.pmf (u₂ col)) *
                        (if (2 : ℝ) ^ (τ .s12) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s12
                          (u₁ (currentColumn D₁ (colOf idx))) (u₂ (currentColumn D₂ (colOf idx))) (zSlice y idx)
                         then (1 : ℝ) else 0) := by
              rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
              conv_lhs => arg 2; ext u₁; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => by ring
            rw [hswap_y]
            have hmarg_u12 : ∀ y : Fin (n + D) → Y,
                ∑ u₁ : Fin B → Fin m → X₁, (∏ col : Fin B, P₁.pmf (u₁ col)) *
                  ∑ u₂ : Fin B → Fin m → X₂, (∏ col : Fin B, P₂.pmf (u₂ col)) *
                    (if (2 : ℝ) ^ (τ .s12) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s12
                      (u₁ (currentColumn D₁ (colOf idx))) (u₂ (currentColumn D₂ (colOf idx))) (zSlice y idx)
                     then (1 : ℝ) else 0) ≤ (2 : ℝ) ^ (-(τ .s12)) := fun y => by
              have hinner_u2 : ∀ u₁ : Fin B → Fin m → X₁,
                  ∑ u₂ : Fin B → Fin m → X₂, (∏ col : Fin B, P₂.pmf (u₂ col)) *
                    (if (2 : ℝ) ^ (τ .s12) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s12
                      (u₁ (currentColumn D₁ (colOf idx))) (u₂ (currentColumn D₂ (colOf idx))) (zSlice y idx)
                     then (1 : ℝ) else 0) =
                  ∑ v₂ : Fin k → Fin m → X₂, (∏ idx : Fin k, P₂.pmf (v₂ idx)) *
                    (if (2 : ℝ) ^ (τ .s12) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s12
                      (u₁ (currentColumn D₁ (colOf idx))) (v₂ idx) (zSlice y idx)
                     then (1 : ℝ) else 0) := fun u₁ =>
                iid_inj_marginal P₂ (fun idx : Fin k => currentColumn D₂ (colOf idx))
                  (fun a b h => hcolOf_inj (currentColumn_injective D₂ h))
                  (fun v₂ => if (2 : ℝ) ^ (τ .s12) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s12
                    (u₁ (currentColumn D₁ (colOf idx))) (v₂ idx) (zSlice y idx) then (1 : ℝ) else 0)
              simp_rw [hinner_u2]
              rw [iid_inj_marginal P₁ (fun idx : Fin k => currentColumn D₁ (colOf idx))
                (fun a b h => hcolOf_inj (currentColumn_injective D₁ h))
                (fun v₁ => ∑ v₂ : Fin k → Fin m → X₂, (∏ idx : Fin k, P₂.pmf (v₂ idx)) *
                  (if (2 : ℝ) ^ (τ .s12) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s12 (v₁ idx) (v₂ idx) (zSlice y idx)
                   then (1 : ℝ) else 0))]
              have heq : ∑ v₁ : Fin k → Fin m → X₁, (∏ idx : Fin k, P₁.pmf (v₁ idx)) *
                  ∑ v₂ : Fin k → Fin m → X₂, (∏ idx : Fin k, P₂.pmf (v₂ idx)) *
                    (if (2 : ℝ) ^ (τ .s12) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s12 (v₁ idx) (v₂ idx) (zSlice y idx)
                     then (1 : ℝ) else 0) =
                ∑ v₁ : Fin k → Fin m → X₁, ∑ v₂ : Fin k → Fin m → X₂,
                  if (2 : ℝ) ^ (τ .s12) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s12 (v₁ idx) (v₂ idx) (zSlice y idx)
                  then (∏ idx : Fin k, P₁.pmf (v₁ idx)) * (∏ idx : Fin k, P₂.pmf (v₂ idx)) else 0 := by
                refine Finset.sum_congr rfl fun v₁ _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v₂ _ => by split_ifs <;> ring
              rw [heq]
              exact multiCol_false_alarm_s12 V P₁ P₂ (zSlice y) (τ .s12)
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => P₁.nonneg _)
              (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => P₂.nonneg _))
            calc ∑ y, (W.power (n + D)).trans (xVec (e1.symm (u10, r₁)) (e2.symm (u20, r₂))) y * _
                ≤ ∑ y, (W.power (n + D)).trans (xVec (e1.symm (u10, r₁)) (e2.symm (u20, r₂))) y * (2 : ℝ) ^ (-(τ .s12)) :=
                  Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hmarg_u12 y) ((W.power (n + D)).nonneg _ _)
              _ = (2 : ℝ) ^ (-(τ .s12)) := by rw [← Finset.sum_mul, (W.power (n + D)).sum_one, one_mul]
          calc _ ≤ ∑ r₂ : Rest2 → Fin B → Fin m → X₂,
                (∏ s : Rest1, ∏ col : Fin B, P₁.pmf (r₁ s col)) *
                (∏ s : Rest2, ∏ col : Fin B, P₂.pmf (r₂ s col)) * (2 : ℝ) ^ (-(τ .s12)) :=
                Finset.sum_le_sum fun r₂ _ => hper_r2 r₂
            _ = (∏ s : Rest1, ∏ col : Fin B, P₁.pmf (r₁ s col)) * (2 : ℝ) ^ (-(τ .s12)) := by
                simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
                rw [← Fintype.prod_sum (fun (_ : Rest2) (u : Fin B → Fin m → X₂) => ∏ col : Fin B, P₂.pmf (u col))]
                have h1 : (∏ _s : Rest2, ∑ u : Fin B → Fin m → X₂, ∏ col : Fin B, P₂.pmf (u col)) = 1 :=
                  Finset.prod_eq_one fun _ _ => by
                    rw [← Fintype.prod_sum (fun (_ : Fin B) (x : Fin m → X₂) => P₂.pmf x)]
                    exact Finset.prod_eq_one fun _ _ => P₂.sum_one
                rw [h1, mul_one]
        calc _ ≤ ∑ r₁ : Rest1 → Fin B → Fin m → X₁, (∏ s : Rest1, ∏ col : Fin B, P₁.pmf (r₁ s col)) * (2 : ℝ) ^ (-(τ .s12)) :=
              Finset.sum_le_sum fun r₁ _ => hper_r1 r₁
          _ = (2 : ℝ) ^ (-(τ .s12)) := by
              rw [← Finset.sum_mul, ← Fintype.prod_sum (fun (_ : Rest1) (u : Fin B → Fin m → X₁) => ∏ col : Fin B, P₁.pmf (u col))]
              have h1 : (∏ _s : Rest1, ∑ u : Fin B → Fin m → X₁, ∏ col : Fin B, P₁.pmf (u col)) = 1 :=
                Finset.prod_eq_one fun _ _ => by
                  rw [← Fintype.prod_sum (fun (_ : Fin B) (x : Fin m → X₁) => P₁.pmf x)]
                  exact Finset.prod_eq_one fun _ _ => P₁.sum_one
              rw [h1, one_mul]
      -- Combine all 5 terms from `hpt`!
      have hcomb :
          ∑ w₁ : CB1, ∑ w₂ : CB2, pCB1 w₁ * pCB2 w₂ *
            ∑ y : Fin (n + D) → Y, (if interleavedFullDec W hm hd_m hn hD hwindow hC hM₁ hM₂ P₁ P₂ a₁ a₁' a₂ b₁ b₂ b₂' ω w₁ w₂ τ y ≠ (m₁.2.1, m₂.2.1)
              then (W.power (n + D)).trans (xVec w₁ w₂) y else 0) ≤
          (∑ w₁ : CB1, ∑ w₂ : CB2, pCB1 w₁ * pCB2 w₂ *
            ∑ y : Fin (n + D) → Y, (W.power (n + D)).trans (xVec w₁ w₂) y *
              (if pilDec W hD hC a₁ a₁' a₂ b₁ b₂ b₂' ω y ≠ H_true then (1 : ℝ) else 0)) +
          (∑ S : SubsetId, ∑ w₁ : CB1, ∑ w₂ : CB2, pCB1 w₁ * pCB2 w₂ *
            ∑ y : Fin (n + D) → Y, (W.power (n + D)).trans (xVec w₁ w₂) y *
              (if ¬ ((2 : ℝ) ^ (τ S) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ S
                (w₁ m₁.2.1 (currentColumn D₁ (colOf idx))) (w₂ m₂.2.1 (currentColumn D₂ (colOf idx))) (zSlice y idx))
               then (1 : ℝ) else 0)) +
          (∑ m₁' : Fin M₁, if m₁' ≠ m₁.2.1 ∧ m₁'.val % C = m₁.2.1.val % C then
            ∑ w₁ : CB1, ∑ w₂ : CB2, pCB1 w₁ * pCB2 w₂ *
              ∑ y : Fin (n + D) → Y, (W.power (n + D)).trans (xVec w₁ w₂) y *
                (if (2 : ℝ) ^ (τ .s1) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s1
                  (w₁ m₁' (currentColumn D₁ (colOf idx))) (w₂ m₂.2.1 (currentColumn D₂ (colOf idx))) (zSlice y idx)
                 then (1 : ℝ) else 0) else 0) +
          (∑ m₂' : Fin M₂, if m₂' ≠ m₂.2.1 ∧ m₂'.val % C = m₂.2.1.val % C then
            ∑ w₁ : CB1, ∑ w₂ : CB2, pCB1 w₁ * pCB2 w₂ *
              ∑ y : Fin (n + D) → Y, (W.power (n + D)).trans (xVec w₁ w₂) y *
                (if (2 : ℝ) ^ (τ .s2) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s2
                  (w₁ m₁.2.1 (currentColumn D₁ (colOf idx))) (w₂ m₂' (currentColumn D₂ (colOf idx))) (zSlice y idx)
                 then (1 : ℝ) else 0) else 0) +
          (∑ m₁' : Fin M₁, ∑ m₂' : Fin M₂, if m₁' ≠ m₁.2.1 ∧ m₂' ≠ m₂.2.1 ∧ m₁'.val % C = m₁.2.1.val % C ∧ m₂'.val % C = m₂.2.1.val % C then
            ∑ w₁ : CB1, ∑ w₂ : CB2, pCB1 w₁ * pCB2 w₂ *
              ∑ y : Fin (n + D) → Y, (W.power (n + D)).trans (xVec w₁ w₂) y *
                (if (2 : ℝ) ^ (τ .s12) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s12
                  (w₁ m₁' (currentColumn D₁ (colOf idx))) (w₂ m₂' (currentColumn D₂ (colOf idx))) (zSlice y idx)
                 then (1 : ℝ) else 0) else 0) := by
        have h1 : ∀ w₁ w₂, ∑ y : Fin (n + D) → Y, (if interleavedFullDec W hm hd_m hn hD hwindow hC hM₁ hM₂ P₁ P₂ a₁ a₁' a₂ b₁ b₂ b₂' ω w₁ w₂ τ y ≠ (m₁.2.1, m₂.2.1)
              then (W.power (n + D)).trans (xVec w₁ w₂) y else 0) ≤
            ∑ y : Fin (n + D) → Y, (W.power (n + D)).trans (xVec w₁ w₂) y * (
              (if pilDec W hD hC a₁ a₁' a₂ b₁ b₂ b₂' ω y ≠ H_true then (1 : ℝ) else 0) +
              (∑ S : SubsetId, if ¬ ((2 : ℝ) ^ (τ S) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ S
                (w₁ m₁.2.1 (currentColumn D₁ (colOf idx))) (w₂ m₂.2.1 (currentColumn D₂ (colOf idx))) (zSlice y idx)) then (1 : ℝ) else 0) +
              (∑ m₁' : Fin M₁, if m₁' ≠ m₁.2.1 ∧ m₁'.val % C = m₁.2.1.val % C ∧
                  (2 : ℝ) ^ (τ .s1) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s1
                    (w₁ m₁' (currentColumn D₁ (colOf idx))) (w₂ m₂.2.1 (currentColumn D₂ (colOf idx))) (zSlice y idx) then (1 : ℝ) else 0) +
              (∑ m₂' : Fin M₂, if m₂' ≠ m₂.2.1 ∧ m₂'.val % C = m₂.2.1.val % C ∧
                  (2 : ℝ) ^ (τ .s2) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s2
                    (w₁ m₁.2.1 (currentColumn D₁ (colOf idx))) (w₂ m₂' (currentColumn D₂ (colOf idx))) (zSlice y idx) then (1 : ℝ) else 0) +
              (∑ m₁' : Fin M₁, ∑ m₂' : Fin M₂, if m₁' ≠ m₁.2.1 ∧ m₂' ≠ m₂.2.1 ∧ m₁'.val % C = m₁.2.1.val % C ∧ m₂'.val % C = m₂.2.1.val % C ∧
                  (2 : ℝ) ^ (τ .s12) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s12
                    (w₁ m₁' (currentColumn D₁ (colOf idx))) (w₂ m₂' (currentColumn D₂ (colOf idx))) (zSlice y idx) then (1 : ℝ) else 0)) := fun w₁ w₂ => by
          refine Finset.sum_le_sum fun y _ => ?_
          have heq : (if interleavedFullDec W hm hd_m hn hD hwindow hC hM₁ hM₂ P₁ P₂ a₁ a₁' a₂ b₁ b₂ b₂' ω w₁ w₂ τ y ≠ (m₁.2.1, m₂.2.1)
              then (W.power (n + D)).trans (xVec w₁ w₂) y else 0) =
            (W.power (n + D)).trans (xVec w₁ w₂) y *
              (if interleavedFullDec W hm hd_m hn hD hwindow hC hM₁ hM₂ P₁ P₂ a₁ a₁' a₂ b₁ b₂ b₂' ω w₁ w₂ τ y ≠ (m₁.2.1, m₂.2.1) then (1 : ℝ) else 0) := by
            split_ifs <;> ring
          rw [heq]; exact mul_le_mul_of_nonneg_left (hpt w₁ w₂ y) ((W.power (n + D)).nonneg _ _)
        refine le_trans (Finset.sum_le_sum fun w₁ _ => Finset.sum_le_sum fun w₂ _ =>
          mul_le_mul_of_nonneg_left (h1 w₁ w₂) (mul_nonneg (hpCB1_nn w₁) (hpCB2_nn w₂))) ?_
        -- Expand `mul_add` and `Finset.sum_add_distrib` and swap finite sums!
        simp only [mul_add, Finset.sum_add_distrib]
        refine add_le_add (add_le_add (add_le_add (add_le_add le_rfl ?_) ?_) ?_) ?_
        · simp_rw [Finset.mul_sum]
          conv_lhs => arg 2; ext w₁; arg 2; ext w₂; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext w₁; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
        · simp_rw [Finset.mul_sum]
          conv_lhs => arg 2; ext w₁; arg 2; ext w₂; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext w₁; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun m₁' _ => ?_
          by_cases hc : m₁' ≠ m₁.2.1 ∧ m₁'.val % C = m₁.2.1.val % C
          · rw [if_pos hc]; refine Finset.sum_le_sum fun w₁ _ => Finset.sum_le_sum fun w₂ _ =>
              Finset.sum_le_sum fun y _ => by simp [hc]
          · rw [if_neg hc]; refine le_of_eq (Finset.sum_eq_zero fun w₁ _ => Finset.sum_eq_zero fun w₂ _ =>
              Finset.sum_eq_zero fun y _ => by
                have hnot : ¬ (m₁' ≠ m₁.2.1 ∧ m₁'.val % C = m₁.2.1.val % C ∧
                  (2 : ℝ) ^ (τ .s1) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s1
                    (w₁ m₁' (currentColumn D₁ (colOf idx))) (w₂ m₂.2.1 (currentColumn D₂ (colOf idx))) (zSlice y idx)) :=
                  fun h => hc ⟨h.1, h.2.1⟩
                simp [hnot])
        · simp_rw [Finset.mul_sum]
          conv_lhs => arg 2; ext w₁; arg 2; ext w₂; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext w₁; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun m₂' _ => ?_
          by_cases hc : m₂' ≠ m₂.2.1 ∧ m₂'.val % C = m₂.2.1.val % C
          · rw [if_pos hc]; refine Finset.sum_le_sum fun w₁ _ => Finset.sum_le_sum fun w₂ _ =>
              Finset.sum_le_sum fun y _ => by simp [hc]
          · rw [if_neg hc]; refine le_of_eq (Finset.sum_eq_zero fun w₁ _ => Finset.sum_eq_zero fun w₂ _ =>
              Finset.sum_eq_zero fun y _ => by
                have hnot : ¬ (m₂' ≠ m₂.2.1 ∧ m₂'.val % C = m₂.2.1.val % C ∧
                  (2 : ℝ) ^ (τ .s2) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s2
                    (w₁ m₁.2.1 (currentColumn D₁ (colOf idx))) (w₂ m₂' (currentColumn D₂ (colOf idx))) (zSlice y idx)) :=
                  fun h => hc ⟨h.1, h.2.1⟩
                simp [hnot])
        · simp_rw [Finset.mul_sum]
          conv_lhs => arg 2; ext w₁; arg 2; ext w₂; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext w₁; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun m₁' _ => ?_
          conv_lhs => arg 2; ext w₁; arg 2; ext w₂; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext w₁; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun m₂' _ => ?_
          by_cases hc : m₁' ≠ m₁.2.1 ∧ m₂' ≠ m₂.2.1 ∧ m₁'.val % C = m₁.2.1.val % C ∧ m₂'.val % C = m₂.2.1.val % C
          · rw [if_pos hc]; refine Finset.sum_le_sum fun w₁ _ => Finset.sum_le_sum fun w₂ _ =>
              Finset.sum_le_sum fun y _ => by simp [hc]
          · rw [if_neg hc]; refine le_of_eq (Finset.sum_eq_zero fun w₁ _ => Finset.sum_eq_zero fun w₂ _ =>
              Finset.sum_eq_zero fun y _ => by
                have hnot : ¬ (m₁' ≠ m₁.2.1 ∧ m₂' ≠ m₂.2.1 ∧ m₁'.val % C = m₁.2.1.val % C ∧ m₂'.val % C = m₂.2.1.val % C ∧
                  (2 : ℝ) ^ (τ .s12) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s12
                    (w₁ m₁' (currentColumn D₁ (colOf idx))) (w₂ m₂' (currentColumn D₂ (colOf idx))) (zSlice y idx)) :=
                  fun h => hc ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
                simp [hnot])
      have h2_sum : (∑ S : SubsetId, Real.exp (-2 * Δ ^ 2 / ((B : ℝ) * (2 * K_bd) ^ 2))) =
          3 * Real.exp (-2 * Δ ^ 2 / ((B : ℝ) * (2 * K_bd) ^ 2)) := by
        have hcardS : (Finset.univ : Finset SubsetId).card = 3 := by decide
        rw [Finset.sum_const, hcardS, nsmul_eq_mul]; norm_num
      have h3_sum : (∑ m₁' : Fin M₁, if m₁' ≠ m₁.2.1 ∧ m₁'.val % C = m₁.2.1.val % C then (2 : ℝ) ^ (-(τ .s1)) else 0) ≤
          (M₁ : ℝ) * (2 : ℝ) ^ (-(τ .s1)) := by
        calc _ ≤ ∑ _m₁' : Fin M₁, (2 : ℝ) ^ (-(τ .s1)) :=
              Finset.sum_le_sum fun _ _ => by split_ifs <;> [exact le_rfl; exact (Real.rpow_pos_of_pos (by norm_num) _).le]
          _ = (M₁ : ℝ) * (2 : ℝ) ^ (-(τ .s1)) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h4_sum : (∑ m₂' : Fin M₂, if m₂' ≠ m₂.2.1 ∧ m₂'.val % C = m₂.2.1.val % C then (2 : ℝ) ^ (-(τ .s2)) else 0) ≤
          (M₂ : ℝ) * (2 : ℝ) ^ (-(τ .s2)) := by
        calc _ ≤ ∑ _m₂' : Fin M₂, (2 : ℝ) ^ (-(τ .s2)) :=
              Finset.sum_le_sum fun _ _ => by split_ifs <;> [exact le_rfl; exact (Real.rpow_pos_of_pos (by norm_num) _).le]
          _ = (M₂ : ℝ) * (2 : ℝ) ^ (-(τ .s2)) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h5_sum : (∑ m₁' : Fin M₁, ∑ m₂' : Fin M₂,
          if m₁' ≠ m₁.2.1 ∧ m₂' ≠ m₂.2.1 ∧ m₁'.val % C = m₁.2.1.val % C ∧ m₂'.val % C = m₂.2.1.val % C then (2 : ℝ) ^ (-(τ .s12)) else 0) ≤
          (M₁ : ℝ) * (M₂ : ℝ) * (2 : ℝ) ^ (-(τ .s12)) := by
        calc _ ≤ ∑ _m₁' : Fin M₁, ∑ _m₂' : Fin M₂, (2 : ℝ) ^ (-(τ .s12)) :=
              Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by
                split_ifs <;> [exact le_rfl; exact (Real.rpow_pos_of_pos (by norm_num) _).le]
          _ = (M₁ : ℝ) * (M₂ : ℝ) * (2 : ℝ) ^ (-(τ .s12)) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have h2_le := Finset.sum_le_sum (s := (Finset.univ : Finset SubsetId)) fun S _ => hterm2 S
      have h3_le : (∑ m₁' : Fin M₁, if m₁' ≠ m₁.2.1 ∧ m₁'.val % C = m₁.2.1.val % C then
            ∑ w₁ : CB1, ∑ w₂ : CB2, pCB1 w₁ * pCB2 w₂ *
              ∑ y : Fin (n + D) → Y, (W.power (n + D)).trans (xVec w₁ w₂) y *
                (if (2 : ℝ) ^ (τ .s1) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s1
                  (w₁ m₁' (currentColumn D₁ (colOf idx))) (w₂ m₂.2.1 (currentColumn D₂ (colOf idx))) (zSlice y idx)
                 then (1 : ℝ) else 0) else 0) ≤
          ∑ m₁' : Fin M₁, if m₁' ≠ m₁.2.1 ∧ m₁'.val % C = m₁.2.1.val % C then (2 : ℝ) ^ (-(τ .s1)) else 0 :=
        Finset.sum_le_sum fun m₁' _ => by split_ifs with hc <;> [exact hterm3 m₁' hc.1 hc.2; exact le_rfl]
      have h4_le : (∑ m₂' : Fin M₂, if m₂' ≠ m₂.2.1 ∧ m₂'.val % C = m₂.2.1.val % C then
            ∑ w₁ : CB1, ∑ w₂ : CB2, pCB1 w₁ * pCB2 w₂ *
              ∑ y : Fin (n + D) → Y, (W.power (n + D)).trans (xVec w₁ w₂) y *
                (if (2 : ℝ) ^ (τ .s2) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s2
                  (w₁ m₁.2.1 (currentColumn D₁ (colOf idx))) (w₂ m₂' (currentColumn D₂ (colOf idx))) (zSlice y idx)
                 then (1 : ℝ) else 0) else 0) ≤
          ∑ m₂' : Fin M₂, if m₂' ≠ m₂.2.1 ∧ m₂'.val % C = m₂.2.1.val % C then (2 : ℝ) ^ (-(τ .s2)) else 0 :=
        Finset.sum_le_sum fun m₂' _ => by split_ifs with hc <;> [exact hterm4 m₂' hc.1 hc.2; exact le_rfl]
      have h5_le : (∑ m₁' : Fin M₁, ∑ m₂' : Fin M₂,
            if m₁' ≠ m₁.2.1 ∧ m₂' ≠ m₂.2.1 ∧ m₁'.val % C = m₁.2.1.val % C ∧ m₂'.val % C = m₂.2.1.val % C then
              ∑ w₁ : CB1, ∑ w₂ : CB2, pCB1 w₁ * pCB2 w₂ *
                ∑ y : Fin (n + D) → Y, (W.power (n + D)).trans (xVec w₁ w₂) y *
                  (if (2 : ℝ) ^ (τ .s12) < ∏ idx : Fin k, colLikRatio (V idx) P₁ P₂ .s12
                    (w₁ m₁' (currentColumn D₁ (colOf idx))) (w₂ m₂' (currentColumn D₂ (colOf idx))) (zSlice y idx)
                   then (1 : ℝ) else 0) else 0) ≤
          ∑ m₁' : Fin M₁, ∑ m₂' : Fin M₂,
            if m₁' ≠ m₁.2.1 ∧ m₂' ≠ m₂.2.1 ∧ m₁'.val % C = m₁.2.1.val % C ∧ m₂'.val % C = m₂.2.1.val % C then (2 : ℝ) ^ (-(τ .s12)) else 0 :=
        Finset.sum_le_sum fun m₁' _ => Finset.sum_le_sum fun m₂' _ => by
          split_ifs with hc <;> [exact hterm5 m₁' m₂' hc.1 hc.2.1 hc.2.2.1 hc.2.2.2; exact le_rfl]
      linarith
    -- Average `hdist_bound` over all 6-tuples `(m₁, m₂)` (bounding non-distinct 6-tuples by `1`!)
    unfold asyncMacBlockError
    have hne0 : ¬ (M₁ = 0 ∨ M₂ = 0) := by omega
    simp_rw [if_neg hne0]
    have h6' : ∀ (w₁ : CB1) (w₂ : CB2),
        (∑ m₁p : Fin M₁, ∑ m₁c : Fin M₁, ∑ m₁n : Fin M₁,
          ∑ m₂p : Fin M₂, ∑ m₂c : Fin M₂, ∑ m₂n : Fin M₂,
            ∑ y : Fin (n + D) → Y,
              if interleavedFullDec W hm hd_m hn hD hwindow hC hM₁ hM₂ P₁ P₂ a₁ a₁' a₂ b₁ b₂ b₂' ω w₁ w₂ τ y ≠ (m₁c, m₂c)
              then (W.power (n + D)).trans
                (fun i => (shiftedSym hD (fun msg => pilotEnc1 a₁ a₁' a₂ ω (col₁ msg) (fun p => interleaveWord (r := r) x₁₀ (w₁ msg) ⟨p.val, by omega⟩))
                             m₁p m₁c m₁n D₁ hD₁ i,
                           shiftedSym hD (fun msg => pilotEnc2 b₁ b₂ b₂' ω (col₂ msg) (fun p => interleaveWord (r := r) x₂₀ (w₂ msg) ⟨p.val, by omega⟩))
                             m₂p m₂c m₂n D₂ hD₂ i)) y
              else 0) =
        ∑ m₁ : Fin M₁ × Fin M₁ × Fin M₁, ∑ m₂ : Fin M₂ × Fin M₂ × Fin M₂,
          ∑ y : Fin (n + D) → Y,
            if interleavedFullDec W hm hd_m hn hD hwindow hC hM₁ hM₂ P₁ P₂ a₁ a₁' a₂ b₁ b₂ b₂' ω w₁ w₂ τ y ≠ (m₁.2.1, m₂.2.1)
            then (W.power (n + D)).trans
              (fun i => (shiftedSym hD (fun msg => pilotEnc1 a₁ a₁' a₂ ω (col₁ msg) (fun p => interleaveWord (r := r) x₁₀ (w₁ msg) ⟨p.val, by omega⟩))
                           m₁.1 m₁.2.1 m₁.2.2 D₁ hD₁ i,
                         shiftedSym hD (fun msg => pilotEnc2 b₁ b₂ b₂' ω (col₂ msg) (fun p => interleaveWord (r := r) x₂₀ (w₂ msg) ⟨p.val, by omega⟩))
                           m₂.1 m₂.2.1 m₂.2.2 D₂ hD₂ i)) y
            else 0 := fun w₁ w₂ => by
      simp only [Fintype.sum_prod_type]
    simp_rw [h6']
    let x6 : CB1 → CB2 → (Fin M₁ × Fin M₁ × Fin M₁) → (Fin M₂ × Fin M₂ × Fin M₂) → Fin (n + D) → X₁ × X₂ :=
      fun w₁ w₂ m₁ m₂ i =>
        (shiftedSym hD (fun msg => pilotEnc1 a₁ a₁' a₂ ω (col₁ msg) (fun p => interleaveWord (r := r) x₁₀ (w₁ msg) ⟨p.val, by omega⟩))
          m₁.1 m₁.2.1 m₁.2.2 D₁ hD₁ i,
         shiftedSym hD (fun msg => pilotEnc2 b₁ b₂ b₂' ω (col₂ msg) (fun p => interleaveWord (r := r) x₂₀ (w₂ msg) ⟨p.val, by omega⟩))
          m₂.1 m₂.2.1 m₂.2.2 D₂ hD₂ i)
    -- Swap `w₁, w₂` inside `m₁, m₂`
    have hswap_m :
        ∑ w₁ : CB1, ∑ w₂ : CB2, pCB1 w₁ * pCB2 w₂ *
          (((1 : ℝ) / (((M₁ * M₂ : ℕ) ^ 3 : ℕ) : ℝ)) *
            ∑ m₁ : Fin M₁ × Fin M₁ × Fin M₁, ∑ m₂ : Fin M₂ × Fin M₂ × Fin M₂,
              ∑ y : Fin (n + D) → Y,
                if interleavedFullDec W hm hd_m hn hD hwindow hC hM₁ hM₂ P₁ P₂ a₁ a₁' a₂ b₁ b₂ b₂' ω w₁ w₂ τ y ≠ (m₁.2.1, m₂.2.1)
                then (W.power (n + D)).trans (x6 w₁ w₂ m₁ m₂) y else 0) =
        ((1 : ℝ) / (((M₁ * M₂ : ℕ) ^ 3 : ℕ) : ℝ)) *
          ∑ m₁ : Fin M₁ × Fin M₁ × Fin M₁, ∑ m₂ : Fin M₂ × Fin M₂ × Fin M₂,
            ∑ w₁ : CB1, ∑ w₂ : CB2, pCB1 w₁ * pCB2 w₂ *
              ∑ y : Fin (n + D) → Y,
                if interleavedFullDec W hm hd_m hn hD hwindow hC hM₁ hM₂ P₁ P₂ a₁ a₁' a₂ b₁ b₂ b₂' ω w₁ w₂ τ y ≠ (m₁.2.1, m₂.2.1)
                then (W.power (n + D)).trans (x6 w₁ w₂ m₁ m₂) y else 0 := by
      simp_rw [← mul_assoc, mul_comm (pCB1 _ * pCB2 _) (1 / _), mul_assoc, ← Finset.mul_sum]
      congr 1; simp_rw [Finset.mul_sum]
      conv_lhs => arg 2; ext w₁; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m₁ _ => ?_
      conv_lhs => arg 2; ext w₁; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    change ∑ w₁ : CB1, ∑ w₂ : CB2, pCB1 w₁ * pCB2 w₂ *
      (((1 : ℝ) / (((M₁ * M₂ : ℕ) ^ 3 : ℕ) : ℝ)) *
        ∑ m₁ : Fin M₁ × Fin M₁ × Fin M₁, ∑ m₂ : Fin M₂ × Fin M₂ × Fin M₂,
          ∑ y : Fin (n + D) → Y,
            if interleavedFullDec W hm hd_m hn hD hwindow hC hM₁ hM₂ P₁ P₂ a₁ a₁' a₂ b₁ b₂ b₂' ω w₁ w₂ τ y ≠ (m₁.2.1, m₂.2.1)
            then (W.power (n + D)).trans (x6 w₁ w₂ m₁ m₂) y else 0) ≤ _
    rw [hswap_m]
    -- Bound each `(m₁, m₂)` by `(if isDist6 m₁ m₂ then distBound else 1)`!
    let Bnd : ℝ :=
      ((Fintype.card (PilotHyp D C) : ℝ) * γ ^ N_min) +
      3 * Real.exp (-2 * Δ ^ 2 / ((B : ℝ) * (2 * K_bd) ^ 2)) +
      (M₁ : ℝ) * (2 : ℝ) ^ (-(τ .s1)) +
      (M₂ : ℝ) * (2 : ℝ) ^ (-(τ .s2)) +
      (M₁ : ℝ) * (M₂ : ℝ) * (2 : ℝ) ^ (-(τ .s12))
    have hBnd_nn : 0 ≤ Bnd := by dsimp only [Bnd]; positivity
    have hper_6 : ∀ m₁ m₂,
        ∑ w₁ : CB1, ∑ w₂ : CB2, pCB1 w₁ * pCB2 w₂ *
          ∑ y : Fin (n + D) → Y,
            (if interleavedFullDec W hm hd_m hn hD hwindow hC hM₁ hM₂ P₁ P₂ a₁ a₁' a₂ b₁ b₂ b₂' ω w₁ w₂ τ y ≠ (m₁.2.1, m₂.2.1)
             then (W.power (n + D)).trans (x6 w₁ w₂ m₁ m₂) y else 0) ≤
        (if ¬ isDist6 m₁ m₂ then (1 : ℝ) else 0) + Bnd := fun m₁ m₂ => by
      by_cases hd6 : isDist6 m₁ m₂
      · rw [if_neg (not_not.mpr hd6), zero_add]; exact hdist_bound m₁ m₂ hd6
      · rw [if_pos hd6]
        have hle1 : ∑ w₁ : CB1, ∑ w₂ : CB2, pCB1 w₁ * pCB2 w₂ *
            ∑ y : Fin (n + D) → Y, (if interleavedFullDec W hm hd_m hn hD hwindow hC hM₁ hM₂ P₁ P₂ a₁ a₁' a₂ b₁ b₂ b₂' ω w₁ w₂ τ y ≠ (m₁.2.1, m₂.2.1)
              then (W.power (n + D)).trans (x6 w₁ w₂ m₁ m₂) y else 0) ≤ 1 := by
          calc _ ≤ ∑ w₁ : CB1, ∑ w₂ : CB2, pCB1 w₁ * pCB2 w₂ * 1 := by
                refine Finset.sum_le_sum fun w₁ _ => Finset.sum_le_sum fun w₂ _ =>
                  mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hpCB1_nn w₁) (hpCB2_nn w₂))
                calc _ ≤ ∑ y : Fin (n + D) → Y, (W.power (n + D)).trans (x6 w₁ w₂ m₁ m₂) y :=
                      Finset.sum_le_sum fun y _ => by split_ifs <;> [exact le_rfl; exact (W.power (n + D)).nonneg _ _]
                  _ = 1 := (W.power (n + D)).sum_one _
            _ = 1 := by simp_rw [mul_one, ← Finset.mul_sum, hpCB2_sum, mul_one, hpCB1_sum]
        linarith
    have hcoll_frac : ((1 : ℝ) / (((M₁ * M₂ : ℕ) ^ 3 : ℕ) : ℝ)) *
        ∑ m₁ : Fin M₁ × Fin M₁ × Fin M₁, ∑ m₂ : Fin M₂ × Fin M₂ × Fin M₂,
          (if ¬ isDist6 m₁ m₂ then (1 : ℝ) else 0) ≤
        3 * ((M₁ / C + 1 : ℕ) : ℝ) / (M₁ : ℝ) + 3 * ((M₂ / C + 1 : ℕ) : ℝ) / (M₂ : ℝ) := by
      -- `¬ isDist6 m₁ m₂` implies `m₁` collides OR `m₂` collides!
      let Coll1 := (Finset.univ : Finset (Fin M₁ × Fin M₁ × Fin M₁)).filter (fun t =>
        t.1.val % C = t.2.1.val % C ∨ t.2.1.val % C = t.2.2.val % C ∨ t.1.val % C = t.2.2.val % C)
      let Coll2 := (Finset.univ : Finset (Fin M₂ × Fin M₂ × Fin M₂)).filter (fun t =>
        t.1.val % C = t.2.1.val % C ∨ t.2.1.val % C = t.2.2.val % C ∨ t.1.val % C = t.2.2.val % C)
      have hpt_c : ∀ m₁ m₂, (if ¬ isDist6 m₁ m₂ then (1 : ℝ) else 0) ≤
          (if m₁ ∈ Coll1 then (1 : ℝ) else 0) + (if m₂ ∈ Coll2 then (1 : ℝ) else 0) := fun m₁ m₂ => by
        by_cases h : isDist6 m₁ m₂
        · rw [if_neg (not_not.mpr h)]; split_ifs <;> norm_num
        · rw [if_pos h]
          have hor : m₁ ∈ Coll1 ∨ m₂ ∈ Coll2 := by
            simp only [Coll1, Coll2, Finset.mem_filter, Finset.mem_univ, true_and, isDist6] at h ⊢
            tauto
          rcases hor with h1 | h2 <;> [rw [if_pos h1]; rw [if_pos h2]] <;> split_ifs <;> norm_num
      have hden_eq : (((M₁ * M₂ : ℕ) ^ 3 : ℕ) : ℝ) = (M₁ : ℝ) ^ 3 * (M₂ : ℝ) ^ 3 := by push_cast; rw [mul_pow]
      have hM1_ne : (M₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM₁.ne'
      have hM2_ne : (M₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM₂.ne'
      calc _ ≤ ((1 : ℝ) / (((M₁ * M₂ : ℕ) ^ 3 : ℕ) : ℝ)) *
              ∑ m₁ : Fin M₁ × Fin M₁ × Fin M₁, ∑ m₂ : Fin M₂ × Fin M₂ × Fin M₂,
                ((if m₁ ∈ Coll1 then (1 : ℝ) else 0) + (if m₂ ∈ Coll2 then (1 : ℝ) else 0)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m₁ _ => Finset.sum_le_sum fun m₂ _ => hpt_c m₁ m₂) (by positivity)
        _ = (Coll1.card : ℝ) / (M₁ : ℝ) ^ 3 + (Coll2.card : ℝ) / (M₂ : ℝ) ^ 3 := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
            rw [hden_eq]; push_cast; field_simp
        _ ≤ 3 * ((M₁ / C + 1 : ℕ) : ℝ) / (M₁ : ℝ) + 3 * ((M₂ / C + 1 : ℕ) : ℝ) / (M₂ : ℝ) := by
            have hc1 : (Coll1.card : ℝ) ≤ 3 * (M₁ : ℝ) * (M₁ : ℝ) * ((M₁ / C + 1 : ℕ) : ℝ) := by
              exact_mod_cast color_collision_triple_card_le (M := M₁) hC
            have hc2 : (Coll2.card : ℝ) ≤ 3 * (M₂ : ℝ) * (M₂ : ℝ) * ((M₂ / C + 1 : ℕ) : ℝ) := by
              exact_mod_cast color_collision_triple_card_le (M := M₂) hC
            have h1 : (Coll1.card : ℝ) / (M₁ : ℝ) ^ 3 ≤ 3 * ((M₁ / C + 1 : ℕ) : ℝ) / (M₁ : ℝ) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            have h2 : (Coll2.card : ℝ) / (M₂ : ℝ) ^ 3 ≤ 3 * ((M₂ / C + 1 : ℕ) : ℝ) / (M₂ : ℝ) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            linarith
    calc _ ≤ ((1 : ℝ) / (((M₁ * M₂ : ℕ) ^ 3 : ℕ) : ℝ)) *
            ∑ m₁ : Fin M₁ × Fin M₁ × Fin M₁, ∑ m₂ : Fin M₂ × Fin M₂ × Fin M₂,
              ((if ¬ isDist6 m₁ m₂ then (1 : ℝ) else 0) + Bnd) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m₁ _ => Finset.sum_le_sum fun m₂ _ => hper_6 m₁ m₂) (by positivity)
      _ = ((1 : ℝ) / (((M₁ * M₂ : ℕ) ^ 3 : ℕ) : ℝ)) *
            (∑ m₁ : Fin M₁ × Fin M₁ × Fin M₁, ∑ m₂ : Fin M₂ × Fin M₂ × Fin M₂, (if ¬ isDist6 m₁ m₂ then (1 : ℝ) else 0)) + Bnd := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
          have hden_pos : (0 : ℝ) < (((M₁ * M₂ : ℕ) ^ 3 : ℕ) : ℝ) := by positivity
          have hcard : (M₁ : ℝ) * ((M₁ : ℝ) * (M₁ : ℝ)) * ((M₂ : ℝ) * ((M₂ : ℝ) * (M₂ : ℝ))) = (((M₁ * M₂ : ℕ) ^ 3 : ℕ) : ℝ) := by
            push_cast; ring
          rw [mul_add]; congr 1
          have : (M₁ : ℝ) * ((M₁ : ℝ) * (M₁ : ℝ)) * ((M₂ : ℝ) * ((M₂ : ℝ) * (M₂ : ℝ)) * Bnd) =
              (((M₁ * M₂ : ℕ) ^ 3 : ℕ) : ℝ) * Bnd := by rw [← hcard]; ring
          push_cast; rw [this]; field_simp; push_cast; ring
      _ ≤ _ := by linarith
  -- Sum `hsingle_delay` over all `(D + 1)²` delay pairs and extract ONE deterministic `(words₁, words₂)`!
  have hsum_all : ∑ w₁ : CB1, ∑ w₂ : CB2, pCB1 w₁ * pCB2 w₂ *
      ∑ D₁ : Fin (D + 1), ∑ D₂ : Fin (D + 1),
        asyncMacBlockError W hD
          (fun msg => pilotEnc1 a₁ a₁' a₂ ω (col₁ msg) (fun p => interleaveWord (r := r) x₁₀ (w₁ msg) ⟨p.val, by omega⟩))
          (fun msg => pilotEnc2 b₁ b₂ b₂' ω (col₂ msg) (fun p => interleaveWord (r := r) x₂₀ (w₂ msg) ⟨p.val, by omega⟩))
          (interleavedFullDec W hm hd_m hn hD hwindow hC hM₁ hM₂ P₁ P₂ a₁ a₁' a₂ b₁ b₂ b₂' ω w₁ w₂ τ)
          D₁.val D₂.val (Nat.lt_succ_iff.mp D₁.isLt) (Nat.lt_succ_iff.mp D₂.isLt) ≤ ε := by
    have hswap : ∑ w₁ : CB1, ∑ w₂ : CB2, pCB1 w₁ * pCB2 w₂ *
          ∑ D₁ : Fin (D + 1), ∑ D₂ : Fin (D + 1),
            asyncMacBlockError W hD
              (fun msg => pilotEnc1 a₁ a₁' a₂ ω (col₁ msg) (fun p => interleaveWord (r := r) x₁₀ (w₁ msg) ⟨p.val, by omega⟩))
              (fun msg => pilotEnc2 b₁ b₂ b₂' ω (col₂ msg) (fun p => interleaveWord (r := r) x₂₀ (w₂ msg) ⟨p.val, by omega⟩))
              (interleavedFullDec W hm hd_m hn hD hwindow hC hM₁ hM₂ P₁ P₂ a₁ a₁' a₂ b₁ b₂ b₂' ω w₁ w₂ τ)
              D₁.val D₂.val (Nat.lt_succ_iff.mp D₁.isLt) (Nat.lt_succ_iff.mp D₂.isLt) =
        ∑ D₁ : Fin (D + 1), ∑ D₂ : Fin (D + 1), ∑ w₁ : CB1, ∑ w₂ : CB2, pCB1 w₁ * pCB2 w₂ *
          asyncMacBlockError W hD
            (fun msg => pilotEnc1 a₁ a₁' a₂ ω (col₁ msg) (fun p => interleaveWord (r := r) x₁₀ (w₁ msg) ⟨p.val, by omega⟩))
            (fun msg => pilotEnc2 b₁ b₂ b₂' ω (col₂ msg) (fun p => interleaveWord (r := r) x₂₀ (w₂ msg) ⟨p.val, by omega⟩))
            (interleavedFullDec W hm hd_m hn hD hwindow hC hM₁ hM₂ P₁ P₂ a₁ a₁' a₂ b₁ b₂ b₂' ω w₁ w₂ τ)
            D₁.val D₂.val (Nat.lt_succ_iff.mp D₁.isLt) (Nat.lt_succ_iff.mp D₂.isLt) := by
      simp_rw [Finset.mul_sum]
      conv_lhs => arg 2; ext w₁; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun D₁ _ => ?_
      conv_lhs => arg 2; ext w₁; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [hswap]
    calc _ ≤ ∑ _D₁ : Fin (D + 1), ∑ _D₂ : Fin (D + 1), _ :=
          Finset.sum_le_sum fun D₁ _ => Finset.sum_le_sum fun D₂ _ =>
            hsingle_delay D₁.val D₂.val (Nat.lt_succ_iff.mp D₁.isLt) (Nat.lt_succ_iff.mp D₂.isLt)
      _ = ((D + 1 : ℝ) ^ 2) * _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ ε := hbudget
  -- By averaging, there exists `(w₁, w₂)` with `∑_{D₁, D₂} err(D₁, D₂) ≤ ε`!
  have hex : ∃ (w₁ : CB1) (w₂ : CB2),
      ∑ D₁ : Fin (D + 1), ∑ D₂ : Fin (D + 1),
        asyncMacBlockError W hD
          (fun msg => pilotEnc1 a₁ a₁' a₂ ω (col₁ msg) (fun p => interleaveWord (r := r) x₁₀ (w₁ msg) ⟨p.val, by omega⟩))
          (fun msg => pilotEnc2 b₁ b₂ b₂' ω (col₂ msg) (fun p => interleaveWord (r := r) x₂₀ (w₂ msg) ⟨p.val, by omega⟩))
          (interleavedFullDec W hm hd_m hn hD hwindow hC hM₁ hM₂ P₁ P₂ a₁ a₁' a₂ b₁ b₂ b₂' ω w₁ w₂ τ)
          D₁.val D₂.val (Nat.lt_succ_iff.mp D₁.isLt) (Nat.lt_succ_iff.mp D₂.isLt) ≤ ε := by
    by_contra hall; push_neg at hall
    have hgt : ε < ∑ w₁ : CB1, ∑ w₂ : CB2, pCB1 w₁ * pCB2 w₂ *
        ∑ D₁ : Fin (D + 1), ∑ D₂ : Fin (D + 1),
          asyncMacBlockError W hD
            (fun msg => pilotEnc1 a₁ a₁' a₂ ω (col₁ msg) (fun p => interleaveWord (r := r) x₁₀ (w₁ msg) ⟨p.val, by omega⟩))
            (fun msg => pilotEnc2 b₁ b₂ b₂' ω (col₂ msg) (fun p => interleaveWord (r := r) x₂₀ (w₂ msg) ⟨p.val, by omega⟩))
            (interleavedFullDec W hm hd_m hn hD hwindow hC hM₁ hM₂ P₁ P₂ a₁ a₁' a₂ b₁ b₂ b₂' ω w₁ w₂ τ)
            D₁.val D₂.val (Nat.lt_succ_iff.mp D₁.isLt) (Nat.lt_succ_iff.mp D₂.isLt) := by
      -- Since `∑_{w₁, w₂} pCB1 w₁ * pCB2 w₂ = 1`, there exists `(w₁₀, w₂₀)` with `pCB1 w₁₀ * pCB2 w₂₀ > 0`!
      have hex_pos : ∃ w₁ : CB1, ∃ w₂ : CB2, 0 < pCB1 w₁ * pCB2 w₂ := by
        by_contra h0; push_neg at h0
        have hsum0 : ∑ w₁ : CB1, ∑ w₂ : CB2, pCB1 w₁ * pCB2 w₂ = 0 :=
          Finset.sum_eq_zero fun w₁ _ => Finset.sum_eq_zero fun w₂ _ =>
            le_antisymm (h0 w₁ w₂) (mul_nonneg (hpCB1_nn w₁) (hpCB2_nn w₂))
        have hsum1 : ∑ w₁ : CB1, ∑ w₂ : CB2, pCB1 w₁ * pCB2 w₂ = 1 := by
          simp_rw [← Finset.mul_sum, hpCB2_sum, mul_one, hpCB1_sum]
        linarith
      obtain ⟨w₁₀, w₂₀, hpos⟩ := hex_pos
      calc ε = ∑ w₁ : CB1, ∑ w₂ : CB2, pCB1 w₁ * pCB2 w₂ * ε := by
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hpCB2_sum, mul_one, hpCB1_sum, one_mul]
        _ < ∑ w₁ : CB1, ∑ w₂ : CB2, pCB1 w₁ * pCB2 w₂ * _ := by
            apply Finset.sum_lt_sum
            · intro w₁ _; exact Finset.sum_le_sum fun w₂ _ =>
                mul_le_mul_of_nonneg_left (hall w₁ w₂).le (mul_nonneg (hpCB1_nn w₁) (hpCB2_nn w₂))
            · refine ⟨w₁₀, Finset.mem_univ _, Finset.sum_lt_sum
                (fun w₂ _ => mul_le_mul_of_nonneg_left (hall w₁₀ w₂).le (mul_nonneg (hpCB1_nn w₁₀) (hpCB2_nn w₂)))
                ⟨w₂₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hall w₁₀ w₂₀) hpos⟩⟩
    linarith
  obtain ⟨w₁, w₂, hw⟩ := hex
  refine ⟨w₁, w₂, fun D₁ D₂ hD₁ hD₂ => ?_⟩
  have hnn_err : ∀ (d₁ d₂ : Fin (D + 1)), 0 ≤ asyncMacBlockError W hD
      (fun msg => pilotEnc1 a₁ a₁' a₂ ω (col₁ msg) (fun p => interleaveWord (r := r) x₁₀ (w₁ msg) ⟨p.val, by omega⟩))
      (fun msg => pilotEnc2 b₁ b₂ b₂' ω (col₂ msg) (fun p => interleaveWord (r := r) x₂₀ (w₂ msg) ⟨p.val, by omega⟩))
      (interleavedFullDec W hm hd_m hn hD hwindow hC hM₁ hM₂ P₁ P₂ a₁ a₁' a₂ b₁ b₂ b₂' ω w₁ w₂ τ)
      d₁.val d₂.val (Nat.lt_succ_iff.mp d₁.isLt) (Nat.lt_succ_iff.mp d₂.isLt) := fun d₁ d₂ => by
    unfold asyncMacBlockError; split_ifs
    · exact le_rfl
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact (W.power (n + D)).nonneg _ _; exact le_rfl])
  have hs1 := Finset.single_le_sum (f := fun d₂ : Fin (D + 1) => asyncMacBlockError W hD _ _ _ D₁ d₂.val hD₁ (Nat.lt_succ_iff.mp d₂.isLt))
    (fun d₂ _ => hnn_err ⟨D₁, Nat.lt_succ_of_le hD₁⟩ d₂) (Finset.mem_univ ⟨D₂, Nat.lt_succ_of_le hD₂⟩)
  have hs2 := Finset.single_le_sum (f := fun d₁ : Fin (D + 1) => ∑ d₂ : Fin (D + 1), asyncMacBlockError W hD _ _ _ d₁.val d₂.val (Nat.lt_succ_iff.mp d₁.isLt) (Nat.lt_succ_iff.mp d₂.isLt))
    (fun d₁ _ => Finset.sum_nonneg fun d₂ _ => hnn_err d₁ d₂) (Finset.mem_univ ⟨D₁, Nat.lt_succ_of_le hD₁⟩)
  exact le_trans hs1 (le_trans hs2 hw)

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
