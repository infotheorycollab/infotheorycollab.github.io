import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.Theorem1

/-! Theorem 1, Part 1, floor form: `-(1/k) log₂ p_k(⌊k r⌋) ≥ E_f(r)` for every `k ≥ 1`, `r ≥ 0`. -/

namespace InfoTheory.PaperProofs.CommunicationDirectProductDuality

open InfoTheory InfoTheory.Bridge

noncomputable section

variable {𝒳 𝒴 : Type} [Fintype 𝒳] [Fintype 𝒴] {k C : ℕ}

/-- `E_f(r) ≤ (1/k) log₂ (1/p)` for every protocol with `C ≤ k r` bits and worst-case success
`p > 0`. -/
lemma Ef_le_of_protocol_rate [NeZero k] (f : 𝒳 → 𝒴 → Bool) (c : OutConv) (pc : KProt 𝒳 𝒴 k C)
    (r : ℝ) (hCr : (C : ℝ) ≤ k * r) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1)
    (hsucc : ∀ x y, p ≤ pc.succProb c x y (fk f x y)) :
    Ef f c r ≤ log2 (1 / p) / k := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have hlog : 0 ≤ log2 (1 / p) := by
    unfold log2
    exact div_nonneg (Real.log_nonneg (by rw [le_div_iff₀ hp]; linarith))
      (Real.log_pos (by norm_num)).le
  unfold Ef
  refine Real.sSup_le ?_ (div_nonneg hlog hk.le)
  rintro _ ⟨μ, rfl⟩
  obtain ⟨A, hL, hU⟩ := protocol_converse pc f c p hp hsucc μ
  have hbdd : BddBelow (Set.range fun A : AuxSeq μ => max (A.L f c) (A.U f c - r)) :=
    ⟨0, by rintro _ ⟨B, rfl⟩; exact le_max_of_le_left (AuxSeq.L_nonneg B f c)⟩
  refine (csInf_le hbdd ⟨A, rfl⟩).trans (max_le ?_ ?_)
  · rw [le_div_iff₀ hk]; linarith
  · rw [le_div_iff₀ hk]; nlinarith

/-- `p_k(C) ≤ 2^{-k E_f(r)}` whenever `C ≤ k r`. -/
theorem pk_le_rate [NeZero k] (f : 𝒳 → 𝒴 → Bool) (c : OutConv) (r : ℝ) (hCr : (C : ℝ) ≤ k * r) :
    pk f c k C ≤ (2 : ℝ) ^ (-(k : ℝ) * Ef f c r) := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  unfold pk
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨pc, rfl⟩
  change worst f c pc ≤ _
  by_cases hw : worst f c pc ≤ 0
  · exact hw.trans (by positivity)
  push_neg at hw
  obtain ⟨xy⟩ : Nonempty ((Fin k → 𝒳) × (Fin k → 𝒴)) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : worst f c pc = 0 := Real.iInf_of_isEmpty _
    linarith
  have hw1 : worst f c pc ≤ 1 :=
    (worst_le f c pc xy.1 xy.2).trans (succProb_le_one c pc _ _ _)
  have hE := Ef_le_of_protocol_rate f c pc r hCr (worst f c pc) hw hw1 (worst_le f c pc)
  have hl : log2 (1 / worst f c pc) = -log2 (worst f c pc) := by
    unfold log2; rw [one_div, Real.log_inv]; ring
  rw [hl, le_div_iff₀ hk] at hE
  have h2 : (2 : ℝ) ^ log2 (worst f c pc) = worst f c pc :=
    Real.rpow_logb (by norm_num) (by norm_num) hw
  rw [← h2]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- **Theorem 1, Part 1 (floor form).** `-(1/k) log₂ p_k(⌊k r⌋) ≥ E_f(r)` for `k ≥ 1`, `r ≥ 0`. -/
theorem converse_floor [NeZero k] [Nonempty 𝒳] [Nonempty 𝒴] (f : 𝒳 → 𝒴 → Bool) (c : OutConv)
    (r : ℝ) (hr : 0 ≤ r) :
    Ef f c r ≤ -(1 / (k : ℝ)) * log2 (pk f c k ⌊(k : ℝ) * r⌋₊) := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have hfl : ((⌊(k : ℝ) * r⌋₊ : ℕ) : ℝ) ≤ k * r := Nat.floor_le (mul_nonneg hk.le hr)
  have h1 := Real.log_le_log (pk_pos (k := k) (C := ⌊(k : ℝ) * r⌋₊) f c)
    (pk_le_rate (k := k) f c r hfl)
  rw [Real.log_rpow (by norm_num)] at h1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 : log2 (pk f c k ⌊(k : ℝ) * r⌋₊) ≤ -(k : ℝ) * Ef f c r := by
    unfold log2; rw [div_le_iff₀ hl2]; exact h1
  rw [neg_mul, one_div, ← div_eq_inv_mul, le_neg, div_le_iff₀ hk]
  linarith

end

end InfoTheory.PaperProofs.CommunicationDirectProductDuality
