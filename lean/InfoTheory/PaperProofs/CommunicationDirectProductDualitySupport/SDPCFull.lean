import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.Achieve
import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.SDPC

/-! Theorem 3, directions (1)/(2) ⟹ (4) and (1)/(2) ⟹ (5). These use Part 2 of Theorem 1 (the
exact exponent), hence the cited Csiszár–Körner Lemma 2.5. -/

namespace InfoTheory.PaperProofs.CommunicationDirectProductDuality

open InfoTheory InfoTheory.Bridge Filter Topology

noncomputable section

/-- A uniform finite-`k` bound `p_k(⌊k r⌋) < 2^{-c k}` forces `E_f(r) ≥ c`. -/
lemma Ef_ge_of_pk {𝒳 𝒴 : Type} [Fintype 𝒳] [Fintype 𝒴] [Nonempty 𝒳] [Nonempty 𝒴]
    (hck : CKShellBound) (f : 𝒳 → 𝒴 → Bool) (c : OutConv) {r c₁ : ℝ} (hr : 0 ≤ r)
    (h : ∀ k : ℕ, 1 ≤ k → pk f c k ⌊(k : ℝ) * r⌋₊ < (2 : ℝ) ^ (-(c₁ * k))) :
    c₁ ≤ Ef f c r := by
  classical
  refine ge_of_tendsto (exact_exponent hck f c hr) ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hp : 0 < pk f c k ⌊(k : ℝ) * r⌋₊ := pk_pos f c
  have hl := Real.log_lt_log hp (h k hk)
  rw [Real.log_rpow (by norm_num)] at hl
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 : log2 (pk f c k ⌊(k : ℝ) * r⌋₊) < -(c₁ * k) := by
    unfold log2; rw [div_lt_iff₀ hl2]; linarith
  have e : -(1 / (k : ℝ)) * log2 (pk f c k ⌊(k : ℝ) * r⌋₊) =
      (-log2 (pk f c k ⌊(k : ℝ) * r⌋₊)) / k := by ring
  rw [e, le_div_iff₀ hkpos]
  linarith

/-- **Theorem 3, (1)/(2) ⟹ (4).** Given the cited Csiszár–Körner Lemma 2.5, the SDPC under
`Bob-only` (resp. `Both-local`) output implies the constrained single-copy criterion. -/
theorem constrained_of_sdpc (hck : CKShellBound) (c : OutConv) (h : SDPC c) : Constrained c := by
  obtain ⟨c₁, c', hc₁, hc', hS⟩ := h
  refine ⟨c₁ / 2, c' / 2, by positivity, by positivity, fun 𝒳 𝒴 _ _ _ _ f hR ε hε => ?_⟩
  have hR1 : (1 : ℝ) ≤ Rthird f c := by exact_mod_cast hR
  set R : ℝ := (Rthird f c : ℝ) with hRdef
  set r : ℝ := c' * R / 2 with hrdef
  have hr : 0 ≤ r := by positivity
  have hE : c₁ ≤ Ef f c r := Ef_ge_of_pk hck f c hr fun k hk => by
    refine hS 𝒳 𝒴 f k _ hk ?_
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hpos : 0 < c' * k * R := by positivity
    calc (⌊(k : ℝ) * r⌋₊ : ℝ) ≤ k * r := Nat.floor_le (by positivity)
      _ = c' * k * R / 2 := by rw [hrdef]; ring
      _ < c' * k * R := by linarith
  rw [Ef_eq_sSup_EfMu] at hE
  obtain ⟨_, ⟨μ, rfl⟩, hμ⟩ := exists_lt_of_lt_csSup (range_mu_nonempty _)
    (show c₁ / 2 < sSup (Set.range fun μ : ProbDist (𝒳 × 𝒴) => EfMu f c μ r) by linarith)
  refine ⟨μ, fun A hL => ?_⟩
  have h1 : EfMu f c μ r ≤ max (A.L f c) (A.U f c - r) := csInf_le (EfMu_bdd f c μ r) ⟨A, rfl⟩
  have h2 : c₁ / 2 < A.U f c - r := by
    rcases le_total (A.L f c) (A.U f c - r) with h | h
    · rw [max_eq_right h] at h1; linarith
    · rw [max_eq_left h] at h1; linarith
  have : c' / 2 * R = r := by rw [hrdef]; ring
  linarith

/-- **Theorem 3, (1)/(2) ⟹ (5).** Given the cited Csiszár–Körner Lemma 2.5, the SDPC under
`Bob-only` (resp. `Both-local`) output implies the unconstrained scalar criterion. -/
theorem scalar_of_sdpc (hck : CKShellBound) (c : OutConv) (h : SDPC c) : Scalar c :=
  scalar_of_constrained c (constrained_of_sdpc hck c h)

/-- **Theorem 3 (for `Bob-only` and `Both-local`).** Given the cited Csiszár–Körner Lemma 2.5,
the SDPC, the constrained criterion, and the scalar criterion are equivalent. -/
theorem sdpc_tfae (hck : CKShellBound) (c : OutConv) :
    (SDPC c ↔ Constrained c) ∧ (SDPC c ↔ Scalar c) :=
  ⟨⟨constrained_of_sdpc hck c, sdpc_of_constrained c⟩, ⟨scalar_of_sdpc hck c, sdpc_of_scalar c⟩⟩

end

end InfoTheory.PaperProofs.CommunicationDirectProductDuality
