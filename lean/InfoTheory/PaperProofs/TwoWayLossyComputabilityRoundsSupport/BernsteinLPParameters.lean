import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinLPAndComputability

/-! # Executable rational choices of the Bernstein meshes -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

theorem omegaAff_mono_slope (k l : ℕ) {A A' v : ℝ} (hA : A ≤ A') (hv : 0 ≤ v) :
    omegaAff k l A v ≤ omegaAff k l A' v := by
  simp only [omegaAff_eq]
  gcongr

/-- A rational upper bound on the continuity slope can be used to compute the meshes
even when the slope itself contains logarithms. -/
def BernsteinLPParams.weakenSlope {k l : ℕ} {A A' M0 ε : ℝ} (p : BernsteinLPParams k l A' M0 ε)
    (hA0 : 0 ≤ A) (hA : A ≤ A') : BernsteinLPParams k l A M0 ε where
  hε0 := p.hε0
  hε1 := p.hε1
  hM0_pos := p.hM0_pos
  hA0_nn := hA0
  η := p.η
  hη_pos := p.hη_pos
  hη_le := p.hη_le
  hη_mod := (omegaAff_mono_slope k l hA (mul_nonneg (by norm_num) p.hη_pos.le)).trans p.hη_mod
  n := p.n
  hn2 := p.hn2
  hn_bern := p.hn_bern
  N := p.N
  hN1 := p.hN1
  J := p.J
  hJ1 := p.hJ1
  hmesh1 := (add_le_add le_rfl
    (omegaAff_mono_slope k l hA (by positivity : (0 : ℝ) ≤ 1 / (p.N : ℝ)))).trans p.hmesh1
  hmesh2 := p.hmesh2

structure RationalBernsteinMeshes where
  eta : ℚ
  n : ℕ
  N : ℕ
  J : ℕ

/-- The exact degree and mesh computation from the manuscript uses rational operations
and ceilings only. -/
def rationalBernsteinMeshes (k l : ℕ) (A0 M0 ε : ℚ) : RationalBernsteinMeshes :=
  let d : ℚ := ((k - 1) + (l - 1) : ℕ)
  let eta : ℚ := min (1 / 4) (ε ^ 2 / (1024 * ((k + l : ℕ) : ℚ) * (A0 + 8) ^ 2))
  let α := ε / (16 * (d + 1))
  let ρ := eta / (4 * (d + 1) ^ 2)
  let B0 := M0 * (46 : ℚ) ^ 3 * ρ ^ (-3 : ℤ)
  let τ := min (ε / 16) (α / (2 * d))
  let n := max 2 (Nat.ceil ((3 * B0 * (d + 1) / τ) ^ 2))
  let U := M0 + 1
  let N1 := Nat.ceil (32 * U * (n : ℚ) * d / ε)
  let N2 := Nat.ceil (1 / (2 * eta))
  let N3 := Nat.ceil (32 * U * (n : ℚ) ^ 3 * d ^ 3 / α)
  let J := max 1 (Nat.ceil (32 * U * (n : ℚ) ^ 2 * d ^ 2 / α))
  ⟨eta, n, max 1 (max N1 (max N2 N3)), J⟩

private theorem natCeil_ratCast (q : ℚ) : Nat.ceil (q : ℝ) = Nat.ceil q :=
  Nat.map_ceil (Rat.castHom ℝ) Rat.cast_strictMono q

set_option maxHeartbeats 400000 in
/-- The mesh values used in the analytic LP proof coincide with the executable rational
values. -/
theorem rationalBernsteinMeshes_eq {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hd : 1 ≤ (k - 1) + (l - 1)) {A0 M0 ε : ℚ}
    (hA0 : 0 ≤ (A0 : ℝ)) (hM0 : 0 < (M0 : ℝ))
    (hε0 : 0 < (ε : ℝ)) (hε1 : (ε : ℝ) ≤ 1) :
    let p := mkBernsteinLPParams hk hl hd hε0 hε1 hM0 hA0
    let r := rationalBernsteinMeshes k l A0 M0 ε
    (r.eta : ℝ) = p.η ∧ r.n = p.n ∧ r.N = p.N ∧ r.J = p.J := by
  let d : ℝ := ((k - 1) + (l - 1) : ℕ)
  let α := (ε : ℝ) / (16 * (d + 1))
  let U := (M0 : ℝ) + 1
  have hform :
      let p := mkBernsteinLPParams hk hl hd hε0 hε1 hM0 hA0
      let ρ := p.η / (4 * (d + 1) ^ 2)
      let B0 := (M0 : ℝ) * (46 : ℝ) ^ 3 * ρ ^ (-3 : ℤ)
      let τ := min ((ε : ℝ) / 16) (α / (2 * d))
      p.η = min (1 / 4 : ℝ) ((ε : ℝ) ^ 2 / (1024 * ((k + l : ℕ) : ℝ) * ((A0 : ℝ) + 8) ^ 2)) ∧
        p.n = max 2 (Nat.ceil ((3 * B0 * (d + 1) / τ) ^ 2)) ∧
        p.N = max 1 (max (Nat.ceil (32 * U * (p.n : ℝ) * d / (ε : ℝ)))
          (max (Nat.ceil (1 / (2 * p.η))) (Nat.ceil (32 * U * (p.n : ℝ) ^ 3 * d ^ 3 / α)))) ∧
        p.J = max 1 (Nat.ceil (32 * U * (p.n : ℝ) ^ 2 * d ^ 2 / α)) :=
    ⟨rfl, rfl, rfl, rfl⟩
  dsimp only at hform ⊢
  generalize hmk : mkBernsteinLPParams hk hl hd hε0 hε1 hM0 hA0 = p at hform ⊢
  rcases hform with ⟨hetaFormula, hnFormula, hNFormula, hJFormula⟩
  let r := rationalBernsteinMeshes k l A0 M0 ε
  change (r.eta : ℝ) = p.η ∧ r.n = p.n ∧ r.N = p.N ∧ r.J = p.J
  let dQ : ℚ := ((k - 1) + (l - 1) : ℕ)
  let αQ := ε / (16 * (dQ + 1))
  let UQ := M0 + 1
  let ρQ := r.eta / (4 * (dQ + 1) ^ 2)
  let B0Q := M0 * (46 : ℚ) ^ 3 * ρQ ^ (-3 : ℤ)
  let τQ := min (ε / 16) (αQ / (2 * dQ))
  have heta : (r.eta : ℝ) = p.η := by
    rw [hetaFormula]
    change ((min (1 / 4 : ℚ) (ε ^ 2 / (1024 * ((k + l : ℕ) : ℚ) * (A0 + 8) ^ 2)) : ℚ) : ℝ) = _
    simp [Rat.cast_min]
  have hdQ : (dQ : ℝ) = d := by simp [dQ, d]
  have hαQ : (αQ : ℝ) = α := by simp [αQ, α, hdQ]
  have hUQ : (UQ : ℝ) = U := by simp [UQ, U]
  have hn : r.n = p.n := by
    have hr : r.n = max 2 (Nat.ceil ((3 * B0Q * (dQ + 1) / τQ) ^ 2)) := rfl
    rw [hr, hnFormula, ← natCeil_ratCast]
    simp [B0Q, ρQ, τQ, Rat.cast_min, hdQ, hαQ, heta]
  have hN : r.N = p.N := by
    have hr : r.N = max 1 (max (Nat.ceil (32 * UQ * (r.n : ℚ) * dQ / ε))
        (max (Nat.ceil (1 / (2 * r.eta))) (Nat.ceil (32 * UQ * (r.n : ℚ) ^ 3 * dQ ^ 3 / αQ)))) := rfl
    rw [hr, hNFormula]
    simp only [← natCeil_ratCast, Rat.cast_div, Rat.cast_mul, Rat.cast_one, Rat.cast_natCast,
      Rat.cast_pow, Rat.cast_ofNat, hdQ, hUQ, hαQ, hn, heta]
  have hJ : r.J = p.J := by
    have hr : r.J = max 1 (Nat.ceil (32 * UQ * (r.n : ℚ) ^ 2 * dQ ^ 2 / αQ)) := rfl
    rw [hr, hJFormula, ← natCeil_ratCast]
    simp [hdQ, hUQ, hαQ, hn]
  exact ⟨heta, hn, hN, hJ⟩

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
