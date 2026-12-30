import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.Covers

/-! Corollary 1 for arbitrary unions of orbit codes: overlaps and distinct
groups are allowed. The uniform orbital converse (Theorem 1) is the only
hypothesis. -/

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open InfoTheory
open InfoTheory.Problems.OrbitalCodesCapacity
open InfoTheory.Known.Certificates.OrbitalCodesCapacity
open Filter Set
open scoped BigOperators Topology

variable {n m : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)

/-- Finite-length form: at most `2^{n(μ+δ)}` orbits, at least `2^{n(C-δ)}`
distinct codewords, and success at most `η` on every orbit of size at least
`2^{n(C-g)}` give success at most `2^{n(μ+2δ-g)} + η` on the union. -/
theorem orbitCodeUnion_rate_bound_of_cover {g μ δ η : ℝ} (hη : 0 ≤ η)
    (v : Fin m → Fin n → Bool) (G : Fin m → Subgroup (Equiv.Perm (Fin n)))
    (hnum : (m : ℝ) ≤ (2 : ℝ)^((n : ℝ)*(μ+δ)))
    (hcard : (2 : ℝ)^((n : ℝ)*(1-binaryEntropy p-δ)) ≤ ((orbitCodeUnion v G).card : ℝ))
    (hlarge : ∀ i, (2 : ℝ)^((n : ℝ)*(1-binaryEntropy p-g)) ≤ ((orbitCode (v i) (G i)).card : ℝ) →
      1 - codeMinError p hp0 hp1 (orbitCode (v i) (G i)) ≤ η) :
    1 - codeMinError p hp0 hp1 (orbitCodeUnion v G) ≤ (2 : ℝ)^((n : ℝ)*(μ+2*δ-g)) + η := by
  let U := orbitCodeUnion v G
  let K : ℝ := (2 : ℝ)^((n : ℝ)*(1-binaryEntropy p-g))
  have hden : 0 < (2 : ℝ)^((n : ℝ)*(1-binaryEntropy p-δ)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hUpos : (0 : ℝ) < U.card := hden.trans_le hcard
  have hU : U.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hUpos)
  have hK : 0 < K := Real.rpow_pos_of_pos (by norm_num) _
  have hbound := orbitCodeUnion_success_le_of_cover p hp0 hp1 v G hU hK.le hη hlarge
  have hratio : (m : ℝ) * K / U.card ≤ (2 : ℝ)^((n : ℝ)*(μ+2*δ-g)) := by
    calc
      _ ≤ ((2 : ℝ)^((n : ℝ)*(μ+δ)) * K) / U.card :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnum hK.le) hUpos.le
      _ ≤ ((2 : ℝ)^((n : ℝ)*(μ+δ)) * K) / ((2 : ℝ)^((n : ℝ)*(1-binaryEntropy p-δ))) :=
        div_le_div_of_nonneg_left (mul_nonneg (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)) hK.le)
          hden hcard
      _ = _ := by
        dsimp [K]
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring
  exact hbound.trans (add_le_add hratio le_rfl)

/-- **Corollary 1 for arbitrary unions.** Under the uniform orbital converse
with gap `g`, every sequence of unions of at most `2^{n(μ+o(1))}` orbit codes
(arbitrary, possibly distinct groups; overlaps allowed) with `μ < g` and
rate at least `C(p) - o(1)` has optimal success tending to zero. -/
theorem orbitCodeUnion_tendsto_zero_of_cover {g μ : ℝ}
    (hu : UniformOrbitalConverse p hp0 hp1 g) (hμ : μ < g)
    (M : ℕ → ℕ) (v : (n : ℕ) → Fin (M n) → Fin n → Bool)
    (G : (n : ℕ) → Fin (M n) → Subgroup (Equiv.Perm (Fin n)))
    (hnum : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, (M n : ℝ) ≤ (2 : ℝ)^((n : ℝ)*(μ+δ)))
    (hrate : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, (2 : ℝ)^((n : ℝ)*(1-binaryEntropy p-δ)) ≤
      ((orbitCodeUnion (v n) (G n)).card : ℝ)) :
    Tendsto (fun n => 1 - codeMinError p hp0 hp1 (orbitCodeUnion (v n) (G n))) atTop (𝓝 0) := by
  let δ := (g-μ)/4
  have hδ : 0 < δ := div_pos (sub_pos.mpr hμ) (by norm_num)
  let α : ℝ := (2 : ℝ)^(μ+2*δ-g)
  have hα : 0 < α := Real.rpow_pos_of_pos (by norm_num) _
  have hα₁ : α < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
    (by dsimp [δ]; linarith only [hμ])
  have ht : Tendsto (fun n : ℕ => α^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hα.le hα₁
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hε' : 0 < ε/2 := half_pos hε
  obtain ⟨N,hN⟩ := hu (ε/2) hε'
  have hpow : ∀ᶠ n : ℕ in atTop, α^n < ε/2 := ht.eventually (Iio_mem_nhds hε')
  filter_upwards [eventually_ge_atTop N, hnum δ hδ, hrate δ hδ, hpow]
    with n hn hMn hcard hAn
  let U := orbitCodeUnion (v n) (G n)
  have hbound := orbitCodeUnion_rate_bound_of_cover p hp0 hp1 hε'.le (v n) (G n)
    hMn hcard (fun i hi => hN n hn (v n i) (G n i) hi)
  have heq : (2 : ℝ)^((n : ℝ)*(μ+2*δ-g)) = α^n := by
    rw [mul_comm, Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  have hsmall : α^n + ε/2 < ε := by linarith only [hAn]
  change dist (1-codeMinError p hp0 hp1 U) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr (codeMinError_le_one p hp0 hp1 U))]
  rw [heq] at hbound
  exact hbound.trans_lt hsmall

end InfoTheory.PaperProofs.OrbitalCodesBscConverse
