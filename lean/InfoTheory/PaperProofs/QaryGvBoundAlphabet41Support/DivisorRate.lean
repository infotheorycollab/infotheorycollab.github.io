import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.DivisorEnsemble

open Filter Finset
open scoped BigOperators Classical Topology

namespace InfoTheory.PaperProofs.QaryGvBoundAlphabet41

/-- With the tower's zeta and class-number limits, the two exponents used
by expurgation come from the exact uniform inclusion probability and the
prefix-sensitive coefficient bound. -/
theorem divisorEnsembleExponents {a θ : ℝ} (hθ : 0 < θ) (n m g : ℕ → ℕ)
    (hn : Tendsto (fun k => (n k : ℝ)) atTop atTop)
    (hn₀ : ∀ k, 0 < n k) (hmg : ∀ k, g k ≤ m k)
    (hm : Tendsto (fun k => (m k : ℝ) / n k) atTop (𝓝 a))
    (hg : Tendsto (fun k => (g k : ℝ) / n k) atTop (𝓝 (1/6)))
    (Z J : ℕ → ℝ) (hZ : ∀ k, 0 < Z k) (hJ : ∀ k, 0 < J k)
    (hz : Tendsto (fun k => Real.log (Z k) / n k) atTop
      (𝓝 (-Real.log (1 - Real.exp (-θ) / 49))))
    (hj : Tendsto (fun k => Real.log (J k) / n k) atTop
      (𝓝 ((1/6) * Real.log 49 - Real.log (1 - 1 / 49)))) :
    ∃ errSingle errPair : ℕ → ℝ,
      Tendsto errSingle atTop (𝓝 0) ∧ Tendsto errPair atTop (𝓝 0) ∧
      (∀ k, (49 : ℝ) ^ (m k - g k + 1) / 49 ^ (2 * n k) =
        Real.exp ((n k : ℝ) * ((a - 13/6) * Real.log 49 + errSingle k))) ∧
      (∀ k, pairRatioPrefactor 49 θ (Z k) (J k) (n k) (m k) =
        Real.exp ((n k : ℝ) * ((a - 13/6) * Real.log 49 + a * θ + errPair k))) := by
  have hnR (k : ℕ) : (0 : ℝ) < n k := Nat.cast_pos.mpr (hn₀ k)
  have hsingle := logJetInclusion_tendsto (Q := 49) (by norm_num) n m g hn hn₀ hmg hm hg
  have hbase : (a - 1/6 - 2) * Real.log 49 = (a - 13/6) * Real.log 49 := by ring
  rw [hbase] at hsingle
  obtain ⟨errSingle, hs₀, hs⟩ := exponentialError_of_logLimit
    (fun k => (n k : ℝ)) (fun k => (49 : ℝ) ^ (m k - g k + 1) / 49 ^ (2 * n k))
    hnR (fun _ => by positivity) hsingle
  have hpair := orderTwoPrefactor_tendsto hθ n m hn hn₀ hm Z J hZ hJ hz hj
  have hp₀ (k : ℕ) : 0 < pairRatioPrefactor 49 θ (Z k) (J k) (n k) (m k) :=
    (pairRatioPrefactor_log (by norm_num) hθ (hZ k) (hJ k) (hn₀ k)).1
  obtain ⟨errPair, hp₁, hp⟩ := exponentialError_of_logLimit
    (fun k => (n k : ℝ)) (fun k => pairRatioPrefactor 49 θ (Z k) (J k) (n k) (m k))
    hnR hp₀ hpair
  exact ⟨errSingle, errPair, hs₀, hp₁, hs, hp⟩

/-- The randomized divisor-class ensemble satisfies the single- and
two-word bounds required by the order-two expurgation theorem. The
geometric inputs are the finite divisor counts, their generating functions,
and the genus, zeta and class-number limits. -/
theorem divisorEnsemble_membershipExponents {K : Type*} [Fintype K] [AddCommGroup K]
    [DecidableEq K] (alphabet : K ≃ Fin 49) {a θ : ℝ} (hθ : 0 < θ) (n m g : ℕ → ℕ)
    (hn : Tendsto (fun k => (n k : ℝ)) atTop atTop)
    (hn₀ : ∀ k, 0 < n k) (hmg : ∀ k, g k ≤ m k)
    (hm : Tendsto (fun k => (m k : ℝ) / n k) atTop (𝓝 a))
    (hg : Tendsto (fun k => (g k : ℝ) / n k) atTop (𝓝 (1/6)))
    (Class : ℕ → Type*) [∀ k, Fintype (Class k)] [∀ k, Nonempty (Class k)]
    (F : ∀ k, Class k → Type*) [∀ k c, Fintype (F k c)] [∀ k c, AddCommGroup (F k c)]
    (ev : ∀ k c, F k c →+ (Fin (n k) → K × K))
    (hev : ∀ k c, Function.Injective (ev k c))
    (hDimension : ∀ k c, Fintype.card (F k c) = 49 ^ (m k - g k + 1))
    (Z : ℕ → ℝ) (hZ : ∀ k, 0 < Z k)
    (A : ∀ k, (Fin (n k) → ℕ) → ℕ → ℝ) (hA : ∀ k v j, 0 ≤ A k v j) :
    let J (k : ℕ) : ℝ := Fintype.card (Class k)
    let Ω (k : ℕ) := Class k × (Fin (n k) → JetShuffle K)
    let code (k : ℕ) (ω : Ω k) :=
      (((univ : Finset (F k ω.1)).image (ev k ω.1)).image (shuffleWord ω.2)).map
        (jetWordRelabel alphabet).toEmbedding
    let μ (k : ℕ) (_ : Ω k) : ℝ := 1 / Fintype.card (Ω k)
    (Tendsto (fun k => Real.log (Z k) / n k) atTop
      (𝓝 (-Real.log (1 - Real.exp (-θ) / 49)))) →
    (Tendsto (fun k => Real.log (J k) / n k) atTop
      (𝓝 ((1/6) * Real.log 49 - Real.log (1 - 1 / 49)))) →
    (∀ k (v : Fin (n k) → ℕ), (∀ i, v i ≤ 2) →
      (∑ c, (Fintype.card {f : F k c // f ≠ 0 ∧
        ∀ i, prefixLengthTwo (ev k c f i) 0 = v i} : ℝ)) / J k =
        (49 - 1) / J k * if (∑ i, v i) ≤ m k then A k v (m k - ∑ i, v i) else 0) →
    (∀ k (v : Fin (n k) → ℕ), (∀ i, v i ≤ 2) → Summable (fun j => A k v j * (Real.exp (-θ) / 49) ^ j) ∧
      (∑' j, A k v j * (Real.exp (-θ) / 49) ^ j) =
        Z k * (1 - Real.exp (-θ) / 49) ^ (n k - (univ.filter (fun i => v i = 2)).card)) →
    ∃ errSingle errPair : ℕ → ℝ,
      Tendsto errSingle atTop (𝓝 0) ∧ Tendsto errPair atTop (𝓝 0) ∧
      (∀ k ω, 0 ≤ μ k ω) ∧ (∀ k, (∑ ω, μ k ω) = 1) ∧
      (∀ k x, (∑ ω, if x ∈ code k ω then μ k ω else 0) =
        Real.exp ((n k : ℝ) * ((a - 13/6) * Real.log 49 + errSingle k))) ∧
      (∀ k x y, x ≠ y →
        (∑ ω, if x ∈ code k ω ∧ y ∈ code k ω then μ k ω else 0) ≤
          Real.exp ((n k : ℝ) * ((a - 13/6) * Real.log 49 + errSingle k)) *
          Real.exp ((n k : ℝ) * ((a - 13/6) * Real.log 49 + a * θ + errPair k)) *
            ∏ i, pairTilt 49 θ 2 (prefixLengthTwo (x i) (y i))) := by
  dsimp only
  intro hz hj hcounts hseries
  let J (k : ℕ) : ℝ := Fintype.card (Class k)
  have hJ (k : ℕ) : 0 < J k := Nat.cast_pos.mpr Fintype.card_pos
  have hK : Fintype.card K = 49 := (Fintype.card_congr alphabet).trans (Fintype.card_fin 49)
  have hKR : (Fintype.card K : ℝ) = 49 := by exact_mod_cast hK
  have hK₁ : 1 < Fintype.card K := by omega
  obtain ⟨errSingle, errPair, hs₀, hp₀, hs, hp⟩ :=
    divisorEnsembleExponents hθ n m g hn hn₀ hmg hm hg Z J hZ hJ hz hj
  let Ω (k : ℕ) := Class k × (Fin (n k) → JetShuffle K)
  let C (k : ℕ) (ω : Ω k) := ((univ : Finset (F k ω.1)).image (ev k ω.1)).image (shuffleWord ω.2)
  let code (k : ℕ) (ω : Ω k) := (C k ω).map (jetWordRelabel alphabet).toEmbedding
  let μ (k : ℕ) (_ : Ω k) : ℝ := 1 / Fintype.card (Ω k)
  let p (k : ℕ) : ℝ := 49 ^ (m k - g k + 1) / 49 ^ (2 * n k)
  let prefactor (k : ℕ) := pairRatioPrefactor 49 θ (Z k) (J k) (n k) (m k)
  have hfinite (k : ℕ) :
      (∀ ω, 0 ≤ μ k ω) ∧ (∑ ω, μ k ω) = 1 ∧
      (∀ x, (∑ ω, if x ∈ code k ω then μ k ω else 0) = p k) ∧
      (∀ x y, x ≠ y → (∑ ω, if x ∈ code k ω ∧ y ∈ code k ω then μ k ω else 0) ≤
        p k * prefactor k * ∏ i, pairTilt 49 θ 2 (prefixLengthTwo (x i) (y i))) := by
    letI : Nonempty (Ω k) := ⟨(Classical.choice (inferInstance : Nonempty (Class k)),
      fun _ => (Equiv.refl K, fun _ => Equiv.refl K))⟩
    have h := averagedJetCode_pairEstimate (m := m k) (hn₀ k) hK₁ (F k) (ev k) (hev k)
      (49 ^ (m k - g k + 1)) (hDimension k) hθ (hZ k) (A k) (hA k)
    dsimp only at h
    simp only [hKR] at h
    obtain ⟨hSingle, hPair⟩ := h (hcounts k) (hseries k)
    have hπ : ((49 ^ (m k - g k + 1) : ℕ) : ℝ) * (((49 : ℝ) ^ 2) ^ (n k))⁻¹ = p k := by
      dsimp only [p]
      rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, div_eq_mul_inv]
    rw [hπ] at hSingle hPair
    exact relabelledJetCode_membership alphabet (C k) 49 θ _ _ hSingle hPair
  refine ⟨errSingle, errPair, hs₀, hp₀, fun k => (hfinite k).1,
    fun k => (hfinite k).2.1, fun k x => ((hfinite k).2.2.1 x).trans (hs k), ?_⟩
  intro k x y hxy
  simpa only [p, prefactor, hs k, hp k] using (hfinite k).2.2.2 x y hxy

open Lean in
run_cmd do
  for result in #[``divisorEnsembleExponents, ``divisorEnsemble_membershipExponents] do
    for ax in ← collectAxioms result do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{result} depends on disallowed axiom {ax}"

end InfoTheory.PaperProofs.QaryGvBoundAlphabet41
