import InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrderSupport.Corollary
import InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrderSupport.Duality
import InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrderSupport.Jeffreys

/-!
# The capacity of the binomial channel up to `o(n^{-1/2})`

Main statements, one per numbered statement of the paper. Definitions are in
`BinomialChannelCapacitySecondOrderSupport.Defs`; all measures live on `ℝ` and logarithms are
natural.

* No published result is assumed.
* Statements about the optimal prior are proved for *every* sequence of capacity-achieving priors,
  so uniqueness of the prior is not used.
* The certified constants of Proposition 3 are not proved in Lean. They enter `corollary_endpoint`
  as the hypothesis `CertifiedFacts` and `kappa_bounds` as two interval memberships.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators Nat

namespace InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder

/-- **Lemma 1 (positive harmonic reference).** -/
theorem lemma_reference {n : ℕ} (hn : 1 ≤ n) :
    (∀ p ∈ Icc (0 : ℝ) 1, kl n p (fun s => vv n s / ZZ n) = Real.log (ZZ n) - RR n p ∧
      0 ≤ RR n p ∧ RR n p ≤ p ^ n + (1 - p) ^ n) ∧
    (∃ ν : Measure ℝ, IsInput ν ∧ (∀ s ≤ n, out n ν s = vv n s) ∧ ν.real univ = ZZ n) ∧
    Cap n ≤ Real.log (ZZ n) := by
  refine ⟨fun p hp => ⟨reference_divergence n hn hp.1 hp.2, ?_, ?_⟩, reference_measure hn,
    Cap_le_log_ZZ hn⟩
  · exact add_nonneg (RL_nonneg n hp.1 hp.2) (RL_nonneg n (by linarith [hp.2]) (by linarith [hp.1]))
  · have h1 := RL_le n hn hp.1 hp.2
    have h2 := RL_le n hn (by linarith [hp.2] : 0 ≤ 1 - p) (by linarith [hp.1])
    rw [sub_sub_cancel] at h2
    unfold RR; linarith

/-- **Proposition 1 (exact variational identity).** The minimum of `F_n` over finite nonnegative
measures on `[0,1]` is `Z_n - e^{C_n}`, attained exactly at the measures `e^{C_n} π` with `π`
capacity achieving; and `F_n(e^{C_n}π) ≤ F_n(ν_n) ≤ 2` for every `ν_n` with `W_n ν_n = v_n`. -/
theorem proposition_identity {n : ℕ} (hn : 1 ≤ n) :
    (∀ π : Measure ℝ, IsPrior π → ∀ t : ℝ, 0 ≤ t →
      Fn n (ENNReal.ofReal t • π) = ZZ n + t * (Real.log t - 1 - mi n π)) ∧
    (∃ π : Measure ℝ, IsCapAch n π) ∧
    (∀ ν : Measure ℝ, IsInput ν → ZZ n - Real.exp (Cap n) ≤ Fn n ν) ∧
    (∀ ν : Measure ℝ, IsInput ν →
      (Fn n ν = ZZ n - Real.exp (Cap n) ↔ ∃ π, IsCapAch n π ∧ ν = nuStar n π)) ∧
    (∀ π ν : Measure ℝ, IsCapAch n π → IsInput ν → (∀ s ≤ n, out n ν s = vv n s) →
      Fn n (nuStar n π) ≤ Fn n ν ∧ Fn n ν ≤ 2) := by
  refine ⟨fun π hπ t ht => Fn_scale hn hπ ht, exists_isCapAch hn, fun ν hν => Fn_ge hn hν,
    fun ν hν => Fn_eq_min_iff hn hν, fun π ν hπ hν hv => ⟨?_, Fn_reference_le hn hν hv⟩⟩
  rw [Fn_nuStar hn hπ]; exact Fn_ge hn hν

/-- The bound `|e_s| ≤ c_s/(24 s) + c_s/(85 s³)` of Lemma 2. -/
lemma abs_ee_le_cc {s : ℕ} (hs : 1 ≤ s) :
    |ee s| ≤ cc s / (24 * (s : ℝ)) + cc s / (85 * (s : ℝ) ^ 3) := by
  have h1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h0 : (0 : ℝ) < s := by linarith
  have hd := dd_pos s
  have hq := qq_pos s
  have hc := cc_pos hs
  obtain ⟨a1, a2⟩ := dd_bounds hs
  obtain ⟨b1, b2⟩ := qq_bounds hs
  rw [Real.log_div hd.ne' hc.ne'] at a1 a2
  rw [Real.log_div hq.ne' hc.ne'] at b1 b2
  set y := Real.log (dd s) - Real.log (qq s) with hy
  have hdq : dd s = qq s * Real.exp y := by
    rw [hy, Real.exp_sub, Real.exp_log hd, Real.exp_log hq]; field_simp
  set u := 1 / (s : ℝ) with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := by rw [hu, div_le_one h0]; exact h1
  have e1 : -1 / (6 * (s : ℝ)) = -u / 6 := by rw [hu]; field_simp
  have e2 : 1 / (90 * (s : ℝ) ^ 3) = u ^ 3 / 90 := by rw [hu]; field_simp
  have e3 : -1 / (8 * (s : ℝ)) = -u / 8 := by rw [hu]; field_simp
  have e4 : 1 / (2880 * (s : ℝ) ^ 3) = u ^ 3 / 2880 := by rw [hu]; field_simp
  have e5 : 1 / (180 * (s : ℝ) ^ 3) = u ^ 3 / 180 := by rw [hu]; field_simp
  rw [e1] at a1; rw [e1, e2] at a2; rw [e3, e4] at b1; rw [e3, e5] at b2
  have hu3 : u ^ 3 ≤ u := by
    calc u ^ 3 = u * u ^ 2 := by ring
      _ ≤ u * 1 := by gcongr; exact pow_le_one₀ hu0.le hu1
      _ = u := mul_one u
  have hu30 : 0 < u ^ 3 := by positivity
  have y1 : -(u / 24 + u ^ 3 / 180) ≤ y := by rw [hy]; linarith
  have y2 : y ≤ 0 := by rw [hy]; linarith
  have hee : ee s = -(qq s * (1 - Real.exp y)) := by unfold ee; rw [hdq]; ring
  have hexp : 1 - Real.exp y ≤ u / 24 + u ^ 3 / 85 := by
    have := Real.add_one_le_exp y; linarith
  have hexp0 : 0 ≤ 1 - Real.exp y := by linarith [Real.exp_le_one_iff.2 y2]
  rw [hee, abs_neg, abs_of_nonneg (mul_nonneg hq.le hexp0)]
  calc qq s * (1 - Real.exp y) ≤ cc s * (u / 24 + u ^ 3 / 85) :=
        mul_le_mul (qq_le_cc hs) hexp hexp0 hc.le
    _ = _ := by rw [hu]; field_simp

/-- **Lemma 2 (factorization of the reference).** `cc s = (2πes)^{-1/2}`, `ee s = d_s - q_s`. -/
theorem lemma_factor :
    (∀ n s : ℕ, s ≤ n → vv n s = AA n * dd s * dd (n - s)) ∧
    (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      |AA n / √(2 * Real.pi * Real.exp 1 * n) - 1| ≤ C / n) ∧
    (∀ s : ℕ, 1 ≤ s →
      (-1 / (6 * (s : ℝ)) ≤ Real.log (dd s / cc s) ∧
        Real.log (dd s / cc s) ≤ -1 / (6 * (s : ℝ)) + 1 / (90 * (s : ℝ) ^ 3)) ∧
      (-1 / (8 * (s : ℝ)) - 1 / (2880 * (s : ℝ) ^ 3) ≤ Real.log (qq s / cc s) ∧
        Real.log (qq s / cc s) ≤ -1 / (8 * (s : ℝ)) + 1 / (180 * (s : ℝ) ^ 3))) ∧
    (∀ s : ℕ, 1 / (10 * √((s : ℝ) + 1)) ≤ dd s ∧ dd s ≤ 1 / √((s : ℝ) + 1)) ∧
    (∀ s : ℕ, 1 ≤ s → |ee s| ≤ cc s / (24 * (s : ℝ)) + cc s / (85 * (s : ℝ) ^ 3)) ∧
    (∀ s : ℕ, Tendsto (fun n => vv n s) atTop (𝓝 (dd s))) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n s : ℕ, s ≤ n →
      c / √(((min s (n - s) : ℕ) : ℝ) + 1) ≤ vv n s ∧
        vv n s ≤ C / √(((min s (n - s) : ℕ) : ℝ) + 1)) ∧
    (Summable fun s => |ee s|) ∧
    (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      |ZZ n - √(n * Real.pi / (2 * Real.exp 1)) - 2 * ∑' s, ee s| ≤ C / √(n : ℝ)) := by
  refine ⟨fun n s hs => vv_factor hs, ⟨1, fun n hn => ?_⟩, fun s hs => ⟨dd_bounds hs, qq_bounds hs⟩,
    fun s => ⟨le_dd s, dd_le s⟩, fun s hs => abs_ee_le_cc hs, tendsto_vv,
    ⟨1 / 100, 20, by norm_num, by norm_num, fun n s hs => ?_⟩, summable_abs_ee, ZZ_expansion⟩
  · have h := AA_asymp hn
    have e : AA n / √(2 * Real.pi * Real.exp 1 * n) = AA n * cc n := by
      unfold cc; ring
    rw [e, abs_of_nonneg h.1]; exact h.2
  · have h := vv_bounds hs
    refine ⟨le_of_eq_of_le ?_ h.1, h.2⟩
    rw [div_div]

/-- **Theorem 2 (Poisson boundary layer).** -/
theorem theorem_boundary_layer :
    0 < BB ∧ BB < 1 ∧ ∃ σs : Measure ℝ, MemM σs ∧ FF σs = BB ∧
      (∀ σ : Measure ℝ, MemM σ → FF σ = BB → σ = σs) ∧
      ∀ π : ℕ → Measure ℝ, (∀ n : ℕ, 1 ≤ n → IsCapAch n (π n)) →
        VagueTendsto (fun n => imL n (nuStar n (π n))) atTop σs ∧
        VagueTendsto (fun n => imR n (nuStar n (π n))) atTop σs ∧
        (∀ s : ℕ, Tendsto (fun n => aa n (π n) s) atTop (𝓝 (Kop σs s))) ∧
        (∀ s : ℕ, Tendsto (fun n => aa n (π n) (n - s)) atTop (𝓝 (Kop σs s))) ∧
        Tendsto (fun n => ZZ n - Real.exp (Cap n)) atTop (𝓝 (2 * BB.toReal)) :=
  poisson_boundary_layer

/-- **Theorem 1 (second-order term).** `B` is attained by a unique `σ_* ∈ 𝓜`, `0 < B < 1`, and
`√n (C_n - ½ ln(nπ/(2e))) → κ = √(8e/π) (∑_s (d_s - q_s) - B)`. -/
theorem theorem_second_order :
    (∃! σ : Measure ℝ, MemM σ ∧ FF σ = BB) ∧ 0 < BB ∧ BB < 1 ∧
    Tendsto (fun n : ℕ => √(n : ℝ) *
      (Cap n - 1 / 2 * Real.log (n * Real.pi / (2 * Real.exp 1)))) atTop
      (𝓝 (√(8 * Real.exp 1 / Real.pi) * (∑' s : ℕ, (dd s - qq s) - BB.toReal))) := by
  obtain ⟨h1, h2, σs, h3, h4, h5, _⟩ := poisson_boundary_layer
  exact ⟨⟨σs, ⟨h3, h4⟩, fun σ h => h5 σ h.1 h.2⟩, h1, h2, second_order⟩

/-- **Theorem 1, enclosure of `κ`** in nats and in bits, given the certified enclosures of
Proposition 3(a). -/
theorem kappa_bounds (hB : BB.toReal ∈ Icc (0.057634956761 : ℝ) 0.057635058971)
    (hE : ∑' s : ℕ, (dd s - qq s) ∈ Icc (0.54761038488 : ℝ) 0.54761038631) :
    √(8 * Real.exp 1 / Real.pi) * (∑' s : ℕ, (dd s - qq s) - BB.toReal) ∈
      Icc (1.289114545 : ℝ) 1.289114818 ∧
    √(8 * Real.exp 1 / Real.pi) * (∑' s : ℕ, (dd s - qq s) - BB.toReal) / Real.log 2 ∈
      Icc (1.85979916 : ℝ) 1.85979956 := by
  have h : √(8 * Real.exp 1 / Real.pi) * (∑' s : ℕ, (dd s - qq s) - BB.toReal) ∈
      Icc (1.289114545 : ℝ) 1.289114818 := kappa_enclosure hB hE
  refine ⟨h, ?_⟩
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have l0 : 0 < Real.log 2 := by linarith
  obtain ⟨k1, k2⟩ := h
  constructor
  · rw [le_div_iff₀ l0]; norm_num at k1 l2 ⊢; linarith
  · rw [div_le_iff₀ l0]; norm_num at k2 l1 ⊢; linarith

/-- **Lemma 3 (uniform output bounds and endpoint exclusion)**, with `C₁ = 42` and `C₂ = 24`. -/
theorem lemma_uniform :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ n : ℕ, 1 ≤ n → ∀ π : Measure ℝ, IsCapAch n π →
      (∀ s ≤ n, 0 < aa n π s ∧ aa n π s ≤ 42 ∧ -Real.log (aa n π s) ≤
        24 * √(((min s (n - s) : ℕ) : ℝ) + 1) * Real.log (((min s (n - s) : ℕ) : ℝ) + 2)) ∧
      (∀ p ∈ π.support, ¬(0 < n * p ∧ n * p < c₀) ∧ ¬(0 < n * (1 - p) ∧ n * (1 - p) < c₀)) :=
  uniform_bounds

/-- **Proposition 2 (Poisson optimality conditions)**, for the minimizer `σ_*` and every sequence
of capacity-achieving priors; the constants are those of Lemma 3. `Gst σ x = r(x) + ∑_s k_s(x) ln(Kσ(s)/d_s)`. -/
theorem proposition_kkt :
    ∀ σ : Measure ℝ, MemM σ → FF σ = BB →
      Kop σ 0 = 1 ∧
      (∀ s : ℕ, 0 < Kop σ s ∧ Kop σ s ≤ 42 ∧
        -Real.log (Kop σ s) ≤ 24 * √((s : ℝ) + 1) * Real.log ((s : ℝ) + 2)) ∧
      (∀ x : ℝ, 0 ≤ x → Summable fun s => kk s x * Real.log (Kop σ s / dd s)) ∧
      (∀ x : ℝ, 0 < x → Gst σ x = -∑' s, kk s x * Real.log (kk s x / Kop σ s)) ∧
      AnalyticOnNhd ℝ (Gst σ) (Ioi 0) ∧
      (∀ π : ℕ → Measure ℝ, (∀ n : ℕ, 1 ≤ n → IsCapAch n (π n)) →
        (∀ X : ℝ, 0 ≤ X → TendstoUniformlyOn
          (fun (n : ℕ) x => Cap n - kl n (x / n) (out n (π n))) (Gst σ) atTop (Icc 0 X)) ∧
        (∀ (k : ℕ) (a b : ℝ), 0 < a → TendstoUniformlyOn
          (fun (n : ℕ) => iteratedDeriv k fun x => Cap n - kl n (x / n) (out n (π n)))
          (iteratedDeriv k (Gst σ)) atTop (Icc a b))) ∧
      (∀ x : ℝ, 0 ≤ x → 0 ≤ Gst σ x) ∧ (∀ x ∈ σ.support, Gst σ x = 0) ∧
      (∀ X : ℝ, (σ.support ∩ Icc 0 X).Finite) ∧ ¬BddAbove σ.support := by
  obtain ⟨hB0, hB1, σ₀, _, _, huniq, _⟩ := poisson_boundary_layer
  obtain ⟨σs, hσs, hF, hall⟩ := exists_isLim
  have hπ0 : ∀ n : ℕ, ∃ π : Measure ℝ, 1 ≤ n → IsCapAch n π := fun n => by
    rcases Nat.lt_or_ge n 1 with h | h
    · exact ⟨0, fun h' => absurd h' (by omega)⟩
    · obtain ⟨π, h1⟩ := exists_isCapAch h
      exact ⟨π, fun _ => h1⟩
  choose π0 hπ0 using hπ0
  intro σ hσ hσB
  have e : σ = σs := (huniq σ hσ hσB).trans (huniq σs hσs hF).symm
  subst e
  have h := (hall π0 hπ0).1
  refine ⟨h.Kop_zero, fun s => ⟨h.Kop_pos s, h.Kop_le s, h.neg_log_le s⟩,
    fun x _ => ?_, fun x hx => h.Gst_eq_entropy hx, h.analytic_Gst,
    fun π hπ => ⟨fun X hX => (hall π hπ).1.slack_unif hX,
      fun k a b ha => (hall π hπ).1.slack_deriv_unif k ha⟩,
    fun x hx => h.Gst_nonneg hx, fun x hx => h.Gst_eq_zero hx,
    h.support_locallyFinite, h.support_unbounded⟩
  exact h.summable_log_ratio x

/-- **Duality relation and weak duality.** -/
theorem poisson_duality (m : ℕ) (f : ℕ → ℝ) :
    (∀ σ : Measure ℝ, MemM σ → FF σ ≠ ⊤ → (FF σ).toReal =
      ∑ s ∈ Finset.range (m + 1), dd s * (1 - Real.exp (f s)) +
        ∑' s, Hent (Kop σ s) (bdual m f s) +
        ∫ x, (rr x + ∑ s ∈ Finset.range (m + 1), f s * kk s x) ∂σ) ∧
    ((∀ x : ℝ, 0 ≤ x → 0 ≤ rr x + ∑ s ∈ Finset.range (m + 1), f s * kk s x) →
      ENNReal.ofReal (∑ s ∈ Finset.range (m + 1), dd s * (1 - Real.exp (f s))) ≤ BB) :=
  ⟨fun _ hσ hF => duality hσ hF m f, weak_duality m f⟩

/-- **Corollary 1 (endpoint structure)**, given the certified facts of Proposition 3(b),(c). The
two cases for `π'` are the two endpoints: `refl π` is the image of `π` under `p ↦ 1 - p`. -/
theorem corollary_endpoint
    (hcert : ∃ x₁ : ℝ, ∀ σ : Measure ℝ, MemM σ → FF σ = BB → CertifiedFacts σ x₁) :
    ∃ σs : Measure ℝ, MemM σs ∧ FF σs = BB ∧ ∃ x₁ ∈ Ioo (2.4285 : ℝ) 2.4575,
      0 < σs.real {x₁} ∧ σs.real {0} ∈ Icc (0.947470 : ℝ) 0.948078 ∧
      σs.real {0} * √(2 * Real.exp 1 / Real.pi) ∈ Icc (1.24638 : ℝ) 1.24719 ∧
      ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ π : ℕ → Measure ℝ, (∀ n : ℕ, 1 ≤ n → IsCapAch n (π n)) →
        ∀ π' : ℕ → Measure ℝ, (π' = π ∨ π' = fun n => refl (π n)) →
          (∀ n : ℕ, 1 ≤ n → ∀ p ∈ (π' n).support, ¬(0 < p ∧ p < c₀ / n)) ∧
          (∃ p : ℕ → ℝ,
            (∀ᶠ n : ℕ in atTop, p n ∈ (π' n).support ∧ 0 < p n ∧ p n ≤ 5.6 / n ∧
              0 < (π' n).real {p n} ∧
              ∀ q ∈ (π' n).support, 0 < q → q ≤ 5.6 / n → q = p n) ∧
            Tendsto (fun n : ℕ => n * p n) atTop (𝓝 x₁) ∧
            Tendsto (fun n : ℕ => Real.exp (Cap n) * (π' n).real {p n}) atTop
              (𝓝 (σs.real {x₁}))) ∧
          Tendsto (fun n => Real.exp (Cap n) * (π' n).real {0}) atTop (𝓝 (σs.real {0})) ∧
          Tendsto (fun n : ℕ => √(n : ℝ) * (π' n).real {0}) atTop
            (𝓝 (σs.real {0} * √(2 * Real.exp 1 / Real.pi))) :=
  endpoint_structure hcert

/-- **Lemma 4 (local mass bound).** -/
theorem lemma_mass : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ n : ℕ, 1 ≤ n → ∀ ν : Measure ℝ, IsInput ν →
    Fn n ν ≤ 2 → ∀ μ : Measure ℝ, (μ = imL n ν ∨ μ = imR n ν) →
      (∀ j : ℕ, μ (JJ j ∩ Icc 0 (3 * (n : ℝ) / 4)) ≤ ENNReal.ofReal C₀) ∧
      (∀ x : ℝ, 0 ≤ x → μ (Icc 0 x) ≤ ENNReal.ofReal (C₀ * (1 + √x))) ∧
      ∫⁻ x, ENNReal.ofReal (Real.exp (-(x / 32))) ∂μ ≤ ENNReal.ofReal C₀ := by
  obtain ⟨C, hC, h⟩ := local_mass_bound
  refine ⟨C + D0.toReal, by positivity, fun n hn ν hν hF μ hμ => ?_⟩
  obtain ⟨h1, h2⟩ := h n hn ν hν hF μ hμ
  have hle : C ≤ C + D0.toReal := le_add_of_nonneg_right ENNReal.toReal_nonneg
  refine ⟨fun j => (h1 j).trans (ENNReal.ofReal_le_ofReal hle),
    fun x hx => (h2 x hx).trans (ENNReal.ofReal_le_ofReal (by gcongr)), ?_⟩
  have h3 : ∫⁻ x, ENNReal.ofReal (Real.exp (-(x / 32))) ∂μ ≤ D0 := by
    rcases hμ with rfl | rfl
    · exact (WB_imL hn hν hF).2
    · rw [imR_eq]; exact (WB_imL hn (isInput_refl hν) (by rw [Fn_refl]; exact hF)).2
  refine h3.trans ?_
  rw [← ENNReal.ofReal_toReal D0_ne_top]
  exact ENNReal.ofReal_le_ofReal (by rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]; linarith)

/-- **Lemma 5(i),(ii),(iv),(v).** -/
theorem lemma_kernels :
    (∀ (s : ℕ) (X : ℝ), 0 ≤ X → ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x → x ≤ X → |binW n (x / n) s - kk s x| ≤ δ n) ∧
    (∀ (s n : ℕ) (x : ℝ), 1 ≤ n → 0 ≤ x → x ≤ n →
      binW n (x / n) s ≤ 2 ^ s * Real.exp (-(x / 2))) ∧
    (∀ (s : ℕ) (x : ℝ), 0 ≤ x → kk s x ≤ 2 ^ s * Real.exp (-(x / 2))) ∧
    (∀ X : ℝ, 0 ≤ X → ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ n : ℕ, X ≤ n → 1 ≤ n → ∀ x : ℝ, 0 ≤ x → x ≤ X → |RL n (x / n) - rr x| ≤ δ n) ∧
    (∀ (n : ℕ) (x : ℝ), 1 ≤ n → 0 ≤ x → x ≤ n → RL n (x / n) ≤ Real.exp (-x)) ∧
    (∀ (s : ℕ) (x : ℝ), 0 ≤ x →
      kk s x ≤ 1 / √((s : ℝ) + 1) * Real.exp (-(√x - √(s : ℝ)) ^ 2)) ∧
    (∀ σ₁ σ₂ : Measure ℝ, MemM σ₁ → MemM σ₂ → (∀ s, Kop σ₁ s = Kop σ₂ s) → σ₁ = σ₂) := by
  refine ⟨fun s X hX => binW_unif s hX, fun s n x hn h0 h1 => ?_, fun s x hx => kk_tail s hx,
    fun X hX => RL_unif hX, fun n x hn h0 h1 => RL_le_exp hn h0 h1, fun s x hx => kk_le_gauss s hx,
    fun σ₁ σ₂ h1 h2 h => Kop_injective_MemM h1 h2 h⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h := binW_tail n s (div_nonneg h0 hn0.le) ((div_le_one hn0).2 h1)
  rwa [mul_div_cancel₀ _ hn0.ne'] at h

/-- **Lemma 5(iii).** Let `μ_n` be measures on `[0,n]` with `∫ e^{-x/32} dμ_n ≤ D` for all large `n`
and, for each `j`, `μ_n(J_j) ≤ C` for all large `n`. If `μ_n → σ` vaguely then `σ(J_j) ≤ 3C` for all
`j`, so `σ ∈ 𝓜`, and the outputs and the penalty converge. -/
theorem lemma_kernels_limit {μ : ℕ → Measure ℝ} {σ : Measure ℝ} {C D : ℝ}
    (h0 : ∀ᶠ n in atTop, μ n (Iio 0) = 0) (hn : ∀ᶠ n : ℕ in atTop, μ n (Ioi (n : ℝ)) = 0)
    (hD : ∀ᶠ n in atTop, ∫⁻ x, ENNReal.ofReal (Real.exp (-(x / 32))) ∂(μ n) ≤ ENNReal.ofReal D)
    (hC : ∀ j, ∀ᶠ n in atTop, μ n (JJ j) ≤ ENNReal.ofReal C)
    (hσ : IsFiniteMeasureOnCompacts σ) (hσ0 : σ (Iio 0) = 0) (hv : VagueTendsto μ atTop σ) :
    (∀ j, σ (JJ j) ≤ 3 * ENNReal.ofReal C) ∧ MemM σ ∧
    (∀ s : ℕ, Tendsto (fun n : ℕ => ∫ x, binW n (x / n) s ∂(μ n)) atTop (𝓝 (Kop σ s))) ∧
    Tendsto (fun n : ℕ => ∫ x, RL n (x / n) ∂(μ n)) atTop (𝓝 (∫ x, rr x ∂σ)) := by
  have hW : ∀ᶠ n in atTop, WB (ENNReal.ofReal D) (μ n) := h0.and hD
  have hJ : ∀ j, σ (JJ j) ≤ 3 * ENNReal.ofReal C := fun j =>
    vague_JJ_le ENNReal.ofReal_ne_top hσ hW hv hC j
  have hfin : ∀ᶠ n in atTop, IsFiniteMeasureOnCompacts (μ n) :=
    hW.mono fun n h => h.finite ENNReal.ofReal_ne_top
  have hWσ : WB (ENNReal.ofReal D) σ :=
    ⟨hσ0, vague_lintegral_le hσ hfin hv (by fun_prop) (fun x => (Real.exp_pos _).le) hD⟩
  refine ⟨hJ, ⟨hσ0, 3 * C, fun j => ?_⟩, fun s => ?_, ?_⟩
  · rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; exact hJ j
  · refine vague_UC le_rfl ENNReal.ofReal_ne_top hWσ hW hn hv (A := 2 ^ s) (by positivity)
      (continuous_kk s).continuousOn
      (fun x hx => by rw [abs_of_nonneg (kk_nonneg s hx)]; exact kk_tail s hx) (UC_binW s)
      (Eventually.of_forall fun n => ?_)
    exact ((continuous_binW n s).comp (continuous_id.div_const _)).aestronglyMeasurable
  · refine vague_UC le_rfl ENNReal.ofReal_ne_top hWσ hW hn hv (A := 1) zero_le_one continuousOn_rr
      (fun x hx => ?_) UC_RL ?_
    · rw [abs_of_nonneg (rr_nonneg hx), one_mul]
      exact (rr_lt_exp hx).le.trans (Real.exp_le_exp.2 (by linarith))
    · filter_upwards [h0, hn, eventually_ge_atTop 1] with n a b hn1
      have hae : ∀ᵐ x ∂(μ n), x ∈ Icc (0 : ℝ) n := by
        have a' : ∀ᵐ x ∂(μ n), x ∉ Iio (0 : ℝ) := by
          rw [ae_iff]; convert a using 2; ext y; simp
        have b' : ∀ᵐ x ∂(μ n), x ∉ Ioi (n : ℝ) := by
          rw [ae_iff]; convert b using 2; ext y; simp
        filter_upwards [a', b'] with x h1 h2 using ⟨not_lt.1 h1, not_lt.1 h2⟩
      rw [← Measure.restrict_eq_self_of_ae_mem hae]
      exact (continuousOn_RL_scaled hn1).aestronglyMeasurable measurableSet_Icc

/-- **Lemma 6 (cutoff).** `splice ρ σ R = (1 - χ_R) ρ + χ_R σ` with `χ_R = chi R`. -/
theorem lemma_cutoff {ρ σ : Measure ℝ} (hρ : MemM ρ) (hd : ∀ s, Kop ρ s = dd s) (hσ : MemM σ)
    (hF : FF σ ≠ ⊤) : (∀ R : ℝ, MemM (splice ρ σ R)) ∧
      Tendsto (fun R : ℝ => FF (splice ρ σ R)) atTop (𝓝 (FF σ)) :=
  ⟨fun R => MemM_splice hρ hσ R, cutoff hρ hd hσ hF⟩

/-- **Proposition 4 (Jeffreys mixture on the scale `1/n`).** `jeff` is `Beta(1/2,1/2)`. Its redundancy
at `θ = x/n`, minus `½ ln(nπ/(2e))`, converges to `J(x) = ∑_s k_s(x) ln(k_s(x)/q_s)` uniformly on
compact subsets of `[0,∞)`, and `J(0) = ½ ln(2e)`. -/
theorem proposition_jeffreys :
    IsPrior jeff ∧
    (∀ X : ℝ, 0 ≤ X → TendstoUniformlyOn
      (fun (n : ℕ) x => kl n (x / n) (out n jeff) -
        1 / 2 * Real.log (n * Real.pi / (2 * Real.exp 1)))
      (fun x => ∑' s : ℕ, kk s x * Real.log (kk s x / qq s)) atTop (Icc 0 X)) ∧
    (∑' s : ℕ, kk s 0 * Real.log (kk s 0 / qq s)) = 1 / 2 * Real.log (2 * Real.exp 1) :=
  ⟨jeff_isPrior, fun _ hX => jeffreys_boundary hX, Jlim_zero⟩

/-- `0` and `1` are support points of every capacity-achieving prior, and `a_{n,0} = a_{n,n} = 1`. -/
theorem endpoints_in_support {n : ℕ} (hn : 1 ≤ n) {π : Measure ℝ} (h : IsCapAch n π) :
    (0 : ℝ) ∈ π.support ∧ (1 : ℝ) ∈ π.support ∧ aa n π 0 = 1 ∧ aa n π n = 1 :=
  ⟨zero_mem_support hn h, one_mem_support hn h, aa_zero hn h, aa_self hn h⟩

end InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder

/-! ### Axiom audit: only `propext`, `Classical.choice`, `Quot.sound` are allowed. -/

open Lean Elab Command in
run_cmd do
  let ns := `InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder
  let names := [`lemma_reference, `proposition_identity, `lemma_factor, `theorem_boundary_layer,
    `theorem_second_order, `kappa_bounds, `lemma_uniform, `proposition_kkt, `poisson_duality,
    `corollary_endpoint, `lemma_mass, `lemma_kernels, `lemma_kernels_limit, `lemma_cutoff,
    `endpoints_in_support, `duality_gap, `proposition_jeffreys]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for x in names do
    let nm := ns ++ x
    unless (← getEnv).contains nm do throwError "missing declaration {nm}"
    let axs ← liftCoreM <| collectAxioms nm
    for a in axs do
      unless allowed.contains a do throwError "{nm} depends on the axiom {a}"
