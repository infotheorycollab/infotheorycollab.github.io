import InfoTheory.PaperProofs.KneserGraphSplittingDeficitSupport.RandomEmbed
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Theorem 3: the joint-`(n,k)` asymptotic lower bound

From the cited random-graph inputs (Frieze–Reed, Bollobás, Matula/Bollobás–Erdős) we extract,
for every large `m`, one graph `F` on `m` vertices with `α(F), ω(F) ≤ 3 log₂ m`,
`χ(F) ≤ m / log₂ m` and an edge clique cover of `F̄` by at most `D (m / log₂ m)²` cliques.
The deterministic pruning and padding step then embeds a large induced subgraph of `F` in
`KG(n,k)` for `m = ⌊a s log₂ s⌋`, giving `imp(KG(n,k)) ≥ c s / log₂ s`.
-/

open InfoTheory InfoTheory.Known
open InfoTheory.PaperProofs.WitsenhausenForestSubadditivity (KneserVertices kneserGraph)
open Filter Topology
open scoped BigOperators

namespace InfoTheory.PaperProofs.KneserGraphSplittingDeficit

theorem log2_nat_ge_four {m : ℕ} (hm : 16 ≤ m) : 4 ≤ log2 m := by
  have h : log2 (16 : ℝ) = 4 := by
    unfold log2
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
    field_simp
    push_cast; ring
  rw [← h]
  exact log2_le_log2 (by norm_num) (by exact_mod_cast hm)

theorem log2_pos_of_one_lt {x : ℝ} (hx : 1 < x) : 0 < log2 x := by
  unfold log2; exact div_pos (Real.log_pos hx) (Real.log_pos (by norm_num))

theorem log2_two_eq : log2 (2 : ℝ) = 1 := by unfold log2; field_simp

/-- The Matula–Bollobás–Erdős centre is at most `3 log₂ m - 1` once `m ≥ 16`. -/
theorem matulaAlpha0_le {m : ℕ} (hm : 16 ≤ m) : matulaAlpha0 m + 1 ≤ 3 * log2 m := by
  unfold matulaAlpha0
  have hL := log2_nat_ge_four hm
  have h1 : 0 ≤ log2 (log2 (m : ℝ)) := by
    have := log2_le_log2 (by norm_num : (0 : ℝ) < 1) (by linarith : (1 : ℝ) ≤ log2 m)
    unfold log2 at this ⊢; simpa using this
  have h2 : log2 (Real.exp 1 / 2) ≤ 1 := by
    have h := log2_le_log2 (by positivity : (0 : ℝ) < Real.exp 1 / 2)
      (show Real.exp 1 / 2 ≤ 2 by have := Real.exp_one_lt_d9; linarith)
    rwa [log2_two_eq] at h
  linarith

/-- **Theorem 3, probabilistic input.** For every large `m` there is one graph on `Fin m` with
all the properties used in the construction. -/
theorem exists_good_graph (hFR : FriezeReedCover) (hB : BollobasChromatic)
    (hM : MatulaIndependence) :
    ∃ D : ℝ, 1 ≤ D ∧ ∃ M : ℕ, ∀ m ≥ M, ∃ F : SimpleGraph (Fin m),
      (∀ S : Finset (Fin m), IsIndepSet F S → (S.card : ℝ) ≤ 3 * log2 m) ∧
      (∀ K : Finset (Fin m), F.IsClique (K : Set (Fin m)) → (K.card : ℝ) ≤ 3 * log2 m) ∧
      (∃ c : ℕ, (c : ℝ) ≤ m / log2 m ∧ F.Colorable c) ∧
      (∃ t : ℕ, (t : ℝ) ≤ D * ((m : ℝ) / log2 m) ^ 2 ∧ HasEdgeCliqueCover Fᶜ t) := by
  obtain ⟨c₂, hc₂, hFR'⟩ := hFR
  set D := max 1 (c₂ / Real.log 2 ^ 2)
  refine ⟨D, le_max_left _ _, ?_⟩
  obtain ⟨M₁, h₁⟩ := hFR' (1 / 8) (by norm_num)
  obtain ⟨M₂, h₂⟩ := hB 1 one_pos (1 / 8) (by norm_num)
  obtain ⟨M₃, h₃⟩ := hM 1 one_pos (1 / 8) (by norm_num)
  refine ⟨max (max M₁ M₂) (max M₃ 16), fun m hm => ?_⟩
  have hm1 : M₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hm2 : M₂ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hm3 : M₃ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hm16 : 16 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
  set EFR : SimpleGraph (Fin m) → Prop := fun G => ∃ t : ℕ,
    (t : ℝ) ≤ c₂ * (m : ℝ) ^ 2 / Real.log m ^ 2 ∧ HasEdgeCliqueCover G t
  set EB : SimpleGraph (Fin m) → Prop := fun G => ∃ t : ℕ,
    (t : ℝ) ≤ (1 + 1) * m / (2 * log2 m) ∧ G.Colorable t
  set EA : SimpleGraph (Fin m) → Prop := fun G => ∀ S : Finset (Fin m), IsIndepSet G S →
    (S.card : ℝ) ≤ matulaAlpha0 m + 1
  have p1 : 1 - 1 / 8 ≤ graphProb m (fun G => EFR Gᶜ) := by
    rw [graphProb_compl]; exact h₁ m hm1
  have p2 : 1 - 1 / 8 ≤ graphProb m EB := h₂ m hm2
  have p3 : 1 - 1 / 8 ≤ graphProb m EA := h₃ m hm3
  have p4 : 1 - 1 / 8 ≤ graphProb m (fun G => EA Gᶜ) := by rw [graphProb_compl]; exact p3
  have q1 := graphProb_and (m := m) (fun G => EFR Gᶜ) EB
  have q2 := graphProb_and (m := m) (fun G => EFR Gᶜ ∧ EB G) EA
  have q3 := graphProb_and (m := m) (fun G => (EFR Gᶜ ∧ EB G) ∧ EA G) (fun G => EA Gᶜ)
  obtain ⟨F, ⟨⟨hF1, hF2⟩, hF3⟩, hF4⟩ := exists_of_graphProb_pos (m := m)
    (E := fun G => ((EFR Gᶜ ∧ EB G) ∧ EA G) ∧ EA Gᶜ) (by linarith)
  have hL4 := log2_nat_ge_four hm16
  have hLpos : 0 < log2 (m : ℝ) := by linarith
  have hα0 := matulaAlpha0_le hm16
  refine ⟨F, fun S hS => (hF3 S hS).trans hα0, fun K hK => ?_, ?_, ?_⟩
  · have hS : IsIndepSet Fᶜ K := by
      intro a ha b hb hab
      have hne : a ≠ b := Fᶜ.ne_of_adj hab
      exact ((SimpleGraph.compl_adj _ _ _).1 hab).2 (hK ha hb hne)
    exact (hF4 K hS).trans hα0
  · obtain ⟨t, ht, hcol⟩ := hF2
    refine ⟨t, ht.trans (le_of_eq ?_), hcol⟩
    field_simp; ring
  · obtain ⟨t, ht, hcov⟩ := hF1
    refine ⟨t, ht.trans ?_, hcov⟩
    have hlog : Real.log m = Real.log 2 * log2 m := by
      unfold log2; field_simp
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [hlog, mul_pow, div_pow]
    have hD : c₂ / Real.log 2 ^ 2 ≤ D := le_max_right _ _
    have e : c₂ * (m : ℝ) ^ 2 / (Real.log 2 ^ 2 * log2 (m : ℝ) ^ 2) =
        c₂ / Real.log 2 ^ 2 * ((m : ℝ) ^ 2 / log2 (m : ℝ) ^ 2) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right hD (by positivity)

/-- `log₂ s → ∞`. -/
theorem tendsto_log2_atTop : Tendsto (fun s : ℝ => log2 s) atTop atTop := by
  unfold log2
  exact Real.tendsto_log_atTop.atTop_div_const (Real.log_pos (by norm_num))

/-- Eventually `log₂ s ≤ s / 2`. -/
theorem eventually_log2_le_half : ∀ᶠ s : ℝ in atTop, log2 s ≤ s / 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := Real.isLittleO_log_id_atTop.bound (c := Real.log 2 / 2) (by positivity)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with s hs hs1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hs1), id,
    abs_of_nonneg (by linarith)] at hs
  unfold log2
  rw [div_le_iff₀ hl2]
  linarith

set_option maxHeartbeats 1000000 in
/-- **Theorem 3 (joint-`(n,k)` asymptotic lower bound), imperfection-ratio form.** -/
theorem prob_lower_bound (hFR : FriezeReedCover) (hB : BollobasChromatic)
    (hM : MatulaIndependence) :
    ∃ c : ℝ, 0 < c ∧ ∃ s₀ : ℝ, 2 ≤ s₀ ∧ ∀ n k : ℕ, 0 < k → 2 * k ≤ n →
      s₀ ≤ sParam n k → c * sParam n k / log2 (sParam n k) ≤ impRatio (kneserGraph n k) := by
  obtain ⟨D, hD1, M, hgood⟩ := exists_good_graph hFR hB hM
  set a : ℝ := 1 / (24 * (D + 2)) with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 / 72 := by
    rw [ha, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have haD : D * a ≤ 1 / 24 := by
    rw [ha, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  refine ⟨a / 144, by positivity, ?_⟩
  -- eventual conditions on `s`
  have hx : Tendsto (fun s : ℝ => a * (s * log2 s)) atTop atTop :=
    (tendsto_id.atTop_mul_atTop₀ tendsto_log2_atTop).const_mul_atTop ha0
  have hev : ∀ᶠ s : ℝ in atTop, (2 * (M + 16 : ℝ) ≤ a * (s * log2 s)) ∧ 1 ≤ a / 2 * log2 s ∧
      log2 s ≤ s / 2 ∧ 4 ≤ s :=
    (hx.eventually_ge_atTop _).and (((tendsto_log2_atTop.const_mul_atTop (by positivity :
      (0 : ℝ) < a / 2))).eventually_ge_atTop 1 |>.and
        (eventually_log2_le_half.and (eventually_ge_atTop 4)))
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 hev
  refine ⟨max s₁ 4, le_trans (by norm_num) (le_max_right _ _), fun n k hk hn hs => ?_⟩
  set s := sParam n k with hsdef
  obtain ⟨hC2, hC3, hC4, hC5⟩ := hs₁ s (le_trans (le_max_left _ _) hs)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hsk : s ≤ k := min_le_left _ _
  have hsn : s ≤ (n : ℝ) / k := min_le_right _ _
  have hks : (k : ℝ) * s ≤ n := by rw [le_div_iff₀ hkR] at hsn; linarith
  have hlogs : 2 ≤ log2 s := by
    have := log2_le_log2 (by norm_num) hC5
    have h4 : log2 (4 : ℝ) = 2 := by
      unfold log2; rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; field_simp
      push_cast; ring
    linarith
  set x := a * (s * log2 s) with hxdef
  have hx2 : 2 ≤ x := by nlinarith
  set m := ⌊x⌋₊ with hmdef
  have hmx : (m : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxm : x - 1 < m := Nat.sub_one_lt_floor x
  have hmhalf : x / 2 ≤ m := by linarith
  have hms : s ≤ (m : ℝ) := by
    have : s ≤ x / 2 := by
      rw [hxdef]; nlinarith
    linarith
  have hmM : M + 16 ≤ m := by
    have : ((M + 16 : ℕ) : ℝ) ≤ m := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨F, hα, hω, ⟨c, hc, ⟨γ⟩⟩, ⟨t, ht, C, hcl, hcov⟩⟩ := hgood m (by omega)
  set L := log2 (m : ℝ) with hLdef
  have hL4 : 4 ≤ L := log2_nat_ge_four (by omega)
  have hL0 : 0 < L := by linarith
  have hLs : log2 s ≤ L := log2_le_log2 (by linarith) hms
  have hLs2 : L ≤ 2 * log2 s := by
    have h1 : L ≤ log2 (s ^ 2) := log2_le_log2 (by linarith : (0 : ℝ) < m) (by
      calc (m : ℝ) ≤ x := hmx
        _ = a * (s * log2 s) := rfl
        _ ≤ 1 * (s * s) := by
          apply mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
            (by positivity) (by norm_num)
        _ = s ^ 2 := by ring)
    have h2 : log2 (s ^ 2) = 2 * log2 s := by
      unfold log2; rw [Real.log_pow]; push_cast; ring
    linarith
  set R := (m : ℝ) / L with hRdef
  have hR0 : 0 ≤ R := by positivity
  have hRas : R ≤ a * s := by
    rw [hRdef, div_le_iff₀ hL0]
    calc (m : ℝ) ≤ a * (s * log2 s) := hmx
      _ ≤ a * (s * L) := by
        apply mul_le_mul_of_nonneg_left _ ha0.le
        exact mul_le_mul_of_nonneg_left hLs (by linarith)
      _ = a * s * L := by ring
  have hmRL : (m : ℝ) = R * L := by rw [hRdef]; field_simp
  set T := ⌊6 * D * R⌋₊ with hTdef
  have hTle : (T : ℝ) ≤ 6 * D * R := Nat.floor_le (by positivity)
  have hTge : 6 * D * R < T + 1 := Nat.lt_floor_add_one _
  have hTk : T + 1 ≤ k := by
    have h1 : 6 * D * R ≤ 6 * (D * a) * s := by
      have := mul_le_mul_of_nonneg_left hRas (by positivity : (0 : ℝ) ≤ 6 * D)
      linarith
    have h2 : 6 * (D * a) * s ≤ s / 4 := by nlinarith
    have : (T : ℝ) + 1 ≤ k := by linarith
    exact_mod_cast this
  have hground : t + m + c * (k - 1) ≤ n := by
    have hk1 : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub hk]; simp
    have hDR : D * R ≤ s := by
      calc D * R ≤ D * (a * s) := mul_le_mul_of_nonneg_left hRas (by linarith)
        _ = (D * a) * s := by ring
        _ ≤ (1 / 24) * s := mul_le_mul_of_nonneg_right haD (by linarith)
        _ ≤ s := by linarith
    have hLk : L ≤ k := by linarith
    have hcR : (c : ℝ) * (k - 1) ≤ R * k := by
      have hc' : (c : ℝ) ≤ R := hc
      have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk
      calc (c : ℝ) * (k - 1) ≤ R * (k - 1) :=
            mul_le_mul_of_nonneg_right hc' (by linarith)
        _ ≤ R * k := mul_le_mul_of_nonneg_left (by linarith) hR0
    have key : (t : ℝ) + m + c * (k - 1) ≤ n := by
      calc (t : ℝ) + m + c * (k - 1) ≤ D * R ^ 2 + R * L + R * k := by
            rw [← hmRL]; linarith
        _ = R * (D * R + L + k) := by ring
        _ ≤ (a * s) * (3 * k) := by
            apply mul_le_mul hRas (by linarith) (by positivity) (by positivity)
        _ = 3 * a * (k * s) := by ring
        _ ≤ 1 * n := by
            apply mul_le_mul (by linarith) hks (by positivity) (by norm_num)
        _ = n := one_mul _
    have : ((t + m + c * (k - 1) : ℕ) : ℝ) ≤ n := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, hk1]; exact key
    exact Nat.cast_le.1 this
  have hA : (0 : ℝ) < 3 * L := by linarith
  have hbad : (t : ℝ) * (3 * L) ≤ (m / 2 : ℝ) * (T + 1) := by
    calc (t : ℝ) * (3 * L) ≤ D * R ^ 2 * (3 * L) := mul_le_mul_of_nonneg_right ht hA.le
      _ = (R * L) / 2 * (6 * D * R) := by ring
      _ ≤ (R * L) / 2 * (T + 1) :=
          mul_le_mul_of_nonneg_left hTge.le (by positivity)
      _ = (m / 2 : ℝ) * (T + 1) := by rw [hmRL]
  have hmain := impRatio_kneser_ge_of_cover hA γ hcl hcov hα hω hTk hground hbad
  refine le_trans ?_ hmain
  have hls0 : 0 < log2 s := by linarith
  rw [div_le_div_iff₀ hls0 (by positivity)]
  calc a / 144 * s * (3 * L * (3 * L)) ≤ a / 144 * s * (36 * log2 s ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith
    _ = x / 4 * log2 s := by rw [hxdef]; ring
    _ ≤ (m / 2 : ℝ) * log2 s := by
        apply mul_le_mul_of_nonneg_right _ hls0.le
        linarith

/-- **Theorem 3, deficit form, with the matching upper bound:**
`log₂ (c s / log₂ s) ≤ Δ(KG(n,k)) ≤ log₂ s`. -/
theorem prob_lower_bound_deficit (hS : SimonyiImperfectionIdentity) (hFR : FriezeReedCover)
    (hB : BollobasChromatic) (hM : MatulaIndependence) :
    ∃ c : ℝ, 0 < c ∧ ∃ s₀ : ℝ, 2 ≤ s₀ ∧ ∀ n k : ℕ, 0 < k → 2 * k ≤ n →
      s₀ ≤ sParam n k →
        log2 (c * sParam n k / log2 (sParam n k)) ≤ splittingDeficit (kneserGraph n k) ∧
          splittingDeficit (kneserGraph n k) ≤ log2 (sParam n k) := by
  obtain ⟨c, hc, s₀, hs₀, h⟩ := prob_lower_bound hFR hB hM
  refine ⟨c, hc, s₀, hs₀, fun n k hk hn hs => ?_⟩
  have hne := InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse.kneserGraph_nonempty
    (n := n) (k := k) (by omega)
  have hlog : 0 < log2 (sParam n k) := log2_pos_of_one_lt (by linarith)
  rw [splittingDeficit_eq hS]
  constructor
  · exact log2_le_log2 (by have : 0 < sParam n k := by linarith
                           positivity) (h n k hk hn hs)
  · refine log2_le_log2 (impRatio_pos _) ?_
    have hk2 : 2 ≤ k := by
      have : (2 : ℝ) ≤ k := le_trans (le_trans hs₀ hs) (min_le_left _ _)
      exact_mod_cast this
    exact (impRatio_kneser_le hk hn).trans (kneserUpper_lt_s hk2 hn).le

end InfoTheory.PaperProofs.KneserGraphSplittingDeficit
