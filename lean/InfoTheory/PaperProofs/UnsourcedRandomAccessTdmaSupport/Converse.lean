import InfoTheory.PaperProofs.UnsourcedRandomAccessTdmaSupport.SoftUser
import Mathlib.Analysis.InnerProductSpace.Trace

/-! The converse half of the threshold theorem: above `1/R₁` users per dimension the single-user
energy is not enough. -/

namespace InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
open MeasureTheory ProbabilityTheory Real InnerProductSpace Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

/-- Projection onto the linear relations of a family of vectors. -/
theorem exists_relation_projection {J : Type} [Fintype J] [DecidableEq J] {n : ℕ} (f : J → Euc n) :
    ∃ P : J → J → ℝ, (∀ a b, P a b = P b a) ∧ (∀ a, ∑ b, P a b • f b = 0) ∧
      (∀ t : J → ℝ, ∑ a, (∑ b, P a b * t b) ^ 2 ≤ ∑ a, t a ^ 2) ∧
      (∀ a b, |P a b| ≤ (P a a + P b b) / 2) ∧ (Fintype.card J : ℝ) - n ≤ ∑ a, P a a := by
  let e := EuclideanSpace.basisFun J ℝ
  let L : EuclideanSpace ℝ J →ₗ[ℝ] Euc n := e.toBasis.constr ℝ f
  have hL : ∀ v, L v = ∑ b, v b • f b := fun v => by
    simp [L, e, Module.Basis.constr_apply_fintype]
  let V := LinearMap.ker L
  let p := V.starProjection
  have hsym : ∀ x y, ⟪p x, y⟫ = ⟪x, p y⟫ := fun x y => V.inner_starProjection_left_eq_right x y
  have hidem : ∀ x, p (p x) = p x := fun x =>
    Submodule.starProjection_eq_self_iff.2 (V.starProjection_apply_mem x)
  let P : J → J → ℝ := fun a b => p (e a) b
  have hP : ∀ a b, P a b = ⟪p (e a), p (e b)⟫ := fun a b => by
    rw [← hsym, hidem]
    simp [P, e, EuclideanSpace.inner_single_right]
  have hPs : ∀ a b, P a b = P b a := fun a b => by rw [hP, hP, real_inner_comm]
  refine ⟨P, hPs, fun a => ?_, fun t => ?_, fun a b => ?_, ?_⟩
  · rw [← hL]; exact LinearMap.mem_ker.1 (V.starProjection_apply_mem (e a))
  · let v : EuclideanSpace ℝ J := WithLp.toLp 2 t
    have h1 : ∀ a, ∑ b, P a b * t b = p v a := fun a => by
      have : p v a = ⟪p (e a), v⟫ := by
        rw [hsym]; simp [e, EuclideanSpace.inner_single_left]
      rw [this, PiLp.inner_apply]
      simp [v, P, mul_comm]
    simp_rw [h1]
    have h2 : ‖p v‖ ≤ ‖v‖ := V.norm_starProjection_apply_le v
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h3
    simpa [v] using h3
  · rw [hP, hP a a, hP b b, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    refine (abs_real_inner_le_norm _ _).trans ?_
    nlinarith [sq_nonneg (‖p (e a)‖ - ‖p (e b)‖)]
  · have h1 : ∑ a, P a a = Module.finrank ℝ V := by
      have h := LinearMap.trace_eq_sum_inner (p : EuclideanSpace ℝ J →ₗ[ℝ] EuclideanSpace ℝ J) e
      have h2 : LinearMap.trace ℝ _ (p : EuclideanSpace ℝ J →ₗ[ℝ] EuclideanSpace ℝ J) = Module.finrank ℝ V := by
        refine LinearMap.IsProj.trace (p := V) ⟨fun x => V.starProjection_apply_mem x, fun x hx => ?_⟩
        exact Submodule.starProjection_eq_self_iff.2 hx
      rw [← h2, h]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hP, hsym]
      show _ = ⟪e a, p (e a)⟫
      rw [hidem]
    rw [h1]
    have h3 := LinearMap.finrank_range_add_finrank_ker L
    have h4 : Module.finrank ℝ (LinearMap.range L) ≤ n := by
      simpa using Submodule.finrank_le (LinearMap.range L)
    rw [finrank_euclideanSpace] at h3
    have : Fintype.card J ≤ n + Module.finrank ℝ V := by show _ ≤ n + Module.finrank ℝ (LinearMap.ker L); omega
    have : (Fintype.card J : ℝ) ≤ n + Module.finrank ℝ V := by exact_mod_cast this
    linarith

variable {n K M : ℕ} [NeZero M]

/-- Users whose clean statistics are almost determined by the output cannot carry more than `n`
almost orthonormal directions. -/
theorem relation_bound (c : Codebooks n K M) {A : ℝ} (hc : PeakEnergy c A) {R : ℕ} (g : Finset (Fin K))
    (α : Fin K → Fin R → Fin M → ℝ) {a₀ v s : ℝ} (hs : 0 < s)
    (h0 : ∀ i ∈ g, ∀ r, ∑ m, α i r m = 0) (ha : ∀ i ∈ g, ∀ r m, |α i r m| ≤ a₀)
    (hG : ∀ i ∈ g, ∀ r r', |⟪dir c i (α i r), dir c i (α i r')⟫ - if r = r' then (1:ℝ) else 0| ≤ 1 / (2 * R))
    (hv : ∀ i ∈ g, ∀ r, condVar c (stat c i (dir c i (α i r)) id) ≤ v) :
    ((g.card * R : ℕ) - n : ℝ) / 2 ≤ (g.card * R : ℕ) * (s * v + (M * a₀) ^ 2 * exp A / s) := by
  classical
  let J := g × Fin R
  have hcard : (Fintype.card J : ℝ) = (g.card * R : ℕ) := by simp [J]
  let u : J → Fin K := fun a => a.1.1
  let β : J → Fin M → ℝ := fun a => α a.1.1 a.2
  let f : J → Euc n := fun a => dir c (u a) (β a)
  have hβ : ∀ a, ∑ m, β a m = 0 := fun a => h0 _ a.1.2 _
  obtain ⟨P, hPs, hPf, hPc, hPd, hPt⟩ := exists_relation_projection f
  let T : J → (Fin K → Fin M) → Euc n → ℝ := fun a => stat c (u a) (f a) id
  have hT : ∀ a w, Tame (T a w) := fun a w => by
    refine ((Tame.norm_sub (rest c (u a) w)).const_mul ‖f a‖).mono (by simp only [T]; unfold stat; fun_prop) fun y => ?_
    exact abs_real_inner_le_norm _ _
  have hdual := dual_bound c u hβ T hT P hs
  -- left side
  have hcorr : ∀ a b, avg (fun w => ∫ y, T a w y * tilt c (u b) (β b) w y ∂stdGaussian (Euc n)) =
      -⟪f a, f b⟫ + if u a = u b then ⟪f a, f b⟫ else 0 := fun a b => by
    by_cases h : u a = u b
    · rw [if_pos h, neg_add_cancel]
      simp only [T]; rw [← h]
      exact avg_stat_tilt_same c (u a) (f a) measurable_id (hβ b)
    · rw [if_neg h, add_zero]; exact avg_stat_tilt_ne c h (f a) (hβ b)
  have hzero : ∑ a, ∑ b, P a b * -⟪f a, f b⟫ = 0 := Finset.sum_eq_zero fun a _ => by
    have := congrArg (fun x => ⟪f a, x⟫) (hPf a)
    simp only [inner_sum, real_inner_smul_right, inner_zero_right] at this
    simp only [mul_neg, Finset.sum_neg_distrib, this, neg_zero]
  have hPnn : ∀ a, 0 ≤ P a a := fun a => by have := hPd a a; linarith [abs_nonneg (P a a)]
  have hblock : (∑ a, P a a) / 2 ≤ ∑ a, ∑ b, P a b * if u a = u b then ⟪f a, f b⟫ else 0 := by
    have e1 : ∀ F : J → J → ℝ, ∑ a, ∑ b, (if u a = u b then F a b else 0) =
        ∑ i : g, ∑ r, ∑ r', F (i, r) (i, r') := fun F => by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i]
      · simp [u]
      · intro j _ hj
        refine Finset.sum_eq_zero fun r' _ => if_neg fun h => hj (Subtype.ext h.symm)
      · simp
    have e2 : ∑ a, P a a = ∑ i : g, ∑ r, P (i, r) (i, r) := Fintype.sum_prod_type _
    simp_rw [mul_ite, mul_zero]
    rw [e1 fun a b => P a b * ⟪f a, f b⟫, e2, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    rcases Nat.eq_zero_or_pos R with rfl | hR
    · simp
    have hR' : (0:ℝ) < R := by exact_mod_cast hR
    have hent : ∀ r r', (P (i, r) (i, r') * if r = r' then (1:ℝ) else 0) -
        (P (i, r) (i, r) + P (i, r') (i, r')) / 2 * (1 / (2 * R)) ≤ P (i, r) (i, r') * ⟪f (i, r), f (i, r')⟫ := by
      intro r r'
      have h1 := hG i i.2 r r'
      have h2 := hPd (i, r) (i, r')
      have h3 : |P (i, r) (i, r') * (⟪f (i, r), f (i, r')⟫ - if r = r' then (1:ℝ) else 0)| ≤
          (P (i, r) (i, r) + P (i, r') (i, r')) / 2 * (1 / (2 * R)) := by
        rw [abs_mul]; exact mul_le_mul h2 h1 (abs_nonneg _) ((abs_nonneg _).trans h2)
      have := (abs_le.1 h3).1
      rw [mul_sub] at this
      linarith
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun r' _ => hent r r')
    simp only [Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp only [← Finset.sum_mul, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    field_simp; ring
  have hleft : (∑ a, P a a) / 2 ≤
      ∑ a, ∑ b, P a b * avg (fun w => ∫ y, T a w y * tilt c (u b) (β b) w y ∂stdGaussian (Euc n)) := by
    simp_rw [hcorr, mul_add, Finset.sum_add_distrib]
    rw [hzero, zero_add]; exact hblock
  -- right side
  have hsecond : ∑ a, avg (fun w => ∫ y, (∑ b, P a b * tilt c (u b) (β b) w y) ^ 2 / lik (signal c w) y
      ∂stdGaussian (Euc n)) ≤ Fintype.card J * ((M * a₀) ^ 2 * exp A) := by
    rw [← avg_sum]
    refine (avg_mono (g := fun _ => Fintype.card J * ((M * a₀) ^ 2 * exp A)) fun w => ?_).trans (avg_const _).le
    have hexp : ∀ a y, (∑ b, P a b * tilt c (u b) (β b) w y) ^ 2 / lik (signal c w) y =
        ∑ b, ∑ b', P a b * P a b' * (tilt c (u b) (β b) w y * tilt c (u b') (β b') w y / lik (signal c w) y) := by
      intro a y
      rw [sq, Finset.sum_mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun b' _ => by ring
    have hi : ∀ a, Integrable (fun y => (∑ b, P a b * tilt c (u b) (β b) w y) ^ 2 / lik (signal c w) y)
        (stdGaussian (Euc n)) := fun a => by
      simp_rw [hexp]
      exact integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun b' _ => (integrable_tilt_mul ..).const_mul _
    have hi2 : ∀ b, Integrable (fun y => tilt c (u b) (β b) w y * tilt c (u b) (β b) w y / lik (signal c w) y)
        (stdGaussian (Euc n)) := fun b => integrable_tilt_mul ..
    rw [← integral_finsetSum _ fun a _ => hi a]
    calc _ ≤ ∫ y, ∑ b, tilt c (u b) (β b) w y * tilt c (u b) (β b) w y / lik (signal c w) y ∂stdGaussian (Euc n) := by
          refine integral_mono (integrable_finsetSum _ fun a _ => hi a) (integrable_finsetSum _ fun b _ => hi2 b) fun y => ?_
          show ∑ a, (∑ b, P a b * tilt c (u b) (β b) w y) ^ 2 / lik (signal c w) y ≤ ∑ b, tilt c (u b) (β b) w y * tilt c (u b) (β b) w y / lik (signal c w) y
          rw [← Finset.sum_div, ← Finset.sum_div]
          refine div_le_div_of_nonneg_right ?_ (lik_pos _ _).le
          simpa only [← sq] using hPc fun b => tilt c (u b) (β b) w y
      _ = ∑ b, (M * β b (w (u b))) * (M * β b (w (u b))) * exp ⟪c (u b) (w (u b)), c (u b) (w (u b))⟫ := by
          rw [integral_finsetSum _ fun b _ => hi2 b]
          exact Finset.sum_congr rfl fun b _ => integral_tilt_mul ..
      _ ≤ ∑ _b : J, (M * a₀) ^ 2 * exp A := by
          refine Finset.sum_le_sum fun b _ => ?_
          have h1 : |β b (w (u b))| ≤ a₀ := ha _ b.1.2 _ _
          have h2 : β b (w (u b)) ^ 2 ≤ a₀ ^ 2 := by rw [← sq_abs]; gcongr
          rw [← sq, mul_pow, mul_pow, real_inner_self_eq_norm_sq]
          gcongr
          exact hc _ _
      _ = _ := by simp
  have hvar : ∑ a, condVar c (T a) ≤ Fintype.card J * v := by
    calc _ ≤ ∑ _a : J, v := Finset.sum_le_sum fun a _ => hv _ a.1.2 _
      _ = _ := by simp
  rw [← hcard]
  have h1 := mul_le_mul_of_nonneg_left hvar hs.le
  have h2 := mul_le_mul_of_nonneg_left hsecond (one_div_nonneg.2 hs.le)
  calc _ ≤ (∑ a, P a a) / 2 := by linarith
    _ ≤ s * (Fintype.card J * v) + 1 / s * (Fintype.card J * ((M * a₀) ^ 2 * exp A)) := by linarith
    _ = _ := by ring

/-- **Soft per-user statement.** -/
theorem soft_user (hM : 2 ≤ M) {A : ℝ} (hA : 0 < A) :
    ∃ a₀ ≥ 0, ∀ v > 0, ∃ κ > 0, κ ≤ 1 ∧ ∀ (n K : ℕ), M - 1 ≤ n → ∀ (c : Codebooks n K M) (dec : Decoder n K M)
      (i : Fin K), PeakEnergy c (A + κ) → PcStar M A - κ ≤ success c dec i →
      ∃ α : Fin (R1 M A) → Fin M → ℝ, (∀ r, ∑ m, α r m = 0) ∧ (∀ r m, |α r m| ≤ a₀) ∧
        (∀ r r', |⟪dir c i (α r), dir c i (α r')⟫ - if r = r' then (1:ℝ) else 0| ≤ 1 / (2 * R1 M A)) ∧
        ∀ r, condVar c (stat c i (dir c i (α r)) id) ≤ v := by
  obtain ⟨t, ht, htt⟩ : ∃ t > 0, t ≤ 1 / (2 * (R1 M A : ℝ)) ∨ R1 M A = 0 := by
    rcases Nat.eq_zero_or_pos (R1 M A) with h | h
    · exact ⟨1, one_pos, .inr h⟩
    · have : (0:ℝ) < R1 M A := by exact_mod_cast h
      exact ⟨_, by positivity, .inl le_rfl⟩
  obtain ⟨κ₁, hκ₁, a₀, ha₀, hloc⟩ := local_data (M := M) hM hA ht
  refine ⟨a₀, ha₀, fun v hv => ?_⟩
  let S := {C ∈ Ball M (A + κ₁) | PcStar M A - κ₁ ≤ Pc C}
  have hS : IsCompact S := (isCompact_Ball _).inter_right (isClosed_le continuous_const continuous_Pc)
  set b : ℝ := M * (a₀ * √(A + κ₁)) with hb
  have hb0 : 0 ≤ b := by positivity
  set m : ℝ := 8 * ((A + κ₁) ^ 2 + m4 (M - 1)) with hm
  have hm0 : 0 ≤ m := by
    have : 0 ≤ m4 (M - 1) := integral_nonneg fun g => by positivity
    positivity
  -- parameters
  obtain ⟨η, hη, hη1⟩ : ∃ η > 0, (M * (a₀ * η)) ^ 2 ≤ v / 3 := by
    have hc : Tendsto (fun η : ℝ => (M * (a₀ * η)) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun η : ℝ => (M * (a₀ * η)) ^ 2 := by fun_prop
      have h := this.tendsto 0
      simp only [mul_zero, zero_pow two_ne_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] at h
      exact h.mono_left nhdsWithin_le_nhds
    obtain ⟨η, h1, h2⟩ := ((hc.eventually (gt_mem_nhds (by positivity : (0:ℝ) < v / 3))).and self_mem_nhdsWithin).exists
    exact ⟨η, h2, h1.le⟩
  obtain ⟨R, hR, hR1⟩ : ∃ R > 0, 4 * b ^ 2 / R ^ 2 * m ≤ v / 3 := by
    refine ⟨√(12 * b ^ 2 * m / v + 1), by positivity, ?_⟩
    rw [sq_sqrt (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : v / 3 * (12 * b ^ 2 * m / v + 1) = 4 * b ^ 2 * m + v / 3 := by field_simp; ring
    rw [this]; linarith
  obtain ⟨Q, κc, hκc, hQ⟩ := finite_shifts hS (fun C hC => (hloc C hC).1) R hη
  set D : ℝ := 4 * b ^ 2 * R ^ 2 / κc with hD
  have hD0 : 0 ≤ D := by positivity
  set E : ℝ := ∑ q ∈ Q, exp (‖q‖ ^ 2) with hE
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun q _ => (exp_pos _).le
  set B : ℝ := 6 * D * E / v + 1 with hBd
  have hB : 0 < B := by positivity
  have hB1 : D * (E / B) ≤ v / 6 := by
    rw [← mul_div_assoc, div_le_iff₀ hB]
    have : v / 6 * B = D * E + v / 6 := by rw [hBd]; field_simp
    rw [this]; linarith
  set ρ : ℝ := v / (6 * (D * (Q.card * B) + 1)) with hρd
  have hρ : 0 < ρ := by positivity
  have hρ1 : D * (Q.card * (B * ρ)) ≤ v / 6 := by
    have h1 : (D * (Q.card * B) + 1) * ρ = v / 6 := by rw [hρd]; field_simp
    nlinarith
  obtain ⟨κ₂, hκ₂, hκ₂'⟩ := PcStar_right_cont (M := M) hA.le (half_pos hρ)
  let κ := min (min κ₁ κ₂) (min (ρ / 2) 1)
  have hκ : 0 < κ := lt_min (lt_min hκ₁ hκ₂) (lt_min (half_pos hρ) one_pos)
  have k1 : κ ≤ κ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have k2 : κ ≤ κ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have k3 : κ ≤ ρ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨κ, hκ, (min_le_right _ _).trans (min_le_right _ _), fun n K hn c dec i hc hsucc => ?_⟩
  obtain ⟨ι, u, C, hu, hcC, hnorm⟩ := exists_reduction hn (c i)
  have hPc : Pc (c i) = Pc C := by
    rw [show c i = fun m => u + ι (C m) from funext hcC]; exact Pc_isometry ι u hu C
  have hreg := regret_nonneg c dec i
  have hsp := success_eq_Pc_sub c dec i
  have hCB : C ∈ Ball M (A + κ) := fun m => (hnorm m).trans (hc i m)
  have hCS : C ∈ S := ⟨Ball_mono (by linarith) hCB, by linarith⟩
  have hregle : regret c dec i ≤ ρ := by
    have h1 := Pc_le_PcStar hCB
    have h2 := PcStar_mono (M := M) (A := A + κ) (B := A + κ₂) (by positivity) (by linarith)
    linarith
  obtain ⟨-, α, hα0, hαa, hαG⟩ := hloc C hCS
  have hdir := fun r => dir_reduction ι u C c i hcC (hα0 r)
  refine ⟨α, hα0, hαa, fun r r' => ?_, fun r => ?_⟩
  · rw [hdir, hdir, ι.inner_map_map]
    rcases htt with h | h
    · exact (hαG r r').trans h
    · exact absurd r.2 (by omega)
  · refine (condVar_stat_le ι u hu C c dec i hcC (by positivity) hCS.1 (hα0 r) ha₀ (hαa r) hR hη hκc hB Q
      (fun ξ ξ' h1 h2 h3 => hQ C hCS ξ ξ' h1 h2 h3)).trans ?_
    rw [← hb, ← hD, ← hm]
    have : D * ∑ q ∈ Q, (B * regret c dec i + exp (‖q‖ ^ 2) / B) ≤ v / 6 + v / 6 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div, mul_add]
      refine add_le_add (le_trans ?_ hρ1) hB1
      gcongr
    linarith

/-- **Converse.** If `R₁ > 0` directions per user do not fit, the single-user energy fails with a
uniform margin: at most `(1+θ)n/R₁` users can be nearly optimal. -/
theorem few_good_users (hM : 2 ≤ M) {A : ℝ} (hA : 0 < A) {θ : ℝ} (hθ : 0 < θ) :
    ∃ κ > 0, ∀ (n K : ℕ), M - 1 ≤ n → ∀ (c : Codebooks n K M) (dec : Decoder n K M),
      PeakEnergy c (A + κ) → ((Finset.univ.filter fun i => PcStar M A - κ ≤ success c dec i).card * R1 M A : ℕ)
        ≤ (1 + θ) * n := by
  classical
  obtain ⟨a₀, ha₀, hsoft⟩ := soft_user hM hA
  set H : ℝ := (M * a₀) ^ 2 * exp (A + 1) with hH
  have hH0 : 0 ≤ H := by positivity
  set θ' : ℝ := θ / (1 + θ) with hθ'
  have hθ0 : 0 < θ' := by positivity
  set s : ℝ := 8 * (H + 1) / θ' with hs
  have hs0 : 0 < s := by positivity
  obtain ⟨κ, hκ, hκ1, h⟩ := hsoft (θ' / (8 * s)) (by positivity)
  refine ⟨κ, hκ, fun n K hn c dec hc => ?_⟩
  set g := Finset.univ.filter fun i => PcStar M A - κ ≤ success c dec i with hg
  have h' : ∀ i ∈ g, _ := fun i hi => h n K hn c dec i hc (Finset.mem_filter.1 hi).2
  choose! α h1 h2 h3 h4 using h'
  have hc1 : PeakEnergy c (A + 1) := fun i m => (hc i m).trans (by linarith)
  have hb := relation_bound c hc1 g α hs0 h1 h2 h3 h4
  set N : ℝ := ((g.card * R1 M A : ℕ) : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have e1 : s * (θ' / (8 * s)) = θ' / 8 := by field_simp
  have e2 : H / s ≤ θ' / 8 := by
    rw [hs, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h5 : (N - n) / 2 ≤ N * (θ' / 4) := hb.trans (mul_le_mul_of_nonneg_left (by rw [e1]; linarith) hN)
  have h6 : N * (1 - θ' / 2) ≤ n := by linarith
  have h7 : 1 - θ' ≤ 1 - θ' / 2 := by linarith
  have h8 : N * (1 - θ') ≤ n := (mul_le_mul_of_nonneg_left h7 hN).trans h6
  have h9 : 1 - θ' = 1 / (1 + θ) := by rw [hθ']; field_simp; ring
  rw [h9, mul_one_div, div_le_iff₀ (by positivity)] at h8
  linarith

end InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
