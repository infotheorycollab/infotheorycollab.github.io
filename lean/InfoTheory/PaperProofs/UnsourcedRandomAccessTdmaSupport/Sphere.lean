import InfoTheory.PaperProofs.UnsourcedRandomAccessTdmaSupport.Phi
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Optimal constellations that do not span `M - 1` dimensions lie on the sphere of full energy.
Among four points of full energy in a plane, the square is best. -/

namespace InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
open MeasureTheory ProbabilityTheory Real InnerProductSpace Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {M : ℕ} [NeZero M]

/-- Moving one point orthogonally to the whole constellation strictly helps. -/
theorem lift_gt {C : Fin M → F} {a b : Fin M} (hab : C a ≠ C b) {e : F} (he : e ≠ 0)
    (horth : ∀ m, ⟪C m, e⟫ = 0) : Pc C < Pc (Function.update C b (C b + e)) := by
  classical
  have hne : a ≠ b := fun h => hab (h ▸ rfl)
  set C' := Function.update C b (C b + e) with hC'
  have hinv : ∀ m z, lik (C m) (e + z) = lik (C m) z := fun m z => by simp [lik, inner_add_right, horth]
  have hinvM : ∀ z, maxLik C (e + z) = maxLik C z := fun z => by simp only [maxLik, hinv]
  let S : Set F := {z | lik (C b) z = maxLik C z}
  have hS : MeasurableSet S := (isClosed_eq (continuous_lik _) (continuous_maxLik C)).measurableSet
  have hSe : ∀ z, e + z ∈ S ↔ z ∈ S := fun z => by simp only [S, Set.mem_setOf_eq, hinv, hinvM]
  have hint : ∫ z, S.indicator (lik (C b + e)) z ∂stdGaussian F = ∫ z, S.indicator (lik (C b)) z ∂stdGaussian F := by
    have h1 := lik_set (C b + e) hS
    have h2 := lik_set (C b) hS
    refine h1.trans (Eq.trans ?_ h2.symm)
    congr 1; ext z
    have := hSe (C b + z)
    simp only [Set.mem_setOf_eq]
    rw [← this]; congr! 1; abel
  let ψ : F → ℝ := fun z => min (max 0 (lik (C b + e) z - maxLik C z)) (maxLik C z - lik (C b) z)
  have hψc : Continuous ψ := (continuous_const.max ((continuous_lik _).sub (continuous_maxLik C))).min
    ((continuous_maxLik C).sub (continuous_lik _))
  have hψ0 : ∀ z, 0 ≤ ψ z := fun z => le_min (le_max_left _ _) (sub_nonneg.2 (le_maxLik C z b))
  have hψi : Integrable ψ (stdGaussian F) := (integrable_maxLik C).mono' hψc.aestronglyMeasurable
    (Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (hψ0 z)]
      exact (min_le_right _ _).trans (by linarith [lik_pos (C b) z]))
  have hpt : ∀ z, S.indicator (lik (C b + e)) z + (maxLik C z - S.indicator (lik (C b)) z) + ψ z ≤ maxLik C' z := fun z => by
    by_cases hz : z ∈ S
    · have hz' : lik (C b) z = maxLik C z := hz
      have h1 : ψ z ≤ 0 := (min_le_right _ _).trans (by rw [hz', sub_self])
      have h2 := le_maxLik C' z b
      rw [hC', Function.update_self] at h2
      rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, hz']; linarith
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
      obtain ⟨m, hm⟩ := exists_maxLik C z
      have hmb : m ≠ b := fun h => hz (by subst h; exact hm)
      have h1 := le_maxLik C' z m
      rw [hC', Function.update_of_ne hmb, hm] at h1
      have h2 := le_maxLik C' z b
      rw [hC', Function.update_self] at h2
      have h3 : ψ z ≤ max 0 (lik (C b + e) z - maxLik C z) := min_le_left _ _
      rcases max_cases (0:ℝ) (lik (C b + e) z - maxLik C z) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, 0 < ψ (C a + t • e) := by
    have h1 : ∀ (m : Fin M) (t : ℝ), lik (C m) (C a + t • e) = lik (C m) (C a) := fun m t => by
      rw [lik, lik, inner_add_right, real_inner_smul_right, horth, mul_zero, add_zero]
    have h2 : ∀ t : ℝ, maxLik C (C a + t • e) = maxLik C (C a) := fun t => by simp only [maxLik, h1]
    have h3 : lik (C b) (C a) < maxLik C (C a) := (lik_self_lt hab.symm).trans_le (le_maxLik C (C a) a)
    have he2 : 0 < ‖e‖ ^ 2 := by have := norm_pos_iff.2 he; positivity
    have h4 : ∀ t : ℝ, lik (C b + e) (C a + t • e) = exp (t * ‖e‖ ^ 2 + (⟪C b + e, C a⟫ - ‖C b + e‖ ^ 2 / 2)) := fun t => by
      rw [lik, inner_add_right, real_inner_smul_right, inner_add_left (C b) e e, horth, real_inner_self_eq_norm_sq]
      congr 1; ring
    have h5 : Tendsto (fun t : ℝ => lik (C b + e) (C a + t • e)) atTop atTop := by
      simp_rw [h4]
      exact tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_mul_const he2))
    obtain ⟨t, ht⟩ := (h5.eventually_gt_atTop (maxLik C (C a))).exists
    refine ⟨t, lt_min (lt_max_of_lt_right ?_) ?_⟩
    · rw [h2]; linarith
    · rw [h2, h1]; linarith
  have hpos := integral_pos_of_pos hψc hψ0 hψi ht
  have i1 : Integrable (S.indicator (lik (C b + e))) (stdGaussian F) := (integrable_lik _).indicator hS
  have i2 : Integrable (S.indicator (lik (C b))) (stdGaussian F) := (integrable_lik _).indicator hS
  have hmono := integral_mono ((i1.add ((integrable_maxLik C).sub i2)).add hψi) (integrable_maxLik C') hpt
  have hsum : ∫ z, ((S.indicator (lik (C b + e)) + (maxLik C - S.indicator (lik (C b)))) + ψ) z ∂stdGaussian F =
      ∫ z, maxLik C z ∂stdGaussian F + ∫ z, ψ z ∂stdGaussian F := by
    rw [integral_add' (i1.add ((integrable_maxLik C).sub i2)) hψi, integral_add' i1 ((integrable_maxLik C).sub i2),
      integral_sub' (integrable_maxLik C) i2, hint]; ring
  have hM0 : (0:ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne M))
  unfold Pc
  refine div_lt_div_of_pos_right ?_ hM0
  have : ∫ z, maxLik C z ∂stdGaussian F + ∫ z, ψ z ∂stdGaussian F ≤ ∫ z, maxLik C' z ∂stdGaussian F := by
    rw [← hsum]; exact hmono
  linarith

/-- Truncated likelihoods have the same integral for all points of one energy. -/
lemma integral_excess_eq {x y : F} (h : ‖x‖ = ‖y‖) (τ : ℝ → ℝ) :
    ∫ z, max 0 (lik x z - τ ‖z‖) ∂stdGaussian F = ∫ z, max 0 (lik y z - τ ‖z‖) ∂stdGaussian F := by
  let ρ : F ≃ₗᵢ[ℝ] F := (ℝ ∙ (x - y))ᗮ.reflection
  have hρ : ρ x = y := Submodule.reflection_sub h
  have h1 := stdGaussian_map ρ
  conv_rhs => rw [← h1]
  have h2 := ρ.toHomeomorph.isClosedEmbedding.measurableEmbedding.integral_map (μ := stdGaussian F)
    fun z => max 0 (lik y z - τ ‖z‖)
  refine Eq.trans ?_ h2.symm
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show _ = max 0 (lik y (ρ z) - τ ‖ρ z‖)
  have h3 : lik y (ρ z) = lik x z := by
    unfold lik
    rw [show ⟪y, ρ z⟫ = ⟪x, z⟫ by rw [← ρ.inner_map_map x z, hρ], ← h]
  rw [h3, ρ.norm_map]
end

variable {M : ℕ} [NeZero M]

/-- An optimal constellation that fits into fewer than `M - 1` dimensions has full energy at every point. -/
theorem full_energy (hM : 2 ≤ M) {A : ℝ} {d : ℕ} (hd : d < M - 1) {D : Fin M → Euc d}
    (hinj : Function.Injective D) (hD : ∀ m, ‖D m‖ ^ 2 ≤ A) (hopt : PcStar M A ≤ Pc D) (b : Fin M) : ‖D b‖ ^ 2 = A := by
  classical
  refine le_antisymm (hD b) (le_of_not_gt fun hlt => ?_)
  obtain ⟨ι, -⟩ := exists_isometry_range hd.le (⊥ : Submodule ℝ (Euc (M - 1))) (by simp)
  have hr : LinearMap.range ι.toLinearMap ≠ ⊤ := fun h => by
    have h1 := LinearMap.finrank_range_of_inj ι.injective
    have h2 : Module.finrank ℝ (LinearMap.range ι.toLinearMap) = d := by
      exact h1.trans (by simp)
    rw [h, finrank_top, finrank_euclideanSpace, Fintype.card_fin] at h2
    omega
  obtain ⟨e₀, he₀, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun h => hr ((Submodule.orthogonal_eq_bot_iff).1 h))
  have horth : ∀ x, ⟪ι x, e₀⟫ = 0 := fun x => (Submodule.mem_orthogonal _ _).1 he₀ _ ⟨x, rfl⟩
  have hn : 0 < ‖e₀‖ := norm_pos_iff.2 hne
  set s := √(A - ‖D b‖ ^ 2) / ‖e₀‖
  have hs : 0 < s := div_pos (sqrt_pos.2 (by linarith)) hn
  obtain ⟨a, hab⟩ : ∃ a : Fin M, a ≠ b := by
    haveI : Nontrivial (Fin M) := Fin.nontrivial_iff_two_le.2 hM
    exact exists_ne b
  have h1 := lift_gt (C := fun m => ι (D m)) (a := a) (b := b) (fun h => hab (hinj (ι.injective h)))
    (e := s • e₀) (smul_ne_zero hs.ne' hne) (fun m => by rw [real_inner_smul_right, horth, mul_zero])
  have h2 : Pc (fun m => ι (D m)) = Pc D := by
    have := Pc_isometry ι 0 (fun x => inner_zero_left _) D
    simpa using this
  have h3 : Function.update (fun m => ι (D m)) b (ι (D b) + s • e₀) ∈ Ball M A := fun m => by
    by_cases h : m = b
    · subst h
      rw [Function.update_self, norm_add_sq_real, real_inner_smul_right, horth, ι.norm_map, norm_smul,
        Real.norm_of_nonneg hs.le, mul_zero, mul_zero, add_zero, div_mul_cancel₀ _ hn.ne', sq_sqrt (by linarith)]
      linarith
    · rw [Function.update_of_ne h, ι.norm_map]; exact hD m
  linarith [Pc_le_PcStar h3]

/-- A constellation of dimension at most `d` attaining the optimum, in coordinates of `ℝ^d`. -/
lemma exists_low {A : ℝ} (hA : 0 < A) (hM : 2 ≤ M) {d : ℕ} (hd : d ≤ M - 1) (h : R1 M A ≤ d) :
    ∃ D : Fin M → Euc d, Function.Injective D ∧ (∀ m, ‖D m‖ ^ 2 ≤ A) ∧ PcStar M A = Pc D := by
  obtain ⟨C, hC, hdim⟩ : R1 M A ∈ affDim '' Optimal M A := Nat.sInf_mem ((exists_optimal hA.le).image _)
  obtain ⟨ι, u, D, hu, hD, hn⟩ := exists_reduction_dim hd C (hdim.trans_le h)
  refine ⟨D, fun a b hab => optimal_injective hM hA hC (by rw [hD, hD, hab]), fun m => (hn m).trans (hC.1 m), ?_⟩
  rw [← hC.2, ← Pc_isometry ι u hu D]
  congr 1; funext m; exact hD m

/-- Optimal constellations of three or more points are not collinear. -/
theorem two_le_R1 (hM : 3 ≤ M) {A : ℝ} (hA : 0 < A) : 2 ≤ R1 M A := by
  by_contra hlt; push Not at hlt
  obtain ⟨D, hinj, hD, hP⟩ := exists_low (M := M) hA (by omega) (d := 1) (by omega) (by omega)
  have h := full_energy (by omega) (by omega) hinj hD hP.le
  have h1 : ∀ m, D m 0 ^ 2 = A := fun m => by
    have := h m
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one] at this
  have hd : ∀ m m', D m 0 = D m' 0 → m = m' := fun m m' e => hinj (by ext i; fin_cases i; exact e)
  let a : Fin M := ⟨0, by omega⟩
  let b : Fin M := ⟨1, by omega⟩
  let c : Fin M := ⟨2, by omega⟩
  have hs : ∀ m m', D m 0 = D m' 0 ∨ D m 0 = -D m' 0 := fun m m' => sq_eq_sq_iff_eq_or_eq_neg.1 ((h1 m).trans (h1 m').symm)
  have hab : D a 0 = -D b 0 := (hs a b).resolve_left fun e => by simpa [a, b] using hd a b e
  have hac : D a 0 = -D c 0 := (hs a c).resolve_left fun e => by simpa [a, c] using hd a c e
  have := hd b c (by linarith)
  simp [b, c] at this

/-- **Ternary payloads**, no cited input. -/
theorem R1_three {A : ℝ} (hA : 0 < A) : R1 3 A = 2 :=
  le_antisymm (R1_le hA.le) (two_le_R1 le_rfl hA)

/-! ### Four points in a plane -/

/-- Signs of the four quadrants. -/
def sgn₁ : Fin 4 → ℝ := ![1, 1, -1, -1]
def sgn₂ : Fin 4 → ℝ := ![1, -1, 1, -1]

/-- The square with vertices `(±r, ±r)`. -/
noncomputable def sq4 (r : ℝ) (m : Fin 4) : Euc 2 := !₂[r * sgn₁ m, r * sgn₂ m]

lemma norm_sq4 (r : ℝ) (m : Fin 4) : ‖sq4 r m‖ ^ 2 = 2 * r ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  fin_cases m <;> simp [sq4, sgn₁, sgn₂] <;> ring

lemma lik_sq4 (r : ℝ) (m : Fin 4) (z : Euc 2) : lik (sq4 r m) z = exp (r * (sgn₁ m * z 0 + sgn₂ m * z 1) - r ^ 2) := by
  rw [lik, norm_sq4, PiLp.inner_apply, Fin.sum_univ_two]
  congr 1
  simp [sq4]; ring

/-- **Four points of energy `2r²` in the plane do no better than the square.** -/
theorem planar_le {r : ℝ} (hr : 0 < r) {D : Fin 4 → Euc 2} (hD : ∀ m, ‖D m‖ ^ 2 = 2 * r ^ 2) : Pc D ≤ Pc (sq4 r) := by
  let τ : ℝ → ℝ := fun s => exp (r * s - r ^ 2)
  have hlow : ∀ z, τ ‖z‖ + ∑ m, max 0 (lik (sq4 r m) z - τ ‖z‖) ≤ maxLik (sq4 r) z := fun z => by
    have hn : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hn0 := norm_nonneg z
    obtain ⟨m, h1, h2⟩ : ∃ m : Fin 4, 0 ≤ sgn₁ m * z 0 ∧ 0 ≤ sgn₂ m * z 1 := by
      rcases le_total 0 (z 0) with a | a <;> rcases le_total 0 (z 1) with b | b
      · exact ⟨0, by simpa [sgn₁] using a, by simpa [sgn₂] using b⟩
      · exact ⟨1, by simpa [sgn₁] using a, by simpa [sgn₂] using b⟩
      · exact ⟨2, by simpa [sgn₁] using a, by simpa [sgn₂] using b⟩
      · exact ⟨3, by simpa [sgn₁] using a, by simpa [sgn₂] using b⟩
    have s1 : ∀ m, sgn₁ m = 1 ∨ sgn₁ m = -1 := fun m => by fin_cases m <;> simp [sgn₁]
    have s2 : ∀ m, sgn₂ m = 1 ∨ sgn₂ m = -1 := fun m => by fin_cases m <;> simp [sgn₂]
    have s3 : ∀ m m', sgn₁ m = sgn₁ m' → sgn₂ m = sgn₂ m' → m = m' := fun m m' => by
      fin_cases m <;> fin_cases m' <;> simp [sgn₁, sgn₂] <;> norm_num
    have hge : τ ‖z‖ ≤ lik (sq4 r m) z := by
      rw [lik_sq4, exp_le_exp]
      have : ‖z‖ ≤ sgn₁ m * z 0 + sgn₂ m * z 1 := by
        refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
        rw [hn]
        have e1 : (sgn₁ m * z 0) ^ 2 = z 0 ^ 2 := by rcases s1 m with h | h <;> rw [h] <;> ring
        have e2 : (sgn₂ m * z 1) ^ 2 = z 1 ^ 2 := by rcases s2 m with h | h <;> rw [h] <;> ring
        nlinarith [mul_nonneg h1 h2]
      nlinarith
    have hz : ∀ m', m' ≠ m → max 0 (lik (sq4 r m') z - τ ‖z‖) = 0 := fun m' hne => by
      refine max_eq_left (sub_nonpos.2 ?_)
      rw [lik_sq4, exp_le_exp]
      have a0 : |z 0| ≤ ‖z‖ := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (z 1)]) hn0
      have a1 : |z 1| ≤ ‖z‖ := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (z 0)]) hn0
      have a0' := abs_le.1 a0
      have a1' := abs_le.1 a1
      have : sgn₁ m' * z 0 + sgn₂ m' * z 1 ≤ ‖z‖ := by
        rcases s1 m with h | h <;> rcases s2 m with h' | h' <;> rcases s1 m' with k | k <;> rcases s2 m' with k' | k' <;>
          first
          | exact absurd (s3 m' m (k.trans h.symm) (k'.trans h'.symm)) hne
          | (rw [h] at h1; rw [h'] at h2; rw [k, k']; linarith)
      nlinarith
    rw [Finset.sum_eq_single m (fun m' _ h => hz m' h) (by simp), max_eq_right (sub_nonneg.2 hge)]
    linarith [le_maxLik (sq4 r) z m]
  have hup : ∀ z, maxLik D z ≤ τ ‖z‖ + ∑ m, max 0 (lik (D m) z - τ ‖z‖) := fun z => maxLik_le fun m => by
    have h1 := Finset.single_le_sum (f := fun m => max 0 (lik (D m) z - τ ‖z‖)) (fun _ _ => le_max_left _ _) (Finset.mem_univ m)
    have h2 := le_max_right 0 (lik (D m) z - τ ‖z‖)
    linarith
  have hτc : Continuous fun z : Euc 2 => τ ‖z‖ := by simp only [τ]; fun_prop
  have iτ : Integrable (fun z : Euc 2 => τ ‖z‖) (stdGaussian (Euc 2)) :=
    (integrable_maxLik (sq4 r)).mono' hτc.aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (exp_pos _).le]
      have := Finset.sum_nonneg (s := Finset.univ) fun (m : Fin 4) _ => le_max_left 0 (lik (sq4 r m) z - τ ‖z‖)
      linarith [hlow z])
  have ie : ∀ x : Euc 2, Integrable (fun z => max 0 (lik x z - τ ‖z‖)) (stdGaussian (Euc 2)) := fun x =>
    (integrable_lik x).mono' (continuous_const.max ((continuous_lik x).sub hτc)).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (le_max_left _ _)]
        exact max_le (lik_pos _ _).le (by linarith [exp_pos (r * ‖z‖ - r ^ 2)]))
  have hc : ∀ C : Fin 4 → Euc 2, ∫ z, (τ ‖z‖ + ∑ m, max 0 (lik (C m) z - τ ‖z‖)) ∂stdGaussian (Euc 2) =
      ∫ z, τ ‖z‖ ∂stdGaussian (Euc 2) + ∑ m, ∫ z, max 0 (lik (C m) z - τ ‖z‖) ∂stdGaussian (Euc 2) := fun C => by
    rw [integral_add iτ (integrable_finsetSum _ fun m _ => ie _), integral_finsetSum _ fun m _ => ie _]
  have i4 : ∀ C : Fin 4 → Euc 2, Integrable (fun z => τ ‖z‖ + ∑ m, max 0 (lik (C m) z - τ ‖z‖)) (stdGaussian (Euc 2)) :=
    fun C => iτ.add (integrable_finsetSum _ fun m _ => ie _)
  have h1 := integral_mono (integrable_maxLik D) (i4 D) hup
  have h2 := integral_mono (i4 (sq4 r)) (integrable_maxLik (sq4 r)) hlow
  rw [hc] at h1 h2
  have h3 : ∀ m, ∫ z, max 0 (lik (D m) z - τ ‖z‖) ∂stdGaussian (Euc 2) =
      ∫ z, max 0 (lik (sq4 r m) z - τ ‖z‖) ∂stdGaussian (Euc 2) := fun m =>
    integral_excess_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ((hD m).trans (norm_sq4 r m).symm)) τ
  simp_rw [h3] at h1
  unfold Pc
  exact div_le_div_of_nonneg_right (h1.trans h2) (Nat.cast_nonneg _)

end InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
