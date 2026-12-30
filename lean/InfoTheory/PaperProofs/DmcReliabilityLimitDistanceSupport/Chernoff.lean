import InfoTheory.PaperProofs.DmcReliabilityLimitDistanceSupport.Basic

/-!
# Pairwise Chernoff coefficients of codewords

`w(u, v') = min_{0 ≤ s ≤ 1} ∑_{y^n} P_u(y^n)^s P_{v'}(y^n)^{1-s}` (common tilt), its product
form, existence of an interior minimizer, and the stationarity condition at the minimizer.
-/

open scoped BigOperators
open Filter Topology

namespace InfoTheory.PaperProofs.DmcReliabilityLimitDistance

open InfoTheory

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Single-letter Chernoff function `Z_{x,x'}(s) = ∑_y W(y|x)^s W(y|x')^{1-s}`. -/
noncomputable def Zs (W : DMC α β) (x x' : α) (s : ℝ) : ℝ :=
  ∑ b, W.trans x b ^ s * W.trans x' b ^ (1 - s)

/-- Word Chernoff function `s ↦ ∑_{y^n} P_u(y^n)^s P_{v'}(y^n)^{1-s}`. -/
noncomputable def chernoffFun (W : DMC α β) {n : ℕ} (u v : Fin n → α) (s : ℝ) : ℝ :=
  ∑ y : Fin n → β, law W u y ^ s * law W v y ^ (1 - s)

/-- Pairwise Chernoff coefficient `w(u, v') = min_{s ∈ [0,1]} ∑ P_u^s P_{v'}^{1-s}`. -/
noncomputable def chernoffCoeff (W : DMC α β) {n : ℕ} (u v : Fin n → α) : ℝ :=
  sInf (chernoffFun W u v '' Set.Icc 0 1)

/-- Exact pairwise overlap `∑_{y^n} min(P_u, P_{v'})`. -/
noncomputable def overlap2 (W : DMC α β) {n : ℕ} (u v : Fin n → α) : ℝ :=
  ∑ y : Fin n → β, min (law W u y) (law W v y)

lemma chernoffFun_eq_prod (W : DMC α β) {n : ℕ} (u v : Fin n → α) (s : ℝ) :
    chernoffFun W u v s = ∏ h, Zs W (u h) (v h) s := by
  classical
  unfold chernoffFun Zs
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [law, DMC.power]
  rw [← Real.finsetProd_rpow _ _ (fun h _ => W.nonneg _ _),
    ← Real.finsetProd_rpow _ _ (fun h _ => W.nonneg _ _), ← Finset.prod_mul_distrib]

lemma rpow_mul_rpow_eq_exp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℝ) :
    a ^ s * b ^ (1 - s) = Real.exp (Real.log a * s + Real.log b * (1 - s)) := by
  rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb, ← Real.exp_add]

lemma Zs_pos (W : DMC α β) [Nonempty β] (hW : W.IsPositive) (x x' : α) (s : ℝ) :
    0 < Zs W x x' s :=
  Finset.sum_pos (fun b _ => mul_pos (Real.rpow_pos_of_pos (hW _ _) _)
    (Real.rpow_pos_of_pos (hW _ _) _)) Finset.univ_nonempty

lemma Zs_le_one (W : DMC α β) (x x' : α) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Zs W x x' s ≤ 1 := by
  unfold Zs
  calc ∑ b, W.trans x b ^ s * W.trans x' b ^ (1 - s)
      ≤ ∑ b, (s * W.trans x b + (1 - s) * W.trans x' b) :=
        Finset.sum_le_sum fun b _ => Real.geom_mean_le_arith_mean2_weighted hs0 (by linarith)
          (W.nonneg _ _) (W.nonneg _ _) (by ring)
    _ = 1 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, W.sum_one, W.sum_one]
        ring

lemma Zs_zero (W : DMC α β) (hW : W.IsPositive) (x x' : α) : Zs W x x' 0 = 1 := by
  unfold Zs
  simp only [Real.rpow_zero, one_mul, sub_zero, Real.rpow_one, W.sum_one]

lemma Zs_one (W : DMC α β) (hW : W.IsPositive) (x x' : α) : Zs W x x' 1 = 1 := by
  unfold Zs
  simp only [Real.rpow_one, sub_self, Real.rpow_zero, mul_one, W.sum_one]

lemma Zs_self (W : DMC α β) (hW : W.IsPositive) (x : α) (s : ℝ) : Zs W x x s = 1 := by
  unfold Zs
  have : ∀ b, W.trans x b ^ s * W.trans x b ^ (1 - s) = W.trans x b := by
    intro b
    rw [← Real.rpow_add (hW _ _)]; simp
  simp_rw [this, W.sum_one]

lemma Zs_eq_exp (W : DMC α β) (hW : W.IsPositive) (x x' : α) (s : ℝ) :
    Zs W x x' s = ∑ b, Real.exp (Real.log (W.trans x b) * s + Real.log (W.trans x' b) * (1 - s)) :=
  Finset.sum_congr rfl fun b _ => rpow_mul_rpow_eq_exp (hW _ _) (hW _ _) s

/-- Derivative of `Z_{x,x'}`. -/
noncomputable def dZs (W : DMC α β) (x x' : α) (s : ℝ) : ℝ :=
  ∑ b, W.trans x b ^ s * W.trans x' b ^ (1 - s) *
    (Real.log (W.trans x b) - Real.log (W.trans x' b))

lemma hasDerivAt_Zs (W : DMC α β) (hW : W.IsPositive) (x x' : α) (s : ℝ) :
    HasDerivAt (Zs W x x') (dZs W x x' s) s := by
  have hfun : Zs W x x' = fun s => ∑ b, Real.exp (Real.log (W.trans x b) * s +
      Real.log (W.trans x' b) * (1 - s)) := funext (Zs_eq_exp W hW x x')
  rw [hfun]
  unfold dZs
  simp_rw [rpow_mul_rpow_eq_exp (hW _ _) (hW _ _)]
  apply HasDerivAt.fun_sum
  intro b _
  have h1 : HasDerivAt (fun s => Real.log (W.trans x b) * s + Real.log (W.trans x' b) * (1 - s))
      (Real.log (W.trans x b) - Real.log (W.trans x' b)) s := by
    have := ((hasDerivAt_id s).const_mul (Real.log (W.trans x b))).add
      (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).const_mul (Real.log (W.trans x' b)))
    convert this using 1
    · funext y; simp
    · ring
  exact h1.exp

lemma chernoffFun_zero (W : DMC α β) (hW : W.IsPositive) {n : ℕ} (u v : Fin n → α) :
    chernoffFun W u v 0 = 1 := by
  rw [chernoffFun_eq_prod]; simp [Zs_zero W hW]

lemma chernoffFun_one (W : DMC α β) (hW : W.IsPositive) {n : ℕ} (u v : Fin n → α) :
    chernoffFun W u v 1 = 1 := by
  rw [chernoffFun_eq_prod]; simp [Zs_one W hW]

lemma chernoffFun_pos (W : DMC α β) [Nonempty β] (hW : W.IsPositive) {n : ℕ} (u v : Fin n → α)
    (s : ℝ) : 0 < chernoffFun W u v s := by
  rw [chernoffFun_eq_prod]; exact Finset.prod_pos fun h _ => Zs_pos W hW _ _ _

lemma chernoffFun_le_one (W : DMC α β) {n : ℕ} (u v : Fin n → α) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) : chernoffFun W u v s ≤ 1 := by
  rw [chernoffFun_eq_prod]
  exact Finset.prod_le_one₀ (fun h _ => by
    unfold Zs; exact Finset.sum_nonneg fun b _ => mul_nonneg
      (Real.rpow_nonneg (W.nonneg _ _) _) (Real.rpow_nonneg (W.nonneg _ _) _))
    (fun h _ => Zs_le_one W _ _ hs0 hs1)

lemma continuous_chernoffFun (W : DMC α β) (hW : W.IsPositive) {n : ℕ} (u v : Fin n → α) :
    Continuous (chernoffFun W u v) := by
  have : chernoffFun W u v = fun s => ∏ h, Zs W (u h) (v h) s :=
    funext (chernoffFun_eq_prod W u v)
  rw [this]
  refine continuous_finsetProd _ fun h _ => ?_
  have : Zs W (u h) (v h) = fun s => ∑ b, Real.exp (Real.log (W.trans (u h) b) * s +
      Real.log (W.trans (v h) b) * (1 - s)) := funext (Zs_eq_exp W hW _ _)
  rw [this]
  fun_prop

/-- There is a minimizer `s* ∈ (0, 1)` of the Chernoff function over `[0, 1]`. -/
lemma exists_interior_min (W : DMC α β) [Nonempty β] (hW : W.IsPositive) {n : ℕ}
    (u v : Fin n → α) :
    ∃ s ∈ Set.Ioo (0 : ℝ) 1, IsMinOn (chernoffFun W u v) (Set.Icc 0 1) s := by
  obtain ⟨s0, hs0, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one)
    (continuous_chernoffFun W hW u v).continuousOn
  by_cases hint : s0 ∈ Set.Ioo (0 : ℝ) 1
  · exact ⟨s0, hint, hmin⟩
  · have hend : s0 = 0 ∨ s0 = 1 := by
      rcases hs0 with ⟨h0, h1⟩
      by_contra hne; push Not at hne
      exact hint ⟨lt_of_le_of_ne h0 (Ne.symm hne.1), lt_of_le_of_ne h1 hne.2⟩
    have hv : chernoffFun W u v s0 = 1 := by
      rcases hend with rfl | rfl
      · exact chernoffFun_zero W hW u v
      · exact chernoffFun_one W hW u v
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun s hs => ?_⟩
    have := hmin hs
    simp only [Set.mem_setOf_eq] at this ⊢
    have hh := chernoffFun_le_one W u v (s := 1 / 2) (by norm_num) (by norm_num)
    linarith

lemma chernoffCoeff_eq_of_isMinOn (W : DMC α β) {n : ℕ} (u v : Fin n → α) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hmin : IsMinOn (chernoffFun W u v) (Set.Icc 0 1) s) :
    chernoffCoeff W u v = chernoffFun W u v s := by
  unfold chernoffCoeff
  apply IsLeast.csInf_eq
  refine ⟨⟨s, hs, rfl⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact hmin ht

lemma chernoffCoeff_le (W : DMC α β) (hW : W.IsPositive) {n : ℕ} (u v : Fin n → α) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : chernoffCoeff W u v ≤ chernoffFun W u v s := by
  unfold chernoffCoeff
  refine csInf_le ⟨0, ?_⟩ ⟨s, hs, rfl⟩
  rintro _ ⟨t, -, rfl⟩
  unfold chernoffFun
  exact Finset.sum_nonneg fun y _ => mul_nonneg (Real.rpow_nonneg (law_nonneg W _ _) _)
    (Real.rpow_nonneg (law_nonneg W _ _) _)

lemma chernoffCoeff_pos (W : DMC α β) [Nonempty β] (hW : W.IsPositive) {n : ℕ}
    (u v : Fin n → α) : 0 < chernoffCoeff W u v := by
  obtain ⟨s, hs, hmin⟩ := exists_interior_min W hW u v
  rw [chernoffCoeff_eq_of_isMinOn W u v (Set.Ioo_subset_Icc_self hs) hmin]
  exact chernoffFun_pos W hW u v s

lemma chernoffCoeff_le_one (W : DMC α β) (hW : W.IsPositive) {n : ℕ} (u v : Fin n → α) :
    chernoffCoeff W u v ≤ 1 :=
  (chernoffCoeff_le W hW u v (s := 0) ⟨le_rfl, zero_le_one⟩).trans
    (chernoffFun_zero W hW u v).le

/-- Upper bound of Lemma 2: `∑ min(P_u, P_{v'}) ≤ w(u, v')`. -/
lemma overlap2_le_chernoffCoeff (W : DMC α β) [Nonempty β] (hW : W.IsPositive) {n : ℕ}
    (u v : Fin n → α) : overlap2 W u v ≤ chernoffCoeff W u v := by
  obtain ⟨s, hs, hmin⟩ := exists_interior_min W hW u v
  rw [chernoffCoeff_eq_of_isMinOn W u v (Set.Ioo_subset_Icc_self hs) hmin]
  unfold overlap2 chernoffFun
  refine Finset.sum_le_sum fun y _ => ?_
  have h0 : 0 ≤ min (law W u y) (law W v y) := le_min (law_nonneg W _ _) (law_nonneg W _ _)
  calc min (law W u y) (law W v y)
      = min (law W u y) (law W v y) ^ s * min (law W u y) (law W v y) ^ (1 - s) := by
        rw [← Real.rpow_add' h0 (by norm_num)]; simp
    _ ≤ law W u y ^ s * law W v y ^ (1 - s) := by
        apply mul_le_mul
        · exact Real.rpow_le_rpow h0 (min_le_left _ _) hs.1.le
        · exact Real.rpow_le_rpow h0 (min_le_right _ _) (by linarith [hs.2])
        · exact Real.rpow_nonneg h0 _
        · exact Real.rpow_nonneg (law_nonneg W _ _) _

/-- Stationarity at an interior minimizer:
`∑_h Z'_{u_h v_h}(s) / Z_{u_h v_h}(s) = 0`. -/
lemma stationarity (W : DMC α β) [Nonempty β] (hW : W.IsPositive) {n : ℕ} (u v : Fin n → α)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hmin : IsMinOn (chernoffFun W u v) (Set.Icc 0 1) s) :
    ∑ h, dZs W (u h) (v h) s / Zs W (u h) (v h) s = 0 := by
  set L : ℝ → ℝ := fun t => ∑ h, Real.log (Zs W (u h) (v h) t)
  have hL : ∀ t, L t = Real.log (chernoffFun W u v t) := by
    intro t
    rw [chernoffFun_eq_prod, Real.log_prod (fun h _ => (Zs_pos W hW _ _ _).ne')]
  have hminL : IsMinOn L (Set.Icc 0 1) s := by
    intro t ht
    simp only [Set.mem_setOf_eq, hL]
    exact Real.log_le_log (chernoffFun_pos W hW u v s) (hmin ht)
  have hloc : IsLocalMin L s := hminL.isLocalMin (Icc_mem_nhds hs.1 hs.2)
  have hder : HasDerivAt L (∑ h, dZs W (u h) (v h) s / Zs W (u h) (v h) s) s := by
    apply HasDerivAt.fun_sum
    intro h _
    exact (hasDerivAt_Zs W hW _ _ s).log (Zs_pos W hW _ _ _).ne'
  exact hloc.hasDerivAt_eq_zero hder

end InfoTheory.PaperProofs.DmcReliabilityLimitDistance
