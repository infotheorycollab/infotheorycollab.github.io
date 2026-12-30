import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.VanishMain

/-!
# The limiting conditional entropy (Theorem 6(1))
-/

open scoped BigOperators ENNReal NNReal Matrix
open Set Filter Topology MeasureTheory WithLp ProbabilityTheory

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {k : ℕ}

/-- The all-ones matrix. -/
def oneM (k : ℕ) : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun _ _ => 1

lemma gN_shift {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosSemidef) (m : Fin k → ℝ) :
    gN m A = (gN 0 A).map fun x => (toLp 2 (x.ofLp + m) : EuclideanSpace ℝ (Fin k)) := by
  have h := gN_map hA (1 : Matrix (Fin k) (Fin k) ℝ) 0 m
  simp only [Matrix.one_mulVec, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, zero_add] at h
  exact h.symm

/-- Statistics that ignore a common additive constant do not see an all-ones covariance component. -/
theorem gN_invariant {β : Type*} [MeasurableSpace β] {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosSemidef) {s : ℝ}
    (hs : 0 ≤ s) (m : Fin k → ℝ) (c : ℝ) {F : (Fin k → ℝ) → β} (hF : Measurable F)
    (hinv : ∀ z c, F (fun i => z i + c) = F z) :
    (gN (fun i => m i + c) (A + s • oneM k)).map (fun x => F x.ofLp) = (gN m A).map fun x => F x.ofLp := by
  have hS : (s • (1 : Matrix Unit Unit ℝ)).PosSemidef := Matrix.PosSemidef.one.smul hs
  have h := gN_sim hS hA (Matrix.of fun (_ : Fin k) (_ : Unit) => (1:ℝ)) 0 (fun i => m i + c)
  have e1 : (Matrix.of fun (_ : Fin k) (_ : Unit) => (1:ℝ)) *ᵥ (0 : Unit → ℝ) + (fun i => m i + c) = fun i => m i + c := by
    simp
  have e2 : (Matrix.of fun (_ : Fin k) (_ : Unit) => (1:ℝ)) * (s • (1 : Matrix Unit Unit ℝ)) *
      (Matrix.of fun (_ : Fin k) (_ : Unit) => (1:ℝ))ᵀ + A = A + s • oneM k := by
    ext i j; simp [Matrix.mul_apply, oneM, add_comm]
  rw [e1, e2] at h
  have hm : Measurable fun p : EuclideanSpace ℝ Unit × EuclideanSpace ℝ (Fin k) =>
      (toLp 2 ((Matrix.of fun (_ : Fin k) (_ : Unit) => (1:ℝ)) *ᵥ p.1.ofLp + (fun i => m i + c) + p.2.ofLp) :
        EuclideanSpace ℝ (Fin k)) := by
    refine Continuous.measurable ?_
    refine (PiLp.continuous_toLp 2 _).comp ((((Continuous.matrix_mulVec continuous_const
      ((PiLp.continuous_ofLp 2 _).comp continuous_fst))).add continuous_const).add ((PiLp.continuous_ofLp 2 _).comp continuous_snd))
  have hF' : Measurable fun x : EuclideanSpace ℝ (Fin k) => F x.ofLp := hF.comp (PiLp.continuous_ofLp 2 _).measurable
  have hsh : Measurable fun x : EuclideanSpace ℝ (Fin k) => (toLp 2 (x.ofLp + m) : EuclideanSpace ℝ (Fin k)) :=
    ((PiLp.continuous_toLp 2 _).comp ((PiLp.continuous_ofLp 2 _).add continuous_const)).measurable
  rw [← h, Measure.map_map hF' hm, gN_shift hA m, Measure.map_map hF' hsh]
  have e3 : ((fun x : EuclideanSpace ℝ (Fin k) => F x.ofLp) ∘ fun p : EuclideanSpace ℝ Unit × EuclideanSpace ℝ (Fin k) =>
      (toLp 2 ((Matrix.of fun (_ : Fin k) (_ : Unit) => (1:ℝ)) *ᵥ p.1.ofLp + (fun i => m i + c) + p.2.ofLp) :
        EuclideanSpace ℝ (Fin k))) = ((fun x : EuclideanSpace ℝ (Fin k) => F x.ofLp) ∘
        fun x : EuclideanSpace ℝ (Fin k) => (toLp 2 (x.ofLp + m) : EuclideanSpace ℝ (Fin k))) ∘ Prod.snd := by
    funext p
    simp only [Function.comp]
    rw [← hinv (p.2.ofLp + m) (p.1.ofLp () + c)]
    congr 1; funext i
    simp [Matrix.mulVec, dotProduct]; ring
  rw [e3, ← Measure.map_map (hF'.comp hsh) measurable_snd, Measure.map_snd_prod]
  simp

lemma integral_invariant {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosSemidef) {s : ℝ} (hs : 0 ≤ s) (m : Fin k → ℝ) (c : ℝ)
    {F : (Fin k → ℝ) → ℝ} (hF : Measurable F) (hinv : ∀ z c, F (fun i => z i + c) = F z) :
    ∫ x, F x.ofLp ∂(gN (fun i => m i + c) (A + s • oneM k)) = ∫ x, F x.ofLp ∂(gN m A) := by
  have hF' : Measurable fun x : EuclideanSpace ℝ (Fin k) => F x.ofLp := hF.comp (PiLp.continuous_ofLp 2 _).measurable
  have h := gN_invariant hA hs m c hF hinv
  have e : ∀ μ : Measure (EuclideanSpace ℝ (Fin k)), ∫ x, F x.ofLp ∂μ = ∫ y, y ∂(μ.map fun x => F x.ofLp) := fun μ =>
    (integral_map hF'.aemeasurable aestronglyMeasurable_id).symm
  rw [e, e, h]

lemma lintegral_invariant {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosSemidef) {s : ℝ} (hs : 0 ≤ s) (m : Fin k → ℝ) (c : ℝ)
    {F : (Fin k → ℝ) → ℝ≥0∞} (hF : Measurable F) (hinv : ∀ z c, F (fun i => z i + c) = F z) :
    ∫⁻ x, F x.ofLp ∂(gN (fun i => m i + c) (A + s • oneM k)) = ∫⁻ x, F x.ofLp ∂(gN m A) := by
  have hF' : Measurable fun x : EuclideanSpace ℝ (Fin k) => F x.ofLp := hF.comp (PiLp.continuous_ofLp 2 _).measurable
  have h := gN_invariant hA hs m c hF hinv
  have e : ∀ μ : Measure (EuclideanSpace ℝ (Fin k)), ∫⁻ x, F x.ofLp ∂μ = ∫⁻ y, y ∂(μ.map fun x => F x.ofLp) := fun μ =>
    (lintegral_map measurable_id hF').symm
  rw [e, e, h]

/-- Limiting Bayes risk of the uniform vertex prior when the score covariance tends to `B`. -/
noncomputable def condEnt (B : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  (k : ℝ)⁻¹ * ∑ j, ∫ z, Hs z.ofLp ∂(gN (fun l => B l j - B l l / 2) B)

/-- Bounded continuous version of `Hs`. -/
noncomputable def HsB (hk : 1 ≤ k) : BoundedContinuousFunction (EuclideanSpace ℝ (Fin k)) ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => Hs z.ofLp) ((continuous_Hs hk).comp (PiLp.continuous_ofLp 2 _))
    (Real.log k) fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (Hs_nonneg hk _)]; exact Hs_le_log hk _

lemma integrable_Hs (hk : 1 ≤ k) (μ : Measure (EuclideanSpace ℝ (Fin k))) [IsFiniteMeasure μ] :
    Integrable (fun z : EuclideanSpace ℝ (Fin k) => Hs z.ofLp) μ := (HsB hk).integrable μ

lemma condEnt_nonneg (hk : 1 ≤ k) (B : Matrix (Fin k) (Fin k) ℝ) : 0 ≤ condEnt B :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => Hs_nonneg hk _)

lemma condEnt_add_one (hk : 1 ≤ k) {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosSemidef) {s : ℝ} (hs : 0 ≤ s) :
    condEnt (A + s • oneM k) = condEnt A := by
  unfold condEnt
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_invariant hA hs (fun l => A l j - A l l / 2) (s / 2) (continuous_Hs hk).measurable Hs_add_const]
  congr 3; funext l
  simp [oneM]; ring

lemma gNP_tendsto {B : ℕ → Matrix (Fin k) (Fin k) ℝ} {B₀ : Matrix (Fin k) (Fin k) ℝ} (h : ∀ j, (B j).PosSemidef)
    (h0 : B₀.PosSemidef) (hB : Tendsto B atTop (𝓝 B₀)) {m : ℕ → Fin k → ℝ} {m₀ : Fin k → ℝ} (hm : Tendsto m atTop (𝓝 m₀)) :
    Tendsto (fun j => gNP (m j) (B j)) atTop (𝓝 (gNP m₀ B₀)) := by
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro t
  simp only [coe_gNP]
  rw [charFun_gN h0]
  simp only [charFun_gN (h _)]
  have h1 : Tendsto (fun j => t.ofLp ⬝ᵥ m j) atTop (𝓝 (t.ofLp ⬝ᵥ m₀)) :=
    ((continuous_const.dotProduct continuous_id).tendsto m₀).comp hm
  have h2 : Tendsto (fun j => t.ofLp ⬝ᵥ B j *ᵥ t.ofLp) atTop (𝓝 (t.ofLp ⬝ᵥ B₀ *ᵥ t.ofLp)) :=
    ((continuous_const.dotProduct (Continuous.matrix_mulVec continuous_id continuous_const)).tendsto B₀).comp hB
  exact (Complex.continuous_exp.tendsto _).comp ((((Complex.continuous_ofReal.tendsto _).comp h1).mul_const _).sub
    (((Complex.continuous_ofReal.tendsto _).comp h2).div_const 2))

lemma condEnt_tendsto (hk : 1 ≤ k) {B : ℕ → Matrix (Fin k) (Fin k) ℝ} {B₀ : Matrix (Fin k) (Fin k) ℝ}
    (h : ∀ j, (B j).PosSemidef) (h0 : B₀.PosSemidef) (hB : Tendsto B atTop (𝓝 B₀)) :
    Tendsto (fun j => condEnt (B j)) atTop (𝓝 (condEnt B₀)) := by
  refine (tendsto_finsetSum _ fun j _ => ?_).const_mul _
  have hm : Tendsto (fun i => fun l => B i l j - B i l l / 2) atTop (𝓝 fun l => B₀ l j - B₀ l l / 2) :=
    tendsto_pi_nhds.mpr fun l => (((continuous_apply_apply l j).tendsto B₀).comp hB).sub
      ((((continuous_apply_apply l l).tendsto B₀).comp hB).div_const 2)
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (gNP_tendsto h h0 hB hm)) (HsB hk)

lemma llv_eq {α : Type*} [Fintype α] (Q : DMC (Fin k) α) (δ : ℝ) {n : ℕ} (y : Fin n → α) :
    llv Q δ y = (∑ r, cS Q δ (y r)).ofLp := by
  funext i; simp [llv]

/-- Convergence of the vertex-prior Bayes risk. -/
theorem vBayes_tendsto (hk : 1 ≤ k) {β : ℕ → Type} [∀ j, Fintype (β j)] {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {ε : ℕ → ℝ} (hε : ∀ j, 0 < ε j) {τ : ℝ} (hτ : Tendsto (fun j => Real.sqrt (N j) * (Real.exp (ε j) - 1)) atTop (𝓝 τ))
    {Q : ∀ j, DMC (Fin k) (β j)} (hQ : ∀ j, IsEpsLDP (ε j) (Q j)) {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosSemidef)
    (hG : Tendsto (fun j => ((N j : ℝ) * (Real.exp (ε j) - 1) ^ 2) • GM (Q j) (Real.exp (ε j) - 1)) atTop (𝓝 A)) :
    Tendsto (fun j => vBayes (Q j) (Real.exp (ε j) - 1) (N j)) atTop (𝓝 (condEnt A)) := by
  unfold vBayes condEnt
  refine (tendsto_finsetSum _ fun j _ => ?_).const_mul _
  have h := loglik_crit hk hN hε hτ hQ (p := fun _ => vertex j) (p₀ := vertex j) tendsto_const_nhds hA hG
  have e : (fun l => (∑ i, A l i * (vertex j).pmf i) - A l l / 2) = fun l => A l j - A l l / 2 := by
    funext l; congr 1; simp only [mul_comm (A l _)]; exact vertex_dot j _
  rw [e] at h
  have h2 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h) (HsB hk)
  refine h2.congr fun i => ?_
  simp only [llv_eq]
  exact (EE_eq_integral (marg_nonneg' (Q i) (vertex j)) (N i) (fun y => ∑ r, cS (Q i) (Real.exp (ε i) - 1) (y r))
    fun z => Hs z.ofLp).symm

/-! ### The critical value -/

/-- `L_j(z) = -log softmax_j(z)`. -/
noncomputable def Lj (j : Fin k) (z : Fin k → ℝ) : ℝ := -Real.log (sm z j)

lemma Lj_eq (hk : 1 ≤ k) (j : Fin k) (z : Fin k → ℝ) : Lj j z = lse z - z j := by unfold Lj; rw [log_sm hk]; ring
lemma Lj_nonneg (hk : 1 ≤ k) (j : Fin k) (z : Fin k → ℝ) : 0 ≤ Lj j z := by
  unfold Lj; rw [neg_nonneg]; exact Real.log_nonpos (sm_pos hk z j).le (sm_le_one hk z j)
lemma continuous_Lj (hk : 1 ≤ k) (j : Fin k) : Continuous (Lj j) :=
  ((continuous_sm hk j).log fun z => (sm_pos hk z j).ne').neg
lemma Lj_add_const (j : Fin k) (z : Fin k → ℝ) (c : ℝ) : Lj j (fun i => z i + c) = Lj j z := by
  unfold Lj; rw [sm_add_const]

/-- `E log(1 + Σ_{i ≠ j} exp(-a + √a (Z_i - Z_j)))`, `Z ~ N(0, I_k)`. -/
noncomputable def critVal (j : Fin k) (a : ℝ) : ℝ :=
  ∫ z, Real.log (1 + ∑ i ∈ Finset.univ.erase j, Real.exp (-a + Real.sqrt a * (z.ofLp i - z.ofLp j))) ∂(gN (0 : Fin k → ℝ) 1)

lemma Lj_shift (hk : 1 ≤ k) (j : Fin k) (a : ℝ) (x : Fin k → ℝ) :
    Lj j (fun i => Real.sqrt a * x i + a * (if i = j then 1 else 0)) =
      Real.log (1 + ∑ i ∈ Finset.univ.erase j, Real.exp (-a + Real.sqrt a * (x i - x j))) := by
  rw [Lj_eq hk]
  unfold lse
  set z : Fin k → ℝ := fun i => Real.sqrt a * x i + a * (if i = j then 1 else 0)
  have hZ := Zs_pos hk z
  have e : Real.log (Zs z) - z j = Real.log (Zs z * Real.exp (-z j)) := by
    rw [Real.log_mul hZ.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  show Real.log (Zs z) - z j = _
  rw [e]
  congr 1
  unfold Zs
  rw [Finset.sum_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Real.exp_add]; congr 1
  simp only [z, if_neg (Finset.ne_of_mem_erase hi), if_true]; ring

lemma gN_perm {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosSemidef) (m : Fin k → ℝ) (π : Equiv.Perm (Fin k)) :
    (gN m A).map (fun x => (toLp 2 (fun i => x.ofLp (π i)) : EuclideanSpace ℝ (Fin k))) =
      gN (fun i => m (π i)) (A.submatrix π π) := by
  have h := gN_map hA (Matrix.of fun i j : Fin k => if j = π i then (1:ℝ) else 0) m 0
  have e1 : ∀ v : Fin k → ℝ, (Matrix.of fun i j : Fin k => if j = π i then (1:ℝ) else 0) *ᵥ v + 0 = fun i => v (π i) := by
    intro v; funext i; simp [Matrix.mulVec, dotProduct]
  have e2 : (Matrix.of fun i j : Fin k => if j = π i then (1:ℝ) else 0) * A *
      (Matrix.of fun i j : Fin k => if j = π i then (1:ℝ) else 0)ᵀ = A.submatrix π π := by
    ext i j; simp [Matrix.mul_apply]
  simp only [e1, e2] at h
  exact h

lemma one_submatrix_perm (a : ℝ) (π : Equiv.Perm (Fin k)) :
    (a • (1 : Matrix (Fin k) (Fin k) ℝ)).submatrix π π = a • 1 := by
  ext i j; simp [Matrix.one_apply]

lemma critVal_const (j j' : Fin k) (a : ℝ) : critVal j a = critVal j' a := by
  unfold critVal
  have h := gN_perm Matrix.PosSemidef.one (0 : Fin k → ℝ) (Equiv.swap j j')
  have e := one_submatrix_perm 1 (Equiv.swap j j')
  rw [one_smul] at e
  rw [e] at h
  have h' : gN (fun i => (0 : Fin k → ℝ) (Equiv.swap j j' i)) (1 : Matrix (Fin k) (Fin k) ℝ) = gN 0 1 := rfl
  rw [h'] at h
  conv_rhs => rw [← h]
  have hcont : Continuous fun z : EuclideanSpace ℝ (Fin k) =>
      1 + ∑ i ∈ Finset.univ.erase j', Real.exp (-a + Real.sqrt a * (z.ofLp i - z.ofLp j')) := by fun_prop
  rw [integral_map]
  · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [Equiv.swap_apply_right]
    congr 2
    refine Finset.sum_equiv (Equiv.swap j j') (fun i => ?_) fun i _ => ?_
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      rw [not_iff_not, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_self]
  · exact (((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (continuous_apply (Equiv.swap j j' i)).comp
      (PiLp.continuous_ofLp 2 _)))).measurable.aemeasurable
  · exact (hcont.log fun z => by positivity).aestronglyMeasurable

/-- The law `N(a e_j, a I)` as an affine image of a standard Gaussian. -/
lemma gN_scaled {a : ℝ} (ha : 0 ≤ a) (j : Fin k) :
    gN (fun i => a * (if i = j then 1 else 0)) (a • (1 : Matrix (Fin k) (Fin k) ℝ)) = (gN 0 1).map fun x =>
      (toLp 2 (fun i => Real.sqrt a * x.ofLp i + a * (if i = j then 1 else 0)) : EuclideanSpace ℝ (Fin k)) := by
  have h := gN_map Matrix.PosSemidef.one (Real.sqrt a • (1 : Matrix (Fin k) (Fin k) ℝ)) 0 (fun i => a * (if i = j then 1 else 0))
  have e1 : ∀ v : Fin k → ℝ, (Real.sqrt a • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ v + (fun i => a * (if i = j then 1 else 0)) =
      fun i => Real.sqrt a * v i + a * (if i = j then 1 else 0) := by
    intro v; funext i; simp [Matrix.smul_mulVec]
  have e2 : (Real.sqrt a • (1 : Matrix (Fin k) (Fin k) ℝ)) * 1 * (Real.sqrt a • (1 : Matrix (Fin k) (Fin k) ℝ))ᵀ = a • 1 := by
    simp [smul_smul, Real.mul_self_sqrt ha]
  simp only [e1, e2] at h
  rw [h]; congr 1; funext i; simp

lemma lint_Lj {a : ℝ} (hk : 1 ≤ k) (ha : 0 ≤ a) (j : Fin k) :
    ∫⁻ x, ENNReal.ofReal (Lj j x.ofLp) ∂(gN (fun i => a * (if i = j then 1 else 0)) (a • (1 : Matrix (Fin k) (Fin k) ℝ))) =
      ∫⁻ z, ENNReal.ofReal (Real.log (1 + ∑ i ∈ Finset.univ.erase j, Real.exp (-a + Real.sqrt a * (z.ofLp i - z.ofLp j)))) ∂(gN 0 1) := by
  rw [gN_scaled ha, lintegral_map]
  · exact lintegral_congr fun z => by rw [← Lj_shift hk]
  · exact (((continuous_Lj hk j).comp (PiLp.continuous_ofLp 2 _)).measurable).ennreal_ofReal
  · exact ((PiLp.continuous_toLp 2 _).comp (by fun_prop)).measurable

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
