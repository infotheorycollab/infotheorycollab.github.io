import InfoTheory.PaperProofs.CarbonCopyingDirtyPaperSupport.OpModel
import InfoTheory.PaperProofs.CarbonCopyingDirtyPaperSupport.GaussLaws
import InfoTheory.PaperProofs.CarbonCopyingDirtyPaperSupport.Rotation
import InfoTheory.PaperProofs.CarbonCopyingDirtyPaperSupport.ProdLaws
import Mathlib.Algebra.Order.Chebyshev

/-!
# Block laws for the converse of Theorem 1

With an orthonormal basis `b` of `ℝ^K` whose first vector is `𝟙/√K`, `Tinv` maps coordinates in
the basis `b` to receiver coordinates and `Tfwd` maps back.

* `state_law`: if the basis coordinates are independent `N(0, Q(1+(K-1)β))` (first) and
  `N(0, Q(1-β))` (others), the receiver coordinates are i.i.d. `N(0, Q[(1-β)I + βJ])` letters;
* `noise_law`: the same map applied to independent `N(0, s_A)`, `N(0, s_r)` coordinates gives
  per-receiver noise `N(0, (s_A + (K-1)s_r)/K)`;
* `ref_rot`: the i.i.d. reference `N(0, v)` is invariant under `Tfwd`, split as first coordinate
  and the rest.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix

noncomputable section

namespace InfoTheory.PaperProofs.CarbonCopyingDirtyPaper

open InfoTheory.PaperProofs.MimoIcConstantDof (vectorGaussian)

variable {K' n : ℕ} (b : OrthonormalBasis (Fin (K' + 1)) ℝ (EuclideanSpace ℝ (Fin (K' + 1))))

theorem vG_def (v : ℝ≥0) :
    vectorGaussian (0 : Fin n → ℝ) v = Measure.pi fun _ => gaussianReal 0 v := rfl

/-- Basis coordinates to receiver coordinates. -/
def Tinv (V : Fin (K' + 1) → Fin n → ℝ) : Fin (K' + 1) → Fin n → ℝ :=
  fun k i => ∑ j, V j i * b j k

/-- Receiver coordinates to basis coordinates. -/
def Tfwd (V : Fin (K' + 1) → Fin n → ℝ) : Fin (K' + 1) → Fin n → ℝ :=
  fun j i => ∑ k, V k i * b j k

theorem measurable_Tinv : Measurable (Tinv (n := n) b) :=
  measurable_pi_iff.mpr fun k => measurable_pi_iff.mpr fun i =>
    Finset.measurable_sum _ fun j _ =>
      ((measurable_pi_apply i).comp (measurable_pi_apply j)).mul_const _

theorem measurable_Tfwd : Measurable (Tfwd (n := n) b) :=
  measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun i =>
    Finset.measurable_sum _ fun k _ =>
      ((measurable_pi_apply i).comp (measurable_pi_apply k)).mul_const _

theorem Tfwd_Tinv (V : Fin (K' + 1) → Fin n → ℝ) : Tfwd b (Tinv b V) = V := by
  funext j i
  simp only [Tfwd, Tinv, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, onb_rows]
  simp

theorem Tinv_Tfwd (V : Fin (K' + 1) → Fin n → ℝ) : Tinv b (Tfwd b V) = V := by
  funext k i
  simp only [Tfwd, Tinv, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, onb_cols]
  simp

theorem Tinv_cons (A : Fin n → ℝ) (B : Fin K' → Fin n → ℝ) (k : Fin (K' + 1)) (i : Fin n) :
    Tinv b (Fin.cons A B) k i = A i * b 0 k + ∑ j, B j i * b j.succ k := by
  simp [Tinv, Fin.sum_univ_succ]

/-- `∑ₖ (∑ⱼ bⱼₖ tⱼ)² = ∑ⱼ tⱼ²`. -/
theorem onb_quad_rows (t : Fin (K' + 1) → ℝ) :
    ∑ k, (∑ j, b j k * t j) ^ 2 = ∑ j, t j ^ 2 := by
  have h : ∀ k, (∑ j, b j k * t j) ^ 2 = ∑ j, ∑ j', t j * t j' * (b j k * b j' k) := by
    intro k
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by ring
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, onb_rows]
  simp [sq]

/-- `∑ⱼ (∑ₖ bⱼₖ tₖ)² = ∑ₖ tₖ²`. -/
theorem onb_quad_cols (t : Fin (K' + 1) → ℝ) :
    ∑ j, (∑ k, b j k * t k) ^ 2 = ∑ k, t k ^ 2 := by
  have h : ∀ j, (∑ k, b j k * t k) ^ 2 = ∑ k, ∑ k', t k * t k' * (b j k * b j k') := by
    intro j
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => by ring
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, onb_cols]
  simp [sq]

/-- The quadratic form of `Q[(1-β)I + βJ]`. -/
theorem eqCov_quad {K : ℕ} (Q β : ℝ) (t : Fin K → ℝ) :
    t ⬝ᵥ eqCov K Q β *ᵥ t = Q * ((1 - β) * ∑ k, t k ^ 2 + β * (∑ k, t k) ^ 2) := by
  classical
  have hmv : eqCov K Q β *ᵥ t = fun k => Q * ((1 - β) * t k + β * ∑ j, t j) := by
    funext k
    simp only [eqCov, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
    calc ∑ j, _ = ∑ j, (Q * (1 - β) * (if k = j then t j else 0) + Q * β * t j) :=
          Finset.sum_congr rfl (fun j _ => by split_ifs <;> ring)
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq]
          simp only [Finset.mem_univ, ite_true]
          ring
  rw [hmv]
  simp only [dotProduct]
  calc ∑ k, t k * (Q * ((1 - β) * t k + β * ∑ j, t j))
      = ∑ k, (Q * (1 - β) * t k ^ 2 + Q * β * (∑ j, t j) * t k) :=
        Finset.sum_congr rfl (fun k _ => by ring)
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        ring

theorem eqCov_posSemidef {K' : ℕ} {Q β : ℝ} (hQ : 0 ≤ Q) (hβ1 : -1 / (K' : ℝ) ≤ β)
    (hβ2 : β ≤ 1) (hK' : 1 ≤ K') : (eqCov (K' + 1) Q β).PosSemidef := by
  classical
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun x => ?_)
  · ext i j
    simp [eqCov, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]
    try (split_ifs <;> ring)
  · simp only [star_trivial]
    rw [eqCov_quad]
    have hK : (1 : ℝ) ≤ K' := by exact_mod_cast hK'
    have hb : 0 ≤ 1 + (K' : ℝ) * β := by
      rw [div_le_iff₀ (by linarith)] at hβ1; nlinarith
    -- `(1-β)∑x² + β(∑x)² = (1-β)(∑x² - (∑x)²/K) + (1+(K-1)β)(∑x)²/K`, both terms nonnegative
    have hcs : (∑ k, x k) ^ 2 ≤ ((K' : ℝ) + 1) * ∑ k, x k ^ 2 := by
      have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
      simpa using h2
    have hKpos : (0 : ℝ) < K' + 1 := by positivity
    have key : (1 - β) * ∑ k, x k ^ 2 + β * (∑ k, x k) ^ 2 =
        (1 - β) * (∑ k, x k ^ 2 - (∑ k, x k) ^ 2 / (K' + 1)) +
          (1 + K' * β) * (∑ k, x k) ^ 2 / (K' + 1) := by
      field_simp; ring
    rw [key]
    apply mul_nonneg hQ
    apply add_nonneg
    · apply mul_nonneg (by linarith)
      rw [sub_nonneg, div_le_iff₀ hKpos]; linarith
    · positivity

/-- The variance profile `(λ₀, λ_r, …, λ_r)`. -/
def lamCons (l0 lr : ℝ≥0) : Fin (K' + 1) → ℝ≥0 := Fin.cons l0 (fun _ => lr)

theorem cons_vG (l0 lr : ℝ≥0) :
    (Fin.cons (vectorGaussian (0 : Fin n → ℝ) l0) (fun _ : Fin K' => vectorGaussian 0 lr) :
      Fin (K' + 1) → Measure (Fin n → ℝ)) =
      fun j => Measure.pi fun _ : Fin n => gaussianReal 0 (lamCons l0 lr j) := by
  funext j
  refine Fin.cases ?_ (fun j' => ?_) j <;> simp [lamCons, vG_def]

/-- **State law.** -/
theorem state_law (hb : b 0 = WithLp.toLp 2 (fun _ => 1 / Real.sqrt (K' + 1))) (hK' : 1 ≤ K')
    {Q β : ℝ} (hQ : 0 ≤ Q) (hβ1 : -1 / (K' : ℝ) ≤ β) (hβ2 : β ≤ 1) (la lr : ℝ≥0)
    (ha : (la : ℝ) = Q * (1 + K' * β)) (hr : (lr : ℝ) = Q * (1 - β)) :
    (Measure.pi (Fin.cons (vectorGaussian (0 : Fin n → ℝ) la)
        (fun _ : Fin K' => vectorGaussian 0 lr))).map (Tinv b) =
      stateBlock n (eqCov (K' + 1) Q β) := by
  rw [cons_vG]
  have hS := eqCov_posSemidef hQ hβ1 hβ2 hK'
  have hq : ∀ t : Fin (K' + 1) → ℝ, ∑ j, (lamCons la lr j : ℝ) * (∑ k, b j k * t k) ^ 2 =
      t ⬝ᵥ eqCov (K' + 1) Q β *ᵥ t := by
    intro t
    have hsum := onb_quad_cols b t
    rw [Fin.sum_univ_succ] at hsum
    rw [Fin.sum_univ_succ, eqCov_quad]
    simp only [lamCons, Fin.cons_zero, Fin.cons_succ]
    rw [← Finset.mul_sum]
    have h0 : ∑ k, b 0 k * t k = (∑ k, t k) / Real.sqrt (K' + 1) := by
      simp_rw [onb_first b hb]
      rw [← Finset.mul_sum]; ring
    have h0sq : (∑ k, b 0 k * t k) ^ 2 = (∑ k, t k) ^ 2 / (K' + 1) := by
      rw [h0, div_pow, Real.sq_sqrt (by positivity)]
    have hrest : ∑ j : Fin K', (∑ k, b j.succ k * t k) ^ 2 =
        ∑ k, t k ^ 2 - (∑ k, t k) ^ 2 / (K' + 1) := by
      rw [← h0sq]; linarith
    rw [hrest, h0sq, ha, hr]
    field_simp
    ring
  have hL : Measurable (fun (x : Fin (K' + 1) → ℝ) (k : Fin (K' + 1)) => ∑ j, x j * b j k) :=
    measurable_pi_iff.mpr fun k => Finset.measurable_sum _ fun j _ =>
      (measurable_pi_apply j).mul_const _
  have hcomp : Tinv (n := n) b = (fun (s : Fin n → Fin (K' + 1) → ℝ) k i => s i k) ∘
      (fun V (i : Fin n) => (fun (x : Fin (K' + 1) → ℝ) (k : Fin (K' + 1)) =>
        ∑ j, x j * b j k) (fun j => V j i)) := rfl
  have hlin := pi_lin_eq_mvG (fun j => lamCons la lr j) (fun j k => b j k) hS hq
  rw [hcomp, ← Measure.map_map measurable_swapKI (by fun_prop),
    block_letter (fun j => gaussianReal 0 (lamCons la lr j)) _ hL, hlin]
  rfl

/-- **Noise law.** -/
theorem noise_law (hb : b 0 = WithLp.toLp 2 (fun _ => 1 / Real.sqrt (K' + 1)))
    (k : Fin (K' + 1)) (sA sr N : ℝ≥0) (hN : (N : ℝ) = (sA + K' * sr) / (K' + 1)) :
    ((Measure.pi fun _ : Fin K' => vectorGaussian (0 : Fin n → ℝ) sr).prod
        (vectorGaussian 0 sA)).map (fun p => Tinv b (Fin.cons p.2 p.1) k) =
      vectorGaussian 0 N := by
  have hsw : (fun p : (Fin K' → Fin n → ℝ) × (Fin n → ℝ) => Tinv b (Fin.cons p.2 p.1) k) =
      ((fun V => Tinv b V k) ∘ (fun p : (Fin n → ℝ) × (Fin K' → Fin n → ℝ) =>
        (Fin.cons p.1 p.2 : Fin (K' + 1) → Fin n → ℝ))) ∘ Prod.swap := rfl
  have hcm : Measurable (fun p : (Fin n → ℝ) × (Fin K' → Fin n → ℝ) =>
      (Fin.cons p.1 p.2 : Fin (K' + 1) → Fin n → ℝ)) := by
    refine measurable_pi_iff.mpr (fun j => ?_)
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp only [Fin.cons_zero]; exact measurable_fst
    · simp only [Fin.cons_succ]; exact (measurable_pi_apply j').comp measurable_snd
  have hTk : Measurable (fun V : Fin (K' + 1) → Fin n → ℝ => Tinv b V k) :=
    (measurable_pi_apply k).comp (measurable_Tinv b)
  rw [hsw, ← Measure.map_map (hTk.comp hcm) measurable_swap, Measure.prod_swap,
    ← Measure.map_map hTk hcm, cons_law, cons_vG]
  have hL : Measurable (fun x : Fin (K' + 1) → ℝ => ∑ j, x j * b j k) :=
    Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).mul_const _
  have hw : (N : ℝ) = ∑ j, (lamCons sA sr j : ℝ) * (b j k) ^ 2 := by
    have hc := onb_cols b k k
    simp only [ite_true] at hc
    rw [Fin.sum_univ_succ] at hc
    rw [Fin.sum_univ_succ]
    simp only [lamCons, Fin.cons_zero, Fin.cons_succ]
    rw [← Finset.mul_sum, onb_first b hb]
    have hrest : ∑ j : Fin K', b j.succ k ^ 2 = 1 - (1 / Real.sqrt (K' + 1)) ^ 2 := by
      rw [← onb_first b hb k]; simp only [sq]; linarith
    rw [hrest, div_pow, Real.sq_sqrt (by positivity), hN]
    field_simp
    ring
  have hlin := pi_lin_eq_gaussianReal (fun j => lamCons sA sr j) (fun j => b j k) N hw
  have hcomp : (fun V : Fin (K' + 1) → Fin n → ℝ => Tinv b V k) =
      fun V (i : Fin n) => (fun x : Fin (K' + 1) → ℝ => ∑ j, x j * b j k) (fun j => V j i) := rfl
  rw [hcomp, block_letter (fun j => gaussianReal 0 (lamCons sA sr j)) _ hL, hlin, vG_def]

/-- The rotation of an i.i.d. Gaussian letter. -/
theorem rot_letter (v : ℝ≥0) :
    (Measure.pi fun _ : Fin (K' + 1) => gaussianReal 0 v).map
        (fun x j => ∑ k, x k * b j k) = Measure.pi fun _ => gaussianReal 0 v := by
  classical
  have h := pi_lin_eq_of_quad (fun _ : Fin (K' + 1) => v) (fun k j => b j k)
    (fun _ : Fin (K' + 1) => v) (fun j' j => if j' = j then (1 : ℝ) else 0) (fun t => by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [← Finset.mul_sum, ← Finset.mul_sum, onb_quad_rows])
  have hid : (fun (x : Fin (K' + 1) → ℝ) (j : Fin (K' + 1)) =>
      ∑ j', x j' * (if j' = j then (1 : ℝ) else 0)) = id := by
    funext x j; simp
  beta_reduce at h
  rw [hid, Measure.map_id] at h
  exact h

/-- **Reference rotation.** -/
theorem ref_rot (v : ℝ≥0) :
    (Measure.pi fun _ : Fin (K' + 1) => vectorGaussian (0 : Fin n → ℝ) v).map
        (fun V => (Tfwd b V 0, fun j' : Fin K' => Tfwd b V j'.succ)) =
      (vectorGaussian 0 v).prod (Measure.pi fun _ : Fin K' => vectorGaussian 0 v) := by
  have hL : Measurable (fun (x : Fin (K' + 1) → ℝ) (j : Fin (K' + 1)) => ∑ k, x k * b j k) :=
    measurable_pi_iff.mpr fun j => Finset.measurable_sum _ fun k _ =>
      (measurable_pi_apply k).mul_const _
  have h1 : (Measure.pi fun _ : Fin (K' + 1) => vectorGaussian (0 : Fin n → ℝ) v).map
      (Tfwd b) = Measure.pi fun _ : Fin (K' + 1) => vectorGaussian (0 : Fin n → ℝ) v := by
    have hcomp : Tfwd (n := n) b = (fun (s : Fin n → Fin (K' + 1) → ℝ) j i => s i j) ∘
        (fun V (i : Fin n) => (fun (x : Fin (K' + 1) → ℝ) (j : Fin (K' + 1)) =>
          ∑ k, x k * b j k) (fun k => V k i)) := rfl
    simp only [vG_def]
    rw [hcomp, ← Measure.map_map measurable_swapKI (by fun_prop),
      block_letter (fun _ => gaussianReal 0 v) _ hL, rot_letter,
      pi_pi_swap (fun (_ : Fin n) (_ : Fin (K' + 1)) => gaussianReal 0 v)]
  have hcons := cons_law (vectorGaussian (0 : Fin n → ℝ) v) (fun _ : Fin K' => vectorGaussian 0 v)
  have hc : (Fin.cons (vectorGaussian (0 : Fin n → ℝ) v) (fun _ : Fin K' => vectorGaussian 0 v) :
      Fin (K' + 1) → Measure (Fin n → ℝ)) = fun _ => vectorGaussian 0 v := by
    funext j; refine Fin.cases ?_ (fun j' => ?_) j <;> simp
  rw [hc] at hcons
  have hsplit : Measurable (fun V : Fin (K' + 1) → Fin n → ℝ => (V 0, fun j' : Fin K' => V j'.succ)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun j' => measurable_pi_apply _)
  have hcm : Measurable (fun p : (Fin n → ℝ) × (Fin K' → Fin n → ℝ) =>
      (Fin.cons p.1 p.2 : Fin (K' + 1) → Fin n → ℝ)) := by
    refine measurable_pi_iff.mpr (fun j => ?_)
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp only [Fin.cons_zero]; exact measurable_fst
    · simp only [Fin.cons_succ]; exact (measurable_pi_apply j').comp measurable_snd
  have : (fun V => (Tfwd b V 0, fun j' : Fin K' => Tfwd b V j'.succ)) =
      (fun V : Fin (K' + 1) → Fin n → ℝ => (V 0, fun j' : Fin K' => V j'.succ)) ∘ Tfwd b := rfl
  rw [this, ← Measure.map_map hsplit (measurable_Tfwd b), h1, ← hcons,
    Measure.map_map hsplit hcm]
  have hid : ((fun V : Fin (K' + 1) → Fin n → ℝ => (V 0, fun j' : Fin K' => V j'.succ)) ∘
      fun p : (Fin n → ℝ) × (Fin K' → Fin n → ℝ) => (Fin.cons p.1 p.2 : Fin (K' + 1) → _)) =
      id := by
    funext p; simp
  rw [hid, Measure.map_id]

open Lean in
run_cmd do
  for decl in #[``Tfwd_Tinv, ``Tinv_Tfwd, ``Tinv_cons, ``onb_quad_rows, ``onb_quad_cols,
      ``eqCov_quad, ``eqCov_posSemidef, ``state_law, ``noise_law, ``rot_letter, ``ref_rot] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CarbonCopyingDirtyPaper
