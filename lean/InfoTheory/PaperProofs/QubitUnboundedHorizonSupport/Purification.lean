import InfoTheory.PaperProofs.QubitUnboundedHorizonSupport.Environment
import InfoTheory.PaperProofs.QubitShortBlock

/-!
# The posterior ensemble of an arbitrary input (notation of Lemma 2)

Factor the input as `ρ = S Sᴴ` and put `φ̃_a(r) = conj S(a, r)`, so `ρ_{ab} = ⟨φ̃_a, φ̃_b⟩`.
The unit vectors `φ_a`, the bit-flip posterior weights `p_x(y) = q_{x⊕y} P_y / d_x`, the reference
states `τ_x`, the posterior flip probabilities `b_x` and the error components of `v̂_x` assemble
into a `QubitShortBlock.Ensemble`. Its overlaps are `C_{xy} = (X_q^{⊗k} ρ)_{xy} / √(d_x d_y)` and
`S(τ_x)` is the entropy of the bit-flip environment block of `x`.
-/

open scoped BigOperators Matrix ComplexOrder
open Matrix

namespace InfoTheory.PaperProofs.QubitUnboundedHorizon

open QubitRepetition QubitUniformHorizonSharp QubitShortBlock QubitEdgePenalty Bridge

variable {k : ℕ}

theorem exists_mul_conjTranspose {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) :
    ∃ S : Matrix (Fin d) (Fin d) ℂ, A = S * Sᴴ := by
  let U : Matrix (Fin d) (Fin d) ℂ := hA.isHermitian.eigenvectorUnitary
  let D : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal (fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ))
  refine ⟨U * D, ?_⟩
  have hD_herm : Dᴴ = D := by
    ext i j
    by_cases h : i = j
    · subst h; simp [D]
    · simp [D, h, Ne.symm h]
  have hDD : D * D = Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
  have hspec : A = U * Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
    have h := hA.isHermitian.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
      using h
  calc A = U * Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) * Uᴴ := hspec
    _ = U * (D * D) * Uᴴ := by rw [hDD]
    _ = (U * D) * (Dᴴ * Uᴴ) := by rw [hD_herm]; simp only [Matrix.mul_assoc]
    _ = (U * D) * (U * D)ᴴ := by rw [Matrix.conjTranspose_mul]

/-- A square root factor `ρ = S Sᴴ`. -/
noncomputable def rootFactor {d : ℕ} (ρ : DensityMatrix d) : Matrix (Fin d) (Fin d) ℂ :=
  Classical.choose (exists_mul_conjTranspose ρ.posSemidef)

theorem rootFactor_spec {d : ℕ} (ρ : DensityMatrix d) :
    ρ.mat = rootFactor ρ * (rootFactor ρ)ᴴ :=
  Classical.choose_spec (exists_mul_conjTranspose ρ.posSemidef)

/-- The zero word. -/
def zeroW : Word k := fun _ => false

@[simp] theorem xorW_zeroW (x : Word k) : xorW x zeroW = x := xorW_zero x

theorem xorW_cancel_left (x β : Word k) : xorW x (xorW x β) = β := by
  funext i; simp [xorW]

theorem noiseWord_zeroW (q : ℝ) : noiseWord q (zeroW : Word k) = (1 - q) ^ k := by
  simp [noiseWord, zeroW, noiseBit]

theorem sum_split_zeroW {M : Type*} [AddCommMonoid M] (f : Word k → M) :
    ∑ β, f β = f zeroW + ∑ β, (if β = zeroW then 0 else f β) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ zeroW)]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ zeroW), if_pos rfl, zero_add]
  exact Finset.sum_congr rfl fun β hβ => (if_neg (Finset.ne_of_mem_erase hβ)).symm

section Ensemble

variable (q : ℝ) (ρ : DensityMatrix (2 ^ k))

/-- Reference vectors `φ̃_a(r) = conj S(a, r)`. -/
noncomputable def refVec (a : Word k) : Fin (2 ^ k) → ℂ :=
  fun r => star (rootFactor ρ (wordIndex k a) r)

/-- Computational-basis input probabilities `P_a = ρ_{aa}`. -/
noncomputable def diagP (a : Word k) : ℝ := (ρ.mat (wordIndex k a) (wordIndex k a)).re

theorem rho_eq_inner (a b : Word k) :
    ρ.mat (wordIndex k a) (wordIndex k b) = ∑ r, star (refVec ρ a r) * refVec ρ b r := by
  rw [rootFactor_spec ρ]
  simp [Matrix.mul_apply, refVec]

theorem diagP_eq (a : Word k) : diagP ρ a = ∑ r, ‖refVec ρ a r‖ ^ 2 := by
  rw [diagP, rho_eq_inner, Complex.re_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem diagP_nonneg (a : Word k) : 0 ≤ diagP ρ a := by
  rw [diagP_eq]; positivity

theorem diagP_complex (a : Word k) :
    ((diagP ρ a : ℝ) : ℂ) = ρ.mat (wordIndex k a) (wordIndex k a) := by
  rw [diagP_eq, rho_eq_inner]
  push_cast
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

theorem sum_diagP : ∑ a, diagP ρ a = 1 := by
  have h := congrArg Complex.re ρ.trace_one
  rw [Matrix.trace, sum_fin_eq_sum_word, Complex.re_sum] at h
  simpa [diagP] using h

theorem refVec_eq_zero {a : Word k} (h : diagP ρ a = 0) (r : Fin (2 ^ k)) : refVec ρ a r = 0 := by
  rw [diagP_eq] at h
  have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => sq_nonneg ‖refVec ρ a r‖)).1 h r
    (Finset.mem_univ r)
  simpa using h'

/-- Unit vectors `φ_a = φ̃_a / √P_a` (a fixed unit vector when `P_a = 0`). -/
noncomputable def unitVec (a : Word k) : Fin (2 ^ k) → ℂ :=
  if diagP ρ a = 0 then Pi.single ⟨0, Nat.pos_of_ne_zero (by positivity)⟩ 1
  else fun r => (((Real.sqrt (diagP ρ a))⁻¹ : ℝ) : ℂ) * refVec ρ a r

theorem unitVec_norm (a : Word k) : ∑ r, ‖unitVec ρ a r‖ ^ 2 = 1 := by
  unfold unitVec
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨0, Nat.pos_of_ne_zero (by positivity)⟩]
    · simp
    · intro r _ hr; rw [Pi.single_apply, if_neg hr]; simp
    · simp
  · have hP : 0 < diagP ρ a := lt_of_le_of_ne (diagP_nonneg ρ a) (Ne.symm h)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [← Finset.mul_sum, ← diagP_eq, inv_pow, Real.sq_sqrt hP.le, inv_mul_cancel₀ hP.ne']

/-- `√(c P_a) φ_a = √c φ̃_a` for `c ≥ 0`. -/
theorem sqrt_mul_unitVec {c : ℝ} (hc : 0 ≤ c) (a : Word k) (r : Fin (2 ^ k)) :
    ((Real.sqrt (c * diagP ρ a) : ℝ) : ℂ) * unitVec ρ a r = ((Real.sqrt c : ℝ) : ℂ) * refVec ρ a r := by
  by_cases h : diagP ρ a = 0
  · simp [h, refVec_eq_zero ρ h]
  · have hP : 0 < diagP ρ a := lt_of_le_of_ne (diagP_nonneg ρ a) (Ne.symm h)
    simp only [unitVec, h, ite_false]
    rw [Real.sqrt_mul hc, ← mul_assoc, ← Complex.ofReal_mul, mul_assoc,
      mul_inv_cancel₀ (Real.sqrt_pos.2 hP).ne', mul_one]

theorem diagP_outer (a : Word k) (r r' : Fin (2 ^ k)) :
    (diagP ρ a : ℂ) * (unitVec ρ a r * star (unitVec ρ a r')) =
      refVec ρ a r * star (refVec ρ a r') := by
  have h1 := sqrt_mul_unitVec ρ (c := 1) zero_le_one a r
  have h2 := sqrt_mul_unitVec ρ (c := 1) zero_le_one a r'
  simp only [one_mul, Real.sqrt_one, Complex.ofReal_one] at h1 h2
  rw [← h1, ← h2, star_mul', Complex.star_def, Complex.conj_ofReal]
  have hs : ((Real.sqrt (diagP ρ a) : ℝ) : ℂ) * ((Real.sqrt (diagP ρ a) : ℝ) : ℂ) =
      (diagP ρ a : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (diagP_nonneg ρ a)]
  rw [← hs]
  ring

variable {q}

/-- `d_x = Σ_β q_β P_{x⊕β}` is the diagonal of the bit-flipped state. -/
theorem flipMass_eq_diagP (x : Word k) :
    flipMass q ρ.mat x = ∑ β, noiseWord q β * diagP ρ (xorW x β) := rfl

theorem flipMass_pos (hq₀ : 0 < q) (hq₁ : q < 1) (x : Word k) : 0 < flipMass q ρ.mat x := by
  rw [flipMass_eq_diagP]
  obtain ⟨y, hy⟩ : ∃ y, 0 < diagP ρ y := by
    by_contra h
    push Not at h
    have : ∑ a, diagP ρ a ≤ 0 := Finset.sum_nonpos fun a _ => h a
    linarith [sum_diagP ρ]
  apply Finset.sum_pos' (fun β _ => mul_nonneg (noiseWord_pos hq₀ hq₁ β).le (diagP_nonneg ρ _))
  refine ⟨xorW x y, Finset.mem_univ _, ?_⟩
  rw [xorW_cancel_left]
  exact mul_pos (noiseWord_pos hq₀ hq₁ _) hy

theorem noErr_le_flipMass (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (x : Word k) :
    (1 - q) ^ k * diagP ρ x ≤ flipMass q ρ.mat x := by
  rw [flipMass_eq_diagP, sum_split_zeroW, xorW_zeroW, noiseWord_zeroW]
  have : 0 ≤ ∑ β, (if β = zeroW then 0 else noiseWord q β * diagP ρ (xorW x β)) :=
    Finset.sum_nonneg fun β _ => by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (noiseWord_nonneg hq₀ hq₁ β) (diagP_nonneg ρ _)
  linarith

end Ensemble

theorem sum_xorW_left {M : Type*} [AddCommMonoid M] (x : Word k) (f : Word k → M) :
    ∑ β, f (xorW x β) = ∑ β, f β := by
  simp_rw [xorW_comm x]
  exact sum_xorW x f

section Build

variable (q : ℝ) (ρ : DensityMatrix (2 ^ k))

/-- Posterior probability of no bit flip given the label `x`. -/
noncomputable def postA (x : Word k) : ℝ := (1 - q) ^ k * diagP ρ x / flipMass q ρ.mat x

/-- Posterior bit-flip probability `b_x`. -/
noncomputable def postB (x : Word k) : ℝ := 1 - postA q ρ x

/-- Posterior law of the input word given the label: `q_{x⊕y} P_y / d_x`. -/
noncomputable def postW (x y : Word k) : ℝ := noiseWord q (xorW x y) * diagP ρ y / flipMass q ρ.mat x

/-- The overlap matrix `C_{xy} = (X_q^{⊗k} ρ)_{xy} / √(d_x d_y)`. -/
noncomputable def overlapC (x y : Word k) : ℂ :=
  (∑ β, (noiseWord q β : ℂ) * ρ.mat (wordIndex k (xorW x β)) (wordIndex k (xorW y β))) /
    ((Real.sqrt (flipMass q ρ.mat x) * Real.sqrt (flipMass q ρ.mat y) : ℝ) : ℂ)

/-- A mixture of the unit vectors with given weights. -/
noncomputable def mixState (w : Word k → ℝ) (hw0 : ∀ y, 0 ≤ w y) (hw1 : ∑ y, w y = 1) :
    DensityMatrix (2 ^ k) where
  mat := ∑ y, (w y : ℂ) • (pureState (unitVec ρ y) (unitVec_norm ρ y)).mat
  posSemidef := Matrix.posSemidef_sum _ fun y _ =>
    (pureState _ _).posSemidef.smul (by exact_mod_cast hw0 y)
  trace_one := by
    rw [Matrix.trace_sum]
    simp only [Matrix.trace_smul, (pureState _ _).trace_one, smul_eq_mul, mul_one]
    exact_mod_cast hw1

variable {q}

theorem flipMass_nonneg (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (x : Word k) : 0 ≤ flipMass q ρ.mat x := by
  rw [flipMass_eq_diagP]
  exact Finset.sum_nonneg fun β _ => mul_nonneg (noiseWord_nonneg hq₀ hq₁ β) (diagP_nonneg ρ _)

theorem postW_nonneg (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (x y : Word k) : 0 ≤ postW q ρ x y :=
  div_nonneg (mul_nonneg (noiseWord_nonneg hq₀ hq₁ _) (diagP_nonneg ρ _))
    (flipMass_nonneg ρ hq₀ hq₁ x)

theorem sum_postW (hq₀ : 0 < q) (hq₁ : q < 1) (x : Word k) : ∑ y, postW q ρ x y = 1 := by
  simp only [postW, ← Finset.sum_div]
  rw [div_eq_one_iff_eq (flipMass_pos ρ hq₀ hq₁ x).ne', flipMass_eq_diagP,
    ← sum_xorW_left x]
  simp only [xorW_cancel_left]

theorem postW_self (x : Word k) : postW q ρ x x = postA q ρ x := by
  unfold postW postA
  rw [xorW_self, show (fun _ => false : Word k) = zeroW from rfl, noiseWord_zeroW]

theorem postA_mem (hq₀ : 0 < q) (hq₁ : q < 1) (x : Word k) : postA q ρ x ∈ Set.Icc (0 : ℝ) 1 := by
  have hd := flipMass_pos ρ hq₀ hq₁ x
  refine ⟨div_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (diagP_nonneg ρ x)) hd.le, ?_⟩
  rw [postA, div_le_one hd]
  exact noErr_le_flipMass ρ hq₀.le hq₁.le x

theorem postB_mem (hq₀ : 0 < q) (hq₁ : q < 1) (x : Word k) : postB q ρ x ∈ Set.Icc (0 : ℝ) 1 := by
  have h := postA_mem ρ hq₀ hq₁ x
  exact ⟨by unfold postB; linarith [h.2], by unfold postB; linarith [h.1]⟩

/-- The off-diagonal posterior weights sum to `b_x`. -/
theorem sum_offW (hq₀ : 0 < q) (hq₁ : q < 1) (x : Word k) :
    ∑ y, (if y = x then 0 else postW q ρ x y) = postB q ρ x := by
  have h := sum_postW ρ hq₀ hq₁ x
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), postW_self] at h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), if_pos rfl, zero_add, postB]
  rw [Finset.sum_congr rfl fun y hy => if_neg (Finset.ne_of_mem_erase hy)]
  linarith

/-- The mixed part `ω_x` of `τ_x` (an arbitrary state if `b_x = 0`). -/
noncomputable def restState (hq₀ : 0 < q) (hq₁ : q < 1) (x : Word k) : DensityMatrix (2 ^ k) :=
  if h : postB q ρ x = 0 then pureState (unitVec ρ x) (unitVec_norm ρ x)
  else mixState ρ (fun y => if y = x then 0 else postW q ρ x y / postB q ρ x)
    (fun y => by
      split_ifs
      · exact le_rfl
      · exact div_nonneg (postW_nonneg ρ hq₀.le hq₁.le x y) (postB_mem ρ hq₀ hq₁ x).1)
    (by
      have hs := sum_offW ρ hq₀ hq₁ x
      rw [← div_self h, ← hs, Finset.sum_div]
      exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp)

variable (q) in
/-- The error component of `v̂_x`, indexed by flip word and reference basis word. -/
noncomputable def errVec (x : Word k) : EuclideanSpace ℂ (Word k × Word k) :=
  WithLp.toLp 2 fun e => if e.1 = zeroW then 0 else
    ((rootWord q e.1 / Real.sqrt (flipMass q ρ.mat x) : ℝ) : ℂ) *
      refVec ρ (xorW x e.1) (wordIndex k e.2)

theorem errVec_inner (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (x y : Word k) :
    inner ℂ (errVec q ρ x) (errVec q ρ y) =
      (∑ β, if β = zeroW then 0 else (noiseWord q β : ℂ) *
        ρ.mat (wordIndex k (xorW x β)) (wordIndex k (xorW y β))) /
        ((Real.sqrt (flipMass q ρ.mat x) * Real.sqrt (flipMass q ρ.mat y) : ℝ) : ℂ) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [errVec, PiLp.toLp_apply, RCLike.inner_apply']
  split_ifs with h
  · simp
  · rw [rho_eq_inner, ← sum_fin_eq_sum_word (fun r => (starRingEnd ℂ)
      (((rootWord q β / Real.sqrt (flipMass q ρ.mat x) : ℝ) : ℂ) * refVec ρ (xorW x β) r) *
      (((rootWord q β / Real.sqrt (flipMass q ρ.mat y) : ℝ) : ℂ) * refVec ρ (xorW y β) r)),
      Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← rootWord_mul_self hq₀ hq₁ β]
    simp only [map_mul, Complex.conj_ofReal, Complex.star_def]
    push_cast
    ring

theorem errVec_norm (hq₀ : 0 < q) (hq₁ : q < 1) (x : Word k) :
    ‖errVec q ρ x‖ = Real.sqrt (postB q ρ x) := by
  have hd := flipMass_pos ρ hq₀ hq₁ x
  have h := errVec_inner ρ hq₀.le hq₁.le x x
  have hsplit := sum_split_zeroW (fun β => (noiseWord q β : ℂ) *
    ρ.mat (wordIndex k (xorW x β)) (wordIndex k (xorW x β)))
  simp only [xorW_zeroW, noiseWord_zeroW] at hsplit
  rw [← flipMass_eq q ρ x, ← diagP_complex] at hsplit
  have hrhs : (∑ β, if β = zeroW then 0 else (noiseWord q β : ℂ) *
      ρ.mat (wordIndex k (xorW x β)) (wordIndex k (xorW x β))) =
      ((flipMass q ρ.mat x - (1 - q) ^ k * diagP ρ x : ℝ) : ℂ) := by
    push_cast at hsplit ⊢; rw [hsplit]; ring
  have hn := inner_self_eq_norm_sq (𝕜 := ℂ) (errVec q ρ x)
  rw [h, hrhs, ← Complex.ofReal_div] at hn
  simp only [RCLike.re_to_complex, Complex.ofReal_re] at hn
  have hb : postB q ρ x = (flipMass q ρ.mat x - (1 - q) ^ k * diagP ρ x) /
      (Real.sqrt (flipMass q ρ.mat x) * Real.sqrt (flipMass q ρ.mat x)) := by
    rw [Real.mul_self_sqrt hd.le, postB, postA]
    field_simp
  rw [hb, hn, Real.sqrt_sq (norm_nonneg _)]

end Build

end InfoTheory.PaperProofs.QubitUnboundedHorizon
