module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Congruence

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {J : Type} [Fintype J] [DecidableEq J]
variable {A B R S H Z : Op J} {a : J → ℂ}

/-- Compress a balanced pair of effects which solve the parallel-sum
equations. Their costs add up to twice the parallel sum expectation. -/
theorem balanced_compression (hR : R.PosSemidef) (hS : S.PosSemidef)
    (hs : R + S = 1) (hR' : A * R = H) (hS' : B * S = H)
    (ha : star a ⬝ᵥ a = 1) (he : quad R a = quad S a) :
    ∃ M ∈ feasible Bool J, risk a (pair A B) 1 (fun _ => 1) M = 2 * Q H a := by
  have hm : pair R S ∈ feasible Bool J := by
    constructor
    · rintro (_|_)
      · exact hS.nonneg
      · exact hR.nonneg
    · simpa [Fintype.sum_bool, pair] using hs.le
  have hx : quad R a + quad S a = 1 := by
    rw [quad, quad, ← dotProduct_add, ← add_mulVec, hs, one_mulVec, ha]
  have h₂ : quad R a = 1 / 2 := by
    linear_combination (norm := ring) hx / 2 + he / 2
  have hi {Y C : Op J} (hy : Y.PosSemidef) (heq : C * Y = H) (hq : quad Y a = 1 / 2) :
      (trim Y a * C).trace = 2 * quad (Y * H) a := by
    rw [trim, Matrix.smul_mul, trace_smul, trace_mul_comm, trace_ket, smul_eq_mul,
      hq, one_div, inv_inv, quad, star_mulVec, hy.isHermitian.eq, ← dotProduct_mulVec,
      mulVec_mulVec _ C, heq, mulVec_mulVec, quad]
  refine ⟨_, trim_feasible hm a, ?_⟩
  have hk : quad (R * H) a + quad (S * H) a = quad H a := by
    rw [quad, quad, ← dotProduct_add, ← add_mulVec, ← Matrix.add_mul, hs, one_mul, quad]
  simp only [risk, remainder_quad, Fintype.sum_bool, pair, ite_true, Bool.false_eq_true,
    ite_false, trim_quad hR, trim_quad hS, ha, hx, sub_self, Complex.zero_re, one_mul, zero_add,
    hi hR hR' h₂, hi hS hS' (he ▸ h₂), ← Complex.add_re, ← mul_add, hk, Q]
  simp

theorem parallel_effects (hA : A.PosDef) (hB : B.PosDef) (hc : Commute A B)
    (hZ : Z.IsHermitian) (hz : Z * Z = 1) (hza : Z *ᵥ a = a)
    (hr : sandwich Z A = B) (ha : star a ⬝ᵥ a = 1) :
    ∃ M ∈ feasible Bool J, risk a (pair A B) 1 (fun _ => 1) M =
      2 * Q (A⁻¹ + B⁻¹)⁻¹ a := by
  let H := (A⁻¹ + B⁻¹)⁻¹
  have hh : (A⁻¹ + B⁻¹).PosDef := hA.inv.add hB.inv
  have hu : Commute A⁻¹ B⁻¹ := (commute_inv_iff hB).mpr ((commute_inv_iff hA).mpr hc.symm).symm
  have hv : Commute A⁻¹ H := (commute_inv_iff hh).mpr ((Commute.refl _).add_right hu)
  have hw : Commute B⁻¹ H := (commute_inv_iff hh).mpr (hu.symm.add_right (Commute.refl _))
  have hR := (Commute.mul_nonneg hA.inv.posSemidef.nonneg hh.inv.posSemidef.nonneg hv).posSemidef
  have hS := (Commute.mul_nonneg hB.inv.posSemidef.nonneg hh.inv.posSemidef.nonneg hw).posSemidef
  refine balanced_compression hR hS ?_ ?_ ?_ ha ?_
  · rw [← Matrix.add_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hh.isUnit)]
  · rw [← Matrix.mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hA.isUnit), one_mul]
  · rw [← Matrix.mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hB.isUnit), one_mul]
  have hi : Z⁻¹ = Z := inv_eq_left_inv hz
  have h₁ : sandwich Z A⁻¹ = B⁻¹ := by rw [← hr, inverse_sandwich, hi]
  have h₂ : sandwich Z B⁻¹ = A⁻¹ := by
    rw [← h₁, sandwich, sandwich, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hz, one_mul,
      Matrix.mul_assoc, hz, mul_one]
  have ht : sandwich Z (A⁻¹ + B⁻¹) = A⁻¹ + B⁻¹ := by
    unfold sandwich at *
    rw [Matrix.mul_add, Matrix.add_mul, h₁, h₂, add_comm]
  have hj : sandwich Z H = H := by
    have h := congrArg Inv.inv ht
    rw [inverse_sandwich, hi] at h
    exact h
  rw [← sandwich_fixes hZ hza (A⁻¹ * H)]
  have hmul : sandwich Z (A⁻¹ * H) = sandwich Z A⁻¹ * sandwich Z H := by
    simp only [sandwich, Matrix.mul_assoc, ← Matrix.mul_assoc Z Z, hz, one_mul]
  rw [hmul, h₁, hj]

/-- Apply the balanced construction at arbitrary block length. -/
theorem commuting_pair_bound (hA : A.PosDef) (hB : B.PosDef) (hc : Commute A B)
    (hZ : Z.IsHermitian) (hz : Z * Z = 1) (hza : Z *ᵥ a = a)
    (hr : sandwich Z A = B) (ha : star a ⬝ᵥ a = 1) (n : ℕ) :
    optimal a (pair A B) 1 (fun _ => 1) n ≤ 2 * harmonic a (pair A B) n := by
  have hct : Commute (tensor n A) (tensor n B) := by
    change _ * _ = _ * _
    rw [← tensor_mul, ← tensor_mul, hc.eq]
  have ht : (tensor n Z).IsHermitian := by
    rw [IsHermitian, ← tensor_adjoint, hZ.eq]
  have hs : sandwich (tensor n Z) (tensor n A) = tensor n B := by
    rw [← tensor_sandwich, hr]
  obtain ⟨M,hm,he⟩ := parallel_effects (tensor_pd hA) (tensor_pd hB) hct ht
    (by rw [← tensor_mul, hz, tensor_one]) (a := copies n a)
    (by rw [tensor_vec, hza]) hs (by rw [copies_inner, ha, one_pow])
  obtain ⟨_,_,_,hk⟩ := optimal_attained a (pair A B) 1 (fun _ => 1) n
  apply (hk M hm).trans_eq
  have h : tensor n ∘ pair A B = pair (tensor n A) (tensor n B) := by funext x; cases x <;> rfl
  rw [h, he, tensor_inverse hA, tensor_inverse hB, harmonic, inverseSum, Fintype.sum_bool]
  rfl

def reflection (a : J → ℂ) := ket a + ket a - 1
def perp (a : J → ℂ) := 1 - ket a

omit [DecidableEq J] in
theorem ket_sandwich (a : J → ℂ) (A : Op J) : sandwich (ket a) A = quad A a • ket a := by
  rw [sandwich, ket, Matrix.mul_assoc, mul_vecMulVec, vecMulVec_mul_vecMulVec, vecMulVec_smul]
  rfl

omit [DecidableEq J] in
theorem ket_idem (ha : star a ⬝ᵥ a = 1) : ket a * ket a = ket a := by
  rw [ket, vecMulVec_mul_vecMulVec, ha, one_smul]

theorem reflection_fixes (ha : star a ⬝ᵥ a = 1) : reflection a *ᵥ a = a := by
  rw [reflection, sub_mulVec, add_mulVec, ket_act, ha, one_smul, one_mulVec, add_sub_cancel_right]

theorem reflection_invol (ha : star a ⬝ᵥ a = 1) : reflection a * reflection a = 1 := by
  simp only [reflection, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add,
    ket_idem ha, mul_one, one_mul]
  abel

omit [Fintype J] in
theorem reflection_adj (a : J → ℂ) : (reflection a).IsHermitian :=
  ((ket_pos a).isHermitian.add (ket_pos a).isHermitian).sub isHermitian_one

theorem reflection_sum (A : Op J) (a : J → ℂ) :
    A + sandwich (reflection a) A =
    sandwich (ket a) A + sandwich (ket a) A + sandwich (perp a) A + sandwich (perp a) A := by
  simp only [reflection, perp, sandwich, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub,
    Matrix.mul_add, mul_one, one_mul]
  abel

theorem reflection_sum_lower
    (h : quad A a • perp a ≤ sandwich (perp a) A) :
    (quad A a + quad A a) • (1 : Op J) ≤ A + sandwich (reflection a) A := by
  rw [reflection_sum, ket_sandwich]
  refine le_trans (le_of_eq ?_) (add_le_add (add_le_add le_rfl h) h)
  rw [perp, smul_sub, add_smul]
  abel

theorem reflection_sum_action (ha : star a ⬝ᵥ a = 1) (A : Op J) :
    (A + sandwich (reflection a) A) *ᵥ a = (quad A a + quad A a) • a := by
  rw [add_mulVec, sandwich, ← mulVec_mulVec, reflection_fixes ha, ← mulVec_mulVec,
    reflection, sub_mulVec, add_mulVec, ket_act, one_mulVec, add_smul, quad]
  abel

theorem reflection_sum_commutes (ha : star a ⬝ᵥ a = 1) (A : Op J) :
    Commute (A + sandwich (reflection a) A) (reflection a) := by
  change _ * _ = _ * _
  rw [Matrix.add_mul, Matrix.mul_add, sandwich, Matrix.mul_assoc _ (reflection a),
    reflection_invol ha, mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    reflection_invol ha, one_mul, add_comm]

theorem reflection_pd (ha : star a ⬝ᵥ a = 1) (hA : A.PosDef) :
    (sandwich (reflection a) A).PosDef := by
  have hu : IsUnit (reflection a) :=
    (isUnit_iff_isUnit_det _).mpr (isUnit_det_of_left_inverse (reflection_invol ha))
  simpa only [sandwich, (reflection_adj a).eq] using
    hA.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr hu)

def normalized (a : J → ℂ) (A : Op J) :=
  (quad A a + quad A a)⁻¹ • (A + sandwich (reflection a) A)

def balance (a : J → ℂ) (A : Op J) := (CFC.sqrt (normalized a A))⁻¹

omit [DecidableEq J] in
theorem pivot_pos (ha : star a ⬝ᵥ a = 1) (hA : A.PosDef) : 0 < quad A a + quad A a := by
  have h : 0 < quad A a := hA.dotProduct_mulVec_pos (by intro he; simp [he] at ha)
  exact add_pos h h

theorem normalized_pd (ha : star a ⬝ᵥ a = 1) (hA : A.PosDef) :
    (normalized a A).PosDef :=
  (hA.add (reflection_pd ha hA)).smul (inv_pos.mpr (pivot_pos ha hA))

theorem balance_props (ha : star a ⬝ᵥ a = 1) (hA : A.PosDef)
    (h : quad A a • perp a ≤ sandwich (perp a) A) :
    (balance a A).PosDef ∧ balance a A ≤ 1 ∧ balance a A *ᵥ a = a ∧
      Commute (balance a A) (reflection a) := by
  have ht := normalized_pd ha hA
  have hs := sqrt_pd ht
  have hp := pivot_pos ha hA
  refine ⟨hs.inv, ?_, ?_, ?_⟩
  · have he : (1 : Op J) ≤ normalized a A := by
      have hk := ((Matrix.le_iff.mp (reflection_sum_lower h)).smul
        (inv_pos.mpr hp).le)
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hp.ne', one_smul] at hk
      exact Matrix.le_iff.mpr hk
    have hi := inverse_antitone PosDef.one ht he
    rw [inv_one] at hi
    have hd : balance a A * balance a A = (normalized a A)⁻¹ := by
      rw [balance, ← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self _ ht.posSemidef.nonneg]
    have hdPos : (balance a A).PosDef := hs.inv
    rw [← CStarAlgebra.norm_le_one_iff_of_nonneg _ hdPos.posSemidef.nonneg,
      contraction_iff, hdPos.isHermitian.eq, hd]
    exact hi
  · have hf : normalized a A *ᵥ a = a := by
      rw [normalized, smul_mulVec, reflection_sum_action ha, smul_smul,
        inv_mul_cancel₀ hp.ne', one_smul]
    have hk := sqrt_fixes ht hf
    have he := congrArg (fun u => (CFC.sqrt (normalized a A))⁻¹ *ᵥ u) hk
    rw [mulVec_mulVec, inv_mul_id hs, one_mulVec] at he
    exact he.symm
  · have hc : Commute (normalized a A) (reflection a) :=
      (reflection_sum_commutes ha A).smul_left _
    have hk : Commute (CFC.sqrt (normalized a A)) (reflection a) := by
      rw [CFC.sqrt_eq_cfc]
      exact hc.cfc_nnreal _
    exact ((commute_inv_iff hs).mpr hk.symm).symm

theorem balance_sum (ha : star a ⬝ᵥ a = 1) (hA : A.PosDef) :
    sandwich (balance a A) A + sandwich (balance a A) (sandwich (reflection a) A) =
      (quad A a + quad A a) • (1 : Op J) := by
  let S := CFC.sqrt (normalized a A)
  have hs : S.PosDef := sqrt_pd (normalized_pd ha hA)
  have he : A + sandwich (reflection a) A = (quad A a + quad A a) • (S * S) := by
    rw [show S * S = normalized a A from
      CFC.sqrt_mul_sqrt_self _ (normalized_pd ha hA).posSemidef.nonneg,
      normalized, smul_smul, mul_inv_cancel₀ (pivot_pos ha hA).ne', one_smul]
  have h := congrArg (sandwich S⁻¹) he
  rw [show ∀ c : ℂ, sandwich S⁻¹ (c • (S * S)) = c • (1 : Op J) from
    fun c => by rw [sandwich, Matrix.mul_smul, Matrix.smul_mul, ← sandwich, square_sandwich hs],
    sandwich, Matrix.mul_add, Matrix.add_mul] at h
  exact h

theorem balance_commute (ha : star a ⬝ᵥ a = 1) (hA : A.PosDef) :
    Commute (sandwich (balance a A) A)
      (sandwich (balance a A) (sandwich (reflection a) A)) := by
  have h := (Commute.one_right (sandwich (balance a A) A)).smul_right (quad A a + quad A a)
  rw [← balance_sum ha hA] at h
  exact add_left_cancel (by simpa only [Matrix.mul_add, Matrix.add_mul] using h.eq)

omit [DecidableEq J] in
theorem sandwich_swap (hc : Commute A B) (R : Op J) :
    sandwich A (sandwich B R) = sandwich B (sandwich A R) := by
  simp only [sandwich, Matrix.mul_assoc]
  rw [hc.symm.eq, ← Matrix.mul_assoc A B, hc.eq, Matrix.mul_assoc]

/-- Theorem 4(a). The hypothesis is the lifted compression inequality
on the orthogonal complement, equivalent to the minimum-eigenvalue test. -/
theorem reflection_sandwich (ha : star a ⬝ᵥ a = 1) (hA : A.PosDef) (hle : A ≤ 1)
    (h : quad A a • perp a ≤ sandwich (perp a) A) (n : ℕ) :
    let ρ := pair A (sandwich (reflection a) A)
    (2/3 : ℝ) * harmonic a ρ n ≤ optimal a ρ 1 (fun _ => 1) n ∧
      optimal a ρ 1 (fun _ => 1) n ≤ 2 * harmonic a ρ n := by
  let Z := reflection a
  let B := sandwich Z A
  let D := balance a A
  have hB := reflection_pd ha hA
  have hu : B ≤ 1 := (sandwich_mono (reflection_adj a) hle).trans_eq
    (by rw [sandwich, mul_one, reflection_invol ha])
  have hp : ∀ x, (pair A B x).PosDef := by rintro (_|_) <;> assumption
  have hl : ∀ x, pair A B x ≤ 1 := by rintro (_|_) <;> assumption
  obtain ⟨hd,hd₁,hf,hc⟩ := balance_props ha hA h
  constructor
  · simpa only [Fintype.card_bool, Nat.cast_ofNat, show (2:ℝ)+1 = 3 by norm_num] using
      harmonic_lower_bound hp hl ha n
  refine (congruence_optimal hd.posSemidef hd₁ hf (pair A B) 1 (fun _ => 1) n).trans ?_
  rw [← congruence_harmonic hd hf (pair A B) n,
    show sandwich D ∘ pair A B = pair (sandwich D A) (sandwich D B) by funext x; cases x <;> rfl]
  exact commuting_pair_bound (sandwich_pd hd hA) (sandwich_pd hd hB) (balance_commute ha hA)
    (reflection_adj a) (reflection_invol ha) (reflection_fixes ha) (sandwich_swap hc.symm A) ha n

open Filter Topology Real

theorem scaled_limit {f : ℕ → ℝ} {L c : ℝ} (hc : 0 < c) (hf : ∀ n, 0 < f n)
    (h : Tendsto (rate f) atTop (𝓝 L)) :
    Tendsto (rate (fun n => c * f n)) atTop (𝓝 L) := by
  have hk : Tendsto (fun n : ℕ => -log c / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hv := hk.add h
  rw [zero_add] at hv
  exact hv.congr fun n => by rw [rate, rate, log_mul hc.ne' (hf n).ne', neg_add, add_div]

theorem rate_reverse {f g : ℕ → ℝ} (hf : ∀ n, 0 < f n) (h : ∀ n, f n ≤ g n) :
    ∀ n, rate g n ≤ rate f n :=
  fun n => div_le_div_of_nonneg_right (neg_le_neg (log_le_log (hf n) (h n))) (by positivity)

theorem optimal_le_unweighted {X : Type} [Fintype X] (ρ : X → Op J) (a : J → ℂ)
    (hρ : ∀ x, (ρ x).PosSemidef) {w : ℝ} {p : X → ℝ} (hw : w ≤ 1) (hp : ∀ x, p x ≤ 1)
    (n : ℕ) : optimal a ρ w p n ≤ optimal a ρ 1 (fun _ => 1) n := by
  obtain ⟨M, hm, he, _⟩ := optimal_attained a ρ 1 (fun _ => 1) n
  obtain ⟨_, _, _, hl⟩ := optimal_attained a ρ w p n
  rw [← he]
  apply (hl M hm).trans
  unfold risk
  exact add_le_add (mul_le_mul_of_nonneg_right hw (Q_nonneg ((feasible_iff _).mp hm).1 _))
    (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hp x)
      (trace_pos (hm.1 x).posSemidef (tensor_psd (hρ x))))

theorem reflection_convergence (ha : star a ⬝ᵥ a = 1) (hA : A.PosDef) (hle : A ≤ 1)
    (h : quad A a • perp a ≤ sandwich (perp a) A)
    {w : ℝ} {p : Bool → ℝ} (hw : w ∈ Set.Ioc (0:ℝ) 1)
    (hp : ∀ x, p x ∈ Set.Ioc (0:ℝ) 1) :
    let ρ := pair A (sandwich (reflection a) A)
    Tendsto (rate (optimal a ρ w p)) atTop (𝓝 (exponentInf (harmonic a ρ))) := by
  let ρ := pair A (sandwich (reflection a) A)
  have hu : sandwich (reflection a) A ≤ 1 := (sandwich_mono (reflection_adj a) hle).trans_eq
    (by rw [sandwich, mul_one, reflection_invol ha])
  have hb := reflection_pd ha hA
  have hρ : ∀ x, (ρ x).PosDef := by rintro (_|_) <;> assumption
  have hl : ∀ x, ρ x ≤ 1 := by rintro (_|_) <;> assumption
  have h₀ := harmonic_pos hρ ha
  have hh := (rate_limit h₀ (harmonic_le_one hρ hl ha) (harmonic_mul hρ a)).2
  let c := min w (min (p true) (p false))
  have hc : 0 < c := lt_min hw.1 (lt_min (hp true).1 (hp false).1)
  have hc' (x : Bool) : c ≤ p x := by
    cases x
    · exact (min_le_right _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
  have hdown (n : ℕ) : c * (2/3) * harmonic a ρ n ≤ optimal a ρ w p n := by
    obtain ⟨M, hm, he, _⟩ := optimal_attained a ρ w p n
    obtain ⟨_, _, _, hk⟩ := optimal_attained a ρ 1 (fun _ => 1) n
    rw [mul_assoc, ← he]
    exact (mul_le_mul_of_nonneg_left ((reflection_sandwich ha hA hle h n).1.trans
      (hk M hm)) hc.le).trans (prior_compare hm _ (fun x => tensor_psd (hρ x).posSemidef)
        (min_le_left _ _) hc')
  have hup (n : ℕ) : optimal a ρ w p n ≤ 2 * harmonic a ρ n :=
    (optimal_le_unweighted ρ a (fun x => (hρ x).posSemidef) hw.2 (fun x => (hp x).2) n).trans
      (reflection_sandwich ha hA hle h n).2
  have hv (n : ℕ) : 0 < c * (2/3) * harmonic a ρ n := mul_pos (by positivity) (h₀ n)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (scaled_limit (by norm_num : (0:ℝ) < 2) h₀ hh)
    (scaled_limit (show 0 < c * (2/3) by positivity) h₀ hh)
    (rate_reverse (fun n => (hv n).trans_le (hdown n)) hup) (rate_reverse hv hdown)

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
