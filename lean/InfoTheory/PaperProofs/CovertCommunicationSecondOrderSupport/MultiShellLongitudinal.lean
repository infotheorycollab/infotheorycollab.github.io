import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiShellRetained
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiWardenShift

/-! Theorem 1, Steps 2–3. A uniform lower bound on the retained types
under the hypothesized second-order message count. -/

open InfoTheory InfoTheory.Bridge Finset Real Filter
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped InnerProductSpace Topology

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

universe u
variable {Y : Type u} [Fintype Y] {I : Type*} [Fintype I]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Valid also for receiver-invisible active rows. -/
theorem multiRow_variance_ratio (P : Option I → ProbDist Y)
    (hQ : ∀ y, 0 < (P none).pmf y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : I, trueRowVar (P none) (P (some i)) ≤
      C * trueRowMean (P none) (P (some i)) := by
  let d := fun i => trueRowMean (P none) (P (some i))
  let v := fun i => trueRowVar (P none) (P (some i))
  have ha (i) : AbsCont (P (some i)) (P none) := fun y hy => ((hQ y).ne' hy).elim
  have hd (i) : 0 ≤ d i := by
    unfold d
    rw [trueRowMean_kl]
    exact mul_nonneg (Real.log_nonneg (by norm_num)) (klDivergence_nonneg _ _ (ha i))
  have hr (i) : 0 ≤ v i / d i := div_nonneg (trueRowVar_nonneg _ _) (hd i)
  refine ⟨∑ i, v i / d i,sum_nonneg (fun i _ => hr i),?_⟩
  intro i
  change v i ≤ _ * d i
  rcases (hd i).eq_or_lt with h|h
  · have he : P (some i) = P none := by
      apply (klDivergence_eq_zero_iff _ _ (ha i)).mp
      unfold d at h
      rw [trueRowMean_kl] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (Real.log_pos (by norm_num)).ne'
    rw [← h,mul_zero]
    have hself (y) := div_self (hQ y).ne'
    simp [v,he,trueRowVar,trueRowMean,trueRowLog,hself]
  · exact (div_le_iff₀ h).mp
      (single_le_sum (f := fun j => v j / d j) (fun j _ => hr j) (mem_univ i))

private theorem quarter_slack (B D z L C R : ℝ) (hC : 0 ≤ C) (hL : 0 ≤ L) (hR : 0 ≤ R) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop, ∀ μ V : ℝ, V ≤ C * μ →
      L * √(n:ℝ) + D * (n:ℝ)^(1/4:ℝ) ≤ μ + z * √V + B + R * log ((n:ℝ)+2) →
      L - A / (n:ℝ)^(1/4:ℝ) ≤ μ / √(n:ℝ) := by
  let A := |z| * √(C*L) + |B| + 2*R + |D|
  refine ⟨A,by unfold A; positivity,?_⟩
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => log n / (n:ℝ)^(1/4:ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2:ℕ),ht.eventually (eventually_ge_atTop 1),
    hl.eventually (gt_mem_nhds zero_lt_one)] with n hn ht' hl'
  intro μ V hv h
  let q := (n:ℝ)^(1/4:ℝ)
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hq : 1 ≤ q := ht'
  have hq' : 0 < q := by linarith
  have hs : √(√(n:ℝ)) = q := by
    unfold q
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hp.le]
    norm_num
  have hs' : √(n:ℝ) = q^2 := by rw [← hs,Real.sq_sqrt (sqrt_nonneg _)]
  have hlog : log ((n:ℝ)+2) ≤ 2*q := by
    have hh : log n ≤ q := by
      have := (div_lt_iff₀ hq').mp hl'
      simpa only [one_mul] using this.le
    calc
      _ ≤ log ((n:ℝ)^2) := Real.log_le_log (by positivity) (by nlinarith)
      _ = 2 * log n := by rw [Real.log_pow]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (by norm_num)
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hp)).mpr
  rw [sub_mul,show A / (n:ℝ)^(1/4:ℝ) * √(n:ℝ) = A * q by
    change A / q * √(n:ℝ) = _
    rw [hs']
    field_simp]
  by_cases hm : L * √(n:ℝ) ≤ μ
  · exact (sub_le_self _ (mul_nonneg (by unfold A; positivity) hq'.le)).trans hm
  have hσ : √V ≤ √(C*L) * q := by
    rw [← hs,← Real.sqrt_mul (mul_nonneg hC hL),mul_assoc]
    exact Real.sqrt_le_sqrt (hv.trans (mul_le_mul_of_nonneg_left (le_of_not_ge hm) hC))
  have hz : z * √V ≤ |z| * (√(C*L) * q) :=
    mul_le_mul (le_abs_self _) hσ (sqrt_nonneg _) (abs_nonneg _)
  have hB := (le_abs_self B).trans (le_mul_of_one_le_right (abs_nonneg B) hq)
  have hD := mul_le_mul_of_nonneg_right (neg_le_abs D) hq'.le
  have hR' := mul_le_mul_of_nonneg_left hlog hR
  change L * √(n:ℝ) + D*q ≤ _ at h
  unfold A
  linarith only [h,hz,hB,hD,hR']

variable [DecidableEq I]

/-- All retained messages at every key satisfy both printed bounds.
The coefficient D is arbitrary and can in particular be B* + η. -/
theorem multiRetained_longitudinal (P : Option I → ProbDist Y)
    (hQ : ∀ y, 0 < (P none).pmf y) {ε : ℝ} (he : 0 < ε) (he' : ε < 1)
    {C : ℝ} (hc : 0 < C) (hBE : PetrovIndependentRows.{u} C)
    (u : I → E) (g : E) {c L : ℝ} (hpos : 0 < c) (hL : 0 ≤ L) (D : ℝ)
    (hsup : ∀ b : I → ℝ, (∀ i, 0 ≤ b i) →
      c * objective (fun i => trueRowMean (P none) (P (some i))) b ≤ ⟪g,mix u b⟫_ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop, ∀ (M K : ℕ) (enc : Fin K → Fin M → Fin n → Option I)
      (dec : Fin K → (Fin n → Y) → Fin M),
      (∀ k j, (∑ y, if dec k y ≠ j then (trueWordLaw (P ∘ enc k j)).pmf y else 0) ≤ ε) →
      L * √(n:ℝ) + D * (n:ℝ)^(1/4:ℝ) ≤ log M →
      ∀ k : Fin K, ∀ j ∈ multiRetained (enc k),
        let m := fun i => ((multiActiveType (enc k j) i).val:ℝ)
        let μ := ∑ i, m i * trueRowMean (P none) (P (some i))
        L - A / (n:ℝ)^(1/4:ℝ) ≤ μ / √(n:ℝ) ∧
        c * L - c * A / (n:ℝ)^(1/4:ℝ) ≤ ⟪g,multiWardenShift u (enc k j)⟫_ℝ := by
  obtain ⟨B,hB⟩ := multiRetained_log P hQ he he' hc hBE
  obtain ⟨T,hT,hv⟩ := multiRow_variance_ratio P hQ
  obtain ⟨A,hA,ha⟩ := quarter_slack B D (gaussQinv (1-ε)) L T
    ((Fintype.card I:ℝ)+3) hT hL (by positivity)
  refine ⟨A,hA,?_⟩
  filter_upwards [ha] with n hn
  intro M K enc dec herr hM k j hj m μ
  let V := ∑ i, m i * trueRowVar (P none) (P (some i))
  have hm (i) : 0 ≤ m i := Nat.cast_nonneg _
  have hV : V ≤ T * μ := by
    unfold μ
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm T]
    exact mul_le_mul_of_nonneg_left (hv i) (hm i)
  have hμ := hn μ V hV (hM.trans ((hB n M K enc dec herr k).2 j hj))
  refine ⟨hμ,?_⟩
  have hproj : c * μ ≤ ⟪g,mix u m⟫_ℝ := hsup m hm
  change _ ≤ ⟪g,(√(n:ℝ))⁻¹ • mix u m⟫_ℝ
  rw [real_inner_smul_right,← div_eq_inv_mul,mul_div_assoc,← mul_sub]
  exact (mul_le_mul_of_nonneg_left hμ hpos.le).trans
    (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hproj (sqrt_nonneg _))

end

open Lean in
run_cmd do
  for decl in [``multiRow_variance_ratio, ``quarter_slack, ``multiRetained_longitudinal] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
