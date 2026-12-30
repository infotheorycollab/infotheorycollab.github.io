import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiProjectionExcess

/-! Theorem 1, Step 4. Uniform longitudinal surplus on retained pairs
with shifts close to s g. -/

open InfoTheory Finset Real Filter
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped InnerProductSpace Topology

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

universe u
variable {Y : Type u} [Fintype Y] {I : Type*} [Fintype I] [DecidableEq I]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem projection_log_error (B R : ℝ) (hR : 0 ≤ R) {η : ℝ} (he : 0 < η) :
    ∀ᶠ n : ℕ in atTop, B + R*log ((n:ℝ)+2) ≤ η * (n:ℝ)^(1/4:ℝ) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => log n / (n:ℝ)^(1/4:ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have h := ((tendsto_const_nhds (x := B)).div_atTop ht).add (hl.const_mul (2*R))
  rw [mul_zero,add_zero] at h
  filter_upwards [eventually_ge_atTop (2:ℕ),h.eventually (gt_mem_nhds he)] with n hn h'
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hlog : log ((n:ℝ)+2) ≤ 2*log n := by
    have hle := Real.log_le_log (by positivity : 0 < (n:ℝ)+2)
      (by nlinarith : (n:ℝ)+2 ≤ (n:ℝ)^2)
    rwa [Real.log_pow,Nat.cast_ofNat] at hle
  change B / (n:ℝ)^(1/4:ℝ) + 2*R * (log n / (n:ℝ)^(1/4:ℝ)) < η at h'
  rw [← mul_div_assoc,← add_div,div_lt_iff₀ (by positivity)] at h'
  linarith only [h',mul_le_mul_of_nonneg_left hlog hR]

private theorem projection_pointwise (u : I → E) (d v : I → ℝ) (g : E)
    {c L z B η δ : ℝ} (hc : 0 < c)
    (hsup : ∀ b : I → ℝ, (∀ i, 0 ≤ b i) → c * objective d b ≤ ⟪g,mix u b⟫_ℝ)
    (hstable : ∀ b : I → ℝ, (∀ i, 0 ≤ b i) →
      L - δ ≤ objective d b → ‖mix u b - (c*L) • g‖ < δ →
      z * √(objective v b) ≤ B + η/2)
    {n : ℕ} (hn : 0 < n) (x : Fin n → Option I)
    (hx : ‖multiWardenShift u x - (c*L) • g‖ < δ) :
    let m := fun i => ((multiActiveType x i).val:ℝ)
    let μ := ∑ i, m i * d i
    let V := ∑ i, m i * v i
    let q := (n:ℝ)^(1/4:ℝ)
    L - δ ≤ μ / √(n:ℝ) →
    L * √(n:ℝ) + (B+η)*q ≤ μ + z*√V + (η/4)*q →
    c*L + (c*(η/4))/q ≤ ⟪g,multiWardenShift u x⟫_ℝ := by
  intro m μ V q hlo hhi
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hq : 0 < q := by unfold q; positivity
  have hsq : √(√(n:ℝ)) = q := by
    unfold q
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hp.le]
    norm_num
  have hqq : q^2 = √(n:ℝ) := by rw [← hsq,Real.sq_sqrt (sqrt_nonneg _)]
  let b := (√(n:ℝ))⁻¹ • m
  have hb (i) : 0 ≤ b i := mul_nonneg (by positivity : 0 ≤ (√(n:ℝ))⁻¹)
    (Nat.cast_nonneg (multiActiveType x i).val)
  have hm : mix u b = multiWardenShift u x := map_smul (mix u) _ _
  have hd : objective d b = μ/√(n:ℝ) := by
    unfold b
    rw [map_smul,smul_eq_mul,div_eq_inv_mul]
    rfl
  have hv : objective v b = V/√(n:ℝ) := by
    unfold b
    rw [map_smul,smul_eq_mul,div_eq_inv_mul]
    rfl
  have h := hstable b hb (by rwa [hd]) (by rwa [hm])
  rw [hv,Real.sqrt_div' _ (sqrt_nonneg _),hsq,← mul_div_assoc,div_le_iff₀ hq] at h
  have hμ : L + (η/4)/q ≤ μ/√(n:ℝ) := by
    rw [le_div_iff₀ (sqrt_pos.mpr hp),add_mul,show η/4/q * √(n:ℝ) = η/4*q by
      rw [← hqq]
      field_simp]
    linarith only [hhi,h]
  have h' := hsup b hb
  rw [hm,hd] at h'
  rw [mul_div_assoc,← mul_add]
  exact (mul_le_mul_of_nonneg_left hμ hc.le).trans h'

theorem multiProjection_surplus (P : Option I → ProbDist Y)
    (hQ : ∀ y, 0 < (P none).pmf y) {ε : ℝ} (he : 0 < ε) (he' : ε < 1)
    {C : ℝ} (hc : 0 < C) (hBE : PetrovIndependentRows.{u} C)
    (u : I → E) (g : E) (hg : ‖g‖ = 1) {c L B η : ℝ} (hpos : 0 < c) (hL : 0 ≤ L)
    (hη : 0 < η)
    (hgeom : ProjectionGeometry u (fun i => trueRowMean (P none) (P (some i))))
    (hsup : ∀ b : I → ℝ, (∀ i, 0 ≤ b i) →
      c * objective (fun i => trueRowMean (P none) (P (some i))) b ≤ ⟪g,mix u b⟫_ℝ)
    (hB : ∀ b ∈ compositionFace u (fun i => trueRowMean (P none) (P (some i))) c g (c*L),
      gaussQinv (1-ε) * √(objective (fun i => trueRowVar (P none) (P (some i))) b) ≤ B) :
    ∃ A δ : ℝ, 0 ≤ A ∧ 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (M K : ℕ) (enc : Fin K → Fin M → Fin n → Option I) (dec : Fin K → (Fin n → Y) → Fin M),
      (∀ k j, (∑ y, if dec k y ≠ j then (trueWordLaw (P ∘ enc k j)).pmf y else 0) ≤ ε) →
      L * √(n:ℝ) + (B+η) * (n:ℝ)^(1/4:ℝ) ≤ log M →
      ∀ k : Fin K, ∀ j ∈ multiRetained (enc k),
        let y := multiWardenShift u (enc k j)
        c*L - A/(n:ℝ)^(1/4:ℝ) ≤ ⟪g,y⟫_ℝ ∧ (‖y - (c*L) • g‖ < δ →
          c*L + (c*(η/4))/(n:ℝ)^(1/4:ℝ) ≤ ⟪g,y⟫_ℝ) := by
  let d := fun i => trueRowMean (P none) (P (some i))
  let v := fun i => trueRowVar (P none) (P (some i))
  obtain ⟨δ,hδ,hstable⟩ := multiFace_stable hgeom hpos hg hsup v (gaussQinv (1-ε)) hB
    (half_pos hη)
  rw [mul_div_cancel_left₀ _ hpos.ne'] at hstable
  obtain ⟨A,hA,ha⟩ := multiRetained_longitudinal P hQ he he' hc hBE u g hpos hL (B+η) hsup
  obtain ⟨R,hr⟩ := multiRetained_log P hQ he he' hc hBE
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp tendsto_natCast_atTop_atTop
  have hsmall := (tendsto_const_nhds (x := A)).div_atTop ht
  have herr' := projection_log_error R ((Fintype.card I:ℝ)+3) (by positivity)
    (show 0 < η/4 by positivity)
  refine ⟨c*A,δ,mul_nonneg hpos.le hA,hδ,?_⟩
  filter_upwards [ha,herr',hsmall.eventually (gt_mem_nhds hδ),eventually_gt_atTop (0:ℕ)]
    with n hn hlog hsm hnp
  intro M K enc dec herr hM k j hj y
  have h := hn M K enc dec herr hM k j hj
  refine ⟨h.2,fun hy => ?_⟩
  refine projection_pointwise u d v g hpos hsup hstable hnp (enc k j) hy
    ((sub_le_sub_left (le_of_lt hsm) L).trans h.1) ?_
  let m := fun i => ((multiActiveType (enc k j) i).val:ℝ)
  let μ := ∑ i, m i * d i
  let V := ∑ i, m i * v i
  have h' : log M ≤ μ + gaussQinv (1-ε)*√V + R +
      ((Fintype.card I:ℝ)+3)*log ((n:ℝ)+2) := (hr n M K enc dec herr k).2 j hj
  change _ ≤ μ + gaussQinv (1-ε)*√V + _
  linarith only [hM,h',hlog]

end

open Lean in
run_cmd do
  for decl in [``projection_log_error, ``projection_pointwise, ``multiProjection_surplus] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
