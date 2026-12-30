import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.MinimaxMain

/-!
# Coordinatewise bounds for experiments

Upper bound: the minimax risk of a vector target is at most the sum of the scalar ones.
Lower bound: a product prior has Bayes risk at least the sum of scalar Bayes risks computed
with all other coordinates disclosed.
-/

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set Filter Topology

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {Ω Ω' Θ Θ' ι κ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι] [Fintype κ]

lemma mmx_comp_le {P : Θ → Measure Ω} {H : Θ → ι → ℝ} (σ : Θ' → Θ) :
    mmx (fun t => P (σ t)) (fun t => H (σ t)) ≤ mmx P H :=
  iInf_mono fun v => iSup_le fun t => le_iSup (fun θ => mRisk (P θ) (H θ) v.1) (σ t)

lemma mmx_comp_eq {P : Θ → Measure Ω} {H : Θ → ι → ℝ} {σ : Θ' → Θ} (hσ : Function.Surjective σ) :
    mmx (fun t => P (σ t)) (fun t => H (σ t)) = mmx P H := by
  refine le_antisymm (mmx_comp_le σ) (iInf_mono fun v => iSup_le fun θ => ?_)
  obtain ⟨t, rfl⟩ := hσ θ
  exact le_iSup (fun t => mRisk (P (σ t)) (H (σ t)) v.1) t

/-- Relabelling (or dropping) target coordinates along an injection. -/
lemma mmx_target_le {P : Θ → Measure Ω} {H : Θ → ι → ℝ} (hH : ∀ θ i, 0 ≤ H θ i) (e : κ → ι)
    (he : Function.Injective e) :
    mmx P (fun θ j => H θ (e j)) ≤ mmx P H := by
  classical
  refine le_iInf fun v => (mmx_le_risk (⟨fun x j => v.1 x (e j),
    measurable_pi_iff.mpr fun j => v.meas_i (e j), fun x j => v.pos x (e j)⟩ : Rule Ω κ)).trans
    (iSup_mono fun θ => lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_)
  unfold loss
  calc ∑ j, phi (H θ (e j)) (v.1 x (e j)) = ∑ i ∈ Finset.univ.map ⟨e, he⟩, phi (H θ i) (v.1 x i) := by
        rw [Finset.sum_map]; rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun i _ _ => phi_nonneg (hH θ i) (v.pos x i)

/-- Scalar rule as a `Unit`-indexed rule, coordinatewise combination. -/
theorem mmx_le_sum {P : Θ → Measure Ω} {H : Θ → ι → ℝ} (hH : ∀ θ i, 0 ≤ H θ i) :
    mmx P H ≤ ∑ i, mmx P (fun θ (_ : Unit) => H θ i) := by
  classical
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hlt => ?_
  have hfin : ∀ i, mmx P (fun θ (_ : Unit) => H θ i) ≠ ∞ := fun i =>
    ((ENNReal.sum_lt_top.mp hlt) i (Finset.mem_univ i)).ne
  have hε' : (0 : ℝ≥0∞) < ε / (Fintype.card ι + 1 : ℝ≥0) := by
    rw [← ENNReal.coe_div (by positivity)]
    exact ENNReal.coe_pos.mpr (by positivity)
  have hex : ∀ i, ∃ v : Rule Ω Unit, ⨆ θ, mRisk (P θ) (fun _ => H θ i) v.1 <
      mmx P (fun θ (_ : Unit) => H θ i) + ε / (Fintype.card ι + 1 : ℝ≥0) := fun i =>
    iInf_lt_iff.mp (ENNReal.lt_add_right (hfin i) hε'.ne')
  choose u hu using hex
  let v : Rule Ω ι := ⟨fun x i => (u i).1 x (), measurable_pi_iff.mpr fun i => (u i).meas_i (),
    fun x i => (u i).pos x ()⟩
  refine (mmx_le_risk v).trans (iSup_le fun θ => ?_)
  rw [mRisk_eq_sum (hH θ) v]
  calc ∑ i, ∫⁻ x, ENNReal.ofReal (phi (H θ i) (v.1 x i)) ∂(P θ)
      = ∑ i, mRisk (P θ) (fun _ : Unit => H θ i) (u i).1 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mRisk_eq_sum (fun _ => hH θ i) (u i)]
        simp [v]
    _ ≤ ∑ i, (mmx P (fun θ (_ : Unit) => H θ i) + ε / (Fintype.card ι + 1 : ℝ≥0)) :=
        Finset.sum_le_sum fun i _ =>
          (le_iSup (fun θ => mRisk (P θ) (fun _ : Unit => H θ i) (u i).1) θ).trans (hu i).le
    _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        gcongr
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.coe_div (by positivity),
          ← ENNReal.coe_natCast, ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
        push_cast
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [ε.coe_nonneg]

/-- Resampling one coordinate does not change a product average. -/
lemma sum_prod_resample [DecidableEq ι] {N : ι → Type*} [∀ i, Fintype (N i)]
    (w : ∀ i, N i → ℝ≥0) (hw : ∀ i, ∑ j, w i j = 1) (i : ι) (f : (∀ i, N i) → ℝ≥0∞) :
    ∑ J : ∀ i, N i, ((∏ l, w l (J l) : ℝ≥0) : ℝ≥0∞) * ∑ j, (w i j : ℝ≥0∞) * f (Function.update J i j) =
      ∑ J : ∀ i, N i, ((∏ l, w l (J l) : ℝ≥0) : ℝ≥0∞) * f J := by
  classical
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product', Finset.univ_product_univ]
  let τ : (∀ i, N i) × N i → (∀ i, N i) × N i := fun p => (Function.update p.1 i p.2, p.1 i)
  have hτ : Function.Involutive τ := fun p => by simp [τ]
  rw [← Equiv.sum_comp (Function.Involutive.toPerm τ hτ)]
  simp only [Function.Involutive.coe_toPerm]
  have hterm : ∀ p : (∀ i, N i) × N i,
      ((∏ l, w l ((τ p).1 l) : ℝ≥0) : ℝ≥0∞) *
        ((w i (τ p).2 : ℝ≥0∞) * f (Function.update (τ p).1 i (τ p).2)) =
      ((∏ l, w l (p.1 l) : ℝ≥0) : ℝ≥0∞) * f p.1 * w i p.2 := by
    rintro ⟨J, j⟩
    have h1 : (∏ l, w l (Function.update J i j l)) * w i (J i) = (∏ l, w l (J l)) * w i j := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun l => w l (J l)) (Finset.mem_univ i)]
      have : ∏ x ∈ Finset.univ.erase i, w x (Function.update J i j x) =
          ∏ x ∈ Finset.univ.erase i, w x (J x) :=
        Finset.prod_congr rfl fun x hx => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
      rw [this, Function.update_self]; ring
    change ((∏ l, w l (Function.update J i j l) : ℝ≥0) : ℝ≥0∞) *
      ((w i (J i) : ℝ≥0∞) * f (Function.update (Function.update J i j) i (J i))) = _
    rw [← mul_assoc, ← ENNReal.coe_mul, h1, Function.update_idem, Function.update_eq_self,
      ENNReal.coe_mul]
    ring
  rw [Finset.sum_congr rfl fun p _ => hterm p, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun J _ => ?_
  dsimp only
  rw [← Finset.mul_sum, ← ENNReal.coe_finsetSum, hw i, ENNReal.coe_one, mul_one]

/-- **Product priors with disclosure.** -/
theorem sum_le_bayes_pi [DecidableEq ι] {N : ι → Type*} [∀ i, Fintype (N i)]
    (w : ∀ i, N i → ℝ≥0) (hw : ∀ i, ∑ j, w i j = 1) (h : ∀ i, N i → ℝ) (hh : ∀ i j, 0 ≤ h i j)
    (P : (∀ i, N i) → Measure Ω) (β : ι → ℝ≥0∞)
    (hβ : ∀ i J, β i ≤ bayes (fun j => P (Function.update J i j)) (fun j (_ : Unit) => h i j) (w i)) :
    ∑ i, β i ≤ bayes P (fun J i => h i (J i)) (fun J => ∏ i, w i (J i)) := by
  classical
  refine le_iInf fun v => ?_
  have hsum1 : ∑ J : ∀ i, N i, ((∏ l, w l (J l) : ℝ≥0) : ℝ≥0∞) = 1 := by
    rw [← ENNReal.coe_finsetSum, ← Fintype.prod_sum fun i j => w i j]
    simp [hw]
  let r : ι → (∀ i, N i) → ℝ≥0∞ := fun i J => ∫⁻ x, ENNReal.ofReal (phi (h i (J i)) (v.1 x i)) ∂(P J)
  have h1 : ∑ J, ((∏ l, w l (J l) : ℝ≥0) : ℝ≥0∞) * mRisk (P J) (fun i => h i (J i)) v.1 =
      ∑ i, ∑ J, ((∏ l, w l (J l) : ℝ≥0) : ℝ≥0∞) * r i J := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [mRisk_eq_sum (fun i => hh i (J i)) v, Finset.mul_sum]
  rw [h1]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← sum_prod_resample w hw i (r i)]
  calc β i = ∑ J : ∀ i, N i, ((∏ l, w l (J l) : ℝ≥0) : ℝ≥0∞) * β i := by
        rw [← Finset.sum_mul, hsum1, one_mul]
    _ ≤ _ := by
        refine Finset.sum_le_sum fun J _ => ?_
        gcongr
        let u : Rule Ω Unit := ⟨fun x _ => v.1 x i, measurable_pi_iff.mpr fun _ => v.meas_i i,
          fun x _ => v.pos x i⟩
        refine (hβ i J).trans ((bayes_le u).trans (le_of_eq ?_))
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mRisk_eq_sum (fun _ => hh i j) u]
        simp [r, u]

/-- Garbling inequality for Bayes risks. -/
theorem bayes_le_of_sim {W : Type*} [MeasurableSpace W] {J : Type*} [Fintype J] {ρ : Measure W}
    [IsProbabilityMeasure ρ] {T : Ω × W → Ω'} (hT : Measurable T) {P : J → Measure Ω}
    [∀ j, SFinite (P j)] {P' : J → Measure Ω'} {h : J → ι → ℝ} (hh : ∀ j i, 0 ≤ h j i)
    (w : J → ℝ≥0) (hP : ∀ j, P' j = ((P j).prod ρ).map T) : bayes P h w ≤ bayes P' h w := by
  refine le_iInf fun v' => ?_
  obtain ⟨v, hv⟩ := exists_rule_of_sim (ρ := ρ) hT v'
  refine (bayes_le v).trans (Finset.sum_le_sum fun j _ => ?_)
  gcongr
  rw [hP j]; exact hv (P j) (h j) (hh j)

theorem bayes_le_of_map {J : Type*} [Fintype J] {T : Ω → Ω'} (hT : Measurable T)
    {P : J → Measure Ω} {P' : J → Measure Ω'} {h : J → ι → ℝ} (w : J → ℝ≥0)
    (hP : ∀ j, P' j = (P j).map T) : bayes P h w ≤ bayes P' h w := by
  refine le_iInf fun v' => (bayes_le (v'.comp hT)).trans (Finset.sum_le_sum fun j _ => ?_)
  gcongr
  rw [hP j, mRisk_map hT]; rfl

lemma bayes_smul {J : Type*} [Fintype J] {P : J → Measure Ω} {h : J → ι → ℝ} {w : J → ℝ≥0}
    {c : ℝ} (hc : 0 < c) : ENNReal.ofReal c * bayes P h w ≤ bayes P (fun j i => c * h j i) w := by
  refine le_iInf fun v => ?_
  let u : Rule Ω ι := ⟨fun x i => c⁻¹ * v.1 x i,
    measurable_pi_iff.mpr fun i => (v.meas_i i).const_mul _,
    fun x i => mul_pos (inv_pos.mpr hc) (v.pos x i)⟩
  calc ENNReal.ofReal c * bayes P h w
      ≤ ENNReal.ofReal c * ∑ j, (w j : ℝ≥0∞) * mRisk (P j) (h j) u.1 := by
        gcongr; exact bayes_le u
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, mul_comm _ (w j : ℝ≥0∞), mul_assoc]
        congr 1
        unfold mRisk
        rw [← lintegral_const_mul _ (u.meas_loss _)]
        refine lintegral_congr fun x => ?_
        rw [← ENNReal.ofReal_mul hc.le]
        congr 1
        simp only [loss, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← phi_homog hc]; simp [u, hc.ne']

/-- Two parameters with a common law: the risk is at least the separation times `ln 2 / 2`. -/
lemma mmx_ge_of_same_law {P : Θ → Measure Ω} {H : Θ → ι → ℝ} (hH : ∀ θ i, 0 ≤ H θ i)
    {θ₀ θ₁ : Θ} [IsProbabilityMeasure (P θ₀)] (hP : P θ₀ = P θ₁) (i : ι) (h0 : H θ₀ i = 0)
    {L : ℝ} (hL : 0 ≤ L) (h1 : H θ₁ i = L) :
    ENNReal.ofReal (L * Real.log 2 / 2) ≤ mmx P H := by
  have key : ∀ v : ℝ, 0 < v → L * Real.log 2 ≤ phi 0 v + phi L v := by
    intro v hv
    rcases hL.eq_or_lt with rfl | hp
    · simp; linarith
    · have h := two_point_phi_ge (div_pos hv hp)
      have e0 : phi 0 v = L * phi 0 (v / L) := by
        rw [← phi_homog hp, mul_zero, mul_div_cancel₀ _ hp.ne']
      have e1 : phi L v = L * phi 1 (v / L) := by
        rw [← phi_homog hp, mul_one, mul_div_cancel₀ _ hp.ne']
      rw [e0, e1]; nlinarith
  refine le_iInf fun v => ?_
  have h2 : ENNReal.ofReal (L * Real.log 2) ≤ mRisk (P θ₀) (H θ₀) v.1 + mRisk (P θ₁) (H θ₁) v.1 := by
    rw [← hP]
    unfold mRisk
    rw [← lintegral_add_left (v.meas_loss _)]
    calc ENNReal.ofReal (L * Real.log 2) = ∫⁻ _, ENNReal.ofReal (L * Real.log 2) ∂(P θ₀) := by simp
      _ ≤ _ := lintegral_mono fun x => by
        rw [← ENNReal.ofReal_add (loss_nonneg (hH θ₀) (v.pos x)) (loss_nonneg (hH θ₁) (v.pos x))]
        refine ENNReal.ofReal_le_ofReal ((key _ (v.pos x i)).trans ?_)
        have a0 : phi (H θ₀ i) (v.1 x i) ≤ loss (H θ₀) (v.1 x) :=
          Finset.single_le_sum (f := fun i => phi (H θ₀ i) (v.1 x i))
            (fun i _ => phi_nonneg (hH θ₀ i) (v.pos x i)) (Finset.mem_univ i)
        have a1 : phi (H θ₁ i) (v.1 x i) ≤ loss (H θ₁) (v.1 x) :=
          Finset.single_le_sum (f := fun i => phi (H θ₁ i) (v.1 x i))
            (fun i _ => phi_nonneg (hH θ₁ i) (v.pos x i)) (Finset.mem_univ i)
        rw [h0] at a0; rw [h1] at a1; linarith
  set s := ⨆ θ, mRisk (P θ) (H θ) v.1
  have h3 : ENNReal.ofReal (L * Real.log 2) ≤ 2 * s := by
    rw [two_mul]
    exact h2.trans (add_le_add (le_iSup (fun θ => mRisk (P θ) (H θ) v.1) θ₀)
      (le_iSup (fun θ => mRisk (P θ) (H θ) v.1) θ₁))
  rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat]
  exact ENNReal.div_le_of_le_mul' h3

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
