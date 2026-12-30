import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.ExactOrbitAndGaussianBarriers
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Exchangeable spherical laws

Use a largest histogram class and its measurable orbit tube. Losing the square
of its mass instead of the collision mass costs only a sublinear logarithm.
This avoids disintegrating a general exchangeable law over its orbits.
-/
namespace InfoTheory.PaperProofs.SphericalCodeEntropyBarriers
open Filter MeasureTheory MeasureTheory.Measure Real Set
open scoped ENNReal InnerProductSpace Topology
noncomputable section
variable {n : ℕ}

def permuteCoords (ρ₀ : Equiv.Perm (Fin n)) (x : Euc n) : Euc n :=
  WithLp.toLp 2 (fun i => x (ρ₀ i))

private theorem perm_meas (ρ₀ : Equiv.Perm (Fin n)) : Measurable (permuteCoords ρ₀) := by
  unfold permuteCoords
  fun_prop

private theorem perm_iso (ρ₀ : Equiv.Perm (Fin n)) (x y : Euc n) :
    ‖permuteCoords ρ₀ x - permuteCoords ρ₀ y‖ = ‖x - y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact Equiv.sum_comp ρ₀ (fun i => ‖x i - y i‖ ^ 2)

private theorem perm_unit (ρ₀ : Equiv.Perm (Fin n)) {x : Euc n} (hx : ‖x‖ = 1) :
    ‖permuteCoords ρ₀ x‖ = 1 := by
  simpa [show permuteCoords ρ₀ (0 : Euc n) = 0 by rfl, hx] using perm_iso ρ₀ x 0

private def hist {k : ℕ} (f : Fin n → Fin k) (b : Fin k) : Fin (n+1) :=
  ⟨Fintype.card {i // f i = b}, Nat.lt_succ_of_le (by
    simpa using Fintype.card_le_of_injective (Subtype.val : {i // f i = b} → Fin n)
      Subtype.val_injective)⟩

private theorem hist_perm {k : ℕ} (f g : Fin n → Fin k) (h : hist f = hist g) :
    ∃ ρ₀ : Equiv.Perm (Fin n), ∀ i, g (ρ₀ i) = f i := by
  let e (b : Fin k) : {i // f i = b} ≃ {i // g i = b} :=
    Fintype.equivOfCardEq (congrArg Fin.val (congrFun h b))
  exact ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv g)),
    fun i => (e (f i) ⟨i,rfl⟩).property⟩

private def bins (n : ℕ) (h : ℝ) := ⌈2 * √(n : ℝ) / h⌉₊ + 1

private def label (n : ℕ) (h x : ℝ) : Fin (bins n h) :=
  ⟨min ⌊(x + 1) * √(n : ℝ) / h⌋₊ ⌈2 * √(n : ℝ) / h⌉₊,
    Nat.lt_succ_of_le (min_le_right _ _)⟩

private theorem label_close {h x y : ℝ} (hn : 0 < n) (hh : 0 < h)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (he : label n h x = label n h y) :
    ‖x - y‖ ≤ h / √(n : ℝ) := by
  have hpos : 0 < √(n : ℝ) := by positivity
  have b (z : ℝ) (hz : ‖z‖ ≤ 1) :
      ((label n h z).val : ℝ) ≤ (z+1) * √(n : ℝ) / h ∧
      (z+1) * √(n : ℝ) / h < (label n h z).val + (1 : ℝ) := by
    rw [Real.norm_eq_abs, abs_le] at hz
    have hz0 : 0 ≤ z+1 := by linarith [hz.1]
    have hle : ⌊(z+1) * √(n : ℝ) / h⌋₊ ≤ ⌈2 * √(n : ℝ) / h⌉₊ := by
      apply Nat.cast_le (α := ℝ) |>.mp
      exact (Nat.floor_le (by positivity)).trans ((div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith : z+1 ≤ 2) hpos.le) hh.le).trans (Nat.le_ceil _))
    simp only [label, min_eq_left hle]
    exact ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  have a := b x hx
  rw [he] at a
  have c := b y hy
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · rw [neg_le, le_div_iff₀ hpos]
    have h' : ((y + 1) * √(n : ℝ) - (x + 1) * √(n : ℝ)) / h < 1 := by
      rw [sub_div]; linarith [a.1,c.2]
    linarith [(div_lt_iff₀ hh).mp h']
  · rw [le_div_iff₀ hpos]
    have h' : ((x + 1) * √(n : ℝ) - (y + 1) * √(n : ℝ)) / h < 1 := by
      rw [sub_div]; linarith [a.2,c.1]
    linarith [(div_lt_iff₀ hh).mp h']

private def tube (a : Euc n) (h : ℝ) : Set (Euc n) :=
  {x | ‖x‖ = 1 ∧ ∃ ρ₀, ‖x - permuteCoords ρ₀ a‖ ≤ h}

private theorem tube_meas (a : Euc n) (h : ℝ) : MeasurableSet (tube a h) := by
  simp only [tube, ofPred_and, ofPred_exists]
  exact (measurableSet_eq_fun measurable_norm measurable_const).inter
    (MeasurableSet.iUnion fun _ => measurableSet_le (by fun_prop) measurable_const)

private theorem heavy_tube {h : ℝ} (hn : 0 < n) (hh : 0 < h)
    (P : Measure (Euc n)) [IsProbabilityMeasure P] (hu : ∀ᵐ x ∂P, ‖x‖ = 1) :
    ∃ a : Euc n, ‖a‖ = 1 ∧ 1 ≤ ((n : ℝ)+1) ^ bins n h * P.real (tube a h) := by
  classical
  let tags (x : Euc n) := fun i => label n h (x i)
  let I := Fin (bins n h) → Fin (n+1)
  let A (b : I) := {x : Euc n | ‖x‖ = 1 ∧ hist (tags x) = b}
  have hfull : P (⋃ b, A b) = 1 := by
    refine (measure_congr (t := Set.univ) ?_).trans measure_univ
    filter_upwards [hu] with x hx
    exact ⟨fun _ => trivial, fun _ => mem_iUnion.mpr ⟨hist (tags x),hx,rfl⟩⟩
  obtain ⟨b,_,hb⟩ := Finset.exists_max_image Finset.univ (fun b => P.real (A b))
    (Finset.univ_nonempty)
  have hmass : 1 ≤ ((n : ℝ)+1) ^ bins n h * P.real (A b) := by
    have hle := (measureReal_iUnion_fintype_le (μ := P) A).trans
      (Finset.sum_le_sum hb)
    simpa [measureReal_def,hfull,I,Fintype.card_fun] using hle
  obtain ⟨a,ha,hab⟩ : ∃ a, ‖a‖ = 1 ∧ hist (tags a) = b := by
    by_contra hbad
    have he : A b = ∅ := Set.eq_empty_of_forall_notMem fun x hx => hbad ⟨x,hx⟩
    norm_num [he] at hmass
  refine ⟨a,ha,hmass.trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by positivity))⟩
  rintro x ⟨hx,hxb⟩
  obtain ⟨ρ₀,hρ₀⟩ := hist_perm (tags x) (tags a) (hxb.trans hab.symm)
  refine ⟨hx,ρ₀,?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) hh.le).mp
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _ : Fin n, (h / √(n : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (label_close hn hh ((PiLp.norm_apply_le x i).trans hx.le)
        ((PiLp.norm_apply_le a (ρ₀ i)).trans ha.le) (hρ₀ i).symm) _
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,div_pow,
        Real.sq_sqrt (Nat.cast_nonneg n)]
      field_simp

private theorem permOrbit_reindex (a : Euc n) (ρ₀ : Equiv.Perm (Fin n)) :
    permOrbitLaw (permuteCoords ρ₀ a) = permOrbitLaw a := by
  let : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  let e := Equiv.mulLeft ρ₀
  let U := unifFinProb (Equiv.Perm (Fin n))
  have hu : U.map e = U := by
    apply Measure.ext_of_singleton
    intro i
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
      show e ⁻¹' {i} = {e.symm i} by ext x; exact e.eq_symm_apply.symm]
    simp [U,unifFinProb,smul_apply]
  change U.map ((fun ρ => permuteCoords ρ a) ∘ e) = U.map _
  rw [← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),hu]
  rfl

private theorem tube_comparison {s h : ℝ} (a : Euc n) (ha : ‖a‖ = 1)
    (P : Measure (Euc n)) [IsProbabilityMeasure P] (hi : ∀ ρ₀, P.map (permuteCoords ρ₀) = P) :
    (P (tube a h)) ^ 2 *
      ((permOrbitLaw a).prod (permOrbitLaw a) (conflict (s+2*h))) ≤ P.prod P (conflict s) := by
  let : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  let U := unifFinProb (Equiv.Perm (Fin n))
  have : IsProbabilityMeasure U := isProbabilityMeasure_unifFinProb _
  let V := U.prod U
  let Q := P.prod P
  let F := fun (z : (Euc n × Euc n) × (Equiv.Perm (Fin n) × Equiv.Perm (Fin n))) =>
    (permuteCoords z.2.1 z.1.1,permuteCoords z.2.2 z.1.2)
  have hm : Measurable F := measurable_from_prod_countable_left fun ρ₀ =>
    ((perm_meas ρ₀.1).comp measurable_fst).prodMk ((perm_meas ρ₀.2).comp measurable_snd)
  have hc (t : ℝ) : MeasurableSet (conflict (E := Euc n) t) :=
    measurableSet_lt measurable_const (by fun_prop)
  let A := F ⁻¹' conflict s
  have hA : MeasurableSet A := hm (hc s)
  have heq : Q.prod V A = Q (conflict s) := by
    rw [Measure.prod_apply_symm hA]
    have h (ρ₀ : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
        Q ((fun z => (z,ρ₀)) ⁻¹' A) = Q (conflict s) := by
      have e := Measure.map_prod_map P P (perm_meas ρ₀.1) (perm_meas ρ₀.2)
      rw [hi,hi] at e
      exact (Measure.map_apply (Measurable.prodMap (perm_meas ρ₀.1) (perm_meas ρ₀.2)) (hc s)).symm.trans
        (congrArg (fun μ : Measure _ => μ (conflict s)) e.symm)
    simp_rw [h]
    simp [V]
  let R := permOrbitLaw a
  let c := R.prod R (conflict (s+2*h))
  have hpoint (x y : Euc n) (hx : x ∈ tube a h) (hy : y ∈ tube a h) :
      c ≤ V (Prod.mk (x,y) ⁻¹' A) := by
    obtain ⟨hx,ρ₀,hρ₀⟩ := hx
    obtain ⟨hy,ρ,hρ⟩ := hy
    let b := permuteCoords ρ₀ a
    let d := permuteCoords ρ a
    have hb : U.map (fun τ => permuteCoords τ b) = R := permOrbit_reindex a ρ₀
    have hd : U.map (fun τ => permuteCoords τ d) = R := permOrbit_reindex a ρ
    have e := Measure.map_prod_map U U (measurable_of_countable (fun τ => permuteCoords τ b))
      (measurable_of_countable (fun τ => permuteCoords τ d))
    rw [hb,hd] at e
    unfold c
    rw [e,Measure.map_apply (measurable_of_countable _) (hc _)]
    apply measure_mono
    rintro ⟨τ,υ⟩ hz
    change s + 2*h < ⟪permuteCoords τ b, permuteCoords υ d⟫_ℝ at hz
    change s < ⟪permuteCoords τ x, permuteCoords υ y⟫_ℝ
    have h1 := (abs_le.mp (abs_real_inner_le_norm
      (permuteCoords τ x - permuteCoords τ b) (permuteCoords υ y))).1
    have h2 := (abs_le.mp (abs_real_inner_le_norm
      (permuteCoords τ b) (permuteCoords υ y - permuteCoords υ d))).1
    rw [inner_sub_left,perm_iso,perm_unit _ hy] at h1
    rw [inner_sub_right,perm_iso,perm_unit _ (perm_unit ρ₀ ha)] at h2
    change ‖x - b‖ ≤ h at hρ₀
    change ‖y - d‖ ≤ h at hρ
    linarith only [h1,h2,hz,hρ₀,hρ]
  change _ ≤ Q (conflict s)
  rw [← heq,Measure.prod_apply hA]
  have ht := (tube_meas a h).prod (tube_meas a h)
  calc
    _ = ∫⁻ z, (tube a h ×ˢ tube a h).indicator (fun _ => c) z ∂Q := by
      rw [lintegral_indicator_const ht,show Q = P.prod P from rfl,Measure.prod_prod,pow_two,mul_comm c]
    _ ≤ _ := by
      apply lintegral_mono
      intro z
      by_cases hz : z ∈ tube a h ×ˢ tube a h
      · rw [Set.indicator_of_mem hz]; exact hpoint _ _ hz.1 hz.2
      · rw [Set.indicator_of_notMem hz]; exact zero_le

private theorem bins_small {h η : ℝ} (hh : 0 < h) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, 2 * (bins n h : ℝ) * log ((n : ℝ)+1) / n ≤ η := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => log ((n : ℝ)+1) / √((n : ℝ)+1)) atTop (𝓝 0) := by
    simp_rw [Real.sqrt_eq_rpow]
    exact (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero.comp ht
  let C := 2 / h + 2
  have hc : 0 < C := by unfold C; positivity
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    hlim.eventually (eventually_lt_nhds (show 0 < η / (4*C) by positivity))] with n hn he
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  let u := √((n : ℝ)+1)
  have hu : 1 ≤ u := Real.one_le_sqrt.mpr (by linarith)
  have hu0 : 0 < u := by linarith
  have hb : (bins n h : ℝ) ≤ C*u := by
    unfold bins C
    rw [Nat.cast_add,Nat.cast_one]
    have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * √(n : ℝ) / h)
    have h2 : √(n : ℝ) ≤ u := Real.sqrt_le_sqrt (by linarith)
    rw [show 2 * √(n : ℝ) / h = (2 / h) * √(n : ℝ) by ring] at h1 ⊢
    rw [add_mul]
    linarith only [h1,hu,mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 / h)]
  have hlog : 0 ≤ log ((n : ℝ)+1) := Real.log_nonneg (by linarith)
  have h3 : 4*C * log ((n : ℝ)+1) ≤ η*u := by
    have h4 : log ((n : ℝ)+1) / u ≤ η / (4*C) := he.le
    linarith only [(div_le_div_iff₀ hu0 (by positivity : 0 < 4*C)).mp h4]
  rw [div_le_iff₀ hn0]
  have hu2 : u^2 = (n : ℝ)+1 := Real.sq_sqrt (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hb hlog,mul_le_mul_of_nonneg_right h3 hu0.le,
    mul_le_mul_of_nonneg_left (show u^2 ≤ 2 * n by linarith) hη.le]

private theorem exchangeable_finite {s h : ℝ} (hn : 0 < n) (hs : 0 < s)
    (hh : 0 < h) (hs1 : s+2*h < 1)
    (P : Measure (Euc n)) [IsProbabilityMeasure P] (hu : ∀ᵐ x ∂P, ‖x‖ = 1)
    (hi : ∀ ρ₀, P.map (permuteCoords ρ₀) = P) :
    ∃ a : Euc n, ‖a‖ = 1 ∧ conflictRate n s P ≤ conflictRate n (s+2*h) (permOrbitLaw a)
      + 2 * (bins n h : ℝ) * log ((n : ℝ)+1) / n := by
  obtain ⟨a,ha,hm⟩ := heavy_tube hn hh P hu
  let : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have : IsProbabilityMeasure (unifFinProb (Equiv.Perm (Fin n))) := isProbabilityMeasure_unifFinProb _
  have : IsProbabilityMeasure (permOrbitLaw a) := by
    unfold permOrbitLaw
    exact ⟨by rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ]; exact measure_univ⟩
  have hu' : ∀ᵐ x ∂(permOrbitLaw a), ‖x‖ = 1 := by
    unfold permOrbitLaw
    rw [ae_map_iff (measurable_of_countable _).aemeasurable (measurableSet_eq_fun measurable_norm measurable_const)]
    exact Eventually.of_forall fun ρ₀ => perm_unit ρ₀ ha
  have hp := conflict_pos_of_unit _ (by positivity : 0 ≤ s+2*h) hs1 hu'
  have hc := ENNReal.toReal_mono (measure_ne_top _ _) (tube_comparison (s := s) (h := h) a ha P hi)
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow] at hc
  have hm0 : 0 < (P (tube a h)).toReal := by
    by_contra! hz
    have h0 := le_antisymm hz ENNReal.toReal_nonneg
    norm_num [measureReal_def,h0] at hm
  have h1 := Real.log_le_log (mul_pos (pow_pos hm0 2) (ENNReal.toReal_pos hp.ne' (measure_ne_top _ _))) hc
  rw [Real.log_mul (by positivity) (ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)).ne',
    Real.log_pow] at h1
  have h2 := Real.log_le_log zero_lt_one hm
  rw [measureReal_def,Real.log_one,Real.log_mul (by positivity) hm0.ne',Real.log_pow] at h2
  refine ⟨a,ha,?_⟩
  unfold conflictRate
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  norm_num at h1
  linarith only [h1,h2]

theorem corollary_2_exchangeable_barrier {s : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (P : ∀ n, Measure (Euc n)) [∀ n, IsProbabilityMeasure (P n)]
    (hu : ∀ n, 2 ≤ n → ∀ᵐ x ∂(P n), ‖x‖ = 1)
    (hi : ∀ n, 2 ≤ n → ∀ ρ₀, (P n).map (permuteCoords ρ₀) = P n)
    (hT1 : Theorem1CitedInputs) :
    ∀ η > 0, ∀ᶠ n : ℕ in atTop, conflictRate n s (P n) ≤ gaussianRate s + η := by
  intro η hη
  have hcont : ContinuousAt (fun h : ℝ => gaussianRate (s+2*h)) 0 := by
    have h0 : 1-(s+2*(0 : ℝ))^2 ≠ 0 := by nlinarith
    unfold gaussianRate
    fun_prop (disch := assumption)
  have ht : ∀ᶠ h : ℝ in 𝓝[>] 0, gaussianRate (s+2*h) < gaussianRate s + η/3 := (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually
    (eventually_lt_nhds (show gaussianRate (s+2*0) < gaussianRate s + η/3 by
      rw [mul_zero,add_zero]; linarith))
  obtain ⟨h,h0,h1,hg⟩ := (show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h < (1-s)/2 ∧
      gaussianRate (s+2*h) < gaussianRate s + η/3 from
    (show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin).and (((eventually_lt_nhds (by linarith : (0 : ℝ) < (1-s)/2)).filter_mono
      nhdsWithin_le_nhds).and ht)).exists
  have hs' : s+2*h < 1 := by linarith
  filter_upwards [eventually_ge_atTop (2 : ℕ),bins_small h0 (by positivity : 0 < η/3),
    theorem_3a_unconditional_perm_orbit_barrier_from_l2 (by positivity) hs' hT1 (η/3)
      (by positivity)] with n hn hb hr
  obtain ⟨a,ha,he⟩ := exchangeable_finite (by omega) hs h0 hs' (P n) (hu n hn) (hi n hn)
  linarith only [he,hb,hr a ha,hg]

end
open Lean in
run_cmd do
  for name in #[``corollary_2_exchangeable_barrier] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.SphericalCodeEntropyBarriers
