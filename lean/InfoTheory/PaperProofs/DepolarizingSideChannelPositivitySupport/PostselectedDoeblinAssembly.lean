import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.KrausFlag

/-! The normalized recovery and replacement-postselection map in Theorem 5(3). -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open scoped Matrix BigOperators ComplexOrder MatrixOrder

variable {A B E : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E]

/-- Normalize the receiver, recovery, and postselection composition by the
weight of the replacement branch. -/
noncomputable def postselectedDoeblinMap (b : ℝ)
    (receiver : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (recovery : Matrix B B ℂ →ₗ[ℂ] Matrix E E ℂ)
    (postselect : Matrix E E ℂ →ₗ[ℂ] Matrix A A ℂ) :
    Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ :=
  ((b⁻¹ : ℝ) : ℂ) • (postselect.comp (recovery.comp receiver))

private lemma complexRealSmul {I : Type*} (c : ℝ) (X : Matrix I I ℂ) :
    (c : ℂ) • X = c • X := by
  ext i j
  simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]

private lemma postselectedDoeblinMap_apply_real (b : ℝ)
    (receiver : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (recovery : Matrix B B ℂ →ₗ[ℂ] Matrix E E ℂ)
    (postselect : Matrix E E ℂ →ₗ[ℂ] Matrix A A ℂ) (X : Matrix A A ℂ) :
    postselectedDoeblinMap b receiver recovery postselect X = b⁻¹ • postselect (recovery (receiver X)) :=
  complexRealSmul _ _

private lemma krausLinear_comp_product
    {I J D : Type*} [Fintype I] [Fintype J] [Fintype D] [DecidableEq D]
    (outer : I → Matrix D B ℂ) (inner : J → Matrix B A ℂ) :
    (krausLinear outer).comp (krausLinear inner) =
      krausLinear (fun z : I × J => outer z.1 * inner z.2) := by
  apply LinearMap.ext
  intro X
  simp only [LinearMap.comp_apply, krausLinear, LinearMap.coe_mk, AddHom.coe_mk,
    Fintype.sum_prod_type, Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul,
    Matrix.mul_assoc]

private lemma krausLinear_scale_root {I : Type*} [Fintype I]
    (K : I → Matrix A A ℂ) {c : ℝ} (hc : 0 ≤ c) :
    krausLinear (fun i => (Real.sqrt c : ℂ) • K i) = (c : ℂ) • krausLinear K := by
  apply LinearMap.ext
  intro X
  simp only [LinearMap.smul_apply, krausLinear, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Complex.star_def, Complex.conj_ofReal, smul_smul, ← Complex.ofReal_mul,
    Real.mul_self_sqrt hc]

/-- Compose Kraus families of arbitrary finite sizes, including the family obtained
by projecting a complementary channel onto its replacement branch. -/
theorem postselectedDoeblinMap_kraus_comp {I J K : Type*}
    [Fintype I] [Fintype J] [Fintype K] {b : ℝ} (hb : 0 < b)
    (Bop : I → Matrix B A ℂ) (Rop : J → Matrix E B ℂ) (Kop : K → Matrix A E ℂ) :
    ∃ ops : K × (J × I) → Matrix A A ℂ,
      postselectedDoeblinMap b (krausLinear Bop) (krausLinear Rop) (krausLinear Kop) =
        krausLinear ops := by
  refine ⟨fun z => (Real.sqrt b⁻¹ : ℂ) • (Kop z.1 * (Rop z.2.1 * Bop z.2.2)), ?_⟩
  rw [postselectedDoeblinMap, krausLinear_comp_product, krausLinear_comp_product,
    ← krausLinear_scale_root _ (inv_nonneg.mpr hb.le)]

/-- A Kraus family for the normalized map, retaining all three input families. -/
theorem postselectedDoeblinMap_kraus {b : ℝ} (hb : 0 < b)
    {receiver : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    {recovery : Matrix B B ℂ →ₗ[ℂ] Matrix E E ℂ}
    {postselect : Matrix E E ℂ →ₗ[ℂ] Matrix A A ℂ}
    (hreceiver : HasKrausForm receiver) (hrecovery : HasKrausForm recovery)
    (hpostselect : HasKrausForm postselect) :
    ∃ K : (E × A) × ((B × E) × (A × B)) → Matrix A A ℂ,
      postselectedDoeblinMap b receiver recovery postselect = krausLinear K := by
  obtain ⟨Bop, rfl⟩ := hreceiver
  obtain ⟨Rop, rfl⟩ := hrecovery
  obtain ⟨Kop, rfl⟩ := hpostselect
  exact postselectedDoeblinMap_kraus_comp hb Bop Rop Kop

private lemma hasKrausForm_pos {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {L : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ}
    (hL : HasKrausForm L) {X : Matrix I I ℂ} (hX : X.PosSemidef) : (L X).PosSemidef := by
  obtain ⟨K, rfl⟩ := hL
  exact krausLinear_posSemidef K hX

/-- The recovery fixed state and the receiver's replacement bounds give the
exact two-sided Doeblin sandwich after normalization by `b`. -/
theorem postselectedDoeblinMap_sandwich_of_positive_maps
    {b k : ℝ} (hb : 0 < b) (hbk : b ≤ k)
    {receiver : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    {recovery : Matrix B B ℂ →ₗ[ℂ] Matrix E E ℂ}
    {postselect : Matrix E E ℂ →ₗ[ℂ] Matrix A A ℂ}
    (hrecovery : ∀ {Y}, Y.PosSemidef → (recovery Y).PosSemidef)
    (hpostselect : ∀ {Y}, Y.PosSemidef → (postselect Y).PosSemidef)
    {σ : Matrix A A ℂ} (hσ : σ.PosSemidef) (hσtrace : σ.trace = 1)
    (τ : Matrix B B ℂ)
    (hlo : ∀ {X}, X.PosSemidef → (receiver X - (b * X.trace.re) • τ).PosSemidef)
    (hhi : ∀ {X}, X.PosSemidef → ((k * X.trace.re) • τ - receiver X).PosSemidef)
    (hfix : postselect (recovery (receiver σ)) = (b : ℂ) • σ) :
    let L := postselectedDoeblinMap b receiver recovery postselect
    let v := b / k
    (∀ X, postselect (recovery (receiver X)) = (b : ℂ) • L X) ∧ L σ = σ ∧
      0 < v ∧ v ≤ 1 ∧
      (∀ {X}, X.PosSemidef → (L X - (v * X.trace.re) • σ).PosSemidef) ∧
      (∀ {X}, X.PosSemidef → ((v⁻¹ * X.trace.re) • σ - L X).PosSemidef) := by
  intro L v
  let U := postselect (recovery τ)
  have hk : 0 < k := hb.trans_le hbk
  have hvinv : v⁻¹ = k / b := inv_div _ _
  have hv : 0 < v := div_pos hb hk
  have hv1 : v ≤ 1 := (div_le_one hk).2 hbk
  have happly (X : Matrix A A ℂ) : L X = b⁻¹ • postselect (recovery (receiver X)) :=
    postselectedDoeblinMap_apply_real b receiver recovery postselect X
  have hσfix : postselect (recovery (receiver σ)) = b • σ := by
    rw [hfix, complexRealSmul]
  have htrace : σ.trace.re = 1 := by rw [hσtrace, Complex.one_re]
  have hPostLo {X : Matrix A A ℂ} (hX : X.PosSemidef) :
      (postselect (recovery (receiver X)) - (b * X.trace.re) • U).PosSemidef := by
    simpa only [map_sub, LinearMap.map_smul_of_tower, U] using
      hpostselect (hrecovery (hlo hX))
  have hPostHi {X : Matrix A A ℂ} (hX : X.PosSemidef) :
      ((k * X.trace.re) • U - postselect (recovery (receiver X))).PosSemidef := by
    simpa only [map_sub, LinearMap.map_smul_of_tower, U] using
      hpostselect (hrecovery (hhi hX))
  have hUhi : (σ - U).PosSemidef := by
    have h := (hPostLo hσ).smul (inv_nonneg.mpr hb.le)
    simpa only [hσfix, htrace, mul_one, smul_sub, smul_smul, inv_mul_cancel₀ hb.ne',
      one_smul] using h
  have hUlo : (U - v • σ).PosSemidef := by
    have h := (hPostHi hσ).smul (inv_nonneg.mpr hk.le)
    simpa only [hσfix, htrace, mul_one, smul_sub, smul_smul, inv_mul_cancel₀ hk.ne',
      one_smul, mul_comm k⁻¹ b, ← div_eq_mul_inv, v] using h
  refine ⟨?_, ?_, hv, hv1, ?_, ?_⟩
  · intro X
    rw [complexRealSmul, happly, smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
  · rw [happly, hσfix, smul_smul, inv_mul_cancel₀ hb.ne', one_smul]
  · intro X hX
    have ht : 0 ≤ X.trace.re := (Complex.le_def.mp hX.trace_nonneg).1
    have h := (hPostLo hX).smul (inv_nonneg.mpr hb.le)
    have hcoeff : b⁻¹ * (b * X.trace.re) = X.trace.re := by
      rw [← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]
    rw [smul_sub, smul_smul, hcoeff, ← happly] at h
    have hu := hUlo.smul ht
    rw [smul_sub, smul_smul, mul_comm X.trace.re v] at hu
    convert h.add hu using 1
    abel
  · intro X hX
    have ht : 0 ≤ X.trace.re := (Complex.le_def.mp hX.trace_nonneg).1
    have h := (hPostHi hX).smul (inv_nonneg.mpr hb.le)
    have hcoeff : b⁻¹ * (k * X.trace.re) = v⁻¹ * X.trace.re := by
      rw [← mul_assoc, hvinv, div_eq_mul_inv, mul_comm b⁻¹ k]
    rw [smul_sub, smul_smul, hcoeff, ← happly] at h
    have hu := hUhi.smul (mul_nonneg (inv_nonneg.mpr hv.le) ht)
    rw [smul_sub] at hu
    convert hu.add h using 1
    abel

/-- The normalized Doeblin bounds for recovery and postselection given in Kraus form. -/
theorem postselectedDoeblinMap_sandwich
    {b k : ℝ} (hb : 0 < b) (hbk : b ≤ k)
    {receiver : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    {recovery : Matrix B B ℂ →ₗ[ℂ] Matrix E E ℂ}
    {postselect : Matrix E E ℂ →ₗ[ℂ] Matrix A A ℂ}
    (hrecovery : HasKrausForm recovery) (hpostselect : HasKrausForm postselect)
    {σ : Matrix A A ℂ} (hσ : σ.PosSemidef) (hσtrace : σ.trace = 1)
    (τ : Matrix B B ℂ)
    (hlo : ∀ {X}, X.PosSemidef → (receiver X - (b * X.trace.re) • τ).PosSemidef)
    (hhi : ∀ {X}, X.PosSemidef → ((k * X.trace.re) • τ - receiver X).PosSemidef)
    (hfix : postselect (recovery (receiver σ)) = (b : ℂ) • σ) :
    let L := postselectedDoeblinMap b receiver recovery postselect
    let v := b / k
    (∀ X, postselect (recovery (receiver X)) = (b : ℂ) • L X) ∧ L σ = σ ∧
      0 < v ∧ v ≤ 1 ∧
      (∀ {X}, X.PosSemidef → (L X - (v * X.trace.re) • σ).PosSemidef) ∧
      (∀ {X}, X.PosSemidef → ((v⁻¹ * X.trace.re) • σ - L X).PosSemidef) :=
  postselectedDoeblinMap_sandwich_of_positive_maps hb hbk
    (fun hY => hasKrausForm_pos hrecovery hY) (fun hY => hasKrausForm_pos hpostselect hY)
    hσ hσtrace τ hlo hhi hfix

run_cmd do
  for result in #[``postselectedDoeblinMap_kraus_comp, ``postselectedDoeblinMap_kraus,
      ``postselectedDoeblinMap_sandwich_of_positive_maps, ``postselectedDoeblinMap_sandwich] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
