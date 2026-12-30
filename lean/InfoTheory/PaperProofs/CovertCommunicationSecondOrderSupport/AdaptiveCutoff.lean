import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AdaptiveHistogram
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.FloorFunction
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.FiniteBerryEsseen

/-! Substep 2b: Typical output set `T`, tilted empirical distribution `Q̂_z`,
unit-interval Berry–Esseen bound via dropping distinctness, and adaptive-cutoff
mean shortfall and variance bounds. -/

open InfoTheory InfoTheory.Bridge Real Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Classical

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

variable {Z : Type*} [Fintype Z]

/-- Typical outputs whose empirical letter frequencies lie within `η₀` of `Q₀`. -/
def typicalOutputs (Q₀ : ProbDist Z) (η₀ : ℝ) (n : ℕ) : Finset (Fin n → Z) :=
  Finset.univ.filter fun z => ∀ a : Z, |(seqHist z a : ℝ) / (n : ℝ) - Q₀.pmf a| ≤ η₀

/-- Chebyshev tail bound for atypical outputs under any product law `P^n` with
`‖P - Q₀‖_∞ ≤ η₀ / 2`. -/
theorem typicalOutputs_compl_mass_le (Q₀ P : ProbDist Z) {η₀ : ℝ} (hη : 0 < η₀)
    (hP : ∀ a : Z, |P.pmf a - Q₀.pmf a| ≤ η₀ / 2) {n : ℕ} (hn : 0 < n) :
    eventMass (iidDist P n) (typicalOutputs Q₀ η₀ n)ᶜ ≤ (Fintype.card Z : ℝ) / ((n : ℝ) * η₀ ^ 2) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpoint (z : Fin n → Z) (hz : z ∈ (typicalOutputs Q₀ η₀ n)ᶜ) :
      (1 : ℝ) ≤ (4 / η₀ ^ 2) * ∑ a : Z, ((seqHist z a : ℝ) / (n : ℝ) - P.pmf a) ^ 2 := by
    rw [Finset.mem_compl, typicalOutputs, Finset.mem_filter] at hz
    push_neg at hz
    obtain ⟨a, ha⟩ := hz (Finset.mem_univ z)
    have hgt : η₀ / 2 < |(seqHist z a : ℝ) / (n : ℝ) - P.pmf a| := by
      have htri := abs_sub_le ((seqHist z a : ℝ) / (n : ℝ)) (P.pmf a) (Q₀.pmf a)
      linarith [hP a]
    have hsq : η₀ ^ 2 / 4 ≤ ((seqHist z a : ℝ) / (n : ℝ) - P.pmf a) ^ 2 := by
      have habs : (η₀ / 2) ^ 2 ≤ (|(seqHist z a : ℝ) / (n : ℝ) - P.pmf a|) ^ 2 :=
        pow_le_pow_left₀ (half_pos hη).le hgt.le 2
      rw [sq_abs] at habs
      linarith
    have hsingle : ((seqHist z a : ℝ) / (n : ℝ) - P.pmf a) ^ 2 ≤
        ∑ b : Z, ((seqHist z b : ℝ) / (n : ℝ) - P.pmf b) ^ 2 :=
      Finset.single_le_sum (f := fun b => ((seqHist z b : ℝ) / (n : ℝ) - P.pmf b) ^ 2)
        (fun b _ => sq_nonneg _) (Finset.mem_univ a)
    have hmul : 1 ≤ (4 / η₀ ^ 2) * (η₀ ^ 2 / 4) := by field_simp [hη.ne']; rfl
    exact hmul.trans (mul_le_mul_of_nonneg_left (hsq.trans hsingle) (by positivity))
  have hstep1 : eventMass (iidDist P n) (typicalOutputs Q₀ η₀ n)ᶜ ≤
      (4 / η₀ ^ 2) * ∑ a : Z,
        finiteMean (iidDist P n) (fun z => ((seqHist z a : ℝ) / (n : ℝ) - P.pmf a) ^ 2) := by
    unfold eventMass
    calc
      ∑ z ∈ (typicalOutputs Q₀ η₀ n)ᶜ, (iidDist P n).pmf z
          ≤ ∑ z ∈ (typicalOutputs Q₀ η₀ n)ᶜ, (iidDist P n).pmf z *
              ((4 / η₀ ^ 2) * ∑ a : Z, ((seqHist z a : ℝ) / (n : ℝ) - P.pmf a) ^ 2) := by
            refine Finset.sum_le_sum fun z hz => ?_
            exact le_mul_of_one_le_right (ProbDist.nonneg _ z) (hpoint z hz)
      _ ≤ ∑ z : Fin n → Z, (iidDist P n).pmf z *
              ((4 / η₀ ^ 2) * ∑ a : Z, ((seqHist z a : ℝ) / (n : ℝ) - P.pmf a) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ =>
              mul_nonneg (ProbDist.nonneg _ z) (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      _ = (4 / η₀ ^ 2) * ∑ a : Z,
            finiteMean (iidDist P n) (fun z => ((seqHist z a : ℝ) / (n : ℝ) - P.pmf a) ^ 2) := by
            unfold finiteMean
            simp_rw [← mul_assoc, mul_comm ((iidDist P n).pmf _) (4 / η₀ ^ 2), mul_assoc,
              ← Finset.mul_sum, Finset.mul_sum]
            rw [Finset.sum_comm]
  refine hstep1.trans ?_
  have hcoord (a : Z) :
      finiteMean (iidDist P n) (fun z => ((seqHist z a : ℝ) / (n : ℝ) - P.pmf a) ^ 2) ≤
        1 / (4 * (n : ℝ)) := by
    let ind (b : Z) : ℝ := if b = a then 1 else 0
    have hind_mean : finiteMean P ind = P.pmf a := by unfold finiteMean ind; simp
    have hind_var : finiteVariance P ind = P.pmf a * (1 - P.pmf a) := by
      unfold finiteVariance
      rw [hind_mean]
      unfold finiteMean
      have hsq (b : Z) : P.pmf b * (ind b - P.pmf a) ^ 2 =
          P.pmf b * ind b - 2 * P.pmf a * (P.pmf b * ind b) + (P.pmf a) ^ 2 * P.pmf b := by
        unfold ind; split_ifs <;> ring
      simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, P.sum_one]
      have hs : (∑ b, P.pmf b * ind b) = P.pmf a := hind_mean
      rw [hs]; ring
    have hseq_eq (z : Fin n → Z) : (seqHist z a : ℝ) = ∑ j : Fin n, ind (z j) := by
      unfold seqHist ind; simp [Finset.sum_boole]
    have hrewrite (z : Fin n → Z) :
        ((seqHist z a : ℝ) / (n : ℝ) - P.pmf a) ^ 2 =
          ((∑ j : Fin n, ind (z j)) - (n : ℝ) * P.pmf a) ^ 2 / (n : ℝ) ^ 2 := by
      rw [hseq_eq z]; field_simp [hn'.ne']
    simp_rw [hrewrite, finiteMean, ← mul_div_assoc, ← Finset.sum_div]
    have hmean_eq : (n : ℝ) * P.pmf a = finiteMean (iidDist P n) (fun z => ∑ j : Fin n, ind (z j)) := by
      rw [finiteMean_iid_sum, hind_mean]
    change finiteMean (iidDist P n) (fun z => ((∑ j : Fin n, ind (z j)) - (n : ℝ) * P.pmf a) ^ 2) /
      (n : ℝ) ^ 2 ≤ _
    rw [hmean_eq]
    change finiteVariance (iidDist P n) (fun z => ∑ j : Fin n, ind (z j)) / (n : ℝ) ^ 2 ≤ _
    rw [finiteVariance_iid_sum, hind_var]
    have h4 : P.pmf a * (1 - P.pmf a) ≤ 1 / 4 := by nlinarith [sq_nonneg (P.pmf a - 1 / 2)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hn']
  calc
    (4 / η₀ ^ 2) * ∑ a : Z,
        finiteMean (iidDist P n) (fun z => ((seqHist z a : ℝ) / (n : ℝ) - P.pmf a) ^ 2)
        ≤ (4 / η₀ ^ 2) * ∑ _ : Z, (1 / (4 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hcoord a) (by positivity)
    _ = (Fintype.card Z : ℝ) / ((n : ℝ) * η₀ ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp [hη.ne', hn'.ne']

/-- Empirical average of `Q₁(z_i)/Q₀(z_i)`. -/
def empAlphaMean (Q₀ Q₁ : ProbDist Z) {n : ℕ} (z : Fin n → Z) : ℝ :=
  (∑ i : Fin n, Q₁.pmf (z i) / Q₀.pmf (z i)) / (n : ℝ)

theorem empAlphaMean_eq_hist (Q₀ Q₁ : ProbDist Z) {n : ℕ} (z : Fin n → Z) :
    empAlphaMean Q₀ Q₁ z = ∑ a : Z, ((seqHist z a : ℝ) / (n : ℝ)) * (Q₁.pmf a / Q₀.pmf a) := by
  unfold empAlphaMean
  have hsum : (∑ i : Fin n, Q₁.pmf (z i) / Q₀.pmf (z i)) =
      ∑ a : Z, (seqHist z a : ℝ) * (Q₁.pmf a / Q₀.pmf a) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := z) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun a _ => ?_
    have : (∑ i ∈ Finset.univ.filter (fun i : Fin n => z i = a), Q₁.pmf (z i) / Q₀.pmf (z i)) =
        ∑ _ ∈ Finset.univ.filter (fun i : Fin n => z i = a), Q₁.pmf a / Q₀.pmf a :=
      Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    rw [this, Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [hsum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => by ring

/-- The tilted empirical distribution `Q̂_z(a) = (hist_z(a)/n) * (Q₁(a)/Q₀(a)) / ᾱ(z)` on `Z`. -/
def tiltedEmpirical (Q₀ Q₁ : ProbDist Z) {n : ℕ} (z : Fin n → Z)
    (hQ₀ : ∀ a, 0 < Q₀.pmf a) (hα : 0 < empAlphaMean Q₀ Q₁ z) : ProbDist Z where
  pmf a := ((seqHist z a : ℝ) / (n : ℝ)) * (Q₁.pmf a / Q₀.pmf a) / empAlphaMean Q₀ Q₁ z
  nonneg a := div_nonneg (mul_nonneg (by positivity) (div_nonneg (Q₁.nonneg a) (hQ₀ a).le)) hα.le
  sum_one := by
    rw [← Finset.sum_div, ← empAlphaMean_eq_hist, div_self hα.ne']

/-- Log-likelihood score on `Z`, zero outside `supp(Q₁)`. -/
def activeLogScore (Q₀ Q₁ : ProbDist Z) (a : Z) : ℝ :=
  if Q₁.pmf a = 0 then 0 else Real.log (Q₁.pmf a / Q₀.pmf a)

/-- Dropping-distinctness bound: for any predicate `P : ℝ → Prop` on `L_S(z)`,
`E_S[L_S(z) 1_{P(L_S(z))}] ≤ (n^w / (w! * choose n w)) * ᾱ(z)^w * P_{Q̂_z^w}(P(∏_r α(X_r)))`. -/
theorem shell_event_le_tilted (Q₀ Q₁ : ProbDist Z) (hQ₀ : ∀ a, 0 < Q₀.pmf a)
    {n w : ℕ} (hw : w ≤ n) (hn : 0 < n) (z : Fin n → Z)
    (hα : 0 < empAlphaMean Q₀ Q₁ z) (P : ℝ → Prop) :
    (∑ S : ShellWord n w, if P (wordLikelihood Q₀ Q₁ S z) then wordLikelihood Q₀ Q₁ S z else 0) /
      (n.choose w : ℝ) ≤
    ((n : ℝ) ^ w / ((w.factorial : ℝ) * (n.choose w : ℝ))) * (empAlphaMean Q₀ Q₁ z) ^ w *
      (∑ x : Fin w → Z, if P (activeWordLikelihood Q₀ Q₁ x)
        then (iidDist (tiltedEmpirical Q₀ Q₁ z hQ₀ hα) w).pmf x else 0) := by
  let r (i : Fin n) : ℝ := Q₁.pmf (z i) / Q₀.pmf (z i)
  have hr (i : Fin n) : 0 ≤ r i := div_nonneg (Q₁.nonneg _) (hQ₀ _).le
  have hfac_pos : (0 : ℝ) < (w.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos w)
  have hch_pos : (0 : ℝ) < (n.choose w : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hw)
  -- Step 1: `(w! : ℝ) * ∑ S, ... ≤ ∑ f : Fin w → Fin n, ...`
  have hinj_sum :
      (w.factorial : ℝ) *
        (∑ S : ShellWord n w, if P (wordLikelihood Q₀ Q₁ S z) then wordLikelihood Q₀ Q₁ S z else 0) ≤
      ∑ f : Fin w → Fin n, if P (∏ j : Fin w, r (f j)) then ∏ j : Fin w, r (f j) else 0 := by
    let Inj := Finset.univ.filter (fun f : Fin w → Fin n => Function.Injective f)
    have hsub :
        (∑ f ∈ Inj, if P (∏ j : Fin w, r (f j)) then ∏ j : Fin w, r (f j) else 0) ≤
        ∑ f : Fin w → Fin n, if P (∏ j : Fin w, r (f j)) then ∏ j : Fin w, r (f j) else 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun f _ _ => by
        split_ifs
        · exact Finset.prod_nonneg fun j _ => hr (f j)
        · exact le_rfl
    refine le_trans ?_ hsub
    -- Group injective `f` by its image `S = Finset.univ.image f ∈ powersetCard w univ`
    let phi : (Fin w → Fin n) → ShellWord n w := fun f =>
      if h : Function.Injective f then
        ⟨Finset.univ.image f, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
          rw [Finset.card_image_of_injective _ h, Finset.card_univ, Fintype.card_fin]⟩⟩
      else ⟨Finset.univ.filter (fun i : Fin n => i.val < w),
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
          have : (Finset.univ.filter (fun i : Fin n => i.val < w)).card = w := by
            have hb : (Finset.univ.filter (fun i : Fin n => i.val < w)) =
                (Finset.univ : Finset (Fin w)).map ⟨Fin.castLE hw, Fin.castLE_injective hw⟩ := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                Function.Embedding.coeFn_mk]
              constructor
              · intro hi; exact ⟨⟨i.val, hi⟩, rfl⟩
              · rintro ⟨j, rfl⟩; exact j.isLt
            rw [hb, Finset.card_map, Finset.card_univ, Fintype.card_fin]
          exact this⟩⟩
    rw [← Finset.sum_fiberwise_of_maps_to (s := Inj) (t := (Finset.univ : Finset (ShellWord n w)))
      (g := phi) (fun _ _ => Finset.mem_univ _)]
    rw [Finset.mul_sum]
    apply le_of_eq
    refine Finset.sum_congr rfl fun S _ => ?_
    have hfib_val (f : Fin w → Fin n) (hf : f ∈ Inj.filter fun f => phi f = S) :
        (if P (∏ j : Fin w, r (f j)) then ∏ j : Fin w, r (f j) else 0) =
        (if P (wordLikelihood Q₀ Q₁ S z) then wordLikelihood Q₀ Q₁ S z else 0) := by
      have hf1 := Finset.mem_filter.mp hf
      have hinj : Function.Injective f := (Finset.mem_filter.mp hf1.1).2
      have himg : Finset.univ.image f = S.val := by
        have hS := hf1.2
        simp only [phi, dif_pos hinj] at hS
        exact congrArg Subtype.val hS
      have hprod : (∏ j : Fin w, r (f j)) = wordLikelihood Q₀ Q₁ S z := by
        unfold wordLikelihood r
        rw [← himg, Finset.prod_image (fun a _ b _ h => hinj h)]
      rw [hprod]
    rw [Finset.sum_congr rfl hfib_val, Finset.sum_const, nsmul_eq_mul]
    congr 1
    -- Cardinality of the fiber is `w.factorial` (bijections `Fin w ≃ S.val`)
    have hcS : Fintype.card S.val = w := by
      rw [Fintype.card_coe]; exact (Finset.mem_powersetCard.mp S.property).2
    have hcard_eq : (Inj.filter fun f => phi f = S).card =
        Fintype.card (Fin w ≃ S.val) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun f hf => ?_) ?_ ?_ ?_
      · have hf1 := Finset.mem_filter.mp hf
        have hinj : Function.Injective f := (Finset.mem_filter.mp hf1.1).2
        have himg : Finset.univ.image f = S.val := by
          have hS := hf1.2; simp only [phi, dif_pos hinj] at hS; exact congrArg Subtype.val hS
        exact Equiv.ofBijective (fun j => ⟨f j, himg ▸ Finset.mem_image_of_mem f (Finset.mem_univ j)⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun a b h => hinj (congrArg Subtype.val h), by rw [Fintype.card_fin, hcS]⟩)
      · intro _ _; exact Finset.mem_univ _
      · intro f₁ hf₁ f₂ hf₂ heq
        funext j
        exact congrArg Subtype.val (Equiv.congr_fun heq j)
      · intro e _
        let f : Fin w → Fin n := fun j => (e j).val
        have hinj : Function.Injective f := fun a b h => e.injective (Subtype.ext h)
        have himg : Finset.univ.image f = S.val := by
          ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, f]
          constructor
          · rintro ⟨j, rfl⟩; exact (e j).property
          · intro hi; exact ⟨e.symm ⟨i, hi⟩, congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)⟩
        refine ⟨f, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj⟩, ?_⟩
          simp only [phi, dif_pos hinj]
          exact Subtype.ext himg
        · ext j; rfl
    rw [hcard_eq]
    have hfac_eq : Fintype.card (Fin w ≃ S.val) = w.factorial := by
      have e : (Fin w ≃ S.val) ≃ Equiv.Perm (Fin w) :=
        Equiv.equivCongr (Equiv.refl (Fin w)) (Fintype.equivFinOfCardEq hcS)
      rw [Fintype.card_congr e, Fintype.card_perm, Fintype.card_fin]
    exact_mod_cast hfac_eq.symm
  -- Step 2: Evaluate `∑ f : Fin w → Fin n, ...` by grouping along `x = z ∘ f`
  have hpush :
      (∑ f : Fin w → Fin n, if P (∏ j : Fin w, r (f j)) then ∏ j : Fin w, r (f j) else 0) =
      ((n : ℝ) * empAlphaMean Q₀ Q₁ z) ^ w *
        ∑ x : Fin w → Z, if P (activeWordLikelihood Q₀ Q₁ x)
          then (iidDist (tiltedEmpirical Q₀ Q₁ z hQ₀ hα) w).pmf x else 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun f : Fin w → Fin n => z ∘ f)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hconst (f : Fin w → Fin n) (hf : f ∈ Finset.univ.filter fun f => z ∘ f = x) :
        (if P (∏ j : Fin w, r (f j)) then ∏ j : Fin w, r (f j) else 0) =
        (if P (activeWordLikelihood Q₀ Q₁ x) then activeWordLikelihood Q₀ Q₁ x else 0) := by
      have hzf := (Finset.mem_filter.mp hf).2
      have hprod : (∏ j : Fin w, r (f j)) = activeWordLikelihood Q₀ Q₁ x := by
        unfold r activeWordLikelihood
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← congrFun hzf j]; rfl
      rw [hprod]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    -- Count `{f : Fin w → Fin n | z ∘ f = x}` = `∏ j : Fin w, seqHist z (x j)`
    have hcnt : (Finset.univ.filter fun f : Fin w → Fin n => z ∘ f = x).card =
        ∏ j : Fin w, seqHist z (x j) := by
      let Sx : Fin w → Finset (Fin n) := fun j => Finset.univ.filter fun i => z i = x j
      have heq : (Finset.univ.filter fun f : Fin w → Fin n => z ∘ f = x) = Fintype.piFinset Sx := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, Sx,
          funext_iff, Function.comp_apply]
      rw [heq, Fintype.card_piFinset]
      rfl
    rw [hcnt, Nat.cast_prod]
    split_ifs
    · unfold iidDist tiltedEmpirical activeWordLikelihood
      dsimp only
      have hpow : ((n : ℝ) * empAlphaMean Q₀ Q₁ z) ^ w =
          ∏ _ : Fin w, ((n : ℝ) * empAlphaMean Q₀ Q₁ z) := by simp
      rw [hpow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
      field_simp [hn0, hα.ne']
    · simp
  -- Combine Step 1 and Step 2
  rw [div_le_iff₀ hch_pos]
  have h1 : (∑ S : ShellWord n w, if P (wordLikelihood Q₀ Q₁ S z) then wordLikelihood Q₀ Q₁ S z else 0) ≤
      ((n : ℝ) * empAlphaMean Q₀ Q₁ z) ^ w / (w.factorial : ℝ) *
        (∑ x : Fin w → Z, if P (activeWordLikelihood Q₀ Q₁ x)
          then (iidDist (tiltedEmpirical Q₀ Q₁ z hQ₀ hα) w).pmf x else 0) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hfac_pos, mul_comm _ (w.factorial : ℝ)]
    exact hinj_sum.trans_eq hpush
  refine h1.trans_eq ?_
  rw [mul_pow]
  field_simp [hfac_pos.ne', hch_pos.ne']

set_option maxHeartbeats 800000 in
/-- Uniform unit-interval bound on the typical set `T(η₀)`:
for small enough `η₀ > 0`, every `z ∈ T(η₀)` and `u ∈ ℝ` satisfies
`E_S[L_S(z) 1_{exp u ≤ L_S(z) < exp(u+1)}] ≤ C * g_w(z) / √w`. -/
theorem typical_unit_interval_bound.{v} {Z : Type v} [Fintype Z]
    (Q₀ Q₁ : ProbDist Z) (hQ₀ : ∀ a, 0 < Q₀.pmf a)
    (hW : 0 < finiteVariance Q₁ (activeLogScore Q₀ Q₁)) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ η₀ > 0, ∃ C > 0, ∀ {n w : ℕ}, 0 < w → w ≤ n → (w : ℝ) ≤ C₀ * Real.sqrt n →
      2 * (w : ℝ) ≤ n →
      (hs : ∀ a, |referenceScore Q₀ (fun _ : Unit => Q₁) n (fun _ => w) a| ≤ 1 / 2) →
      ∀ z ∈ typicalOutputs Q₀ η₀ n, ∀ u : ℝ,
        let N := iidDist Q₀ n
        let G := iidDist (referenceMarginal Q₀ (fun _ : Unit => Q₁) hQ₀ n (fun _ => w) hs) n
        (∑ S : ShellWord n w,
          if Real.exp u ≤ wordLikelihood Q₀ Q₁ S z ∧ wordLikelihood Q₀ Q₁ S z < Real.exp (u + 1)
          then wordLikelihood Q₀ Q₁ S z else 0) / (n.choose w : ℝ) ≤
        C * (G.pmf z / N.pmf z) / Real.sqrt w := by
  let ℓ := activeLogScore Q₀ Q₁
  let V := finiteVariance Q₁ ℓ
  let Amax : ℝ := ∑ a : Z, Q₁.pmf a / Q₀.pmf a
  have hAmax : 1 ≤ Amax := by
    have h1 : (∑ a : Z, Q₁.pmf a) ≤ Amax := Finset.sum_le_sum fun a _ => by
      have hq1 : Q₀.pmf a ≤ 1 := by
        have := Finset.single_le_sum (fun b _ => Q₀.nonneg b) (Finset.mem_univ a)
        linarith [Q₀.sum_one]
      exact (le_div_iff₀ (hQ₀ a)).mpr (mul_le_of_le_one_right (Q₁.nonneg a) hq1)
    linarith [Q₁.sum_one]
  let M : ℝ := 1 + ∑ a : Z, |ℓ a|
  have hM : 1 ≤ M := by
    unfold M
    linarith [Finset.sum_nonneg (s := (Finset.univ : Finset Z)) fun a _ => abs_nonneg (ℓ a)]
  have hℓ_le (a : Z) : |ℓ a| ≤ M := by
    have h1 := Finset.single_le_sum (f := fun b => |ℓ b|) (fun b _ => abs_nonneg (ℓ b)) (Finset.mem_univ a)
    unfold M; linarith
  let Umax : ℝ := ∑ a : Z, |Q₁.pmf a / Q₀.pmf a - 1|
  have hUmax (a : Z) : |Q₁.pmf a / Q₀.pmf a - 1| ≤ Umax :=
    Finset.single_le_sum (f := fun b => |Q₁.pmf b / Q₀.pmf b - 1|) (fun b _ => abs_nonneg _) (Finset.mem_univ a)
  let δ₁ := min (1 / 2) (V / (6 * M ^ 2))
  have hδ₁ : 0 < δ₁ := by unfold δ₁; positivity
  let η₀ := δ₁ / (4 * Amax)
  have hη₀ : 0 < η₀ := by unfold η₀; positivity
  obtain ⟨Bbe, hBbe, hBE⟩ := petrov_berryEsseen_finite.{v}
  let Cbe := Real.sqrt (2 / V) + 16 * Bbe * M ^ 3 * (2 / V) ^ (3 / 2 : ℝ)
  have hCbe : 0 < Cbe := by unfold Cbe; positivity
  let C1 := Real.exp (2 * C₀ ^ 2 * (1 + Umax ^ 2))
  have hC1 : 0 < C1 := Real.exp_pos _
  refine ⟨η₀, hη₀, C1 * Cbe, mul_pos hC1 hCbe, ?_⟩
  intro n w hw hwn hwC hw2 hs z hz u N G
  have hn : 0 < n := lt_of_lt_of_le hw hwn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hw' : (0 : ℝ) < w := Nat.cast_pos.mpr hw
  have hz' : ∀ a : Z, |(seqHist z a : ℝ) / (n : ℝ) - Q₀.pmf a| ≤ η₀ := (Finset.mem_filter.mp hz).2
  -- Step 1: Bound `|empAlphaMean - 1| ≤ δ₁ / 4 ≤ 1 / 8`
  have halpha_diff : |empAlphaMean Q₀ Q₁ z - 1| ≤ δ₁ / 4 := by
    have h1 : (∑ a : Z, Q₀.pmf a * (Q₁.pmf a / Q₀.pmf a)) = 1 := by
      have : ∀ a : Z, Q₀.pmf a * (Q₁.pmf a / Q₀.pmf a) = Q₁.pmf a :=
        fun a => mul_div_cancel₀ _ (hQ₀ a).ne'
      simp_rw [this, Q₁.sum_one]
    rw [empAlphaMean_eq_hist, ← h1, ← Finset.sum_sub_distrib]
    calc
      |∑ a : Z, ((seqHist z a : ℝ) / (n : ℝ) * (Q₁.pmf a / Q₀.pmf a) -
          Q₀.pmf a * (Q₁.pmf a / Q₀.pmf a))|
          ≤ ∑ a : Z, |((seqHist z a : ℝ) / (n : ℝ) - Q₀.pmf a) * (Q₁.pmf a / Q₀.pmf a)| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
            rw [sub_mul]
      _ ≤ ∑ a : Z, η₀ * (Q₁.pmf a / Q₀.pmf a) := by
            refine Finset.sum_le_sum fun a _ => ?_
            rw [abs_mul, abs_of_nonneg (div_nonneg (Q₁.nonneg a) (hQ₀ a).le)]
            exact mul_le_mul_of_nonneg_right (hz' a) (div_nonneg (Q₁.nonneg a) (hQ₀ a).le)
      _ = η₀ * Amax := (Finset.mul_sum _ _ _).symm
      _ = δ₁ / 4 := by unfold η₀; field_simp [(show 0 < Amax by linarith).ne']
  have hα_lo : 1 / 2 ≤ empAlphaMean Q₀ Q₁ z := by
    have h1 := (abs_le.mp halpha_diff).1
    have h2 : δ₁ ≤ 1 / 2 := min_le_left _ _
    linarith
  have hα_pos : 0 < empAlphaMean Q₀ Q₁ z := by linarith
  -- Step 2: `L¹` distance between `tiltedEmpirical` and `Q₁` is at most `δ₁`
  let Qhat := tiltedEmpirical Q₀ Q₁ z hQ₀ hα_pos
  have hQhat_l1 : (∑ a : Z, |Qhat.pmf a - Q₁.pmf a|) ≤ δ₁ := by
    have hterm (a : Z) : |Qhat.pmf a - Q₁.pmf a| ≤
        2 * (η₀ * (Q₁.pmf a / Q₀.pmf a) + Q₁.pmf a * |empAlphaMean Q₀ Q₁ z - 1|) := by
      have heq : Qhat.pmf a - Q₁.pmf a =
          (((seqHist z a : ℝ) / (n : ℝ) - Q₀.pmf a) * (Q₁.pmf a / Q₀.pmf a) -
            Q₁.pmf a * (empAlphaMean Q₀ Q₁ z - 1)) / empAlphaMean Q₀ Q₁ z := by
        unfold Qhat tiltedEmpirical
        dsimp only
        field_simp [hα_pos.ne', (hQ₀ a).ne']
        ring
      rw [heq, abs_div, abs_of_pos hα_pos]
      have hnum : |((seqHist z a : ℝ) / (n : ℝ) - Q₀.pmf a) * (Q₁.pmf a / Q₀.pmf a) -
          Q₁.pmf a * (empAlphaMean Q₀ Q₁ z - 1)| ≤
          η₀ * (Q₁.pmf a / Q₀.pmf a) + Q₁.pmf a * |empAlphaMean Q₀ Q₁ z - 1| := by
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg (div_nonneg (Q₁.nonneg a) (hQ₀ a).le)]
          exact mul_le_mul_of_nonneg_right (hz' a) (div_nonneg (Q₁.nonneg a) (hQ₀ a).le)
        · rw [abs_mul, abs_of_nonneg (Q₁.nonneg a)]
      calc
        _ ≤ (η₀ * (Q₁.pmf a / Q₀.pmf a) + Q₁.pmf a * |empAlphaMean Q₀ Q₁ z - 1|) / (1 / 2) :=
          div_le_div₀ (add_nonneg (mul_nonneg hη₀.le (div_nonneg (Q₁.nonneg a) (hQ₀ a).le))
            (mul_nonneg (Q₁.nonneg a) (abs_nonneg _))) hnum (by norm_num) hα_lo
        _ = 2 * (η₀ * (Q₁.pmf a / Q₀.pmf a) + Q₁.pmf a * |empAlphaMean Q₀ Q₁ z - 1|) := by ring
    calc
      ∑ a : Z, |Qhat.pmf a - Q₁.pmf a|
          ≤ ∑ a : Z, 2 * (η₀ * (Q₁.pmf a / Q₀.pmf a) + Q₁.pmf a * |empAlphaMean Q₀ Q₁ z - 1|) :=
        Finset.sum_le_sum fun a _ => hterm a
      _ = 2 * (η₀ * Amax + |empAlphaMean Q₀ Q₁ z - 1|) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          Q₁.sum_one, one_mul]
      _ ≤ 2 * (δ₁ / 4 + δ₁ / 4) := by
        have hηA : η₀ * Amax = δ₁ / 4 := by unfold η₀; field_simp [(show 0 < Amax by linarith).ne']
        linarith [halpha_diff, hηA]
      _ = δ₁ := by ring
  -- Step 3: `finiteVariance Qhat ℓ ≥ V / 2` and `finiteThirdCentered Qhat ℓ ≤ 8 * M^3`
  have hmean_le (P : ProbDist Z) : |finiteMean P ℓ| ≤ M := by
    unfold finiteMean
    calc
      |∑ a : Z, P.pmf a * ℓ a| ≤ ∑ a : Z, |P.pmf a * ℓ a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Z, P.pmf a * M := Finset.sum_le_sum fun a _ => by
        rw [abs_mul, abs_of_nonneg (P.nonneg a)]
        exact mul_le_mul_of_nonneg_left (hℓ_le a) (P.nonneg a)
      _ = M := by rw [← Finset.sum_mul, P.sum_one, one_mul]
  have hvar_eq (P : ProbDist Z) :
      finiteVariance P ℓ = finiteMean P (fun a => (ℓ a) ^ 2) - (finiteMean P ℓ) ^ 2 := by
    unfold finiteVariance finiteMean
    have hsq (a : Z) : P.pmf a * (ℓ a - ∑ b, P.pmf b * ℓ b) ^ 2 =
        P.pmf a * (ℓ a) ^ 2 - 2 * (∑ b, P.pmf b * ℓ b) * (P.pmf a * ℓ a) +
          (∑ b, P.pmf b * ℓ b) ^ 2 * P.pmf a := by ring
    simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, P.sum_one]
    ring
  have hmean_diff : |finiteMean Qhat ℓ - finiteMean Q₁ ℓ| ≤ M * δ₁ := by
    unfold finiteMean
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ a : Z, (Qhat.pmf a * ℓ a - Q₁.pmf a * ℓ a)|
          ≤ ∑ a : Z, |(Qhat.pmf a - Q₁.pmf a) * ℓ a| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
            rw [sub_mul]
      _ ≤ ∑ a : Z, |Qhat.pmf a - Q₁.pmf a| * M := Finset.sum_le_sum fun a _ => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hℓ_le a) (abs_nonneg _)
      _ = (∑ a : Z, |Qhat.pmf a - Q₁.pmf a|) * M := (Finset.sum_mul _ _ _).symm
      _ ≤ δ₁ * M := mul_le_mul_of_nonneg_right hQhat_l1 (by linarith)
      _ = M * δ₁ := mul_comm _ _
  have hsq_diff : |finiteMean Qhat (fun a => (ℓ a) ^ 2) - finiteMean Q₁ (fun a => (ℓ a) ^ 2)| ≤ M ^ 2 * δ₁ := by
    unfold finiteMean
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ a : Z, (Qhat.pmf a * (ℓ a) ^ 2 - Q₁.pmf a * (ℓ a) ^ 2)|
          ≤ ∑ a : Z, |(Qhat.pmf a - Q₁.pmf a) * (ℓ a) ^ 2| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
            rw [sub_mul]
      _ ≤ ∑ a : Z, |Qhat.pmf a - Q₁.pmf a| * M ^ 2 := Finset.sum_le_sum fun a _ => by
            rw [abs_mul, abs_of_nonneg (sq_nonneg (ℓ a))]
            have h2 : (ℓ a) ^ 2 ≤ M ^ 2 := by
              rw [← sq_abs (ℓ a)]; exact pow_le_pow_left₀ (abs_nonneg _) (hℓ_le a) 2
            exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = (∑ a : Z, |Qhat.pmf a - Q₁.pmf a|) * M ^ 2 := (Finset.sum_mul _ _ _).symm
      _ ≤ δ₁ * M ^ 2 := mul_le_mul_of_nonneg_right hQhat_l1 (by positivity)
      _ = M ^ 2 * δ₁ := mul_comm _ _
  have hvar_lo : V / 2 ≤ finiteVariance Qhat ℓ := by
    have hdiff : |finiteVariance Qhat ℓ - V| ≤ 3 * M ^ 2 * δ₁ := by
      unfold V
      rw [hvar_eq Qhat, hvar_eq Q₁]
      have hre : (finiteMean Qhat (fun a => (ℓ a) ^ 2) - (finiteMean Qhat ℓ) ^ 2) -
          (finiteMean Q₁ (fun a => (ℓ a) ^ 2) - (finiteMean Q₁ ℓ) ^ 2) =
          (finiteMean Qhat (fun a => (ℓ a) ^ 2) - finiteMean Q₁ (fun a => (ℓ a) ^ 2)) -
          (finiteMean Qhat ℓ - finiteMean Q₁ ℓ) * (finiteMean Qhat ℓ + finiteMean Q₁ ℓ) := by ring
      rw [hre]
      have hsum_le : |finiteMean Qhat ℓ + finiteMean Q₁ ℓ| ≤ 2 * M :=
        (abs_add_le _ _).trans (by linarith [hmean_le Qhat, hmean_le Q₁])
      have hprod_le : |(finiteMean Qhat ℓ - finiteMean Q₁ ℓ) * (finiteMean Qhat ℓ + finiteMean Q₁ ℓ)| ≤
          2 * M ^ 2 * δ₁ := by
        rw [abs_mul]
        calc
          _ ≤ (M * δ₁) * (2 * M) := mul_le_mul hmean_diff hsum_le (abs_nonneg _) (by positivity)
          _ = 2 * M ^ 2 * δ₁ := by ring
      calc
        _ ≤ |finiteMean Qhat (fun a => (ℓ a) ^ 2) - finiteMean Q₁ (fun a => (ℓ a) ^ 2)| +
            |(finiteMean Qhat ℓ - finiteMean Q₁ ℓ) * (finiteMean Qhat ℓ + finiteMean Q₁ ℓ)| := abs_sub _ _
        _ ≤ M ^ 2 * δ₁ + 2 * M ^ 2 * δ₁ := add_le_add hsq_diff hprod_le
        _ = 3 * M ^ 2 * δ₁ := by ring
    have h3 : 3 * M ^ 2 * δ₁ ≤ V / 2 := by
      have hle : δ₁ ≤ V / (6 * M ^ 2) := min_le_right _ _
      have := mul_le_mul_of_nonneg_left hle (show 0 ≤ 3 * M ^ 2 by positivity)
      have heq : 3 * M ^ 2 * (V / (6 * M ^ 2)) = V / 2 := by field_simp [(show 0 < M by linarith).ne']; ring
      linarith
    linarith [(abs_le.mp hdiff).1]
  have hvar_pos : 0 < finiteVariance Qhat ℓ := lt_of_lt_of_le (half_pos hW) hvar_lo
  have hthird_le : finiteThirdCentered Qhat ℓ ≤ 8 * M ^ 3 := by
    unfold finiteThirdCentered finiteMean
    calc
      ∑ a : Z, Qhat.pmf a * |ℓ a - finiteMean Qhat ℓ| ^ 3
          ≤ ∑ a : Z, Qhat.pmf a * (2 * M) ^ 3 := Finset.sum_le_sum fun a _ => by
            apply mul_le_mul_of_nonneg_left _ (Qhat.nonneg a)
            have h1 : |ℓ a - finiteMean Qhat ℓ| ≤ 2 * M :=
              (abs_sub _ _).trans (by linarith [hℓ_le a, hmean_le Qhat])
            exact pow_le_pow_left₀ (abs_nonneg _) h1 3
      _ = (2 * M) ^ 3 := by rw [← Finset.sum_mul, Qhat.sum_one, one_mul]
      _ = 8 * M ^ 3 := by ring
  -- Step 4: Berry–Esseen unit-interval bound under `iidDist Qhat w`
  have hprob_le :
      (∑ x : Fin w → Z,
        if Real.exp u ≤ activeWordLikelihood Q₀ Q₁ x ∧ activeWordLikelihood Q₀ Q₁ x < Real.exp (u + 1)
        then (iidDist Qhat w).pmf x else 0) ≤ Cbe / Real.sqrt w := by
    let score (x : Fin w → Z) := ∑ j : Fin w, ℓ (x j)
    have himp (x : Fin w → Z)
        (hx : Real.exp u ≤ activeWordLikelihood Q₀ Q₁ x ∧ activeWordLikelihood Q₀ Q₁ x < Real.exp (u + 1)) :
        u ≤ score x ∧ score x < u + 1 := by
      have hpos : 0 < activeWordLikelihood Q₀ Q₁ x := (Real.exp_pos u).trans_le hx.1
      have hq1_pos (j : Fin w) : Q₁.pmf (x j) ≠ 0 := by
        intro h0
        have hzero : activeWordLikelihood Q₀ Q₁ x = 0 := by
          unfold activeWordLikelihood
          exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h0])
        linarith
      have hlog_eq : Real.log (activeWordLikelihood Q₀ Q₁ x) = score x := by
        unfold activeWordLikelihood score ℓ activeLogScore
        rw [Real.log_prod fun j _ => (div_pos (lt_of_le_of_ne (Q₁.nonneg _) (Ne.symm (hq1_pos j))) (hQ₀ _)).ne']
        refine Finset.sum_congr rfl fun j _ => by simp [hq1_pos j]
      rw [← hlog_eq]
      exact ⟨(Real.le_log_iff_exp_le hpos).mpr hx.1, (Real.log_lt_iff_lt_exp hpos).mpr hx.2⟩
    have hsub :
        (∑ x : Fin w → Z,
          if Real.exp u ≤ activeWordLikelihood Q₀ Q₁ x ∧ activeWordLikelihood Q₀ Q₁ x < Real.exp (u + 1)
          then (iidDist Qhat w).pmf x else 0) ≤
        scoreCDFLeft (iidDist Qhat w) score (u + 1) - scoreCDFLeft (iidDist Qhat w) score u := by
      unfold scoreCDFLeft
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hx : Real.exp u ≤ activeWordLikelihood Q₀ Q₁ x ∧ activeWordLikelihood Q₀ Q₁ x < Real.exp (u + 1)
      · obtain ⟨hlo, hhi⟩ := himp x hx
        rw [if_pos hx, if_pos hhi, if_neg (not_lt.mpr hlo), sub_zero]
      · rw [if_neg hx]
        by_cases h1 : score x < u
        · rw [if_pos (h1.trans (by linarith)), if_pos h1, sub_self]
        · rw [if_neg h1, sub_zero]
          split_ifs <;> [exact ProbDist.nonneg _ _; exact le_rfl]
    refine hsub.trans ?_
    let g (a : Z) := ℓ a - finiteMean Qhat ℓ
    have hg_mean : finiteMean Qhat g = 0 := by
      unfold finiteMean g
      have h1 : (∑ a : Z, Qhat.pmf a * (ℓ a - finiteMean Qhat ℓ)) =
          (∑ a : Z, Qhat.pmf a * ℓ a) - (∑ a : Z, Qhat.pmf a) * finiteMean Qhat ℓ := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [h1, Qhat.sum_one, one_mul]
      exact sub_self _
    let σ := Real.sqrt ((w : ℝ) * finiteVariance Qhat ℓ)
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (mul_pos hw' hvar_pos)
    have hσ_lo : Real.sqrt (V / 2) * Real.sqrt w ≤ σ := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hbe_at (b : ℝ) :
        |scoreCDFLeft (iidDist Qhat w) score b -
          stdNormalCDF ((b - (w : ℝ) * finiteMean Qhat ℓ) / σ)| ≤
        Bbe * ((w : ℝ) * finiteThirdCentered Qhat ℓ) / σ ^ 3 := by
      have h := hBE Qhat g hg_mean w hw hvar_pos ((b - (w : ℝ) * finiteMean Qhat ℓ) / σ)
      dsimp only at h
      have heq : scoreCDFLeft (iidDist Qhat w)
          (fun x => (∑ j, g (x j)) / Real.sqrt ((w : ℝ) * finiteMean Qhat fun a => g a ^ 2))
          ((b - (w : ℝ) * finiteMean Qhat ℓ) / σ) = scoreCDFLeft (iidDist Qhat w) score b := by
        unfold scoreCDFLeft
        refine Finset.sum_congr rfl fun x _ => ?_
        have hsum : (∑ j : Fin w, g (x j)) = score x - (w : ℝ) * finiteMean Qhat ℓ := by
          unfold g score; simp [Finset.sum_sub_distrib, nsmul_eq_mul]
        have hσ_eq : Real.sqrt ((w : ℝ) * finiteMean Qhat fun a => g a ^ 2) = σ := rfl
        dsimp only
        refine if_congr ?_ rfl rfl
        rw [hσ_eq, hsum, div_lt_div_iff_of_pos_right hσ_pos, sub_lt_sub_iff_right]
      have hσ_eq : Real.sqrt ((w : ℝ) * finiteMean Qhat fun a => g a ^ 2) = σ := rfl
      have h3_eq : finiteMean Qhat (fun a => |g a| ^ 3) = finiteThirdCentered Qhat ℓ := rfl
      rw [heq, hσ_eq, h3_eq] at h
      exact h
    have h1 := hbe_at (u + 1)
    have h2 := hbe_at u
    have hlip : |stdNormalCDF ((u + 1 - (w : ℝ) * finiteMean Qhat ℓ) / σ) -
        stdNormalCDF ((u - (w : ℝ) * finiteMean Qhat ℓ) / σ)| ≤ 1 / σ := by
      refine (stdNormalCDF_lip _ _).trans_eq ?_
      rw [show (u + 1 - (w : ℝ) * finiteMean Qhat ℓ) / σ -
        (u - (w : ℝ) * finiteMean Qhat ℓ) / σ = 1 / σ by ring, abs_of_pos (one_div_pos.mpr hσ_pos)]
    have hstep : scoreCDFLeft (iidDist Qhat w) score (u + 1) - scoreCDFLeft (iidDist Qhat w) score u ≤
        1 / σ + 2 * (Bbe * ((w : ℝ) * finiteThirdCentered Qhat ℓ) / σ ^ 3) := by
      linarith [(abs_le.mp h1).2, (abs_le.mp h2).1, (abs_le.mp hlip).2]
    refine hstep.trans ?_
    have hterm1 : 1 / σ ≤ Real.sqrt (2 / V) / Real.sqrt w := by
      rw [div_le_div_iff₀ hσ_pos (Real.sqrt_pos.mpr hw'), one_mul]
      have hVpos : 0 < V := hW
      have : Real.sqrt (2 / V) * Real.sqrt (V / 2) = 1 := by
        rw [← Real.sqrt_mul (by positivity), show (2 / V) * (V / 2) = 1 by field_simp [hVpos.ne'], Real.sqrt_one]
      have hmul := mul_le_mul_of_nonneg_left hσ_lo (Real.sqrt_nonneg (2 / V))
      rw [← mul_assoc, this, one_mul] at hmul
      exact hmul
    have hterm2 : 2 * (Bbe * ((w : ℝ) * finiteThirdCentered Qhat ℓ) / σ ^ 3) ≤
        16 * Bbe * M ^ 3 * (2 / V) ^ (3 / 2 : ℝ) / Real.sqrt w := by
      have hnum : 2 * (Bbe * ((w : ℝ) * finiteThirdCentered Qhat ℓ)) ≤ 16 * Bbe * M ^ 3 * (w : ℝ) := by
        have := mul_le_mul_of_nonneg_left hthird_le (show 0 ≤ 2 * Bbe * (w : ℝ) by positivity)
        linarith
      have hden : (Real.sqrt (V / 2) * Real.sqrt w) ^ 3 ≤ σ ^ 3 :=
        pow_le_pow_left₀ (by positivity) hσ_lo 3
      calc
        2 * (Bbe * ((w : ℝ) * finiteThirdCentered Qhat ℓ) / σ ^ 3)
            = (2 * (Bbe * ((w : ℝ) * finiteThirdCentered Qhat ℓ))) / σ ^ 3 := by ring
        _ ≤ (16 * Bbe * M ^ 3 * (w : ℝ)) / (Real.sqrt (V / 2) * Real.sqrt w) ^ 3 :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 16 * Bbe * M ^ 3 * (2 / V) ^ (3 / 2 : ℝ) / Real.sqrt w := by
          have hpow3 : (Real.sqrt (V / 2)) ^ 3 = (V / 2) ^ (3 / 2 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num
          have hinv3 : ((V / 2) ^ (3 / 2 : ℝ))⁻¹ = (2 / V) ^ (3 / 2 : ℝ) := by
            rw [← Real.inv_rpow (by positivity), inv_div]
          have hw3 : (Real.sqrt w) ^ 3 = (w : ℝ) * Real.sqrt w := by
            rw [pow_succ, Real.sq_sqrt hw'.le]
          rw [mul_pow, hpow3, hw3]
          field_simp [hw'.ne', (Real.sqrt_pos.mpr hw').ne', (Real.rpow_pos_of_pos (half_pos hW) _).ne']
          rw [← hinv3]
          field_simp [(Real.rpow_pos_of_pos (half_pos hW) _).ne']
    rw [add_div]
    exact add_le_add hterm1 hterm2
  -- Step 5: Bound `(n^w / (w! * choose n w)) * (empAlphaMean)^w ≤ C1 * (G.pmf z / N.pmf z)`
  have hpre : ((n : ℝ) ^ w / ((w.factorial : ℝ) * (n.choose w : ℝ))) * (empAlphaMean Q₀ Q₁ z) ^ w ≤
      C1 * (G.pmf z / N.pmf z) := by
    have hd : 0 < (n : ℝ) - w := by linarith
    have hfac : ((n : ℝ) - w) ^ w ≤ (w.factorial : ℝ) * (n.choose w : ℝ) := by
      rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose, ← Nat.cast_sub hwn]
      exact_mod_cast (Nat.pow_le_pow_left (show n - w ≤ n + 1 - w by omega) w).trans
        (Nat.pow_sub_le_descFactorial n w)
    have h1 : (n : ℝ) ^ w / ((w.factorial : ℝ) * (n.choose w : ℝ)) ≤ Real.exp (2 * (w : ℝ) ^ 2 / n) := by
      have hx : (n : ℝ) / ((n : ℝ) - w) ≤ Real.exp (2 * (w : ℝ) / n) := by
        refine le_trans ?_ (Real.add_one_le_exp _)
        rw [div_le_iff₀ hd, add_mul, div_mul_eq_mul_div, one_mul, ← sub_le_iff_le_add, le_div_iff₀ hn']
        nlinarith [mul_le_mul_of_nonneg_left hw2 (Nat.cast_nonneg w)]
      calc
        (n : ℝ) ^ w / ((w.factorial : ℝ) * (n.choose w : ℝ))
            ≤ (n : ℝ) ^ w / ((n : ℝ) - w) ^ w :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
        _ = ((n : ℝ) / ((n : ℝ) - w)) ^ w := (div_pow _ _ _).symm
        _ ≤ (Real.exp (2 * (w : ℝ) / n)) ^ w := pow_le_pow_left₀ (by positivity) hx w
        _ = Real.exp (2 * (w : ℝ) ^ 2 / n) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have h2 : (empAlphaMean Q₀ Q₁ z) ^ w ≤
        Real.exp (∑ i : Fin n, referenceScore Q₀ (fun _ : Unit => Q₁) n (fun _ => w) (z i)) := by
      have ha : empAlphaMean Q₀ Q₁ z ≤ Real.exp (empAlphaMean Q₀ Q₁ z - 1) := by
        simpa using Real.add_one_le_exp (empAlphaMean Q₀ Q₁ z - 1)
      calc
        (empAlphaMean Q₀ Q₁ z) ^ w ≤ (Real.exp (empAlphaMean Q₀ Q₁ z - 1)) ^ w :=
          pow_le_pow_left₀ hα_pos.le ha w
        _ = Real.exp (∑ i : Fin n, referenceScore Q₀ (fun _ : Unit => Q₁) n (fun _ => w) (z i)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          simp only [empAlphaMean, referenceScore, Fintype.sum_unique]
          rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          field_simp [hn'.ne']
    have h3 : (∑ i : Fin n, referenceScore Q₀ (fun _ : Unit => Q₁) n (fun _ => w) (z i)) ≤
        Real.log (G.pmf z / N.pmf z) + 2 * (w : ℝ) ^ 2 / n * Umax ^ 2 := by
      have hGlog : Real.log (G.pmf z / N.pmf z) =
          ∑ i : Fin n, Real.log (1 + referenceScore Q₀ (fun _ : Unit => Q₁) n (fun _ => w) (z i)) :=
        referenceLogLikelihood_eq Q₀ (fun _ : Unit => Q₁) hQ₀ n (fun _ => w) hs z
      have hpt (i : Fin n) :
          referenceScore Q₀ (fun _ : Unit => Q₁) n (fun _ => w) (z i) ≤
          Real.log (1 + referenceScore Q₀ (fun _ : Unit => Q₁) n (fun _ => w) (z i)) +
          2 * (referenceScore Q₀ (fun _ : Unit => Q₁) n (fun _ => w) (z i)) ^ 2 := by
        let x := referenceScore Q₀ (fun _ : Unit => Q₁) n (fun _ => w) (z i)
        have hx : |x| ≤ 1 / 2 := hs (z i)
        have hp : 0 < 1 + x := by linarith [(abs_le.mp hx).1]
        have hlog := Real.one_sub_inv_le_log_of_pos hp
        have hstep : x - 2 * x ^ 2 ≤ 1 - (1 + x)⁻¹ := by
          rw [le_sub_comm, inv_le_iff_one_le_mul₀ hp]
          nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 + 2 * x by linarith [(abs_le.mp hx).1])]
        linarith
      have hsq_sum : (∑ i : Fin n, (referenceScore Q₀ (fun _ : Unit => Q₁) n (fun _ => w) (z i)) ^ 2) ≤
          (w : ℝ) ^ 2 / n * Umax ^ 2 := by
        have hpt2 (i : Fin n) :
            (referenceScore Q₀ (fun _ : Unit => Q₁) n (fun _ => w) (z i)) ^ 2 ≤
            ((w : ℝ) / n) ^ 2 * Umax ^ 2 := by
          simp only [referenceScore, Fintype.sum_unique]
          rw [mul_div_right_comm, mul_pow, ← sq_abs (Q₁.pmf (z i) / Q₀.pmf (z i) - 1)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hUmax (z i)) 2) (sq_nonneg _)
        calc
          _ ≤ ∑ _ : Fin n, ((w : ℝ) / n) ^ 2 * Umax ^ 2 := Finset.sum_le_sum fun i _ => hpt2 i
          _ = (n : ℝ) * (((w : ℝ) / n) ^ 2 * Umax ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]
          _ = (w : ℝ) ^ 2 / n * Umax ^ 2 := by field_simp [hn'.ne']
      rw [hGlog]
      calc
        _ ≤ ∑ i : Fin n, (Real.log (1 + referenceScore Q₀ (fun _ : Unit => Q₁) n (fun _ => w) (z i)) +
            2 * (referenceScore Q₀ (fun _ : Unit => Q₁) n (fun _ => w) (z i)) ^ 2) :=
          Finset.sum_le_sum fun i _ => hpt i
        _ = (∑ i : Fin n, Real.log (1 + referenceScore Q₀ (fun _ : Unit => Q₁) n (fun _ => w) (z i))) +
            2 * ∑ i : Fin n, (referenceScore Q₀ (fun _ : Unit => Q₁) n (fun _ => w) (z i)) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ (∑ i : Fin n, Real.log (1 + referenceScore Q₀ (fun _ : Unit => Q₁) n (fun _ => w) (z i))) +
            2 * ((w : ℝ) ^ 2 / n * Umax ^ 2) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq_sum zero_le_two)
        _ = (∑ i : Fin n, Real.log (1 + referenceScore Q₀ (fun _ : Unit => Q₁) n (fun _ => w) (z i))) +
            2 * (w : ℝ) ^ 2 / n * Umax ^ 2 := by ring
    have hw2n : (w : ℝ) ^ 2 / n ≤ C₀ ^ 2 := by
      rw [div_le_iff₀ hn']
      have := pow_le_pow_left₀ hw'.le hwC 2
      rwa [mul_pow, Real.sq_sqrt hn'.le] at this
    have hNpos : 0 < N.pmf z := by
      dsimp only [N, iidDist]; exact Finset.prod_pos fun j _ => hQ₀ (z j)
    have hGpos : 0 < G.pmf z := by
      dsimp only [G, iidDist, referenceMarginal]
      exact Finset.prod_pos fun j _ => mul_pos (hQ₀ (z j)) (by linarith [(abs_le.mp (hs (z j))).1])
    calc
      ((n : ℝ) ^ w / ((w.factorial : ℝ) * (n.choose w : ℝ))) * (empAlphaMean Q₀ Q₁ z) ^ w
          ≤ Real.exp (2 * (w : ℝ) ^ 2 / n) *
            Real.exp (∑ i : Fin n, referenceScore Q₀ (fun _ : Unit => Q₁) n (fun _ => w) (z i)) :=
          mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
      _ = Real.exp (2 * (w : ℝ) ^ 2 / n +
            ∑ i : Fin n, referenceScore Q₀ (fun _ : Unit => Q₁) n (fun _ => w) (z i)) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp (2 * C₀ ^ 2 * (1 + Umax ^ 2) + Real.log (G.pmf z / N.pmf z)) := by
          apply Real.exp_le_exp.mpr
          have h4 : 2 * (w : ℝ) ^ 2 / n * (1 + Umax ^ 2) ≤ 2 * C₀ ^ 2 * (1 + Umax ^ 2) :=
            mul_le_mul_of_nonneg_right (by rw [mul_div_assoc]; linarith) (by positivity)
          linarith [h3, h4]
      _ = C1 * (G.pmf z / N.pmf z) := by
          rw [Real.exp_add, Real.exp_log (div_pos hGpos hNpos)]
  -- Combine `shell_event_le_tilted`, `hpre`, and `hprob_le`
  have hsh := shell_event_le_tilted Q₀ Q₁ hQ₀ hwn hn z hα_pos
    (fun t => Real.exp u ≤ t ∧ t < Real.exp (u + 1))
  have hsh' :
      (∑ S : ShellWord n w,
        if Real.exp u ≤ wordLikelihood Q₀ Q₁ S z ∧ wordLikelihood Q₀ Q₁ S z < Real.exp (u + 1)
        then wordLikelihood Q₀ Q₁ S z else 0) / (n.choose w : ℝ) ≤
      ((n : ℝ) ^ w / ((w.factorial : ℝ) * (n.choose w : ℝ))) * (empAlphaMean Q₀ Q₁ z) ^ w *
        ∑ x : Fin w → Z,
          if Real.exp u ≤ activeWordLikelihood Q₀ Q₁ x ∧ activeWordLikelihood Q₀ Q₁ x < Real.exp (u + 1)
          then (iidDist (tiltedEmpirical Q₀ Q₁ z hQ₀ hα_pos) w).pmf x else 0 := by
    convert hsh using 2 <;> exact Finset.sum_congr rfl fun _ _ => by congr 1
  refine hsh'.trans ?_
  calc
    _ ≤ (C1 * (G.pmf z / N.pmf z)) * (Cbe / Real.sqrt w) :=
      mul_le_mul hpre hprob_le
        (Finset.sum_nonneg fun x _ => by split_ifs <;> [exact ProbDist.nonneg _ _; exact le_rfl])
        (mul_nonneg hC1.le (div_nonneg (ProbDist.nonneg _ _) (ProbDist.nonneg _ _)))
    _ = (C1 * Cbe) * (G.pmf z / N.pmf z) / Real.sqrt w := by ring

/-- Adaptive-cutoff mean shortfall: for `T ≤ m₀` and `z ∈ T(η₀)`,
`0 ≤ l₀(z) - μ_T(z) ≤ C * g_w(z) * (1 + (m₀ - T)) / √w`. -/
theorem adaptive_shortfall_le (Q₀ Q₁ : ProbDist Z) (hQ₀ : ∀ a, 0 < Q₀.pmf a)
    {n w : ℕ} (hw : w ≤ n) {C g : ℝ} (hC : 0 ≤ C) (hg : 0 ≤ g) (z : Fin n → Z)
    (hunit : ∀ u : ℝ,
      (∑ S : ShellWord n w,
        if Real.exp u ≤ wordLikelihood Q₀ Q₁ S z ∧ wordLikelihood Q₀ Q₁ S z < Real.exp (u + 1)
        then wordLikelihood Q₀ Q₁ S z else 0) / (n.choose w : ℝ) ≤ C * g / Real.sqrt w)
    {T m₀ : ℝ} (hTm : T ≤ m₀) :
    0 ≤ fixedCutoffDensity Q₀ Q₁ w m₀ z - fixedCutoffDensity Q₀ Q₁ w T z ∧
    fixedCutoffDensity Q₀ Q₁ w m₀ z - fixedCutoffDensity Q₀ Q₁ w T z ≤
      C * g * (1 + (m₀ - T)) / Real.sqrt w := by
  have hch : (0 : ℝ) < (n.choose w : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hw)
  have hlik_nn (S : ShellWord n w) : 0 ≤ wordLikelihood Q₀ Q₁ S z :=
    Finset.prod_nonneg fun i _ => div_nonneg (Q₁.nonneg _) (hQ₀ _).le
  constructor
  · unfold fixedCutoffDensity
    rw [← sub_div, ← Finset.sum_sub_distrib]
    refine div_nonneg (Finset.sum_nonneg fun S _ => ?_) hch.le
    by_cases h1 : wordLikelihood Q₀ Q₁ S z ≤ Real.exp T
    · rw [if_pos (h1.trans (Real.exp_le_exp.mpr hTm)), if_pos h1, sub_self]
    · rw [if_neg h1, sub_zero]
      split_ifs <;> [exact hlik_nn S; exact le_rfl]
  · let K := ⌊m₀ - T⌋₊ + 1
    have hK_le : (K : ℝ) ≤ 1 + (m₀ - T) := by
      have : (⌊m₀ - T⌋₊ : ℝ) ≤ m₀ - T := Nat.floor_le (sub_nonneg.mpr hTm)
      push_cast [K]; linarith
    have hK_gt : m₀ < T + (K : ℝ) := by
      have : m₀ - T < (⌊m₀ - T⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (m₀ - T)
      push_cast [K]; linarith
    have hcover (S : ShellWord n w) :
        (if wordLikelihood Q₀ Q₁ S z ≤ Real.exp m₀ then wordLikelihood Q₀ Q₁ S z else 0) -
        (if wordLikelihood Q₀ Q₁ S z ≤ Real.exp T then wordLikelihood Q₀ Q₁ S z else 0) ≤
        ∑ k ∈ Finset.range K,
          if Real.exp (T + k) ≤ wordLikelihood Q₀ Q₁ S z ∧ wordLikelihood Q₀ Q₁ S z < Real.exp (T + k + 1)
          then wordLikelihood Q₀ Q₁ S z else 0 := by
      by_cases h1 : wordLikelihood Q₀ Q₁ S z ≤ Real.exp T
      · rw [if_pos (h1.trans (Real.exp_le_exp.mpr hTm)), if_pos h1, sub_self]
        exact Finset.sum_nonneg fun k _ => by split_ifs <;> [exact hlik_nn S; exact le_rfl]
      · rw [if_neg h1, sub_zero]
        by_cases h2 : wordLikelihood Q₀ Q₁ S z ≤ Real.exp m₀
        · rw [if_pos h2]
          have hpos : 0 < wordLikelihood Q₀ Q₁ S z := (Real.exp_pos T).trans (lt_of_not_ge h1)
          have hlog_gt : T < Real.log (wordLikelihood Q₀ Q₁ S z) :=
            (Real.lt_log_iff_exp_lt hpos).mpr (lt_of_not_ge h1)
          have hlog_le : Real.log (wordLikelihood Q₀ Q₁ S z) ≤ m₀ :=
            (Real.log_le_iff_le_exp hpos).mpr h2
          let k₀ := ⌊Real.log (wordLikelihood Q₀ Q₁ S z) - T⌋₊
          have hk₀_mem : k₀ ∈ Finset.range K := by
            rw [Finset.mem_range]
            have : (k₀ : ℝ) ≤ m₀ - T := (Nat.floor_le (by linarith)).trans (by linarith)
            have hlt : (k₀ : ℝ) < (K : ℝ) := by push_cast [K]; linarith [Nat.lt_floor_add_one (m₀ - T)]
            exact_mod_cast hlt
          have hlo : Real.exp (T + k₀) ≤ wordLikelihood Q₀ Q₁ S z := by
            rw [← Real.le_log_iff_exp_le hpos]
            linarith [Nat.floor_le (show 0 ≤ Real.log (wordLikelihood Q₀ Q₁ S z) - T by linarith)]
          have hhi : wordLikelihood Q₀ Q₁ S z < Real.exp (T + k₀ + 1) := by
            rw [← Real.log_lt_iff_lt_exp hpos]
            linarith [Nat.lt_floor_add_one (Real.log (wordLikelihood Q₀ Q₁ S z) - T)]
          calc
            wordLikelihood Q₀ Q₁ S z
                = if Real.exp (T + k₀) ≤ wordLikelihood Q₀ Q₁ S z ∧
                    wordLikelihood Q₀ Q₁ S z < Real.exp (T + k₀ + 1)
                  then wordLikelihood Q₀ Q₁ S z else 0 := (if_pos ⟨hlo, hhi⟩).symm
            _ ≤ _ := Finset.single_le_sum
                (f := fun k : ℕ =>
                  if Real.exp (T + k) ≤ wordLikelihood Q₀ Q₁ S z ∧
                      wordLikelihood Q₀ Q₁ S z < Real.exp (T + k + 1)
                  then wordLikelihood Q₀ Q₁ S z else 0)
                (fun k _ => by split_ifs <;> [exact hlik_nn S; exact le_rfl]) hk₀_mem
        · rw [if_neg h2]
          exact Finset.sum_nonneg fun k _ => by split_ifs <;> [exact hlik_nn S; exact le_rfl]
    unfold fixedCutoffDensity
    rw [← sub_div, ← Finset.sum_sub_distrib]
    calc
      _ ≤ (∑ S : ShellWord n w, ∑ k ∈ Finset.range K,
            if Real.exp (T + k) ≤ wordLikelihood Q₀ Q₁ S z ∧ wordLikelihood Q₀ Q₁ S z < Real.exp (T + k + 1)
            then wordLikelihood Q₀ Q₁ S z else 0) / (n.choose w : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun S _ => hcover S) hch.le
      _ = ∑ k ∈ Finset.range K,
            (∑ S : ShellWord n w,
              if Real.exp (T + k) ≤ wordLikelihood Q₀ Q₁ S z ∧ wordLikelihood Q₀ Q₁ S z < Real.exp (T + k + 1)
              then wordLikelihood Q₀ Q₁ S z else 0) / (n.choose w : ℝ) := by
          rw [Finset.sum_comm, Finset.sum_div]
      _ ≤ ∑ _ ∈ Finset.range K, (C * g / Real.sqrt w) :=
          Finset.sum_le_sum fun k _ => hunit (T + k)
      _ = (K : ℝ) * (C * g / Real.sqrt w) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (1 + (m₀ - T)) * (C * g / Real.sqrt w) :=
          mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = C * g * (1 + (m₀ - T)) / Real.sqrt w := by ring

/-- Adaptive-cutoff truncated second moment: for any `T : ℝ` and `z ∈ T(η₀)`,
`E_S[L_S(z)² 1_{L_S(z) ≤ exp T}] ≤ (2 / (1 - exp(-1))) * exp T * C * g_w(z) / √w`. -/
theorem adaptive_second_moment_le (Q₀ Q₁ : ProbDist Z) (hQ₀ : ∀ a, 0 < Q₀.pmf a)
    {n w : ℕ} (hw : w ≤ n) {C g : ℝ} (hC : 0 ≤ C) (hg : 0 ≤ g) (z : Fin n → Z)
    (hunit : ∀ u : ℝ,
      (∑ S : ShellWord n w,
        if Real.exp u ≤ wordLikelihood Q₀ Q₁ S z ∧ wordLikelihood Q₀ Q₁ S z < Real.exp (u + 1)
        then wordLikelihood Q₀ Q₁ S z else 0) / (n.choose w : ℝ) ≤ C * g / Real.sqrt w)
    (T : ℝ) :
    (∑ S : ShellWord n w, if wordLikelihood Q₀ Q₁ S z ≤ Real.exp T
      then (wordLikelihood Q₀ Q₁ S z) ^ 2 else 0) / (n.choose w : ℝ) ≤
    (2 / (1 - Real.exp (-1))) * Real.exp T * C * g / Real.sqrt w := by
  have hch : (0 : ℝ) < (n.choose w : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hw)
  have hlik_nn (S : ShellWord n w) : 0 ≤ wordLikelihood Q₀ Q₁ S z :=
    Finset.prod_nonneg fun i _ => div_nonneg (Q₁.nonneg _) (hQ₀ _).le
  let Pos := Finset.univ.filter fun S : ShellWord n w =>
    0 < wordLikelihood Q₀ Q₁ S z ∧ wordLikelihood Q₀ Q₁ S z ≤ Real.exp T
  let K : ℕ := 1 + Finset.sup Pos fun S => ⌊T - Real.log (wordLikelihood Q₀ Q₁ S z)⌋₊
  have hcover (S : ShellWord n w) :
      (if wordLikelihood Q₀ Q₁ S z ≤ Real.exp T then (wordLikelihood Q₀ Q₁ S z) ^ 2 else 0) ≤
      ∑ k ∈ Finset.range K, Real.exp (T - k) *
        ((if Real.exp (T - k - 1) ≤ wordLikelihood Q₀ Q₁ S z ∧
            wordLikelihood Q₀ Q₁ S z < Real.exp (T - k) then wordLikelihood Q₀ Q₁ S z else 0) +
         (if Real.exp (T - k) ≤ wordLikelihood Q₀ Q₁ S z ∧
            wordLikelihood Q₀ Q₁ S z < Real.exp (T - k + 1) then wordLikelihood Q₀ Q₁ S z else 0)) := by
    have hnn_sum : ∀ k ∈ Finset.range K, (0 : ℝ) ≤ Real.exp (T - k) *
        ((if Real.exp (T - k - 1) ≤ wordLikelihood Q₀ Q₁ S z ∧
            wordLikelihood Q₀ Q₁ S z < Real.exp (T - k) then wordLikelihood Q₀ Q₁ S z else 0) +
         (if Real.exp (T - k) ≤ wordLikelihood Q₀ Q₁ S z ∧
            wordLikelihood Q₀ Q₁ S z < Real.exp (T - k + 1) then wordLikelihood Q₀ Q₁ S z else 0)) :=
      fun k _ => mul_nonneg (Real.exp_pos _).le (add_nonneg
        (by split_ifs <;> [exact hlik_nn S; exact le_rfl])
        (by split_ifs <;> [exact hlik_nn S; exact le_rfl]))
    by_cases hle : wordLikelihood Q₀ Q₁ S z ≤ Real.exp T
    · rw [if_pos hle]
      rcases eq_or_lt_of_le (hlik_nn S) with hzero | hpos
      · have h0 : (wordLikelihood Q₀ Q₁ S z) ^ 2 = 0 := by rw [← hzero]; norm_num
        rw [h0]
        exact Finset.sum_nonneg fun k hk => hnn_sum k hk
      · have hSpos : S ∈ Pos := Finset.mem_filter.mpr ⟨Finset.mem_univ S, hpos, hle⟩
        let k₀ := ⌊T - Real.log (wordLikelihood Q₀ Q₁ S z)⌋₊
        have hk₀_mem : k₀ ∈ Finset.range K := by
          rw [Finset.mem_range]
          have hsup := Finset.le_sup (f := fun S => ⌊T - Real.log (wordLikelihood Q₀ Q₁ S z)⌋₊) hSpos
          omega
        have hlog_le : Real.log (wordLikelihood Q₀ Q₁ S z) ≤ T := (Real.log_le_iff_le_exp hpos).mpr hle
        have hk_lo : (k₀ : ℝ) ≤ T - Real.log (wordLikelihood Q₀ Q₁ S z) :=
          Nat.floor_le (sub_nonneg.mpr hlog_le)
        have hk_hi : T - Real.log (wordLikelihood Q₀ Q₁ S z) < (k₀ : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have hL_le : wordLikelihood Q₀ Q₁ S z ≤ Real.exp (T - k₀) :=
          (Real.log_le_iff_le_exp hpos).mp (by linarith)
        have hL_ge : Real.exp (T - k₀ - 1) ≤ wordLikelihood Q₀ Q₁ S z :=
          (Real.le_log_iff_exp_le hpos).mp (by linarith)
        have hsq_le : (wordLikelihood Q₀ Q₁ S z) ^ 2 ≤
            Real.exp (T - k₀) * wordLikelihood Q₀ Q₁ S z := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hL_le hpos.le
        have hterm_ge : wordLikelihood Q₀ Q₁ S z ≤
            (if Real.exp (T - k₀ - 1) ≤ wordLikelihood Q₀ Q₁ S z ∧
                wordLikelihood Q₀ Q₁ S z < Real.exp (T - k₀) then wordLikelihood Q₀ Q₁ S z else 0) +
            (if Real.exp (T - k₀) ≤ wordLikelihood Q₀ Q₁ S z ∧
                wordLikelihood Q₀ Q₁ S z < Real.exp (T - k₀ + 1) then wordLikelihood Q₀ Q₁ S z else 0) := by
          rcases lt_or_eq_of_le hL_le with hlt | heq
          · rw [if_pos ⟨hL_ge, hlt⟩]
            exact le_add_of_nonneg_right (by split_ifs <;> [exact hlik_nn S; exact le_rfl])
          · have hlt1 : wordLikelihood Q₀ Q₁ S z < Real.exp (T - k₀ + 1) := by
              rw [heq]; exact Real.exp_lt_exp.mpr (by linarith)
            have h1 : ¬(Real.exp (T - k₀ - 1) ≤ wordLikelihood Q₀ Q₁ S z ∧
                wordLikelihood Q₀ Q₁ S z < Real.exp (T - k₀)) := fun h => h.2.ne heq
            rw [if_neg h1, if_pos ⟨heq.ge, hlt1⟩, zero_add]
        exact (hsq_le.trans (mul_le_mul_of_nonneg_left hterm_ge (Real.exp_pos _).le)).trans
          (Finset.single_le_sum hnn_sum hk₀_mem)
    · rw [if_neg hle]; exact Finset.sum_nonneg fun k hk => hnn_sum k hk
  have hgeom : (∑ k ∈ Finset.range K, Real.exp (-(k : ℝ))) ≤ 1 / (1 - Real.exp (-1)) := by
    have hr_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hr_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr hr_lt
    have hpow (k : ℕ) : Real.exp (-(k : ℝ)) = (Real.exp (-1)) ^ k := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    simp_rw [hpow]
    rw [geom_sum_eq hr_lt.ne]
    have hdiv : ((Real.exp (-1)) ^ K - 1) / (Real.exp (-1) - 1) =
        (1 - (Real.exp (-1)) ^ K) / (1 - Real.exp (-1)) := by
      have hne1 : Real.exp (-1) - 1 ≠ 0 := sub_ne_zero.mpr hr_lt.ne
      field_simp [hne1, hr_pos.ne']; ring
    rw [hdiv]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (Real.exp_pos (-1)).le K]) hr_pos.le
  calc
    _ ≤ (∑ S : ShellWord n w, ∑ k ∈ Finset.range K, Real.exp (T - k) *
          ((if Real.exp (T - k - 1) ≤ wordLikelihood Q₀ Q₁ S z ∧
              wordLikelihood Q₀ Q₁ S z < Real.exp (T - k) then wordLikelihood Q₀ Q₁ S z else 0) +
           (if Real.exp (T - k) ≤ wordLikelihood Q₀ Q₁ S z ∧
              wordLikelihood Q₀ Q₁ S z < Real.exp (T - k + 1) then wordLikelihood Q₀ Q₁ S z else 0))) /
          (n.choose w : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun S _ => hcover S) hch.le
    _ = ∑ k ∈ Finset.range K, Real.exp (T - k) *
          ((∑ S : ShellWord n w,
              if Real.exp (T - k - 1) ≤ wordLikelihood Q₀ Q₁ S z ∧
                 wordLikelihood Q₀ Q₁ S z < Real.exp (T - k)
              then wordLikelihood Q₀ Q₁ S z else 0) / (n.choose w : ℝ) +
           (∑ S : ShellWord n w,
              if Real.exp (T - k) ≤ wordLikelihood Q₀ Q₁ S z ∧
                 wordLikelihood Q₀ Q₁ S z < Real.exp (T - k + 1)
              then wordLikelihood Q₀ Q₁ S z else 0) / (n.choose w : ℝ)) := by
        rw [Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_div_assoc, add_div]
    _ ≤ ∑ k ∈ Finset.range K, Real.exp (T - k) * (2 * (C * g / Real.sqrt w)) := by
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have h1 := hunit (T - k - 1)
        rw [show T - k - 1 + 1 = T - k by ring] at h1
        have h2 := hunit (T - k)
        linarith
    _ = (Real.exp T * ∑ k ∈ Finset.range K, Real.exp (-(k : ℝ))) * (2 * (C * g / Real.sqrt w)) := by
        rw [← Finset.sum_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ => by
          rw [← Real.exp_add, show T + -(k : ℝ) = T - k by ring]
    _ ≤ (Real.exp T * (1 / (1 - Real.exp (-1)))) * (2 * (C * g / Real.sqrt w)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgeom (Real.exp_pos _).le) (by positivity)
    _ = (2 / (1 - Real.exp (-1))) * Real.exp T * C * g / Real.sqrt w := by ring

end

open Lean in
run_cmd do
  for decl in [``typicalOutputs_compl_mass_le, ``empAlphaMean_eq_hist,
      ``shell_event_le_tilted, ``typical_unit_interval_bound,
      ``adaptive_shortfall_le, ``adaptive_second_moment_le] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
