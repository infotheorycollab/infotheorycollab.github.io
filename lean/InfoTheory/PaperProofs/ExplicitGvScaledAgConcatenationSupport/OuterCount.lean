import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.Defs

/-!
# Lemma 2 (Abstract Zero-Set Outer Moment Bounds)

Formalizes Lemma 2 (`lem:outer-count`): upper and lower bounds on
`(∑_{f ∈ C_out \ {0}} β^{wt(f)}) / (Q^K Z̃(β)^n)` in terms of `Bin(n, q₀(β))`
for any abstract linear outer code satisfying the Riemann--Roch primal and dual distance bounds.
-/

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Finset BigOperators
open scoped Classical

noncomputable section

/-- `Z̃(β) = β + (1 - β) / Q`. -/
def Ztilde (Q : ℕ) (β : ℝ) : ℝ := β + (1 - β) / (Q : ℝ)

/-- `q₀(β) = (1 - β) / (Q * Z̃(β))`. -/
def q0Param (Q : ℕ) (β : ℝ) : ℝ := (1 - β) / ((Q : ℝ) * Ztilde Q β)

lemma Ztilde_pos {Q : ℕ} (hQ : 2 ≤ Q) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    0 < Ztilde Q β := by
  rw [Ztilde]
  have hQ0 : (0 : ℝ) < Q := by positivity
  have : 0 < (1 - β) / (Q : ℝ) := div_pos (by linarith) hQ0
  linarith

lemma Ztilde_lt_one {Q : ℕ} (hQ : 2 ≤ Q) {β : ℝ} (hβ1 : β < 1) :
    Ztilde Q β < 1 := by
  rw [Ztilde]
  have hQ2 : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hdiv : (1 - β) / (Q : ℝ) < 1 - β := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  linarith

lemma q0Param_pos {Q : ℕ} (hQ : 2 ≤ Q) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    0 < q0Param Q β := by
  rw [q0Param]
  have hZ := Ztilde_pos hQ hβ0 hβ1
  have hQ0 : (0 : ℝ) < Q := by positivity
  exact div_pos (by linarith) (mul_pos hQ0 hZ)

lemma q0Param_lt_one {Q : ℕ} (hQ : 2 ≤ Q) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    q0Param Q β < 1 := by
  rw [q0Param]
  have hZ := Ztilde_pos hQ hβ0 hβ1
  have hQ0 : (0 : ℝ) < Q := by positivity
  rw [div_lt_one (mul_pos hQ0 hZ), Ztilde]
  have hQne : (Q : ℝ) ≠ 0 := hQ0.ne'
  have : (Q : ℝ) * (β + (1 - β) / (Q : ℝ)) = (Q : ℝ) * β + (1 - β) := by field_simp [hQne]
  rw [this]
  nlinarith

lemma one_sub_q0Param {Q : ℕ} (hQ : 2 ≤ Q) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    1 - q0Param Q β = β / Ztilde Q β := by
  have hZ : Ztilde Q β ≠ 0 := (Ztilde_pos hQ hβ0 hβ1).ne'
  have hQne : (Q : ℝ) ≠ 0 := by positivity
  rw [q0Param]
  field_simp [hQne, hZ]
  rw [Ztilde]
  field_simp [hQne]
  ring

/-- Expansion of `β^{wt(f)}` over forced zero sets `S₀ ⊆ Fin n`. -/
lemma beta_pow_hammingWt_eq_sum {F : Type*} [Zero F] [DecidableEq F] {n : ℕ}
    (β : ℝ) (f : Fin n → F) :
    β ^ hammingWt f =
      ∑ S₀ : Finset (Fin n),
        β ^ (n - S₀.card) * (1 - β) ^ S₀.card * (if ∀ i ∈ S₀, f i = 0 then 1 else 0) := by
  have h1 : β ^ hammingWt f = ∏ i : Fin n, ((if f i = 0 then 1 - β else 0) + β) := by
    have hpt : ∀ i : Fin n, (if f i = 0 then 1 - β else 0) + β =
        β ^ (if f i ≠ 0 then 1 else 0) := by
      intro i
      by_cases h : f i = 0 <;> simp [h]
    simp_rw [hpt]
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    simp [hammingWt, Finset.card_filter]
  rw [h1, Finset.prod_add]
  have hpow_eq : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by
    ext s; simp
  rw [hpow_eq]
  refine Finset.sum_congr rfl fun S₀ _ => ?_
  have hcard : (Finset.univ \ S₀).card = n - S₀.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S₀), Finset.card_univ, Fintype.card_fin]
  rw [Finset.prod_const, hcard]
  by_cases hzero : ∀ i ∈ S₀, f i = 0
  · rw [if_pos hzero, mul_one]
    have hprod : ∏ i ∈ S₀, (if f i = 0 then 1 - β else 0) = (1 - β) ^ S₀.card := by
      calc ∏ i ∈ S₀, (if f i = 0 then 1 - β else 0)
          = ∏ _i ∈ S₀, (1 - β) := Finset.prod_congr rfl fun i hi => by simp [hzero i hi]
        _ = (1 - β) ^ S₀.card := Finset.prod_const _
    rw [hprod, mul_comm]
  · rw [if_neg hzero, mul_zero]
    push Not at hzero
    obtain ⟨i₀, hi₀, hfi₀⟩ := hzero
    have hprod0 : ∏ i ∈ S₀, (if f i = 0 then 1 - β else 0) = 0 :=
      Finset.prod_eq_zero hi₀ (by simp [hfi₀])
    rw [hprod0, zero_mul]

/-- Restriction linear map from an abstract AG code to a coordinate subset `S₀`. -/
def codeRestrict {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n K g : ℕ}
    (C : AbstractAGCode F n K g) (S₀ : Finset (Fin n)) : C.code →ₗ[F] (S₀ → F) where
  toFun f i := f.1 i.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Number of nonzero codewords in `C` vanishing on `S₀`. -/
def zeroSetCount {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n K g : ℕ}
    (C : AbstractAGCode F n K g) (S₀ : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter (fun f : Fin n → F => f ∈ C.code ∧ f ≠ 0 ∧ ∀ i ∈ S₀, f i = 0)).card

lemma zeroSetCount_eq_card_ker_sub_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n K g : ℕ} (C : AbstractAGCode F n K g) (S₀ : Finset (Fin n)) :
    zeroSetCount C S₀ = Fintype.card (LinearMap.ker (codeRestrict C S₀)) - 1 := by
  classical
  set kerSet := Finset.univ.filter (fun f : Fin n → F => f ∈ C.code ∧ ∀ i ∈ S₀, f i = 0)
  have hker_card : kerSet.card = Fintype.card (LinearMap.ker (codeRestrict C S₀)) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun f hf => ⟨⟨f, (Finset.mem_filter.mp hf).2.1⟩, ?_⟩) ?_ ?_ ?_
    · rw [LinearMap.mem_ker]
      ext i
      exact (Finset.mem_filter.mp hf).2.2 i.1 i.2
    · intro _ _; exact Finset.mem_univ _
    · intro f₁ _ f₂ _ h
      exact congrArg (fun x => x.1.1) h
    · intro x _
      refine ⟨x.1.1, ?_, by ext; rfl⟩
      simp only [kerSet, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨x.1.2, fun i hi => ?_⟩
      have hx := congrFun (LinearMap.mem_ker.mp x.2) ⟨i, hi⟩
      exact hx
  have h0mem : (0 : Fin n → F) ∈ kerSet := by
    simp [kerSet, C.code.zero_mem]
  have hfilt : Finset.univ.filter (fun f : Fin n → F => f ∈ C.code ∧ f ≠ 0 ∧ ∀ i ∈ S₀, f i = 0) =
      kerSet.erase 0 := by
    ext f
    simp only [kerSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    tauto
  rw [zeroSetCount, hfilt, Finset.card_erase_of_mem h0mem, hker_card]

/-- Case 1 of Lemma 2: for `|S₀| ≤ K - g`, restriction to `S₀` is surjective and
    `N(S₀) = Q^{K - |S₀|} - 1`. -/
lemma zeroSetCount_eq_small {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n K g : ℕ}
    (C : AbstractAGCode F n K g) (S₀ : Finset (Fin n)) (hj : S₀.card ≤ K - g) :
    zeroSetCount C S₀ = (Fintype.card F) ^ (K - S₀.card) - 1 := by
  classical
  -- Step 1: `codeRestrict C S₀` is surjective
  have hsurj : LinearMap.range (codeRestrict C S₀) = ⊤ := by
    by_contra hne
    have hlt : LinearMap.range (codeRestrict C S₀) < ⊤ := lt_top_iff_ne_top.mpr hne
    obtain ⟨φ, hφ_ne, hφ_le⟩ := Submodule.exists_le_ker_of_lt_top (LinearMap.range (codeRestrict C S₀)) hlt
    -- Construct dual vector `u : Fin n → F` supported on `S₀`
    let u : Fin n → F := fun i => if hi : i ∈ S₀ then φ (Pi.single ⟨i, hi⟩ 1) else 0
    have hu_orth : ∀ f ∈ C.code, ∑ i : Fin n, u i * f i = 0 := by
      intro f hf
      have hsum : ∑ i : Fin n, u i * f i = ∑ i ∈ S₀, u i * f i := by
        symm
        apply Finset.sum_subset (Finset.subset_univ S₀)
        intro i _ hi
        simp [u, hi]
      rw [hsum, ← Finset.sum_coe_sort S₀]
      have hterm : ∀ i : S₀, u i.1 * f i.1 = φ (f i.1 • Pi.single i (1 : F)) := by
        intro i
        rw [map_smul, smul_eq_mul, mul_comm]
        simp [u, i.2]
      simp_rw [hterm, ← map_sum]
      have hvec : ∑ i : S₀, f i.1 • Pi.single i (1 : F) = codeRestrict C S₀ ⟨f, hf⟩ := by
        ext j
        simp [codeRestrict, Finset.sum_apply, Pi.single_apply]
      rw [hvec]
      exact LinearMap.mem_ker.mp (hφ_le (LinearMap.mem_range_self (codeRestrict C S₀) ⟨f, hf⟩))
    have hu_ne : u ≠ 0 := by
      intro hu0
      apply hφ_ne
      refine LinearMap.ext fun v => ?_
      have hv : v = ∑ i : S₀, v i • Pi.single i (1 : F) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hv, map_sum]
      simp only [map_smul, smul_eq_mul, LinearMap.zero_apply]
      apply Finset.sum_eq_zero
      intro i _
      have := congrFun hu0 i.1
      simp [u, i.2] at this
      simp [this]
    have hu_wt : hammingWt u ≤ S₀.card := by
      apply Finset.card_le_card
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_contra hnot
      exact hi (by simp [u, hnot])
    have hdual := C.dual_dist u hu_orth hu_ne
    omega
  -- Step 2: By rank-nullity, `finrank (ker (codeRestrict C S₀)) = K - S₀.card`
  have hrn := LinearMap.finrank_range_add_finrank_ker (codeRestrict C S₀)
  rw [hsurj, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, C.finrank_eq] at hrn
  have hker_dim : Module.finrank F (LinearMap.ker (codeRestrict C S₀)) = K - S₀.card := by omega
  rw [zeroSetCount_eq_card_ker_sub_one, Module.card_eq_pow_finrank (K := F), hker_dim]

/-- Case 2 of Lemma 2: for `|S₀| ≤ K + g - 1`, `N(S₀) ≤ Q^{K + g - |S₀|} - 1`. -/
lemma zeroSetCount_le_mid {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n K g : ℕ}
    (C : AbstractAGCode F n K g) (S₀ : Finset (Fin n)) (hj : S₀.card ≤ K + g - 1) :
    zeroSetCount C S₀ ≤ (Fintype.card F) ^ (K + g - S₀.card) - 1 := by
  classical
  have hmu := C.hmu_lt
  have hKpos := C.hK_pos
  have hTcard : K + g - S₀.card ≤ S₀ᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨T, hTsub, hTlen⟩ := Finset.exists_subset_card_eq hTcard
  let projT : LinearMap.ker (codeRestrict C S₀) →ₗ[F] (T → F) :=
    { toFun := fun f i => f.1.1 i.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective projT := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have hdisj : Disjoint S₀ T := Finset.disjoint_left.mpr fun x hxS hxT =>
      Finset.mem_compl.mp (hTsub hxT) hxS
    have hvanish : ∀ i ∈ S₀ ∪ T, f.1.1 i = 0 := by
      intro i hi
      rcases Finset.mem_union.mp hi with hS | hT
      · exact congrFun (LinearMap.mem_ker.mp f.2) ⟨i, hS⟩
      · exact congrFun hf ⟨i, hT⟩
    have hwt : hammingWt f.1.1 ≤ n - (S₀ ∪ T).card := by
      have hsub : Finset.univ.filter (fun i : Fin n => f.1.1 i ≠ 0) ⊆ (S₀ ∪ T)ᶜ := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_compl.mpr fun hmem => hi (hvanish i hmem)
      calc hammingWt f.1.1 ≤ (S₀ ∪ T)ᶜ.card := Finset.card_le_card hsub
        _ = n - (S₀ ∪ T).card := by rw [Finset.card_compl, Fintype.card_fin]
    have hunion_card : (S₀ ∪ T).card = K + g := by
      rw [Finset.card_union_of_disjoint hdisj, hTlen]
      omega
    have hf0 : f.1.1 = 0 := by
      by_contra hne
      have hpd := C.primal_dist f.1.1 f.1.2 hne
      omega
    ext i
    exact congrFun hf0 i
  have hle : Fintype.card (LinearMap.ker (codeRestrict C S₀)) ≤ Fintype.card (T → F) :=
    Fintype.card_le_of_injective projT hinj
  rw [Fintype.card_fun, Fintype.card_coe, hTlen] at hle
  rw [zeroSetCount_eq_card_ker_sub_one]
  omega

/-- Case 3 of Lemma 2: for `|S₀| > K + g - 1`, `N(S₀) = 0`. -/
lemma zeroSetCount_eq_zero_large {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n K g : ℕ}
    (C : AbstractAGCode F n K g) (S₀ : Finset (Fin n)) (hj : K + g - 1 < S₀.card) :
    zeroSetCount C S₀ = 0 := by
  rw [zeroSetCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro f _ ⟨hfC, hfne, hfzero⟩
  have hwt : hammingWt f ≤ n - S₀.card := by
    have hsub : Finset.univ.filter (fun i : Fin n => f i ≠ 0) ⊆ S₀ᶜ := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_compl.mpr fun hmem => hi (hfzero i hmem)
    calc hammingWt f ≤ S₀ᶜ.card := Finset.card_le_card hsub
      _ = n - S₀.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hpd := C.primal_dist f hfC hfne
  have hmu := C.hmu_lt
  omega

lemma sum_binProb_eq_one (n : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.Icc 0 n, binProb n p j = 1 := by
  have h := add_pow p (1 - p) n
  rw [add_sub_cancel, one_pow] at h
  have hIcc : Finset.Icc 0 n = Finset.range (n + 1) := by ext j; simp [Nat.lt_succ_iff]
  rw [h, hIcc]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [binProb]
  ring

lemma binTailLe_le_one (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k₀ : ℕ) :
    binTailLe n p k₀ ≤ 1 := by
  rw [binTailLe, ← sum_binProb_eq_one n p]
  have hsub : Finset.Icc 0 (min k₀ n) ⊆ Finset.Icc 0 n :=
    Finset.Icc_subset_Icc_right (min_le_right k₀ n)
  have hfilt : ∑ j ∈ Finset.Icc 0 k₀, binProb n p j =
      ∑ j ∈ Finset.Icc 0 (min k₀ n), binProb n p j := by
    symm
    apply Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left k₀ n))
    intro j hj hnot
    simp only [Finset.mem_Icc] at hj hnot
    have hjn : n < j := by omega
    simp [binProb, Nat.choose_eq_zero_of_lt hjn]
  rw [hfilt]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => by
    rw [binProb]
    have h1p : 0 ≤ 1 - p := by linarith
    positivity)

/-- **Lemma 2 (Abstract Zero-Set Outer Moment Bounds — eq. (outer-count)).** -/
theorem lemma2_outer_count {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n K g : ℕ}
    (C : AbstractAGCode F n K g) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {j₁ : ℕ} (hj₁ : j₁ ≤ K - g) :
    let Q := Fintype.card F
    let Zt := Ztilde Q β
    let q₀ := q0Param Q β
    (1 - ((Q : ℝ) ^ (K - j₁))⁻¹) * binTailLe n q₀ j₁ ≤
      (∑ f ∈ Finset.univ.filter (fun f : Fin n → F => f ∈ C.code ∧ f ≠ 0), β ^ hammingWt f) /
        ((Q : ℝ) ^ K * Zt ^ n) ∧
    (∑ f ∈ Finset.univ.filter (fun f : Fin n → F => f ∈ C.code ∧ f ≠ 0), β ^ hammingWt f) /
        ((Q : ℝ) ^ K * Zt ^ n) ≤
      1 + (Q : ℝ) ^ g * binTailGt n q₀ (K - g) := by
  intro Q Zt q₀
  have hQ2 : 2 ≤ Q := Fintype.one_lt_card
  have hQ_pos : (0 : ℝ) < Q := by positivity
  have hZt_pos : 0 < Zt := Ztilde_pos hQ2 hβ0 hβ1
  have hq0_pos : 0 < q₀ := q0Param_pos hQ2 hβ0 hβ1
  have hq0_lt1 : q₀ < 1 := q0Param_lt_one hQ2 hβ0 hβ1
  have h1q0 : 1 - q₀ = β / Zt := one_sub_q0Param hQ2 hβ0 hβ1
  have hden_pos : 0 < (Q : ℝ) ^ K * Zt ^ n := by positivity
  -- Expand the numerator over forced zero sets `S₀`
  have hexpand : ∑ f ∈ Finset.univ.filter (fun f : Fin n → F => f ∈ C.code ∧ f ≠ 0),
        β ^ hammingWt f =
      ∑ S₀ : Finset (Fin n),
        β ^ (n - S₀.card) * (1 - β) ^ S₀.card * (zeroSetCount C S₀ : ℝ) := by
    simp_rw [beta_pow_hammingWt_eq_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S₀ _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [zeroSetCount, Finset.sum_boole]
    congr 2
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  -- Direct identity: `β^(n-j) * (1-β)^j * c / (Q^K * Zt^n) = (c * Q^j / Q^K) * (1-q₀)^(n-j) * q₀^j`
  have hterm_id : ∀ (j : ℕ) (c : ℝ), j ≤ n →
      β ^ (n - j) * (1 - β) ^ j * c / ((Q : ℝ) ^ K * Zt ^ n) =
        (c * (Q : ℝ) ^ j / (Q : ℝ) ^ K) * ((1 - q₀) ^ (n - j) * q₀ ^ j) := by
    intro j c hj
    have h1 : β = Zt * (1 - q₀) := by rw [h1q0]; field_simp [hZt_pos.ne']
    have h2 : 1 - β = (Q : ℝ) * Zt * q₀ := by
      rw [show q₀ = (1 - β) / ((Q : ℝ) * Zt) from rfl]
      field_simp [hQ_pos.ne', hZt_pos.ne']
    rw [h2, h1, mul_pow, mul_pow, mul_pow]
    have hZpow : Zt ^ (n - j) * Zt ^ j = Zt ^ n := by rw [← pow_add, Nat.sub_add_cancel hj]
    field_simp [hQ_pos.ne', hZt_pos.ne']
    rw [← hZpow]; ring
  -- Group `∑ S₀` by `j = S₀.card ∈ Icc 0 n`
  have hratio : (∑ f ∈ Finset.univ.filter (fun f : Fin n → F => f ∈ C.code ∧ f ≠ 0),
        β ^ hammingWt f) / ((Q : ℝ) ^ K * Zt ^ n) =
      ∑ j ∈ Finset.Icc 0 n,
        ∑ S₀ ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          ((zeroSetCount C S₀ : ℝ) * (Q : ℝ) ^ j / (Q : ℝ) ^ K) *
            ((1 - q₀) ^ (n - j) * q₀ ^ j) := by
    rw [hexpand, Finset.sum_div]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 0 n)
      (fun S₀ _ => Finset.mem_Icc.mpr ⟨Nat.zero_le _, by simpa using Finset.card_le_univ S₀⟩)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
    have hfilt : (Finset.univ : Finset (Finset (Fin n))).filter (fun S₀ => S₀.card = j) =
        Finset.powersetCard j (Finset.univ : Finset (Fin n)) := by
      ext S₀; simp
    rw [hfilt]
    refine Finset.sum_congr rfl fun S₀ hS₀ => ?_
    have hcard : S₀.card = j := (Finset.mem_powersetCard.mp hS₀).2
    rw [hcard, hterm_id j _ hjn]
  rw [hratio]
  have hKg := C.hKg
  have hmu := C.hmu_lt
  constructor
  · -- Lower bound: keep only `0 ≤ j ≤ j₁`
    have hsub : Finset.Icc 0 j₁ ⊆ Finset.Icc 0 n :=
      Finset.Icc_subset_Icc_right (by omega)
    have hle1 : ∑ j ∈ Finset.Icc 0 j₁,
          ∑ S₀ ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
            ((zeroSetCount C S₀ : ℝ) * (Q : ℝ) ^ j / (Q : ℝ) ^ K) *
              ((1 - q₀) ^ (n - j) * q₀ ^ j) ≤
        ∑ j ∈ Finset.Icc 0 n,
          ∑ S₀ ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
            ((zeroSetCount C S₀ : ℝ) * (Q : ℝ) ^ j / (Q : ℝ) ^ K) *
              ((1 - q₀) ^ (n - j) * q₀ ^ j) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ =>
        Finset.sum_nonneg fun S₀ _ => by
          have : 0 ≤ 1 - q₀ := by linarith
          positivity
    refine le_trans ?_ hle1
    rw [binTailLe, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hjj1 : j ≤ j₁ := (Finset.mem_Icc.mp hj).2
    have hjKg : j ≤ K - g := le_trans hjj1 hj₁
    have hjK : j ≤ K := by omega
    have hterm_ge : ∀ S₀ ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        (1 - ((Q : ℝ) ^ (K - j₁))⁻¹) * ((1 - q₀) ^ (n - j) * q₀ ^ j) ≤
          ((zeroSetCount C S₀ : ℝ) * (Q : ℝ) ^ j / (Q : ℝ) ^ K) *
            ((1 - q₀) ^ (n - j) * q₀ ^ j) := by
      intro S₀ hS₀
      have hcard : S₀.card = j := (Finset.mem_powersetCard.mp hS₀).2
      rw [zeroSetCount_eq_small C S₀ (hcard ▸ hjKg), hcard]
      have h1le : 1 ≤ Q ^ (K - j) := Nat.one_le_pow _ _ (by omega)
      rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_one]
      have hcoef : ((Q : ℝ) ^ (K - j) - 1) * (Q : ℝ) ^ j / (Q : ℝ) ^ K =
          1 - ((Q : ℝ) ^ (K - j))⁻¹ := by
        have hQpow : (Q : ℝ) ^ (K - j) * (Q : ℝ) ^ j = (Q : ℝ) ^ K := by
          rw [← pow_add, Nat.sub_add_cancel hjK]
        field_simp [hQ_pos.ne']
        rw [← hQpow]; ring
      rw [hcoef]
      have hpow_le : (Q : ℝ) ^ (K - j₁) ≤ (Q : ℝ) ^ (K - j) :=
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ Q)) (by omega)
      have hinv_le : ((Q : ℝ) ^ (K - j))⁻¹ ≤ ((Q : ℝ) ^ (K - j₁))⁻¹ :=
        inv_anti₀ (by positivity) hpow_le
      have hprob_nn : 0 ≤ (1 - q₀) ^ (n - j) * q₀ ^ j := by
        have h1q : 0 ≤ 1 - q₀ := by linarith
        positivity
      exact mul_le_mul_of_nonneg_right (by linarith) hprob_nn
    calc (1 - ((Q : ℝ) ^ (K - j₁))⁻¹) * binProb n q₀ j
        = ∑ _S₀ ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
            (1 - ((Q : ℝ) ^ (K - j₁))⁻¹) * ((1 - q₀) ^ (n - j) * q₀ ^ j) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, binProb]
          ring
      _ ≤ ∑ S₀ ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
            ((zeroSetCount C S₀ : ℝ) * (Q : ℝ) ^ j / (Q : ℝ) ^ K) *
              ((1 - q₀) ^ (n - j) * q₀ ^ j) :=
          Finset.sum_le_sum hterm_ge
  · -- Upper bound: split `Icc 0 n` at `K - g`
    have hsplit : Finset.Icc 0 n = Finset.Icc 0 (K - g) ∪ Finset.Icc (K - g + 1) n := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 0 (K - g)) (Finset.Icc (K - g + 1) n) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      simp only [Finset.mem_Icc] at h1 h2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hpart1 : ∑ j ∈ Finset.Icc 0 (K - g),
          ∑ S₀ ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
            ((zeroSetCount C S₀ : ℝ) * (Q : ℝ) ^ j / (Q : ℝ) ^ K) *
              ((1 - q₀) ^ (n - j) * q₀ ^ j) ≤ 1 := by
      calc ∑ j ∈ Finset.Icc 0 (K - g),
            ∑ S₀ ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
              ((zeroSetCount C S₀ : ℝ) * (Q : ℝ) ^ j / (Q : ℝ) ^ K) *
                ((1 - q₀) ^ (n - j) * q₀ ^ j)
          ≤ ∑ j ∈ Finset.Icc 0 (K - g), binProb n q₀ j := by
            apply Finset.sum_le_sum
            intro j hj
            have hjKg : j ≤ K - g := (Finset.mem_Icc.mp hj).2
            have hjK : j ≤ K := by omega
            calc ∑ S₀ ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
                  ((zeroSetCount C S₀ : ℝ) * (Q : ℝ) ^ j / (Q : ℝ) ^ K) *
                    ((1 - q₀) ^ (n - j) * q₀ ^ j)
                ≤ ∑ _S₀ ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
                    ((1 - q₀) ^ (n - j) * q₀ ^ j) := by
                  apply Finset.sum_le_sum
                  intro S₀ hS₀
                  have hcard : S₀.card = j := (Finset.mem_powersetCard.mp hS₀).2
                  rw [zeroSetCount_eq_small C S₀ (hcard ▸ hjKg), hcard]
                  have hcoef_le : ((Q ^ (K - j) - 1 : ℕ) : ℝ) * (Q : ℝ) ^ j / (Q : ℝ) ^ K ≤ 1 := by
                    have h1le : 1 ≤ Q ^ (K - j) := Nat.one_le_pow _ _ (by omega)
                    rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_one, div_le_one (by positivity)]
                    have hQpow : (Q : ℝ) ^ (K - j) * (Q : ℝ) ^ j = (Q : ℝ) ^ K := by
                      rw [← pow_add, Nat.sub_add_cancel hjK]
                    nlinarith [pow_nonneg hQ_pos.le j]
                  have hprob_nn : 0 ≤ (1 - q₀) ^ (n - j) * q₀ ^ j := by
                    have h1q : 0 ≤ 1 - q₀ := by linarith
                    positivity
                  simpa using mul_le_mul_of_nonneg_right hcoef_le hprob_nn
              _ = binProb n q₀ j := by
                  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
                    nsmul_eq_mul, binProb]; ring
        _ = binTailLe n q₀ (K - g) := rfl
        _ ≤ 1 := binTailLe_le_one n hq0_pos.le hq0_lt1.le (K - g)
    have hpart2 : ∑ j ∈ Finset.Icc (K - g + 1) n,
          ∑ S₀ ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
            ((zeroSetCount C S₀ : ℝ) * (Q : ℝ) ^ j / (Q : ℝ) ^ K) *
              ((1 - q₀) ^ (n - j) * q₀ ^ j) ≤
        (Q : ℝ) ^ g * binTailGt n q₀ (K - g) := by
      rw [binTailGt, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      calc ∑ S₀ ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
            ((zeroSetCount C S₀ : ℝ) * (Q : ℝ) ^ j / (Q : ℝ) ^ K) *
              ((1 - q₀) ^ (n - j) * q₀ ^ j)
          ≤ ∑ _S₀ ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
              (Q : ℝ) ^ g * ((1 - q₀) ^ (n - j) * q₀ ^ j) := by
            apply Finset.sum_le_sum
            intro S₀ hS₀
            have hcard : S₀.card = j := (Finset.mem_powersetCard.mp hS₀).2
            have hprob_nn : 0 ≤ (1 - q₀) ^ (n - j) * q₀ ^ j := by
              have h1q : 0 ≤ 1 - q₀ := by linarith
              positivity
            apply mul_le_mul_of_nonneg_right _ hprob_nn
            by_cases hmid : j ≤ K + g - 1
            · have hle := zeroSetCount_le_mid C S₀ (hcard ▸ hmid)
              rw [hcard] at hle
              have hcast : (zeroSetCount C S₀ : ℝ) ≤ (Q : ℝ) ^ (K + g - j) := by
                calc (zeroSetCount C S₀ : ℝ)
                    ≤ ((Q ^ (K + g - j) - 1 : ℕ) : ℝ) := by exact_mod_cast hle
                  _ ≤ (Q ^ (K + g - j) : ℕ) := by exact_mod_cast Nat.sub_le _ 1
                  _ = (Q : ℝ) ^ (K + g - j) := by push_cast; rfl
              rw [div_le_iff₀ (by positivity)]
              have hQpow : (Q : ℝ) ^ (K + g - j) * (Q : ℝ) ^ j = (Q : ℝ) ^ g * (Q : ℝ) ^ K := by
                rw [← pow_add, ← pow_add]
                congr 1
                omega
              calc (zeroSetCount C S₀ : ℝ) * (Q : ℝ) ^ j
                  ≤ (Q : ℝ) ^ (K + g - j) * (Q : ℝ) ^ j :=
                    mul_le_mul_of_nonneg_right hcast (by positivity)
                _ = (Q : ℝ) ^ g * (Q : ℝ) ^ K := hQpow
            · push Not at hmid
              rw [zeroSetCount_eq_zero_large C S₀ (hcard ▸ hmid)]
              simp
        _ = (Q : ℝ) ^ g * binProb n q₀ j := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, binProb]; ring
    linarith

/-- Particular case of Lemma 2: if `g ≤ (K + 1) / 2` (i.e. `g ≤ ⌈K/2⌉`), choosing `j₁ = K / 2`
    gives the lower bound `(1 - Q^{-K/2}) Pr[J ≤ ⌊K/2⌋]`. -/
theorem lemma2_outer_count_half {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n K g : ℕ}
    (C : AbstractAGCode F n K g) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hg : g ≤ (K + 1) / 2) :
    let Q := Fintype.card F
    let Zt := Ztilde Q β
    let q₀ := q0Param Q β
    (1 - ((Q : ℝ) ^ ((K : ℝ) / 2))⁻¹) * binTailLe n q₀ (K / 2) ≤
      (∑ f ∈ Finset.univ.filter (fun f : Fin n → F => f ∈ C.code ∧ f ≠ 0), β ^ hammingWt f) /
        ((Q : ℝ) ^ K * Zt ^ n) := by
  intro Q Zt q₀
  have hj₁ : K / 2 ≤ K - g := by omega
  have hlow := (lemma2_outer_count C hβ0 hβ1 hj₁).1
  refine le_trans ?_ hlow
  have hQ2 : 2 ≤ Q := Fintype.one_lt_card
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast (by omega : 1 ≤ Q)
  have hQ_pos : (0 : ℝ) < Q := by positivity
  have hpow : (Q : ℝ) ^ ((K : ℝ) / 2) ≤ (Q : ℝ) ^ (K - K / 2) := by
    rw [← Real.rpow_natCast (Q : ℝ) (K - K / 2)]
    apply Real.rpow_le_rpow_of_exponent_le hQ1
    have : K ≤ 2 * (K - K / 2) := by omega
    have hcast : (K : ℝ) ≤ 2 * ((K - K / 2 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hinv : ((Q : ℝ) ^ (K - K / 2))⁻¹ ≤ ((Q : ℝ) ^ ((K : ℝ) / 2))⁻¹ :=
    inv_anti₀ (Real.rpow_pos_of_pos hQ_pos _) hpow
  have htail_nn : 0 ≤ binTailLe n q₀ (K / 2) := by
    apply Finset.sum_nonneg
    intro j _
    rw [binProb]
    have h1 := q0Param_pos hQ2 hβ0 hβ1
    have h2 := q0Param_lt_one hQ2 hβ0 hβ1
    have : 0 ≤ 1 - q₀ := by linarith
    positivity
  exact mul_le_mul_of_nonneg_right (by linarith) htail_nn

end

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation
