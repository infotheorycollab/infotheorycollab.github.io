import InfoTheory.PaperProofs.MrdAgreementProcessSupport.Defs

/-!
# Grassmannian Counting, q-Binomial Bounds, and Direct Families

Establishes:
- Exact cardinality of injective linear maps and of the Grassmannian `G(n, t)`.
- The q-binomial product formula (eq. `eq:N`) and Euler-product bounds (eq. `eq:between`).
- The subspace intersection probability bound (eq. `eq:meet`).
- Characterization and uniform sampling of ordered direct families of `t`-subspaces.
-/

namespace InfoTheory.PaperProofs.MrdAgreementProcess

open scoped BigOperators
open Classical

section Helpers

private lemma prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hih hfs (le_trans hfa hga)

private lemma one_le_prod_real {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  simpa using prod_le_prod_real s (f := fun _ => (1 : ℝ)) (g := f) (fun _ _ => by norm_num) hf

private lemma prod_le_one_real {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  simpa using prod_le_prod_real s (f := f) (g := fun _ => (1 : ℝ)) hf0 hf1

end Helpers

section GrassmannianCounting

variable {F : Type*} [Field F] [Fintype F]

/-- Cardinality of a finite-dimensional subspace `U` of `F^n` is `|F|^{dim U}`. -/
lemma card_submodule (n : ℕ) (U : Submodule F (Fin n → F)) :
    Fintype.card U = Fintype.card F ^ Module.finrank F U := by
  let b := Module.finBasis F U
  rw [Fintype.card_congr b.equivFun.toEquiv]
  simp

/-- Number of injective linear maps `F^t →ₗ F^n` is `∏_{i=0}^{t-1} (q^n - q^i)`. -/
lemma card_injective_linMap (t n : ℕ) :
    Fintype.card { f : LinMap F t n // Function.Injective f } =
      ∏ i ∈ Finset.range t, (Fintype.card F ^ n - Fintype.card F ^ i) := by
  induction t with
  | zero =>
    rw [Finset.prod_range_zero]
    have : Unique { f : LinMap F 0 n // Function.Injective f } :=
      ⟨⟨⟨0, fun x y _ => Subsingleton.elim x y⟩⟩, fun ⟨f, _⟩ => by
        apply Subtype.ext
        apply LinearMap.ext
        intro x
        rw [Subsingleton.elim x 0]
        exact map_zero f⟩
    exact Fintype.card_unique
  | succ t ih =>
    rw [Finset.prod_range_succ, ← ih]
    let emb : (Fin t → F) →ₗ[F] (Fin (t + 1) → F) :=
      { toFun := fun x => Fin.snoc x 0
        map_add' := fun x y => by ext i; refine Fin.lastCases ?_ ?_ i <;> simp
        map_smul' := fun c x => by ext i; refine Fin.lastCases ?_ ?_ i <;> simp }
    let eLast : Fin (t + 1) → F := Pi.single (Fin.last t) 1
    let restrict : { f : LinMap F (t + 1) n // Function.Injective f } →
        { f₀ : LinMap F t n // Function.Injective f₀ } :=
      fun ⟨f, hf⟩ => ⟨f.comp emb, hf.comp (fun x y h => by
        ext i
        have := congrFun h (Fin.castSucc i)
        simpa [emb] using this)⟩
    let SigmaT := (f₀ : { f₀ : LinMap F t n // Function.Injective f₀ }) ×
      { v : Fin n → F // v ∉ LinearMap.range f₀.1 }
    have hcard_sigma : Fintype.card SigmaT =
        Fintype.card { f₀ : LinMap F t n // Function.Injective f₀ } *
          (Fintype.card F ^ n - Fintype.card F ^ t) := by
      rw [Fintype.card_sigma]
      have hfib : ∀ f₀ : { f₀ : LinMap F t n // Function.Injective f₀ },
          Fintype.card { v : Fin n → F // v ∉ LinearMap.range f₀.1 } =
            Fintype.card F ^ n - Fintype.card F ^ t := by
        intro ⟨f₀, hf₀⟩
        have hdim : Module.finrank F (LinearMap.range f₀) = t := by
          rw [LinearMap.finrank_range_of_inj hf₀, Module.finrank_fin_fun]
        have hrcard : Fintype.card (LinearMap.range f₀) = Fintype.card F ^ t := by
          convert (card_submodule n (LinearMap.range f₀)).trans (by rw [hdim])
        have hcomp : Fintype.card { v : Fin n → F // v ∉ LinearMap.range f₀ } =
            Fintype.card (Fin n → F) - Fintype.card (LinearMap.range f₀) := by
          convert Fintype.card_subtype_compl (fun v => v ∈ LinearMap.range f₀)
        have htot : Fintype.card (Fin n → F) = Fintype.card F ^ n := by simp
        rw [hcomp, htot, hrcard]
      simp_rw [hfib]
      simp
    rw [← hcard_sigma]
    refine Fintype.card_congr ?_
    refine Equiv.ofBijective
      (fun f => ⟨restrict f, ⟨f.1 eLast, by
        intro hmem
        obtain ⟨x, hx⟩ := hmem
        have heq : f.1 (emb x) = f.1 eLast := hx
        have hxe := f.2 heq
        have hlast := congrFun hxe (Fin.last t)
        simp [emb, eLast] at hlast⟩⟩)
      ⟨?_, ?_⟩
    · intro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ h
      have h1 : restrict ⟨f₁, hf₁⟩ = restrict ⟨f₂, hf₂⟩ := congrArg Sigma.fst h
      have h2 : f₁ eLast = f₂ eLast := congrArg (fun p : SigmaT => p.2.1) h
      apply Subtype.ext
      apply LinearMap.ext
      intro x
      have hx : x = emb (Fin.init x) + x (Fin.last t) • eLast := by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp [emb, eLast]
        · intro j
          simp [emb, eLast, Fin.init]
      rw [hx, map_add, map_add, map_smul, map_smul, h2]
      have hr : f₁.comp emb = f₂.comp emb := congrArg Subtype.val h1
      have := LinearMap.congr_fun hr (Fin.init x)
      simpa using congrArg (· + x (Fin.last t) • f₂ eLast) this
    · rintro ⟨⟨f₀, hf₀⟩, ⟨v, hv⟩⟩
      let f : LinMap F (t + 1) n :=
        { toFun := fun x => f₀ (Fin.init x) + x (Fin.last t) • v
          map_add' := fun x y => by
            have hi : Fin.init (x + y) = Fin.init x + Fin.init y := by ext i; rfl
            rw [hi, map_add, Pi.add_apply, add_smul]
            abel
          map_smul' := fun c x => by
            have hi : Fin.init (c • x) = c • Fin.init x := by ext i; rfl
            rw [hi, map_smul, Pi.smul_apply, smul_add, smul_assoc]
            rfl }
      have hf_inj : Function.Injective f := by
        rw [injective_iff_map_eq_zero]
        intro x hx
        by_cases hc : x (Fin.last t) = 0
        · have h0 : f₀ (Fin.init x) = 0 := by simpa [f, hc] using hx
          have hi0 : Fin.init x = 0 := (injective_iff_map_eq_zero f₀).mp hf₀ _ h0
          ext i
          refine Fin.lastCases ?_ ?_ i
          · exact hc
          · intro j
            have := congrFun hi0 j
            simpa [Fin.init] using this
        · exfalso
          apply hv
          refine ⟨-(x (Fin.last t))⁻¹ • Fin.init x, ?_⟩
          have h1 : x (Fin.last t) • v = -f₀ (Fin.init x) := eq_neg_of_add_eq_zero_right hx
          rw [map_smul, neg_smul, ← smul_neg, ← h1, inv_smul_smul₀ hc]
      refine ⟨⟨f, hf_inj⟩, ?_⟩
      have hres : restrict ⟨f, hf_inj⟩ = ⟨f₀, hf₀⟩ := by
        apply Subtype.ext
        apply LinearMap.ext
        intro x
        have hi : Fin.init (emb x) = x := by ext i; simp [emb, Fin.init]
        have hl : emb x (Fin.last t) = 0 := by simp [emb]
        simp [restrict, f, hi, hl]
      refine Sigma.ext hres ?_
      refine (Subtype.heq_iff_coe_eq (fun y => by dsimp only; rw [hres])).mpr ?_
      have hi : Fin.init eLast = 0 := by
        ext i
        simp [eLast, Fin.init, Fin.castSucc_ne_last]
      have hl : eLast (Fin.last t) = 1 := by simp [eLast]
      simp [f, hi, hl]

/-- Product identity for the Grassmannian cardinality:
`|G(n, t)| * ∏_{i<t} (q^t - q^i) = ∏_{i<t} (q^n - q^i)`. -/
lemma card_grassmannian_mul (n t : ℕ) :
    Fintype.card (Grassmannian F n t) *
      (∏ i ∈ Finset.range t, (Fintype.card F ^ t - Fintype.card F ^ i)) =
    ∏ i ∈ Finset.range t, (Fintype.card F ^ n - Fintype.card F ^ i) := by
  rw [← card_injective_linMap t n]
  let rangeMap : { f : LinMap F t n // Function.Injective f } → Grassmannian F n t :=
    fun ⟨f, hf⟩ => ⟨LinearMap.range f, by rw [LinearMap.finrank_range_of_inj hf, Module.finrank_fin_fun]⟩
  have hfib : ∀ U : Grassmannian F n t,
      Fintype.card { f : { f : LinMap F t n // Function.Injective f } // rangeMap f = U } =
        ∏ i ∈ Finset.range t, (Fintype.card F ^ t - Fintype.card F ^ i) := by
    intro U
    rw [← card_injective_linMap t t]
    let eU : U.1 ≃ₗ[F] (Fin t → F) :=
      (Module.finBasis F U.1).equivFun.trans
        (LinearEquiv.funCongrLeft F F (finCongr U.2.symm))
    refine Fintype.card_congr ?_
    refine Equiv.ofBijective
      (fun ⟨⟨f, hf⟩, hrange⟩ => ⟨eU.toLinearMap.comp (f.codRestrict U.1 (fun x => by
          have : LinearMap.range f = U.1 := congrArg Subtype.val hrange
          rw [← this]
          exact LinearMap.mem_range_self f x)), by
        intro x y hxy
        have h1 := eU.injective hxy
        exact hf (congrArg Subtype.val h1)⟩)
      ⟨?_, ?_⟩
    · intro ⟨⟨f₁, hf₁⟩, hr₁⟩ ⟨⟨f₂, hf₂⟩, hr₂⟩ h
      apply Subtype.ext
      apply Subtype.ext
      apply LinearMap.ext
      intro x
      have h1 := LinearMap.congr_fun (congrArg Subtype.val h) x
      have h2 := eU.injective h1
      exact congrArg Subtype.val h2
    · intro ⟨g, hg⟩
      let f : LinMap F t n := U.1.subtype.comp (eU.symm.toLinearMap.comp g)
      have hf_inj : Function.Injective f :=
        U.1.injective_subtype.comp (eU.symm.injective.comp hg)
      have hbij : Function.Bijective g :=
        (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg, rfl⟩
      have hrange : LinearMap.range f = U.1 := by
        ext v
        constructor
        · rintro ⟨x, rfl⟩
          exact (eU.symm (g x)).2
        · intro hv
          obtain ⟨x, hx⟩ := hbij.2 (eU ⟨v, hv⟩)
          refine ⟨x, ?_⟩
          simp [f, hx]
      refine ⟨⟨⟨f, hf_inj⟩, Subtype.ext hrange⟩, ?_⟩
      apply Subtype.ext
      apply LinearMap.ext
      intro x
      dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [← eU.apply_symm_apply (g x)]
      congr 1
  have hsum' : Fintype.card { f : LinMap F t n // Function.Injective f } =
      ∑ U : Grassmannian F n t,
        Fintype.card { f : { f : LinMap F t n // Function.Injective f } // rangeMap f = U } := by
    rw [Fintype.card_eq_sum_ones]
    rw [← Finset.sum_fiberwise_of_maps_to (g := rangeMap) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [← Finset.card_eq_sum_ones, ← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact Equiv.subtypeEquivRight fun _ => by simp
  rw [hsum']
  simp [hfib]

lemma card_field_ge_two : 2 ≤ Fintype.card F :=
  Fintype.one_lt_card

lemma card_grassmannian_pos {n t : ℕ} (ht : t ≤ n) :
    0 < Fintype.card (Grassmannian F n t) := by
  have hmul := card_grassmannian_mul (F := F) n t
  have hpos : 0 < ∏ i ∈ Finset.range t, (Fintype.card F ^ n - Fintype.card F ^ i) := by
    refine Finset.prod_pos fun i hi => ?_
    have hit : i < t := Finset.mem_range.mp hi
    have hq : 1 < Fintype.card F := Fintype.one_lt_card
    have : Fintype.card F ^ i < Fintype.card F ^ n := Nat.pow_lt_pow_right hq (by omega)
    omega
  by_contra h0
  push Not at h0
  have hzero : Fintype.card (Grassmannian F n t) = 0 := Nat.eq_zero_of_le_zero h0
  rw [hzero, zero_mul] at hmul
  omega

/-- Exact product formula (eq. `eq:N`):
`|G(n, t)| = q^{t(n-t)} ∏_{i=0}^{t-1} (1 - q^{i-n}) / (1 - q^{i-t})`. -/
lemma card_grassmannian_eq_prod {n t : ℕ} (ht : t ≤ n) :
    (Fintype.card (Grassmannian F n t) : ℝ) =
      (Fintype.card F : ℝ) ^ (t * (n - t)) *
        ∏ i ∈ Finset.range t,
          (1 - (Fintype.card F : ℝ) ^ ((i : ℤ) - (n : ℤ))) /
          (1 - (Fintype.card F : ℝ) ^ ((i : ℤ) - (t : ℤ))) := by
  set q : ℕ := Fintype.card F
  have hq_ge2 : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hmul : (Fintype.card (Grassmannian F n t) : ℝ) *
      ∏ i ∈ Finset.range t, ((q : ℝ) ^ t - (q : ℝ) ^ i) =
      ∏ i ∈ Finset.range t, ((q : ℝ) ^ n - (q : ℝ) ^ i) := by
    have h := congrArg (Nat.cast (R := ℝ)) (card_grassmannian_mul (F := F) n t)
    push_cast at h
    have h1 : ∀ m, t ≤ m →
        (∏ i ∈ Finset.range t, ((q ^ m - q ^ i : ℕ) : ℝ)) =
        ∏ i ∈ Finset.range t, ((q : ℝ) ^ m - (q : ℝ) ^ i) := by
      intro m hm
      refine Finset.prod_congr rfl fun i hi => ?_
      have hit : i < t := Finset.mem_range.mp hi
      have hle : q ^ i ≤ q ^ m := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.cast_sub hle]
      push_cast
      rfl
    rw [h1 t le_rfl, h1 n ht] at h
    exact h
  have hden_pos : ∀ i ∈ Finset.range t, (0 : ℝ) < 1 - (q : ℝ) ^ ((i : ℤ) - (t : ℤ)) := by
    intro i hi
    have hit : i < t := Finset.mem_range.mp hi
    have hlt : (q : ℝ) ^ ((i : ℤ) - (t : ℤ)) < 1 := by
      rw [zpow_lt_one_iff_right₀ (by exact_mod_cast (by omega : 1 < q))]
      omega
    linarith
  have hfac : ∀ m, t ≤ m →
      ∏ i ∈ Finset.range t, ((q : ℝ) ^ m - (q : ℝ) ^ i) =
      (q : ℝ) ^ (t * m) * ∏ i ∈ Finset.range t, (1 - (q : ℝ) ^ ((i : ℤ) - (m : ℤ))) := by
    intro m _
    have h1 : ∏ i ∈ Finset.range t, ((q : ℝ) ^ m - (q : ℝ) ^ i) =
        ∏ i ∈ Finset.range t, ((q : ℝ) ^ m * (1 - (q : ℝ) ^ ((i : ℤ) - (m : ℤ)))) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_sub, mul_one, zpow_sub₀ hq_ne, zpow_natCast, zpow_natCast, mul_div_cancel₀ _ (pow_ne_zero m hq_ne)]
    rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm m t]
  rw [hfac t le_rfl, hfac n ht] at hmul
  have hden_ne : (q : ℝ) ^ (t * t) * ∏ i ∈ Finset.range t, (1 - (q : ℝ) ^ ((i : ℤ) - (t : ℤ))) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ hq_ne) (Finset.prod_ne_zero_iff.mpr fun i hi => ne_of_gt (hden_pos i hi))
  have hdiv : (Fintype.card (Grassmannian F n t) : ℝ) =
      ((q : ℝ) ^ (t * n) * ∏ i ∈ Finset.range t, (1 - (q : ℝ) ^ ((i : ℤ) - (n : ℤ)))) /
      ((q : ℝ) ^ (t * t) * ∏ i ∈ Finset.range t, (1 - (q : ℝ) ^ ((i : ℤ) - (t : ℤ)))) := by
    exact eq_div_of_mul_eq hden_ne hmul
  rw [hdiv, mul_div_mul_comm, Finset.prod_div_distrib]
  congr 1
  have hpow : t * n = t * (n - t) + t * t := by
    rw [← Nat.mul_add, Nat.sub_add_cancel ht]
  rw [hpow, pow_add, mul_div_cancel_right₀ _ (pow_ne_zero _ hq_ne)]

/-- Euler-type product lower bound: for any `q ≥ 2` and `t : ℕ`,
`1 / 4 < ∏_{i=1}^t (1 - q^{-i})`. -/
lemma euler_prod_gt_quarter {q : ℕ} (hq : 2 ≤ q) (t : ℕ) :
    (1 / 4 : ℝ) < ∏ i ∈ Finset.Icc 1 t, (1 - (q : ℝ) ^ (-(i : ℤ))) := by
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hmono : ∏ i ∈ Finset.Icc 1 t, (1 - (2 : ℝ) ^ (-(i : ℤ))) ≤
      ∏ i ∈ Finset.Icc 1 t, (1 - (q : ℝ) ^ (-(i : ℤ))) := by
    refine prod_le_prod_real _ (fun i _ => ?_) (fun i _ => ?_)
    · have h1 : (2 : ℝ) ^ (-(i : ℤ)) ≤ 1 := by
        rw [zpow_neg, zpow_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      linarith
    · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      have h1 : (2 : ℝ) ^ i ≤ (q : ℝ) ^ i := pow_le_pow_left₀ (by norm_num) hqR i
      have h2 : ((q : ℝ) ^ i)⁻¹ ≤ ((2 : ℝ) ^ i)⁻¹ := inv_anti₀ (by positivity) h1
      linarith
  suffices h2 : (1 / 4 : ℝ) < ∏ i ∈ Finset.Icc 1 t, (1 - (2 : ℝ) ^ (-(i : ℤ))) by
    linarith
  match t with
  | 0 => simp; norm_num
  | 1 => simp [Finset.Icc_self]; norm_num
  | 2 =>
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.prod_pair (by decide)]
    norm_num
  | t + 3 =>
    have htail : ∀ k : ℕ, (3 / 4 : ℝ) + (2 : ℝ) ^ (-((k + 2 : ℕ) : ℤ)) ≤
        ∏ i ∈ Finset.Icc 3 (k + 2), (1 - (2 : ℝ) ^ (-(i : ℤ))) := by
      intro k
      induction k with
      | zero =>
        simp
        norm_num
      | succ k ih =>
        have hIcc : Finset.Icc 3 (k + 3) = insert (k + 3) (Finset.Icc 3 (k + 2)) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hIcc, Finset.prod_insert (by simp)]
        have hpow : (2 : ℝ) ^ (-((k + 2 : ℕ) : ℤ)) = 2 * (2 : ℝ) ^ (-((k + 3 : ℕ) : ℤ)) := by
          rw [show (-((k + 2 : ℕ) : ℤ)) = 1 + (-((k + 3 : ℕ) : ℤ)) by omega,
            zpow_add₀ (by norm_num)]
          simp
        set u : ℝ := (2 : ℝ) ^ (-((k + 3 : ℕ) : ℤ))
        have hu_pos : 0 < u := by positivity
        have hu_le : u ≤ 1 / 8 := by
          have : (-((k + 3 : ℕ) : ℤ)) ≤ -3 := by omega
          calc u = (2 : ℝ) ^ (-((k + 3 : ℕ) : ℤ)) := rfl
            _ ≤ (2 : ℝ) ^ (-3 : ℤ) := zpow_le_zpow_right₀ (by norm_num) this
            _ = 1 / 8 := by norm_num
        have h1 : 0 ≤ 1 - u := by linarith
        have hstep : (3 / 4 : ℝ) + u ≤ (1 - u) * ((3 / 4 : ℝ) + 2 * u) := by nlinarith
        have hmul : (1 - u) * ((3 / 4 : ℝ) + (2 : ℝ) ^ (-((k + 2 : ℕ) : ℤ))) ≤
            (1 - u) * ∏ x ∈ Finset.Icc 3 (k + 2), (1 - (2 : ℝ) ^ (-(x : ℤ))) :=
          mul_le_mul_of_nonneg_left ih h1
        rw [hpow] at hmul
        exact le_trans hstep hmul
    have hsplit : Finset.Icc 1 (t + 3) = {1, 2} ∪ Finset.Icc 3 (t + 3) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hdisj : Disjoint ({1, 2} : Finset ℕ) (Finset.Icc 3 (t + 3)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
      simp only [Finset.mem_Icc] at hx2
      omega
    rw [hsplit, Finset.prod_union hdisj, Finset.prod_pair (by decide)]
    have ht' := htail (t + 1)
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(((t + 1) + 2 : ℕ) : ℤ)) := by positivity
    have hprod_ge : (3 / 4 : ℝ) < ∏ i ∈ Finset.Icc 3 (t + 3), (1 - (2 : ℝ) ^ (-(i : ℤ))) := by
      have : (t + 1) + 2 = t + 3 := by omega
      rw [this] at ht' hpos
      linarith
    have h12 : (1 - (2 : ℝ) ^ (-((1 : ℕ) : ℤ))) * (1 - (2 : ℝ) ^ (-((2 : ℕ) : ℤ))) = 3 / 8 := by
      norm_num
    rw [h12]
    linarith

/-- Lower and upper bounds on `|G(n, t)|`: `q^{t(n-t)} ≤ |G(n, t)| < 4 q^{t(n-t)}`. -/
lemma card_grassmannian_bounds {n t : ℕ} (ht : t ≤ n) :
    (Fintype.card F : ℝ) ^ (t * (n - t)) ≤ (Fintype.card (Grassmannian F n t) : ℝ) ∧
    (Fintype.card (Grassmannian F n t) : ℝ) < 4 * (Fintype.card F : ℝ) ^ (t * (n - t)) := by
  rw [card_grassmannian_eq_prod ht]
  set q : ℕ := Fintype.card F
  have hq_ge2 : 2 ≤ q := Fintype.one_lt_card
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hpow_pos : (0 : ℝ) < (q : ℝ) ^ (t * (n - t)) := by positivity
  constructor
  · have hprod_ge1 : 1 ≤ ∏ i ∈ Finset.range t,
        (1 - (q : ℝ) ^ ((i : ℤ) - (n : ℤ))) / (1 - (q : ℝ) ^ ((i : ℤ) - (t : ℤ))) := by
      refine one_le_prod_real _ fun i hi => ?_
      have hit : i < t := Finset.mem_range.mp hi
      have hden_pos : 0 < 1 - (q : ℝ) ^ ((i : ℤ) - (t : ℤ)) := by
        have : (q : ℝ) ^ ((i : ℤ) - (t : ℤ)) < 1 :=
          (zpow_lt_one_iff_right₀ hq_gt1).mpr (by omega)
        linarith
      rw [one_le_div hden_pos]
      have hle : (q : ℝ) ^ ((i : ℤ) - (n : ℤ)) ≤ (q : ℝ) ^ ((i : ℤ) - (t : ℤ)) :=
        zpow_le_zpow_right₀ (le_of_lt hq_gt1) (by omega)
      linarith
    nlinarith
  · have hnum_le1 : ∏ i ∈ Finset.range t, (1 - (q : ℝ) ^ ((i : ℤ) - (n : ℤ))) ≤ 1 := by
      refine prod_le_one_real _ (fun i hi => ?_) (fun i _ => ?_)
      · have hit : i < t := Finset.mem_range.mp hi
        have : (q : ℝ) ^ ((i : ℤ) - (n : ℤ)) ≤ 1 :=
          (zpow_le_one_iff_right₀ hq_gt1).mpr (by omega)
        linarith
      · have : (0 : ℝ) ≤ (q : ℝ) ^ ((i : ℤ) - (n : ℤ)) := by positivity
        linarith
    have hden_eq : ∏ i ∈ Finset.range t, (1 - (q : ℝ) ^ ((i : ℤ) - (t : ℤ))) =
        ∏ j ∈ Finset.Icc 1 t, (1 - (q : ℝ) ^ (-(j : ℤ))) := by
      refine Finset.prod_bij (fun i _ => t - i) ?_ ?_ ?_ ?_
      · intro i hi
        have hit : i < t := Finset.mem_range.mp hi
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro i₁ hi₁ i₂ hi₂ h
        have h1 : i₁ < t := Finset.mem_range.mp hi₁
        have h2 : i₂ < t := Finset.mem_range.mp hi₂
        omega
      · intro j hj
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjt : j ≤ t := (Finset.mem_Icc.mp hj).2
        exact ⟨t - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i hi
        have hit : i < t := Finset.mem_range.mp hi
        congr 2
        omega
    have hden_gt : (1 / 4 : ℝ) < ∏ i ∈ Finset.range t, (1 - (q : ℝ) ^ ((i : ℤ) - (t : ℤ))) := by
      rw [hden_eq]
      exact euler_prod_gt_quarter hq_ge2 t
    rw [Finset.prod_div_distrib]
    have hquot_lt4 :
        (∏ i ∈ Finset.range t, (1 - (q : ℝ) ^ ((i : ℤ) - (n : ℤ)))) /
        (∏ i ∈ Finset.range t, (1 - (q : ℝ) ^ ((i : ℤ) - (t : ℤ)))) < 4 := by
      rw [div_lt_iff₀ (by linarith)]
      linarith
    nlinarith

/-- Equation `eq:between`: `q^{t(n-t) - m} ≤ λ < 4 q^{t(n-t) - m}`. -/
lemma lambdaParam_bounds {n m t : ℕ} (ht : t ≤ n) :
    (Fintype.card F : ℝ) ^ (((t * (n - t) : ℕ) : ℤ) - (m : ℤ)) ≤ lambdaParam F n m t ∧
    lambdaParam F n m t < 4 * (Fintype.card F : ℝ) ^ (((t * (n - t) : ℕ) : ℤ) - (m : ℤ)) := by
  unfold lambdaParam
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hQ_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ m := by positivity
  have hzpow : (Fintype.card F : ℝ) ^ (((t * (n - t) : ℕ) : ℤ) - (m : ℤ)) =
      (Fintype.card F : ℝ) ^ (t * (n - t)) / (Fintype.card F : ℝ) ^ m := by
    rw [zpow_sub₀ (ne_of_gt hq_pos), zpow_natCast, zpow_natCast]
  rw [hzpow]
  obtain ⟨hlo, hhi⟩ := card_grassmannian_bounds (F := F) ht
  constructor
  · exact div_le_div_of_nonneg_right hlo (le_of_lt hQ_pos)
  · rw [← mul_div_assoc]
    exact div_lt_div_of_pos_right hhi hQ_pos

omit [Fintype F] in
/-- For any two nonzero vectors `w, v ∈ F^n`, there is a linear automorphism sending `w` to `v`. -/
lemma exists_linearEquiv_map_eq {n : ℕ} {w v : Fin n → F} (hw : w ≠ 0) (hv : v ≠ 0) :
    ∃ φ : (Fin n → F) ≃ₗ[F] (Fin n → F), φ w = v := by
  let Lw : Submodule F (Fin n → F) := Submodule.span F {w}
  let Lv : Submodule F (Fin n → F) := Submodule.span F {v}
  obtain ⟨Kw, hKw⟩ := Submodule.exists_isCompl Lw
  obtain ⟨Kv, hKv⟩ := Submodule.exists_isCompl Lv
  have hLw : Module.finrank F Lw = 1 := finrank_span_singleton hw
  have hLv : Module.finrank F Lv = 1 := finrank_span_singleton hv
  have hdimK : Module.finrank F Kw = Module.finrank F Kv := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hKw
    have h2 := Submodule.finrank_add_eq_of_isCompl hKv
    omega
  let eK : Kw ≃ₗ[F] Kv := LinearEquiv.ofFinrankEq Kw Kv hdimK
  -- Build `eL : Lw ≃ₗ[F] Lv` sending `w` to `v` via `F ≃ₗ Lw` and `F ≃ₗ Lv`.
  let mkLine : ∀ (u : Fin n → F), u ≠ 0 → F ≃ₗ[F] (Submodule.span F {u}) := fun u hu =>
    LinearEquiv.ofBijective
      ((LinearMap.toSpanSingleton F (Fin n → F) u).codRestrict (Submodule.span F {u})
        (fun c => Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton u))))
      ⟨fun c₁ c₂ h => by
        have h1 : c₁ • u = c₂ • u := congrArg Subtype.val h
        have h2 : (c₁ - c₂) • u = 0 := by rw [sub_smul, h1, sub_self]
        rcases smul_eq_zero.mp h2 with hc | h0
        · exact sub_eq_zero.mp hc
        · exact absurd h0 hu,
      fun ⟨y, hy⟩ => by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
        exact ⟨c, Subtype.ext rfl⟩⟩
  let eLw : F ≃ₗ[F] Lw := mkLine w hw
  let eLv : F ≃ₗ[F] Lv := mkLine v hv
  let eL : Lw ≃ₗ[F] Lv := eLw.symm.trans eLv
  have heLw : (eL ⟨w, Submodule.subset_span (Set.mem_singleton w)⟩ : Fin n → F) = v := by
    have h1 : eLw 1 = ⟨w, Submodule.subset_span (Set.mem_singleton w)⟩ := by
      apply Subtype.ext; change (1 : F) • w = w; simp
    have h2 : eLv 1 = ⟨v, Submodule.subset_span (Set.mem_singleton v)⟩ := by
      apply Subtype.ext; change (1 : F) • v = v; simp
    rw [← h1]
    change (eLv (eLw.symm (eLw 1)) : Fin n → F) = v
    rw [eLw.symm_apply_apply, h2]
  let φ : (Fin n → F) ≃ₗ[F] (Fin n → F) :=
    (Submodule.prodEquivOfIsCompl Lw Kw hKw).symm.trans
      ((eL.prodCongr eK).trans (Submodule.prodEquivOfIsCompl Lv Kv hKv))
  refine ⟨φ, ?_⟩
  have hpre : (Submodule.prodEquivOfIsCompl Lw Kw hKw).symm w =
      (⟨w, Submodule.subset_span (Set.mem_singleton w)⟩, 0) := by
    apply (Submodule.prodEquivOfIsCompl Lw Kw hKw).injective
    rw [LinearEquiv.apply_symm_apply]
    change w = w + (0 : Fin n → F)
    simp
  change (Submodule.prodEquivOfIsCompl Lv Kv hKv)
    ((eL.prodCongr eK) ((Submodule.prodEquivOfIsCompl Lw Kw hKw).symm w)) = v
  rw [hpre]
  change (eL ⟨w, Submodule.subset_span (Set.mem_singleton w)⟩ : Fin n → F) +
    (eK 0 : Fin n → F) = v
  rw [heLw, map_zero, Submodule.coe_zero, add_zero]

/-- Every nonzero vector `v ∈ F^n` lies in the same number of `t`-subspaces, namely
`|G(n, t)| * (q^t - 1) / (q^n - 1)` (written multiplicatively). -/
lemma card_grassmannian_mem_vec {n t : ℕ} (v : Fin n → F) (hv : v ≠ 0) :
    Fintype.card { U : Grassmannian F n t // v ∈ U.1 } * (Fintype.card F ^ n - 1) =
      Fintype.card (Grassmannian F n t) * (Fintype.card F ^ t - 1) := by
  have hconst : ∀ w : Fin n → F, w ≠ 0 →
      Fintype.card { U : Grassmannian F n t // w ∈ U.1 } =
        Fintype.card { U : Grassmannian F n t // v ∈ U.1 } := by
    intro w hw
    obtain ⟨φ, hφw⟩ := exists_linearEquiv_map_eq hw hv
    refine Fintype.card_congr ?_
    refine Equiv.ofBijective
      (fun ⟨U, hU⟩ => ⟨⟨U.1.map φ.toLinearMap, by
          rw [LinearEquiv.finrank_map_eq, U.2]⟩, ⟨w, hU, hφw⟩⟩)
      ⟨?_, ?_⟩
    · intro ⟨U₁, _⟩ ⟨U₂, _⟩ h
      have hmap : U₁.1.map φ.toLinearMap = U₂.1.map φ.toLinearMap :=
        congrArg (fun x => x.1.1) h
      apply Subtype.ext
      apply Subtype.ext
      ext x
      constructor
      · intro hx
        have : φ x ∈ U₂.1.map φ.toLinearMap := hmap ▸ ⟨x, hx, rfl⟩
        obtain ⟨y, hy, hyx⟩ := this
        exact φ.injective hyx ▸ hy
      · intro hx
        have : φ x ∈ U₁.1.map φ.toLinearMap := hmap.symm ▸ ⟨x, hx, rfl⟩
        obtain ⟨y, hy, hyx⟩ := this
        exact φ.injective hyx ▸ hy
    · rintro ⟨U, hU⟩
      let U' : Grassmannian F n t := ⟨U.1.map φ.symm.toLinearMap, by
        rw [LinearEquiv.finrank_map_eq, U.2]⟩
      have hwU' : w ∈ U'.1 := ⟨v, hU, by rw [← hφw]; exact φ.symm_apply_apply w⟩
      refine ⟨⟨U', hwU'⟩, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      ext x
      simp [U']
  let P := { p : { w : Fin n → F // w ≠ 0 } × Grassmannian F n t // p.1.1 ∈ p.2.1 }
  have h1 : Fintype.card P =
      (Fintype.card F ^ n - 1) * Fintype.card { U : Grassmannian F n t // v ∈ U.1 } := by
    have heq : P ≃ (w : { w : Fin n → F // w ≠ 0 }) × { U : Grassmannian F n t // w.1 ∈ U.1 } :=
      { toFun := fun ⟨⟨w, U⟩, h⟩ => ⟨w, ⟨U, h⟩⟩
        invFun := fun ⟨w, ⟨U, h⟩⟩ => ⟨⟨w, U⟩, h⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heq, Fintype.card_sigma]
    have hcard_nz : Fintype.card { w : Fin n → F // w ≠ 0 } = Fintype.card F ^ n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      simp
    simp_rw [fun w : { w : Fin n → F // w ≠ 0 } => hconst w.1 w.2]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard_nz]
  have h2 : Fintype.card P =
      Fintype.card (Grassmannian F n t) * (Fintype.card F ^ t - 1) := by
    have heq : P ≃ (U : Grassmannian F n t) × { w : U.1 // w.1 ≠ 0 } :=
      { toFun := fun ⟨⟨⟨w, hw⟩, U⟩, h⟩ => ⟨U, ⟨⟨w, h⟩, hw⟩⟩
        invFun := fun ⟨U, ⟨⟨w, h⟩, hw⟩⟩ => ⟨⟨⟨w, hw⟩, U⟩, h⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heq, Fintype.card_sigma]
    have hfib : ∀ U : Grassmannian F n t,
        Fintype.card { w : U.1 // w.1 ≠ 0 } = Fintype.card F ^ t - 1 := by
      intro U
      have hne : Fintype.card { w : U.1 // w ≠ 0 } = Fintype.card U.1 - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      have hcardU : Fintype.card U.1 = Fintype.card F ^ t := by
        rw [card_submodule, U.2]
      rw [← hcardU, ← hne]
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun w => ?_)
      exact ⟨fun h h0 => h (congrArg Subtype.val h0), fun h h0 => h (Subtype.ext h0)⟩
    simp_rw [hfib]
    simp
  linarith

/-- Equation `eq:meet`: for a fixed `a`-dimensional subspace `S` and a uniform `t`-subspace `W`,
`Pr(W ⊓ S ≠ ⊥) ≤ (q^a - 1)(q^t - 1) / (q^n - 1) ≤ 2 q^{a + t - n}`. -/
lemma prob_meet_subspace_le {n t a : ℕ} (hn : 1 ≤ n) (ht : t ≤ n)
    (S : Submodule F (Fin n → F)) (hS : Module.finrank F S = a) :
    ((Finset.univ.filter (fun W : Grassmannian F n t => W.1 ⊓ S ≠ ⊥)).card : ℝ) /
      (Fintype.card (Grassmannian F n t) : ℝ) ≤
      (((Fintype.card F : ℝ) ^ a - 1) * ((Fintype.card F : ℝ) ^ t - 1)) /
        ((Fintype.card F : ℝ) ^ n - 1) ∧
    (((Fintype.card F : ℝ) ^ a - 1) * ((Fintype.card F : ℝ) ^ t - 1)) /
      ((Fintype.card F : ℝ) ^ n - 1) ≤
      2 * (Fintype.card F : ℝ) ^ ((a : ℤ) + (t : ℤ) - (n : ℤ)) := by
  set q : ℕ := Fintype.card F
  have hq_ge2 : 2 ≤ q := Fintype.one_lt_card
  have hG_pos : (0 : ℝ) < (Fintype.card (Grassmannian F n t) : ℝ) := by
    exact_mod_cast card_grassmannian_pos (F := F) ht
  have hqn_gt1 : 1 < q ^ n := one_lt_pow₀ (by omega) (by omega)
  have hqn_sub_pos : (0 : ℝ) < (q : ℝ) ^ n - 1 := by
    have : (1 : ℝ) < (q : ℝ) ^ n := by exact_mod_cast hqn_gt1
    linarith
  constructor
  · have hcard_le :
        (Finset.univ.filter (fun W : Grassmannian F n t => W.1 ⊓ S ≠ ⊥)).card * (q ^ n - 1) ≤
          (q ^ a - 1) * (Fintype.card (Grassmannian F n t) * (q ^ t - 1)) := by
      have hsub : (Finset.univ.filter (fun W : Grassmannian F n t => W.1 ⊓ S ≠ ⊥)) ⊆
          (Finset.univ.filter (fun v : S => v.1 ≠ 0)).biUnion
            (fun v => Finset.univ.filter (fun W : Grassmannian F n t => v.1 ∈ W.1)) := by
        intro W hW
        have hne : W.1 ⊓ S ≠ ⊥ := (Finset.mem_filter.mp hW).2
        obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
        rw [Finset.mem_biUnion]
        exact ⟨⟨v, hv_mem.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_ne⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_mem.1⟩⟩
      calc (Finset.univ.filter (fun W : Grassmannian F n t => W.1 ⊓ S ≠ ⊥)).card * (q ^ n - 1)
          ≤ ((Finset.univ.filter (fun v : S => v.1 ≠ 0)).biUnion
              (fun v => Finset.univ.filter (fun W : Grassmannian F n t => v.1 ∈ W.1))).card *
              (q ^ n - 1) := Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
        _ ≤ (∑ v ∈ Finset.univ.filter (fun v : S => v.1 ≠ 0),
              (Finset.univ.filter (fun W : Grassmannian F n t => v.1 ∈ W.1)).card) *
              (q ^ n - 1) := Nat.mul_le_mul_right _ Finset.card_biUnion_le
        _ = ∑ v ∈ Finset.univ.filter (fun v : S => v.1 ≠ 0),
              ((Finset.univ.filter (fun W : Grassmannian F n t => v.1 ∈ W.1)).card * (q ^ n - 1)) := by
            rw [Finset.sum_mul]
        _ = ∑ v ∈ Finset.univ.filter (fun v : S => v.1 ≠ 0),
              (Fintype.card (Grassmannian F n t) * (q ^ t - 1)) := by
            refine Finset.sum_congr rfl fun v hv => ?_
            have hv_ne : v.1 ≠ 0 := (Finset.mem_filter.mp hv).2
            rw [← Fintype.card_subtype]
            exact card_grassmannian_mem_vec v.1 hv_ne
        _ = (Finset.univ.filter (fun v : S => v.1 ≠ 0)).card *
              (Fintype.card (Grassmannian F n t) * (q ^ t - 1)) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ = (q ^ a - 1) * (Fintype.card (Grassmannian F n t) * (q ^ t - 1)) := by
            congr 1
            rw [← Fintype.card_subtype]
            have hne : Fintype.card { v : S // v ≠ 0 } = Fintype.card S - 1 := by
              rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
            have hcardS : Fintype.card S = q ^ a := by rw [card_submodule, hS]
            rw [← hcardS, ← hne]
            refine Fintype.card_congr (Equiv.subtypeEquivRight fun v => ?_)
            exact ⟨fun h h0 => h (congrArg Subtype.val h0), fun h h0 => h (Subtype.ext h0)⟩
    have hR : ((Finset.univ.filter (fun W : Grassmannian F n t => W.1 ⊓ S ≠ ⊥)).card : ℝ) *
        ((q : ℝ) ^ n - 1) ≤
        ((q : ℝ) ^ a - 1) * ((Fintype.card (Grassmannian F n t) : ℝ) * ((q : ℝ) ^ t - 1)) := by
      have h := Nat.cast_le (α := ℝ).mpr hcard_le
      have h1 : 1 ≤ q ^ n := Nat.one_le_pow _ _ (by omega)
      have h2 : 1 ≤ q ^ a := Nat.one_le_pow _ _ (by omega)
      have h3 : 1 ≤ q ^ t := Nat.one_le_pow _ _ (by omega)
      simp only [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3,
        Nat.cast_pow, Nat.cast_one] at h
      exact h
    rw [div_le_div_iff₀ hG_pos hqn_sub_pos]
    linarith
  · have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hqn_ge2 : (2 : ℝ) ≤ (q : ℝ) ^ n := by
      have : 2 ≤ q ^ n := le_trans hq_ge2 (Nat.le_self_pow (by omega) q)
      exact_mod_cast this
    have hden : (q : ℝ) ^ n / 2 ≤ (q : ℝ) ^ n - 1 := by linarith
    have hnum : ((q : ℝ) ^ a - 1) * ((q : ℝ) ^ t - 1) ≤ (q : ℝ) ^ a * (q : ℝ) ^ t := by
      have ha : (1 : ℝ) ≤ (q : ℝ) ^ a := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ q))
      have ht' : (1 : ℝ) ≤ (q : ℝ) ^ t := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ q))
      nlinarith
    have hzpow : 2 * (q : ℝ) ^ ((a : ℤ) + (t : ℤ) - (n : ℤ)) =
        ((q : ℝ) ^ a * (q : ℝ) ^ t) / ((q : ℝ) ^ n / 2) := by
      rw [zpow_sub₀ (ne_of_gt hq_pos), zpow_add₀ (ne_of_gt hq_pos), zpow_natCast, zpow_natCast,
        zpow_natCast]
      field_simp
    rw [hzpow]
    calc (((q : ℝ) ^ a - 1) * ((q : ℝ) ^ t - 1)) / ((q : ℝ) ^ n - 1)
        ≤ ((q : ℝ) ^ a * (q : ℝ) ^ t) / ((q : ℝ) ^ n - 1) :=
          div_le_div_of_nonneg_right hnum (le_of_lt hqn_sub_pos)
      _ ≤ ((q : ℝ) ^ a * (q : ℝ) ^ t) / ((q : ℝ) ^ n / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden

end GrassmannianCounting

section DirectFamilies

variable {F : Type*} [Field F]

/-- An ordered family `U : Fin s → Grassmannian F n t` is direct if its sum has dimension `s * t`. -/
def IsDirectFamily {n t s : ℕ} (U : Fin s → Grassmannian F n t) : Prop :=
  Module.finrank F ↥(⨆ i : Fin s, (U i).1) = s * t

/-- Block embedding `(Fin s → Fin t → F) ≃ₗ (Fin (s * t) → F)`. -/
noncomputable def blockLinEquiv (F : Type*) [Field F] (s t : ℕ) :
    (Fin s → Fin t → F) ≃ₗ[F] (Fin (s * t) → F) :=
  (LinearEquiv.curry F F (Fin s) (Fin t)).symm.trans
    (LinearEquiv.funCongrLeft F F finProdFinEquiv.symm)

/-- The `i`-th block of a linear map `M : (Fin s → Fin t → F) →ₗ (Fin n → F)`. -/
noncomputable def blockOf {n t s : ℕ} (M : (Fin s → Fin t → F) →ₗ[F] (Fin n → F))
    (i : Fin s) : LinMap F t n :=
  M.comp (LinearMap.single F (fun _ : Fin s => Fin t → F) i)

/-- The range of a block map `M` is the supremum of the ranges of its blocks. -/
lemma range_eq_iSup_blockOf {n t s : ℕ} (M : (Fin s → Fin t → F) →ₗ[F] (Fin n → F)) :
    LinearMap.range M = ⨆ i : Fin s, LinearMap.range (blockOf M i) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    have hx : x = ∑ i : Fin s, Pi.single i (x i) := by
      ext j k
      rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro c _ hcj
        simp [Pi.single_eq_of_ne (Ne.symm hcj)]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    show M x ∈ ⨆ i : Fin s, LinearMap.range (blockOf M i)
    rw [hx, map_sum]
    refine Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ?_
    exact ⟨x i, rfl⟩
  · rw [iSup_le_iff]
    intro i _ hv
    obtain ⟨v, rfl⟩ := hv
    exact ⟨Pi.single i v, rfl⟩

/-- If `M : (Fin s → Fin t → F) →ₗ F^n` is injective, its block ranges form a direct family. -/
lemma isDirectFamily_of_injective {n t s : ℕ}
    (M : (Fin s → Fin t → F) →ₗ[F] (Fin n → F)) (hM : Function.Injective M) :
    IsDirectFamily (fun i : Fin s =>
      ⟨LinearMap.range (blockOf M i), by
        have hinj : Function.Injective (blockOf M i) :=
          hM.comp (Pi.single_injective (M := fun _ : Fin s => Fin t → F) i)
        rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]⟩) := by
  unfold IsDirectFamily
  change Module.finrank F ↥(⨆ i : Fin s, LinearMap.range (blockOf M i)) = s * t
  rw [← range_eq_iSup_blockOf M, LinearMap.finrank_range_of_inj hM]
  simp [Module.finrank_pi_fintype]

/-- Every ordered direct family `U : Fin s → G(n, t)` has the exact same number of injective
block parametrizations `M : (Fin s → Fin t → F) →ₗ F^n`, namely `(∏_{i<t} (q^t - q^i))^s`. -/
lemma card_injective_block_fiber [Fintype F] {n t s : ℕ}
    (U : Fin s → Grassmannian F n t) (hU : IsDirectFamily U) :
    Fintype.card { M : (Fin s → Fin t → F) →ₗ[F] (Fin n → F) //
      Function.Injective M ∧ ∀ i : Fin s, LinearMap.range (blockOf M i) = (U i).1 } =
      (∏ i ∈ Finset.range t, (Fintype.card F ^ t - Fintype.card F ^ i)) ^ s := by
  have hcard_single : ∀ i : Fin s,
      Fintype.card { f : LinMap F t n // Function.Injective f ∧ LinearMap.range f = (U i).1 } =
        ∏ j ∈ Finset.range t, (Fintype.card F ^ t - Fintype.card F ^ j) := by
    intro i
    rw [← card_injective_linMap t t]
    let eU : (U i).1 ≃ₗ[F] (Fin t → F) :=
      (Module.finBasis F (U i).1).equivFun.trans
        (LinearEquiv.funCongrLeft F F (finCongr (U i).2.symm))
    refine Fintype.card_congr ?_
    refine Equiv.ofBijective
      (fun ⟨f, hf, hrange⟩ => ⟨eU.toLinearMap.comp (f.codRestrict (U i).1 (fun x =>
        hrange ▸ LinearMap.mem_range_self f x)), fun x y hxy =>
        hf (congrArg Subtype.val (eU.injective hxy))⟩)
      ⟨?_, ?_⟩
    · intro ⟨f₁, _, _⟩ ⟨f₂, _, _⟩ h
      apply Subtype.ext
      apply LinearMap.ext
      intro x
      exact congrArg Subtype.val (eU.injective (LinearMap.congr_fun (congrArg Subtype.val h) x))
    · intro ⟨g, hg⟩
      let f : LinMap F t n := (U i).1.subtype.comp (eU.symm.toLinearMap.comp g)
      have hf_inj : Function.Injective f :=
        (U i).1.injective_subtype.comp (eU.symm.injective.comp hg)
      have hbij : Function.Bijective g :=
        (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg, rfl⟩
      have hrange : LinearMap.range f = (U i).1 := by
        ext v
        constructor
        · rintro ⟨x, rfl⟩; exact (eU.symm (g x)).2
        · intro hv
          obtain ⟨x, hx⟩ := hbij.2 (eU ⟨v, hv⟩)
          exact ⟨x, by simp [f, hx]⟩
      refine ⟨⟨f, hf_inj, hrange⟩, ?_⟩
      apply Subtype.ext
      apply LinearMap.ext
      intro x
      dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [← eU.apply_symm_apply (g x)]
      congr 1
  have hprod : Fintype.card (∀ i : Fin s,
      { f : LinMap F t n // Function.Injective f ∧ LinearMap.range f = (U i).1 }) =
      (∏ j ∈ Finset.range t, (Fintype.card F ^ t - Fintype.card F ^ j)) ^ s := by
    rw [Fintype.card_pi]
    simp [hcard_single]
  rw [← hprod]
  refine Fintype.card_congr ?_
  refine Equiv.ofBijective
    (fun ⟨M, hM, hrange⟩ i => ⟨blockOf M i,
      hM.comp (Pi.single_injective (M := fun _ : Fin s => Fin t → F) i), hrange i⟩)
    ⟨?_, ?_⟩
  · intro ⟨M₁, _, _⟩ ⟨M₂, _, _⟩ h
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    have hx : x = ∑ i : Fin s, Pi.single i (x i) := by
      ext j k
      rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro c _ hcj
        simp [Pi.single_eq_of_ne (Ne.symm hcj)]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rw [hx, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : blockOf M₁ i = blockOf M₂ i := congrArg Subtype.val (congrFun h i)
    exact LinearMap.congr_fun hi (x i)
  · intro fs
    let M : (Fin s → Fin t → F) →ₗ[F] (Fin n → F) :=
      LinearMap.lsum F (fun _ : Fin s => Fin t → F) F (fun i => (fs i).1)
    have hblock : ∀ i : Fin s, blockOf M i = (fs i).1 := by
      intro i
      apply LinearMap.ext
      intro v
      simp only [blockOf, M, LinearMap.comp_apply, LinearMap.single_apply, LinearMap.lsum_apply,
        LinearMap.sum_apply, LinearMap.proj_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        rw [Pi.single_eq_of_ne hji, map_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have hrange : LinearMap.range M = ⨆ i : Fin s, (U i).1 := by
      rw [range_eq_iSup_blockOf M]
      congr 1
      ext i
      rw [hblock i, (fs i).2.2]
    have hM_inj : Function.Injective M := by
      have hdim_range : Module.finrank F (LinearMap.range M) = s * t := by
        rw [hrange]; exact hU
      have hdim_dom : Module.finrank F (Fin s → Fin t → F) = s * t := by
        simp [Module.finrank_pi_fintype]
      have hrn := LinearMap.finrank_range_add_finrank_ker M
      have hker0 : Module.finrank F (LinearMap.ker M) = 0 := by omega
      exact LinearMap.ker_eq_bot.mp ((Submodule.finrank_eq_zero).mp hker0)
    refine ⟨⟨M, hM_inj, fun i => by rw [hblock i, (fs i).2.2]⟩, ?_⟩
    funext i
    apply Subtype.ext
    exact hblock i

end DirectFamilies

end InfoTheory.PaperProofs.MrdAgreementProcess
