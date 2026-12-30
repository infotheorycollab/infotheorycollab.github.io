import InfoTheory.PaperProofs.GilbertVarshamovStoppedSieveSupport.StoppedSieve
import InfoTheory.PaperProofs.GilbertVarshamovStoppedSieveSupport.ReturnBounds

/-!
# Exponential Marked Total-Variation and Minimum-Distance CDF (Theorem 1)

Formalizes Theorem 1 (`thm:exp-tv`):
- Marked total-variation bound (`eq:marked-tv`):
  `d_TV({(x, G x) : x ∈ L₀, G x ∈ K}, {(x, Z x) : x ∈ L₀, Z x ∈ K}) ≤ exp(-c n)`
  whenever `t / n ∈ [θ₁, θ₂] ⊂ (0, 1 - 1/q)` and `|L₀| a ≤ ε n`.
- Uniform minimum-distance CDF bound (`eq:cdf-exp`):
  `sup_{t ≥ 0} |Pr[d_min(C) > t] - Pr[min_{i ≤ N} wt(Z_i) > t]| ≤ exp(-c' n)`
  uniformly over `m / n ∈ [R₁, R₂] ⊂ (0, 1)`.
-/

namespace InfoTheory.PaperProofs.GilbertVarshamovStoppedSieve

open scoped BigOperators Classical
open Finset Filter Topology

section ExponentialTV

noncomputable local instance instFintypeLinMapQ {F V W : Type*}
    [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V]
    [AddCommGroup W] [Module F W] [Fintype W] :
    Fintype (V →ₗ[F] W) :=
  haveI : Finite (V →ₗ[F] W) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  Fintype.ofFinite _

/-- A set `L₀ ⊆ F^m` is projective if it contains no zero vector and no two distinct vectors
are scalar multiples of each other. -/
def IsProjectiveSet {F : Type*} [Field F] {m : ℕ} (L₀ : Finset (Fin m → F)) : Prop :=
  (∀ x ∈ L₀, x ≠ 0) ∧ (∀ x ∈ L₀, ∀ y ∈ L₀, x ≠ y → ∀ c : F, c • x ≠ y)

/-- Linear generator maps `F^m →ₗ F^n`. -/
abbrev GenQ (F : Type*) [Field F] (m n : ℕ) := (Fin m → F) →ₗ[F] (Fin n → F)

/-- Marked low-weight set `{(x, f x) : x ∈ L₀, f x ∈ K}`. -/
noncomputable def markedHits {F : Type*} [Fintype F] [Zero F] {m n : ℕ}
    (L₀ : Finset (Fin m → F)) (t : ℕ) (f : ↥L₀ → (Fin n → F)) : Finset (↥L₀ × (Fin n → F)) :=
  (Finset.univ.filter (fun x : ↥L₀ => f x ∈ hammingBall F n t)).image (fun x => (x, f x))

/-- Probability of an event `E` on marked low-weight sets under uniform linear generator `G`. -/
noncomputable def probMarkedLin (F : Type*) [Field F] [Fintype F] {m n : ℕ}
    (L₀ : Finset (Fin m → F)) (t : ℕ) (E : Finset (↥L₀ × (Fin n → F)) → Prop) : ℝ :=
  ((Finset.univ.filter (fun G : GenQ F m n => E (markedHits L₀ t (fun x => G x.1)))).card : ℝ) /
    (Fintype.card (GenQ F m n) : ℝ)

/-- Probability of an event `E` on marked low-weight sets under i.i.d. uniform words `Z`. -/
noncomputable def probMarkedInd (F : Type*) [Field F] [Fintype F] {m n : ℕ}
    (L₀ : Finset (Fin m → F)) (t : ℕ) (E : Finset (↥L₀ × (Fin n → F)) → Prop) : ℝ :=
  ((Finset.univ.filter (fun Z : ↥L₀ → (Fin n → F) => E (markedHits L₀ t Z))).card : ℝ) /
    (Fintype.card (↥L₀ → (Fin n → F)) : ℝ)

/-- Evaluation of a uniform linear map `G : F^m →ₗ F^n` on any linearly independent subset `T`
is uniformly distributed on `T → F^n`. -/
lemma eval_indep_uniform {F : Type*} [Field F] [Fintype F] {m n : ℕ}
    {ι : Type*} [DecidableEq ι] (v : ι → (Fin m → F)) (T : Finset ι)
    (hT : IsIndep (K := F) v T) (h : (↥T → (Fin n → F)) → ℝ) :
    (∑ G : GenQ F m n, h (fun x : ↥T => G (v x.1))) / (Fintype.card (GenQ F m n) : ℝ) =
    (∑ Z : ↥T → (Fin n → F), h Z) / (Fintype.card (↥T → (Fin n → F)) : ℝ) := by
  let L : GenQ F m n →ₗ[F] (↥T → (Fin n → F)) :=
    { toFun := fun G x => G (v x.1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsurj : Function.Surjective L := by
    intro Z
    let b := Module.Basis.span hT
    let f : Submodule.span F (Set.range (fun x : ↥T => v x.1)) →ₗ[F] (Fin n → F) := b.constr F Z
    obtain ⟨G, hG⟩ := f.exists_extend
    refine ⟨G, funext fun x => ?_⟩
    have hxmem : v x.1 ∈ Submodule.span F (Set.range (fun y : ↥T => v y.1)) :=
      Submodule.subset_span ⟨x, rfl⟩
    have h1 : G (v x.1) = f ⟨v x.1, hxmem⟩ := by
      have := LinearMap.congr_fun hG ⟨v x.1, hxmem⟩
      simpa using this
    change G (v x.1) = Z x
    rw [h1]
    have hbx : (⟨v x.1, hxmem⟩ : Submodule.span F (Set.range (fun y : ↥T => v y.1))) = b x :=
      (Module.Basis.span_apply hT x).symm
    rw [hbx, Module.Basis.constr_basis]
  have hker : ∀ Z : ↥T → (Fin n → F),
      (Finset.univ.filter (fun G : GenQ F m n => L G = Z)).card =
      Fintype.card (LinearMap.ker L) := by
    intro Z
    obtain ⟨G₀, rfl⟩ := hsurj Z
    refine Finset.card_bij
      (fun G hG => (⟨G - G₀, by simp only [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact (mem_filter.mp hG).2⟩ : LinearMap.ker L))
      (fun _ _ => mem_univ _)
      (fun G₁ _ G₂ _ h => sub_left_inj.mp (congrArg Subtype.val h))
      (fun H _ => ⟨H.1 + G₀, mem_filter.mpr ⟨mem_univ _, by simp [H.2]⟩, by ext x; simp⟩)
  have htot : (Fintype.card (GenQ F m n) : ℝ) =
      (Fintype.card (LinearMap.ker L) : ℝ) * (Fintype.card (↥T → (Fin n → F)) : ℝ) := by
    have hnat : Fintype.card (GenQ F m n) =
        Fintype.card (LinearMap.ker L) * Fintype.card (↥T → (Fin n → F)) := by
      rw [← Finset.card_univ]
      have hbi : (Finset.univ : Finset (GenQ F m n)) =
          Finset.univ.biUnion (fun Z : ↥T → (Fin n → F) => Finset.univ.filter (fun G : GenQ F m n => L G = Z)) := by
        ext G; simp
      rw [hbi, Finset.card_biUnion]
      · simp_rw [hker, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      · intro Z₁ _ Z₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left, mem_filter, mem_univ, true_and]
        intro G h1 h2; exact hne (h1.symm.trans h2)
    exact_mod_cast hnat
  have hsum : ∑ G : GenQ F m n, h (L G) =
      (Fintype.card (LinearMap.ker L) : ℝ) * ∑ Z : ↥T → (Fin n → F), h Z := by
    have hbi : (Finset.univ : Finset (GenQ F m n)) =
        Finset.univ.biUnion (fun Z : ↥T → (Fin n → F) => Finset.univ.filter (fun G : GenQ F m n => L G = Z)) := by
      ext G; simp
    conv_lhs => rw [hbi]
    rw [Finset.sum_biUnion]
    · rw [Finset.mul_sum]
      refine sum_congr rfl fun Z _ => ?_
      rw [Finset.sum_congr rfl (fun G hG => by rw [(mem_filter.mp hG).2]), Finset.sum_const,
        hker Z, nsmul_eq_mul]
    · intro Z₁ _ Z₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left, mem_filter, mem_univ, true_and]
      intro G h1 h2; exact hne (h1.symm.trans h2)
  change (∑ G : GenQ F m n, h (L G)) / (Fintype.card (GenQ F m n) : ℝ) = _
  rw [hsum, htot]
  have hker_ne : (Fintype.card (LinearMap.ker L) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp [hker_ne]

/-- Density upper bound for a `q`-ary Hamming ball: for `0 < t < n`, `θ = t/n < 1 - 1/q`,
`a = |K| / q^n ≤ exp(-n D_e(θ ‖ 1 - 1/q))`. -/
lemma hammingBall_density_le_exp_neg_KL (F : Type*) [Field F] [Fintype F]
    (n t : ℕ) (ht0 : 0 < t) (htn : t < n)
    (hθ : (t : ℝ) / (n : ℝ) < 1 - 1 / (Fintype.card F : ℝ)) :
    let q : ℝ := (Fintype.card F : ℝ)
    let θ : ℝ := (t : ℝ) / (n : ℝ)
    ((hammingBall F n t).card : ℝ) / q ^ n ≤ Real.exp (-(n : ℝ) * binKLNat θ (1 - 1 / q)) := by
  intro q θ
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hq2r : (2 : ℝ) ≤ q := by dsimp [q]; exact_mod_cast hq2
  have hq1_pos : 0 < q - 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hθ0 : 0 < θ := div_pos (by positivity) hn_pos
  have hθ1 : θ < 1 := by dsimp [θ]; rw [div_lt_one hn_pos]; exact_mod_cast htn
  let p : ℝ := 1 - 1 / q
  have hp0 : 0 < p := by
    dsimp [p]; have : 1 / q ≤ 1 / 2 := by rw [div_le_div_iff₀ hq_pos (by norm_num)]; linarith
    linarith
  have hp1 : p < 1 := by dsimp [p]; have hinv : 0 < 1 / q := div_pos one_pos hq_pos; linarith
  have h1p : 0 < 1 - p := by linarith
  have h1θ : 0 < 1 - θ := by linarith
  let s : ℝ := (θ * (1 - p)) / (p * (1 - θ))
  have hs0 : 0 < s := by dsimp [s]; positivity
  have hs1 : s < 1 := by
    dsimp [s]; rw [div_lt_one (mul_pos hp0 h1θ)]; nlinarith
  have h1 : ((hammingBall F n t).card : ℝ) ≤ s⁻¹ ^ t * ∑ x : Fin n → F, s ^ hammingWt x := by
    calc ((hammingBall F n t).card : ℝ)
        = ∑ _x ∈ hammingBall F n t, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ x ∈ hammingBall F n t, s⁻¹ ^ t * s ^ hammingWt x := by
          refine sum_le_sum fun x hx => ?_
          have hwt : hammingWt x ≤ t := (mem_filter.mp hx).2
          have hspow : s ^ t ≤ s ^ hammingWt x := pow_le_pow_of_le_one (le_of_lt hs0) (le_of_lt hs1) hwt
          have : s⁻¹ ^ t * s ^ t = 1 := by rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt hs0), one_pow]
          nlinarith [pow_nonneg (inv_nonneg.mpr (le_of_lt hs0)) t]
      _ ≤ ∑ x : Fin n → F, s⁻¹ ^ t * s ^ hammingWt x :=
          Finset.sum_le_univ_sum_of_nonneg fun x => by positivity
      _ = s⁻¹ ^ t * ∑ x : Fin n → F, s ^ hammingWt x := (Finset.mul_sum _ _ _).symm
  have hsum : ∑ x : Fin n → F, s ^ hammingWt x = (1 + (q - 1) * s) ^ n := by
    have hprod : ∀ x : Fin n → F, s ^ hammingWt x = ∏ i : Fin n, if x i ≠ 0 then s else 1 := by
      intro x
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => x i ≠ 0)]
      have ha : ∏ i ∈ Finset.univ.filter (fun i => x i ≠ 0), (if x i ≠ 0 then s else 1) = s ^ hammingWt x := by
        rw [Finset.prod_congr rfl (fun i hi => if_pos (mem_filter.mp hi).2), Finset.prod_const]
        congr 1
      have hb : ∏ i ∈ Finset.univ.filter (fun i => ¬ x i ≠ 0), (if x i ≠ 0 then s else 1) = 1 := by
        rw [Finset.prod_congr rfl (fun i hi => if_neg (mem_filter.mp hi).2), Finset.prod_const_one]
      rw [ha, hb, mul_one]
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (a : F) => if a ≠ 0 then s else 1)]
    have h1D : ∀ _i : Fin n, ∑ a : F, (if a ≠ 0 then s else 1) = 1 + (q - 1) * s := by
      intro _
      rw [← Finset.add_sum_erase _ _ (mem_univ (0 : F))]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      have hrest : ∀ a ∈ (Finset.univ : Finset F).erase 0, (if a ≠ 0 then s else 1) = s := fun a ha => by
        simp [Finset.ne_of_mem_erase ha]
      rw [Finset.sum_congr rfl hrest, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem (mem_univ (0 : F)), Finset.card_univ,
        Nat.cast_sub (by omega : 1 ≤ Fintype.card F), Nat.cast_one]
    rw [Finset.prod_congr rfl (fun i _ => h1D i), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hdiv : ((hammingBall F n t).card : ℝ) / q ^ n ≤ s⁻¹ ^ t * ((1 - p) + p * s) ^ n := by
    rw [div_le_iff₀ (by positivity)]
    have hq_eq : (1 + (q - 1) * s) = q * ((1 - p) + p * s) := by
      dsimp [p]; field_simp [ne_of_gt hq_pos]; ring
    rw [hsum, hq_eq, mul_pow] at h1
    linarith
  have hexact : s⁻¹ ^ t * ((1 - p) + p * s) ^ n = Real.exp (-(n : ℝ) * binKLNat θ p) := by
    have h1ps : (1 - p) + p * s = (1 - p) / (1 - θ) := by
      dsimp [s]; have h1θ : 1 - θ ≠ 0 := by linarith
      field_simp [ne_of_gt hp0, h1θ]; ring
    rw [h1ps]
    have hposL : 0 < s⁻¹ ^ t * ((1 - p) / (1 - θ)) ^ n := by positivity
    rw [← Real.exp_log hposL]; congr 1
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_inv]
    have hlog_s : Real.log s = Real.log (θ / p) - Real.log ((1 - θ) / (1 - p)) := by
      dsimp [s]
      have h1θ : 0 < 1 - θ := by linarith
      have h1p : 0 < 1 - p := by linarith
      rw [show θ * (1 - p) / (p * (1 - θ)) = (θ / p) / ((1 - θ) / (1 - p)) by
        field_simp [ne_of_gt hp0, ne_of_gt h1θ, ne_of_gt h1p]]
      rw [Real.log_div (by positivity) (by positivity)]
    have hlog_inv : Real.log ((1 - p) / (1 - θ)) = -Real.log ((1 - θ) / (1 - p)) := by
      rw [← Real.log_inv, inv_div]
    rw [hlog_s, hlog_inv]
    unfold binKLNat
    have ht_eq : (t : ℝ) = (n : ℝ) * θ := by dsimp [θ]; field_simp [ne_of_gt hn_pos]
    rw [ht_eq]; ring
  rwa [hexact] at hdiv

set_option maxHeartbeats 800000 in
/-- **Theorem 1, Part 1 (`eq:marked-tv`):** Exponential total-variation approximation of the marked
low-weight point process `{(x, G x) : x ∈ L₀, G x ∈ K}` by i.i.d. uniform words `Z_x`. -/
theorem exponential_marked_tv (F : Type*) [Field F] [Fintype F]
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₁₂ : θ₁ ≤ θ₂)
    (hθ₂ : θ₂ < 1 - 1 / (Fintype.card F : ℝ)) :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m ≥ 1, ∀ t : ℕ,
      θ₁ ≤ (t : ℝ) / (n : ℝ) → (t : ℝ) / (n : ℝ) ≤ θ₂ →
      ∀ L₀ : Finset (Fin m → F), IsProjectiveSet L₀ →
        let a : ℝ := ((hammingBall F n t).card : ℝ) / (Fintype.card F : ℝ) ^ n
        (L₀.card : ℝ) * a ≤ ε * (n : ℝ) →
        ∀ E : Finset (↥L₀ × (Fin n → F)) → Prop,
          |probMarkedLin F L₀ t E - probMarkedInd F L₀ t E| ≤ Real.exp (-c * (n : ℝ)) := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq_pos : 0 < q := by dsimp [q]; positivity
  obtain ⟨c₀, hc₀_pos, N_ret, hret⟩ := uniform_qary_return_bound F θ₁ θ₂ hθ₁ hθ₁₂ hθ₂
  let c₁ : ℝ := 2 * (1 - 1 / q - θ₂) ^ 2
  have hc₁_pos : 0 < c₁ := by
    dsimp [c₁]
    have hdiff : 0 < 1 - 1 / q - θ₂ := by linarith
    exact mul_pos two_pos (sq_pos_of_pos hdiff)
  let cstar : ℝ := min c₀ c₁
  have hcstar_pos : 0 < cstar := lt_min hc₀_pos hc₁_pos
  let ε : ℝ := cstar / (4 * q)
  have hε_pos : 0 < ε := div_pos hcstar_pos (by positivity)
  let c : ℝ := cstar / 3
  have hc_pos : 0 < c := by dsimp [c]; linarith
  -- Choose `N₂` so that `2 ≤ exp((cstar / 6) * n)` for `n ≥ N₂`
  have hev2 : ∃ N₂ : ℕ, ∀ n ≥ N₂, (2 : ℝ) ≤ Real.exp ((cstar / 6) * (n : ℝ)) := by
    refine ⟨Nat.ceil (Real.log 2 / (cstar / 6)) + 1, fun n hn => ?_⟩
    rw [← Real.log_le_iff_le_exp (by norm_num)]
    have h1 : Real.log 2 / (cstar / 6) ≤ (n : ℝ) := by
      have := Nat.le_ceil (Real.log 2 / (cstar / 6))
      have : (Nat.ceil (Real.log 2 / (cstar / 6)) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : Nat.ceil _ ≤ n)
      linarith
    have hc6 : 0 < cstar / 6 := by linarith
    rwa [div_le_iff₀ hc6, mul_comm] at h1
  obtain ⟨N₂, hN₂⟩ := hev2
  refine ⟨c, ε, hc_pos, hε_pos, max (max N_ret N₂) 1, ?_⟩
  intro n hn m _ t hlo hhi L₀ hproj a hMa E
  have hn_ret : N_ret ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have ht0 : 0 < t := by
    by_contra h0; push_neg at h0
    have : t = 0 := by omega
    subst this; simp at hlo; linarith
  have htn : t < n := by
    have hinv : 0 < 1 / q := div_pos one_pos hq_pos
    have : (t : ℝ) / (n : ℝ) < 1 := lt_of_le_of_lt hhi (lt_trans hθ₂ (by linarith))
    rw [div_lt_one hn_pos] at this; exact_mod_cast this
  -- Apply `stopped_sieve_two_models`!
  let v : ↥L₀ → (Fin m → F) := Subtype.val
  let S₁ (G : GenQ F m n) : Finset ↥L₀ := Finset.univ.filter (fun x : ↥L₀ => G x.1 ∈ hammingBall F n t)
  let S₂ (Z : ↥L₀ → (Fin n → F)) : Finset ↥L₀ := Finset.univ.filter (fun x : ↥L₀ => Z x ∈ hammingBall F n t)
  let w₁ (_ : GenQ F m n) : ℝ := 1 / (Fintype.card (GenQ F m n) : ℝ)
  let w₂ (_ : ↥L₀ → (Fin n → F)) : ℝ := 1 / (Fintype.card (↥L₀ → (Fin n → F)) : ℝ)
  let f₁ (G : GenQ F m n) (A : Finset ↥L₀) : ℝ := if E (A.image (fun x => (x, G x.1))) then 1 else 0
  let f₂ (Z : ↥L₀ → (Fin n → F)) (A : Finset ↥L₀) : ℝ := if E (A.image (fun x => (x, Z x))) then 1 else 0
  have hprob1 : probMarkedLin F L₀ t E = ∑ G : GenQ F m n, w₁ G * f₁ G (S₁ G) := by
    unfold probMarkedLin
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_div]
    refine sum_congr rfl fun G _ => ?_
    have heq : (S₁ G).image (fun x => (x, G x.1)) = markedHits L₀ t (fun x => G x.1) := by
      ext p; simp [S₁, markedHits]
    dsimp only [w₁, f₁]
    rw [heq]; split_ifs <;> ring
  have hprob2 : probMarkedInd F L₀ t E = ∑ Z : ↥L₀ → (Fin n → F), w₂ Z * f₂ Z (S₂ Z) := by
    unfold probMarkedInd
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_div]
    refine sum_congr rfl fun Z _ => ?_
    have heq : (S₂ Z).image (fun x => (x, Z x)) = markedHits L₀ t Z := by
      ext p; simp [S₂, markedHits]
    dsimp only [w₂, f₂]
    rw [heq]; split_ifs <;> ring
  -- Marginal matching on every linearly independent `T ⊆ L₀`!
  have hmarg : ∀ T : Finset ↥L₀, IsIndep (K := F) v T →
      (∑ G : GenQ F m n, w₁ G * (if T ⊆ S₁ G then ieDiff (f₁ G) T else 0)) =
      (∑ Z : ↥L₀ → (Fin n → F), w₂ Z * (if T ⊆ S₂ Z then ieDiff (f₂ Z) T else 0)) := by
    intro T hT
    let restrictF (vals : ↥T → (Fin n → F)) (A : Finset ↥L₀) : ℝ :=
      if hA : A ⊆ T then
        if E (A.attach.image (fun x => (x.1, vals ⟨x.1, hA x.2⟩))) then 1 else 0
      else 0
    let H (vals : ↥T → (Fin n → F)) : ℝ :=
      if ∀ x : ↥T, vals x ∈ hammingBall F n t then ieDiff (restrictF vals) T else 0
    have hL_eq : ∑ G : GenQ F m n, w₁ G * (if T ⊆ S₁ G then ieDiff (f₁ G) T else 0) =
        (∑ G : GenQ F m n, H (fun x : ↥T => G (v x.1))) / (Fintype.card (GenQ F m n) : ℝ) := by
      rw [Finset.sum_div]
      refine sum_congr rfl fun G _ => ?_
      dsimp [w₁, H]
      rw [one_div, inv_mul_eq_div]
      congr 1
      have hiff : T ⊆ S₁ G ↔ ∀ x : ↥T, G (v x.1) ∈ hammingBall F n t := by
        simp [S₁, Finset.subset_iff, v]
      by_cases hc : T ⊆ S₁ G
      · rw [if_pos hc, if_pos (hiff.mp hc)]
        unfold ieDiff
        refine sum_congr rfl fun A hA => ?_
        congr 1
        dsimp [f₁, restrictF]
        rw [dif_pos (mem_powerset.mp hA)]
        have himg : A.image (fun x => (x, G x.1)) =
            A.attach.image (fun x => (x.1, G (v x.1))) := by
          ext p; simp [v]
        rw [himg]
      · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h))]
    have hR_eq : ∑ Z : ↥L₀ → (Fin n → F), w₂ Z * (if T ⊆ S₂ Z then ieDiff (f₂ Z) T else 0) =
        (∑ Z : ↥T → (Fin n → F), H Z) / (Fintype.card (↥T → (Fin n → F)) : ℝ) := by
      -- Factor `↥L₀ → F^n` into `(↥T → F^n) × ({x : ↥L₀ // x ∉ T} → F^n)`!
      let Rest := {x : ↥L₀ // x ∉ T}
      let e : (↥L₀ → (Fin n → F)) ≃ (↥T → (Fin n → F)) × (Rest → (Fin n → F)) :=
        { toFun := fun Z => (fun x => Z x.1, fun r => Z r.1)
          invFun := fun p x => if hx : x ∈ T then p.1 ⟨x, hx⟩ else p.2 ⟨x, hx⟩
          left_inv := fun Z => by funext x; by_cases hx : x ∈ T <;> simp [hx]
          right_inv := fun ⟨a, b⟩ => by
            ext x
            · simp [x.2]
            · simp [x.2] }
      have hcard_eq : (Fintype.card (↥L₀ → (Fin n → F)) : ℝ) =
          (Fintype.card (↥T → (Fin n → F)) : ℝ) * (Fintype.card (Rest → (Fin n → F)) : ℝ) := by
        exact_mod_cast (by rw [Fintype.card_congr e, Fintype.card_prod])
      have hsum_eq : ∑ Z : ↥L₀ → (Fin n → F), (if T ⊆ S₂ Z then ieDiff (f₂ Z) T else 0) =
          (Fintype.card (Rest → (Fin n → F)) : ℝ) * ∑ Z : ↥T → (Fin n → F), H Z := by
        rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.mul_sum]
        refine sum_congr rfl fun a _ => ?_
        have hconst : ∀ b : Rest → (Fin n → F),
            (if T ⊆ S₂ (e.symm (a, b)) then ieDiff (f₂ (e.symm (a, b))) T else 0) = H a := by
          intro b
          dsimp [H]
          have hiff : T ⊆ S₂ (e.symm (a, b)) ↔ ∀ x : ↥T, a x ∈ hammingBall F n t := by
            constructor
            · intro h x; have hx := h x.2; simpa [S₂, e, x.2] using hx
            · intro h x hx; simpa [S₂, e, hx] using h ⟨x, hx⟩
          by_cases hc : T ⊆ S₂ (e.symm (a, b))
          · rw [if_pos hc, if_pos (hiff.mp hc)]
            unfold ieDiff
            refine sum_congr rfl fun A hA => ?_
            congr 1
            dsimp [f₂, restrictF]
            rw [dif_pos (mem_powerset.mp hA)]
            have himg : A.image (fun x => (x, e.symm (a, b) x)) =
                A.attach.image (fun x => (x.1, a ⟨x.1, mem_powerset.mp hA x.2⟩)) := by
              ext ⟨u, w⟩
              constructor
              · intro h
                rcases mem_image.mp h with ⟨x, hxA, hx⟩
                refine mem_image.mpr ⟨⟨x, hxA⟩, mem_attach _ _, ?_⟩
                rw [← hx]; exact Prod.ext rfl (by simp [e, mem_powerset.mp hA hxA])
              · intro h
                rcases mem_image.mp h with ⟨⟨x, hxA⟩, _, hx⟩
                refine mem_image.mpr ⟨x, hxA, ?_⟩
                rw [← hx]; exact Prod.ext rfl (by simp [e, mem_powerset.mp hA hxA])
            rw [himg]
          · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h))]
        simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hL2 : ∑ Z : ↥L₀ → (Fin n → F), w₂ Z * (if T ⊆ S₂ Z then ieDiff (f₂ Z) T else 0) =
          (∑ Z : ↥L₀ → (Fin n → F), (if T ⊆ S₂ Z then ieDiff (f₂ Z) T else 0)) /
            (Fintype.card (↥L₀ → (Fin n → F)) : ℝ) := by
        rw [Finset.sum_div]; refine sum_congr rfl fun Z _ => by dsimp [w₂]; ring
      rw [hL2, hsum_eq, hcard_eq]
      have hne : (Fintype.card (Rest → (Fin n → F)) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      field_simp [hne]
    rw [hL_eq, hR_eq]
    exact eval_indep_uniform v T hT H
  -- Apply `stopped_sieve_two_models`!
  rw [hprob1, hprob2]
  have hsieve := stopped_sieve_two_models (K := F) v S₁ w₁ (fun _ => by dsimp [w₁]; positivity)
    S₂ w₂ (fun _ => by dsimp [w₂]; positivity) f₁ f₂
    (fun G A _ => by dsimp [f₁]; split_ifs <;> norm_num)
    (fun Z A _ => by dsimp [f₂]; split_ifs <;> norm_num)
    hmarg
  -- Bound each independent `T` term:
  -- 1. If `|T| ≤ 1`, `depCount v (S₁ G) T = 0` and `depCount v (S₂ Z) T = 0` (by `IsProjectiveSet L₀`).
  -- 2. If `|T| ≥ 2`, there are `< q^{|T|}` vectors `y ∈ L₀ \ T` in `span(T)`, each with
  --    `Pr[T ⊆ S₁, y ∈ S₁] ≤ a^{|T|} * exp(-c₀ n)` and `Pr[T ⊆ S₂, y ∈ S₂] = a^{|T| + 1}`.
  let ρ : ℝ := Real.exp (-c₀ * (n : ℝ))
  have hterm_bound : ∀ T ∈ (Finset.univ : Finset ↥L₀).powerset.filter (IsIndep (K := F) v),
      (2 : ℝ) ^ T.card *
        ((∑ G : GenQ F m n, w₁ G * (if T ⊆ S₁ G then (depCount (K := F) v (S₁ G) T : ℝ) else 0)) +
         (∑ Z : ↥L₀ → (Fin n → F), w₂ Z * (if T ⊆ S₂ Z then (depCount (K := F) v (S₂ Z) T : ℝ) else 0))) ≤
      if 2 ≤ T.card then (ρ + a) * (2 * q * a) ^ T.card else 0 := by
    intro T hT
    have hTind : IsIndep (K := F) v T := (mem_filter.mp hT).2
    let SpanT := (Finset.univ \ T).filter (fun y : ↥L₀ => v y ∈ Submodule.span F (v '' (T : Set ↥L₀)))
    -- First, if `T.card ≤ 1`, `SpanT = ∅`!
    by_cases hT2 : 2 ≤ T.card
    · rw [if_pos hT2]
      -- `SpanT.card ≤ q^{T.card}` because `v` is injective on `↥L₀` and `|span(v '' T)| = q^{|T|}`!
      have hSpanT_card : (SpanT.card : ℝ) ≤ q ^ T.card := by
        have hsub : SpanT.image v ⊆ (Finset.univ.filter (fun u : Fin m → F => u ∈ Submodule.span F (v '' (T : Set ↥L₀)))) := by
          intro u hu
          rcases mem_image.mp hu with ⟨y, hy, rfl⟩
          exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩
        have hinj : Function.Injective v := Subtype.val_injective
        have hcard1 : SpanT.card ≤ (Finset.univ.filter (fun u : Fin m → F => u ∈ Submodule.span F (v '' (T : Set ↥L₀)))).card := by
          rw [← Finset.card_image_of_injective SpanT hinj]
          exact card_le_card hsub
        have hspan_card : (Finset.univ.filter (fun u : Fin m → F => u ∈ Submodule.span F (v '' (T : Set ↥L₀)))).card =
            (Fintype.card F) ^ T.card := by
          have hrange : v '' (T : Set ↥L₀) = Set.range (fun x : ↥T => v x.1) := by ext z; simp
          rw [hrange]
          let b := Module.Basis.span hTind
          have h1 : (Finset.univ.filter (fun u : Fin m → F => u ∈ Submodule.span F (Set.range (fun x : ↥T => v x.1)))).card =
              Fintype.card (Submodule.span F (Set.range (fun x : ↥T => v x.1))) := by
            refine Finset.card_bij (fun u hu => ⟨u, (mem_filter.mp hu).2⟩)
              (fun _ _ => mem_univ _)
              (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun u _ => ⟨u.1, mem_filter.mpr ⟨mem_univ _, u.2⟩, rfl⟩)
          rw [h1, Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, Fintype.card_coe]
        dsimp [q]; exact_mod_cast hcard1.trans (le_of_eq hspan_card)
      -- For each `y ∈ SpanT`, `Pr[T ⊆ S₁ ∧ y ∈ S₁] ≤ a^{|T|} * ρ`!
      have hlin_y : ∀ y ∈ SpanT,
          (∑ G : GenQ F m n, w₁ G * (if T ⊆ S₁ G ∧ y ∈ S₁ G then (1 : ℝ) else 0)) ≤ a ^ T.card * ρ := by
        intro y hy
        have hy_notT : y ∉ T := (mem_sdiff.mp (mem_filter.mp hy).1).2
        have hy_span : v y ∈ Submodule.span F (v '' (T : Set ↥L₀)) := (mem_filter.mp hy).2
        have hrange : v '' (T : Set ↥L₀) = Set.range (fun x : ↥T => v x.1) := by ext z; simp
        rw [hrange, Submodule.mem_span_range_iff_exists_fun] at hy_span
        rcases hy_span with ⟨coeff, hcoeff⟩
        -- Support `I = {x : ↥T | coeff x ≠ 0}` has `|I| ≥ 2` (by `IsProjectiveSet L₀`)!
        let I : Finset ↥T := Finset.univ.filter (fun x : ↥T => coeff x ≠ 0)
        have hI2 : 2 ≤ I.card := by
          by_contra hlt
          have hle1 : I.card ≤ 1 := by omega
          have hle1_eq := Finset.card_le_one.mp hle1
          by_cases hI0 : I = ∅
          · have hvy0 : v y = 0 := by
              rw [← hcoeff]
              refine Finset.sum_eq_zero fun x _ => ?_
              have : coeff x = 0 := by
                by_contra hne
                have : x ∈ I := mem_filter.mpr ⟨mem_univ _, hne⟩
                rw [hI0] at this; exact Finset.notMem_empty _ this
              simp [this]
            exact hproj.1 y.1 y.2 hvy0
          · obtain ⟨x₁, hx₁⟩ := Finset.nonempty_iff_ne_empty.mpr hI0
            have hI_eq : I = {x₁} := by
              apply le_antisymm
              · intro x hx
                exact mem_singleton.mpr (hle1_eq x hx x₁ hx₁)
              · exact Finset.singleton_subset_iff.mpr hx₁
            have hvy_eq : coeff x₁ • v x₁.1 = v y := by
              rw [← hcoeff]
              rw [Finset.sum_eq_single x₁]
              · intro x _ hxne
                have : coeff x = 0 := by
                  by_contra hne
                  have : x ∈ I := mem_filter.mpr ⟨mem_univ _, hne⟩
                  rw [hI_eq, mem_singleton] at this; exact hxne this
                simp [this]
              · intro h; exact absurd (mem_univ x₁) h
            have hne_xy : x₁.1.1 ≠ y.1 := fun h => hy_notT (Subtype.ext h ▸ x₁.2)
            exact hproj.2 x₁.1.1 x₁.1.2 y.1 y.2 hne_xy (coeff x₁) hvy_eq
        -- Evaluate `G` on `T`: `G (v y) = ∑_{x ∈ I} coeff x • G (v x)`!
        let H_y (Z : ↥T → (Fin n → F)) : ℝ :=
          if (∀ x : ↥T, Z x ∈ hammingBall F n t) ∧ (∑ x ∈ I, coeff x • Z x) ∈ hammingBall F n t then 1 else 0
        have hLHS_eq : ∑ G : GenQ F m n, w₁ G * (if T ⊆ S₁ G ∧ y ∈ S₁ G then (1 : ℝ) else 0) =
            (∑ G : GenQ F m n, H_y (fun x : ↥T => G (v x.1))) / (Fintype.card (GenQ F m n) : ℝ) := by
          rw [Finset.sum_div]
          refine sum_congr rfl fun G _ => ?_
          dsimp [w₁, H_y]
          rw [one_div, inv_mul_eq_div]
          congr 1
          have hGy : G (v y) = ∑ x ∈ I, coeff x • G (v x.1) := by
            rw [← hcoeff, map_sum]
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : ↥T => coeff x ≠ 0)]
            have h0 : ∑ x ∈ Finset.univ.filter (fun x : ↥T => ¬ coeff x ≠ 0), G (coeff x • v x.1) = 0 :=
              Finset.sum_eq_zero fun x hx => by
                have hc0 : coeff x = 0 := not_not.mp (mem_filter.mp hx).2
                simp [hc0]
            rw [h0, add_zero]
            refine sum_congr rfl fun x _ => map_smul G (coeff x) (v x.1)
          have hiff : (T ⊆ S₁ G ∧ y ∈ S₁ G) ↔
              ((∀ x : ↥T, G (v x.1) ∈ hammingBall F n t) ∧ (∑ x ∈ I, coeff x • G (v x.1)) ∈ hammingBall F n t) := by
            simp [S₁, Finset.subset_iff, v, ← hGy]
          by_cases hc : T ⊆ S₁ G ∧ y ∈ S₁ G
          · rw [if_pos hc, if_pos (hiff.mp hc)]
          · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h))]
        rw [hLHS_eq, eval_indep_uniform v T hTind H_y]
        -- Compute `(∑ Z : ↥T → F^n, H_y Z) / (q^n)^{|T|} = a^{|T|} * returnProbQ F n t |I| α`!
        let eI : Fin I.card ≃ ↥I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
        let α : Fin I.card → Fˣ := fun i => Units.mk0 (coeff (eI i).1) (mem_filter.mp (eI i).2).2
        have hret_eq : (∑ Z : ↥T → (Fin n → F), H_y Z) / (Fintype.card (↥T → (Fin n → F)) : ℝ) =
            a ^ T.card * returnProbQ F n t I.card α := by
          -- Count `Z : ↥T → ↥K` whose `I`-weighted sum is in `K`!
          let K := hammingBall F n t
          have hcard_num : ∑ Z : ↥T → (Fin n → F), H_y Z =
              ((Finset.univ.filter (fun U : Fin I.card → ↥K =>
                (∑ i : Fin I.card, (α i : F) • (U i).1) ∈ K)).card : ℝ) *
                (K.card : ℝ) ^ (T.card - I.card) := by
            -- Restrict `Z : ↥T → F^n` to `Z : ↥T → ↥K`, then split into `↥I → ↥K` and `{x : ↥T // x ∉ I} → ↥K`!
            have h1 : ∑ Z : ↥T → (Fin n → F), H_y Z =
                ((Finset.univ.filter (fun Z : ↥T → ↥K => (∑ x ∈ I, coeff x • (Z x).1) ∈ K)).card : ℝ) := by
              rw [Finset.card_filter, Nat.cast_sum]
              let emb : (↥T → ↥K) → (↥T → (Fin n → F)) := fun Z x => (Z x).1
              have hemb_inj : Function.Injective emb := fun a b h => funext fun x => Subtype.ext (congrFun h x)
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun Z : ↥T → (Fin n → F) => ∀ x, Z x ∈ K)]
              have h0 : ∑ Z ∈ Finset.univ.filter (fun Z : ↥T → (Fin n → F) => ¬ ∀ x, Z x ∈ K), H_y Z = 0 :=
                sum_eq_zero fun Z hZ => by dsimp [H_y]; rw [if_neg (fun h => (mem_filter.mp hZ).2 h.1)]
              rw [h0, add_zero]
              refine Finset.sum_bij (fun Z hZ => fun x => ⟨Z x, (mem_filter.mp hZ).2 x⟩)
                (fun _ _ => mem_univ _)
                (fun Z₁ _ Z₂ _ h => funext fun x => congrArg Subtype.val (congrFun h x))
                (fun Z _ => ⟨emb Z, mem_filter.mpr ⟨mem_univ _, fun x => (Z x).2⟩, by funext x; rfl⟩)
                (fun Z hZ => by
                  dsimp [H_y]
                  have hK : ∀ x : ↥T, Z x ∈ K := (mem_filter.mp hZ).2
                  by_cases hsum : (∑ x ∈ I, coeff x • Z x) ∈ K
                  · rw [if_pos ⟨hK, hsum⟩, if_pos hsum]; rfl
                  · rw [if_neg (fun h => hsum h.2), if_neg hsum]; rfl)
            rw [h1]
            let RestI := {x : ↥T // x ∉ I}
            let eSplit : (↥T → ↥K) ≃ (Fin I.card → ↥K) × (RestI → ↥K) :=
              { toFun := fun Z => (fun i => Z (eI i).1, fun r => Z r.1)
                invFun := fun p x => if hx : x ∈ I then p.1 (eI.symm ⟨x, hx⟩) else p.2 ⟨x, hx⟩
                left_inv := fun Z => by funext x; by_cases hx : x ∈ I <;> simp [hx]
                right_inv := fun ⟨a, b⟩ => by
                  ext i
                  · simp [(eI i).2]
                  · simp [i.2] }
            have hsum_eq : ∀ p : (Fin I.card → ↥K) × (RestI → ↥K),
                ∑ x ∈ I, coeff x • (eSplit.symm p x).1 = ∑ i : Fin I.card, (α i : F) • (p.1 i).1 := by
              rintro ⟨a', b'⟩
              rw [← Finset.sum_coe_sort I (fun x => coeff x • (eSplit.symm (a', b') x).1)]
              rw [← Equiv.sum_comp eI (fun x : ↥I => coeff x.1 • (eSplit.symm (a', b') x.1).1)]
              refine sum_congr rfl fun i _ => by simp [eSplit, α, (eI i).2]
            have hcard_rest : Fintype.card RestI = T.card - I.card := by
              have h1' : Fintype.card RestI = (Finset.univ.filter (fun x : ↥T => x ∉ I)).card :=
                Fintype.card_subtype _
              have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ↥T)) (p := fun x => x ∈ I)
              have hI_eq : (Finset.univ.filter (fun x : ↥T => x ∈ I)).card = I.card := by
                rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
              simp only [Finset.card_univ, Fintype.card_coe] at hc
              omega
            have hnat : (Finset.univ.filter (fun Z : ↥T → ↥K => (∑ x ∈ I, coeff x • (Z x).1) ∈ K)).card =
                (Finset.univ.filter (fun U : Fin I.card → ↥K => (∑ i : Fin I.card, (α i : F) • (U i).1) ∈ K)).card *
                  K.card ^ (T.card - I.card) := by
              rw [Finset.card_filter, ← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
              have hinner : ∀ a' : Fin I.card → ↥K,
                  ∑ b' : RestI → ↥K, (if (∑ x ∈ I, coeff x • (eSplit.symm (a', b') x).1) ∈ K then 1 else 0) =
                  (if (∑ i : Fin I.card, (α i : F) • (a' i).1) ∈ K then 1 else 0) * K.card ^ (T.card - I.card) := by
                intro a'
                simp_rw [hsum_eq (a', _)]
                rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fun, hcard_rest, Fintype.card_coe, mul_comm]
              simp_rw [hinner, ← Finset.sum_mul, ← Finset.card_filter]
            exact_mod_cast hnat
          rw [hcard_num]
          unfold returnProbQ
          have hcard_dom : (Fintype.card (↥T → (Fin n → F)) : ℝ) = ((Fintype.card F : ℝ) ^ n) ^ T.card := by
            rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]; push_cast; rfl
          rw [hcard_dom]
          have hK_pos : (0 : ℝ) < (K.card : ℝ) := by exact_mod_cast card_hammingBall_pos (F := F) n t
          have hq_ne : (Fintype.card F : ℝ) ^ n ≠ 0 := by positivity
          have hI_le_T : I.card ≤ T.card := by
            have := Finset.card_le_univ I; simpa using this
          dsimp [a, K]
          rw [div_pow]
          have hpow : ((hammingBall F n t).card : ℝ) ^ T.card =
              ((hammingBall F n t).card : ℝ) ^ I.card * ((hammingBall F n t).card : ℝ) ^ (T.card - I.card) := by
            rw [← pow_add, Nat.add_sub_cancel' hI_le_T]
          rw [hpow]
          field_simp [ne_of_gt hK_pos, hq_ne]
          rw [mul_div_cancel_right₀ _ (pow_ne_zero _ (ne_of_gt hK_pos))]
        rw [hret_eq]
        exact mul_le_mul_of_nonneg_left (hret n hn_ret t hlo hhi I.card hI2 α) (by positivity)
      -- Similarly for `S₂` (independent model): `Pr[T ⊆ S₂ ∧ y ∈ S₂] = a^{|T| + 1}`!
      have hind_y : ∀ y ∈ SpanT,
          (∑ Z : ↥L₀ → (Fin n → F), w₂ Z * (if T ⊆ S₂ Z ∧ y ∈ S₂ Z then (1 : ℝ) else 0)) = a ^ (T.card + 1) := by
        intro y hy
        have hy_notT : y ∉ T := (mem_sdiff.mp (mem_filter.mp hy).1).2
        let Ty := insert y T
        let Rest := {x : ↥L₀ // x ∉ Ty}
        let e : (↥L₀ → (Fin n → F)) ≃ (↥Ty → (Fin n → F)) × (Rest → (Fin n → F)) :=
          { toFun := fun Z => (fun x => Z x.1, fun r => Z r.1)
            invFun := fun p x => if hx : x ∈ Ty then p.1 ⟨x, hx⟩ else p.2 ⟨x, hx⟩
            left_inv := fun Z => by funext x; by_cases hx : x ∈ Ty <;> simp [hx]
            right_inv := fun ⟨a', b'⟩ => by ext x <;> simp [x.2] }
        have hLHS : ∑ Z : ↥L₀ → (Fin n → F), w₂ Z * (if T ⊆ S₂ Z ∧ y ∈ S₂ Z then (1 : ℝ) else 0) =
            ((Finset.univ.filter (fun Z : ↥L₀ → (Fin n → F) => ∀ x ∈ Ty, Z x ∈ hammingBall F n t)).card : ℝ) /
              (Fintype.card (↥L₀ → (Fin n → F)) : ℝ) := by
          rw [Finset.card_filter, Nat.cast_sum, Finset.sum_div]
          refine sum_congr rfl fun Z _ => ?_
          dsimp [w₂]; rw [one_div, inv_mul_eq_div]; congr 1
          have hiff : (T ⊆ S₂ Z ∧ y ∈ S₂ Z) ↔ ∀ x ∈ Ty, Z x ∈ hammingBall F n t := by
            simp [S₂, Ty, Finset.subset_iff, and_comm]
          by_cases hc : T ⊆ S₂ Z ∧ y ∈ S₂ Z
          · rw [if_pos hc, if_pos (hiff.mp hc)]; simp
          · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h))]; simp
        rw [hLHS]
        have hnum : (Finset.univ.filter (fun Z : ↥L₀ → (Fin n → F) => ∀ x ∈ Ty, Z x ∈ hammingBall F n t)).card =
            (hammingBall F n t).card ^ Ty.card * Fintype.card (Rest → (Fin n → F)) := by
          rw [Finset.card_filter, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
          have hcond : ∀ p : (↥Ty → (Fin n → F)) × (Rest → (Fin n → F)),
              (∀ x ∈ Ty, e.symm p x ∈ hammingBall F n t) ↔ ∀ x : ↥Ty, p.1 x ∈ hammingBall F n t := by
            rintro ⟨a', b'⟩
            constructor
            · intro h x; simpa [e, x.2] using h x.1 x.2
            · intro h x hx; simpa [e, hx] using h ⟨x, hx⟩
          have hinner : ∀ a' : ↥Ty → (Fin n → F),
              ∑ b' : Rest → (Fin n → F), (if ∀ x ∈ Ty, e.symm (a', b') x ∈ hammingBall F n t then 1 else 0) =
              (if ∀ x : ↥Ty, a' x ∈ hammingBall F n t then 1 else 0) * Fintype.card (Rest → (Fin n → F)) := by
            intro a'
            simp_rw [hcond (a', _)]
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
          simp_rw [hinner, ← Finset.sum_mul, ← Finset.card_filter]
          congr 1
          have hbij : (Finset.univ.filter (fun a' : ↥Ty → (Fin n → F) => ∀ x : ↥Ty, a' x ∈ hammingBall F n t)).card =
              Fintype.card (↥Ty → ↥(hammingBall F n t)) := by
            refine Finset.card_bij (fun a' ha' => fun x => ⟨a' x, (mem_filter.mp ha').2 x⟩)
              (fun _ _ => mem_univ _)
              (fun _ _ _ _ h => funext fun x => congrArg Subtype.val (congrFun h x))
              (fun f _ => ⟨fun x => (f x).1, mem_filter.mpr ⟨mem_univ _, fun x => (f x).2⟩, by funext x; rfl⟩)
          rw [hbij, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe]
        have hden : Fintype.card (↥L₀ → (Fin n → F)) =
            (Fintype.card F ^ n) ^ Ty.card * Fintype.card (Rest → (Fin n → F)) := by
          rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
            Fintype.card_fin, Fintype.card_coe]
        rw [hnum, hden]
        push_cast
        have hne : (Fintype.card (Rest → (Fin n → F)) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
        have hTy : Ty.card = T.card + 1 := Finset.card_insert_of_notMem hy_notT
        rw [hTy]
        dsimp [a, q]; rw [div_pow]; field_simp [hne]
      -- Sum over `y ∈ SpanT`!
      have hdep_sum : ∀ S : Finset ↥L₀, (depCount (K := F) v S T : ℝ) =
          ∑ y ∈ SpanT, if y ∈ S then (1 : ℝ) else 0 := by
        intro S
        unfold depCount
        rw [Finset.sum_boole]
        norm_cast
        congr 1
        ext y
        simp only [SpanT, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.coe_image, and_assoc, and_left_comm, and_comm]
      have hsum1 : ∑ G : GenQ F m n, w₁ G * (if T ⊆ S₁ G then (depCount (K := F) v (S₁ G) T : ℝ) else 0) ≤
          q ^ T.card * (a ^ T.card * ρ) := by
        have hrew : ∑ G : GenQ F m n, w₁ G * (if T ⊆ S₁ G then (depCount (K := F) v (S₁ G) T : ℝ) else 0) =
            ∑ y ∈ SpanT, ∑ G : GenQ F m n, w₁ G * (if T ⊆ S₁ G ∧ y ∈ S₁ G then (1 : ℝ) else 0) := by
          simp_rw [hdep_sum]
          trans ∑ G : GenQ F m n, ∑ y ∈ SpanT, w₁ G * (if T ⊆ S₁ G ∧ y ∈ S₁ G then (1 : ℝ) else 0)
          · refine sum_congr rfl fun G _ => ?_
            by_cases hTG : T ⊆ S₁ G
            · simp only [hTG, ↓reduceIte, true_and, Finset.mul_sum]
            · simp [hTG]
          · rw [Finset.sum_comm]
        rw [hrew]
        calc ∑ y ∈ SpanT, ∑ G : GenQ F m n, w₁ G * (if T ⊆ S₁ G ∧ y ∈ S₁ G then (1 : ℝ) else 0)
            ≤ ∑ _y ∈ SpanT, (a ^ T.card * ρ) := sum_le_sum hlin_y
          _ = (SpanT.card : ℝ) * (a ^ T.card * ρ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ q ^ T.card * (a ^ T.card * ρ) := mul_le_mul_of_nonneg_right hSpanT_card (by positivity)
      have hsum2 : ∑ Z : ↥L₀ → (Fin n → F), w₂ Z * (if T ⊆ S₂ Z then (depCount (K := F) v (S₂ Z) T : ℝ) else 0) ≤
          q ^ T.card * a ^ (T.card + 1) := by
        have hrew : ∑ Z : ↥L₀ → (Fin n → F), w₂ Z * (if T ⊆ S₂ Z then (depCount (K := F) v (S₂ Z) T : ℝ) else 0) =
            ∑ y ∈ SpanT, ∑ Z : ↥L₀ → (Fin n → F), w₂ Z * (if T ⊆ S₂ Z ∧ y ∈ S₂ Z then (1 : ℝ) else 0) := by
          simp_rw [hdep_sum]
          trans ∑ Z : ↥L₀ → (Fin n → F), ∑ y ∈ SpanT, w₂ Z * (if T ⊆ S₂ Z ∧ y ∈ S₂ Z then (1 : ℝ) else 0)
          · refine sum_congr rfl fun Z _ => ?_
            by_cases hTZ : T ⊆ S₂ Z
            · simp only [hTZ, ↓reduceIte, true_and, Finset.mul_sum]
            · simp [hTZ]
          · rw [Finset.sum_comm]
        rw [hrew, Finset.sum_congr rfl hind_y, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hSpanT_card (by positivity)
      calc (2 : ℝ) ^ T.card * ((∑ G, _) + (∑ Z, _))
          ≤ (2 : ℝ) ^ T.card * (q ^ T.card * (a ^ T.card * ρ) + q ^ T.card * a ^ (T.card + 1)) :=
            mul_le_mul_of_nonneg_left (add_le_add hsum1 hsum2) (by positivity)
        _ = (ρ + a) * (2 * q * a) ^ T.card := by rw [mul_pow, mul_pow, pow_succ]; ring
    · rw [if_neg hT2]
      have hSpan_empty : ∀ S : Finset ↥L₀, depCount (K := F) v S T = 0 := by
        intro S
        unfold depCount
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro y hy hy_span
        have hy_notT : y ∉ T := (mem_sdiff.mp hy).2
        have hle1 : T.card ≤ 1 := by omega
        have hle1_eq := Finset.card_le_one.mp hle1
        by_cases hT0 : T = ∅
        · rw [hT0] at hy_span; simp at hy_span
          exact hproj.1 y.1 y.2 hy_span
        · obtain ⟨x₁, hx₁⟩ := Finset.nonempty_iff_ne_empty.mpr hT0
          have hT_eq : T = {x₁} := by
            apply le_antisymm
            · intro x hx; exact mem_singleton.mpr (hle1_eq x hx x₁ hx₁)
            · exact Finset.singleton_subset_iff.mpr hx₁
          rw [hT_eq] at hy_span
          simp only [coe_singleton, Set.image_singleton, Submodule.mem_span_singleton] at hy_span
          rcases hy_span with ⟨α, hα⟩
          have hne : x₁.1 ≠ y.1 := fun h => hy_notT (hT_eq ▸ mem_singleton.mpr (Subtype.ext h).symm)
          exact hproj.2 x₁.1 x₁.2 y.1 y.2 hne α hα
      simp [hSpan_empty]
  -- Sum over `b = |T|` from `2` to `M = L₀.card`, using `C(M, b) ≤ M^b / b!` and `∑ x^b / b! ≤ exp x`!
  have hsum_all : ∑ T ∈ (Finset.univ : Finset ↥L₀).powerset.filter (IsIndep (K := F) v),
        (if 2 ≤ T.card then (ρ + a) * (2 * q * a) ^ T.card else 0) ≤
      (ρ + a) * Real.exp (2 * q * (L₀.card : ℝ) * a) := by
    calc ∑ T ∈ (Finset.univ : Finset ↥L₀).powerset.filter (IsIndep (K := F) v),
          (if 2 ≤ T.card then (ρ + a) * (2 * q * a) ^ T.card else 0)
        ≤ ∑ T ∈ (Finset.univ : Finset ↥L₀).powerset,
          ((ρ + a) * (2 * q * a) ^ T.card) := by
            refine (Finset.sum_le_sum fun T _ => ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity))
            split_ifs
            · exact le_rfl
            · positivity
      _ = (ρ + a) * ∑ b ∈ range (L₀.card + 1), (L₀.card.choose b : ℝ) * (2 * q * a) ^ b := by
            rw [← Finset.mul_sum]; congr 1
            rw [Finset.sum_powerset_apply_card (f := fun b => (2 * q * a) ^ b)]
            simp only [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ = (ρ + a) * (1 + 2 * q * a) ^ L₀.card := by
            congr 1; rw [add_comm 1, add_pow]
            refine sum_congr rfl fun b _ => by rw [one_pow, mul_one, mul_comm]
      _ ≤ (ρ + a) * Real.exp (2 * q * (L₀.card : ℝ) * a) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have h1 : 1 + 2 * q * a ≤ Real.exp (2 * q * a) := by linarith [Real.add_one_le_exp (2 * q * a)]
            calc (1 + 2 * q * a) ^ L₀.card
                ≤ (Real.exp (2 * q * a)) ^ L₀.card := pow_le_pow_left₀ (by positivity) h1 _
              _ = Real.exp (2 * q * (L₀.card : ℝ) * a) := by rw [← Real.exp_nat_mul]; congr 1; ring
  -- Bound `a ≤ exp(-c₁ n)` and combine with `ρ = exp(-c₀ n)` and `2 q M a ≤ (cstar / 2) n`!
  have ha_le : a ≤ Real.exp (-c₁ * (n : ℝ)) := by
    have hKL := hammingBall_density_le_exp_neg_KL F n t ht0 htn (lt_of_le_of_lt hhi hθ₂)
    have hinv_pos : 0 < 1 / (Fintype.card F : ℝ) := div_pos one_pos hq_pos
    have hq2r : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq2
    have hpin : 2 * ((t : ℝ) / (n : ℝ) - (1 - 1 / (Fintype.card F : ℝ))) ^ 2 ≤
        binKLNat ((t : ℝ) / (n : ℝ)) (1 - 1 / (Fintype.card F : ℝ)) :=
      binKLNat_ge_two_sq (lt_of_lt_of_le hθ₁ hlo) (by linarith)
        (by have : 1 / (Fintype.card F : ℝ) ≤ 1 / 2 := by
              rw [div_le_div_iff₀ hq_pos (by norm_num)]; linarith
            linarith)
        (by linarith)
    have hc1_le : c₁ ≤ binKLNat ((t : ℝ) / (n : ℝ)) (1 - 1 / q) := by
      dsimp [c₁, q]
      have hdiff : 1 - 1 / (Fintype.card F : ℝ) - θ₂ ≤ 1 - 1 / (Fintype.card F : ℝ) - (t : ℝ) / (n : ℝ) := by linarith
      have hpos : 0 ≤ 1 - 1 / (Fintype.card F : ℝ) - θ₂ := by linarith
      have hsq : (1 - 1 / (Fintype.card F : ℝ) - θ₂) ^ 2 ≤ ((t : ℝ) / (n : ℝ) - (1 - 1 / (Fintype.card F : ℝ))) ^ 2 := by nlinarith
      linarith
    exact hKL.trans (Real.exp_le_exp.mpr (by nlinarith))
  have hρa : ρ + a ≤ 2 * Real.exp (-cstar * (n : ℝ)) := by
    have h1 : ρ ≤ Real.exp (-cstar * (n : ℝ)) := Real.exp_le_exp.mpr (by nlinarith [min_le_left c₀ c₁])
    have h2 : a ≤ Real.exp (-cstar * (n : ℝ)) := ha_le.trans (Real.exp_le_exp.mpr (by nlinarith [min_le_right c₀ c₁]))
    linarith
  have hexp_Ma : Real.exp (2 * q * (L₀.card : ℝ) * a) ≤ Real.exp ((cstar / 2) * (n : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have h1 : 2 * q * ((L₀.card : ℝ) * a) ≤ 2 * q * (ε * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hMa (by positivity)
    have h2 : 2 * q * (ε * (n : ℝ)) = (cstar / 2) * (n : ℝ) := by
      dsimp [ε]; field_simp [ne_of_gt hq_pos]; ring
    linarith
  calc |∑ G, w₁ G * f₁ G (S₁ G) - ∑ Z, w₂ Z * f₂ Z (S₂ Z)|
      ≤ ∑ T ∈ (Finset.univ : Finset ↥L₀).powerset.filter (IsIndep (K := F) v),
          (2 : ℝ) ^ T.card * ((∑ G, _) + (∑ Z, _)) := hsieve
    _ ≤ ∑ T ∈ (Finset.univ : Finset ↥L₀).powerset.filter (IsIndep (K := F) v),
          (if 2 ≤ T.card then (ρ + a) * (2 * q * a) ^ T.card else 0) := sum_le_sum hterm_bound
    _ ≤ (ρ + a) * Real.exp (2 * q * (L₀.card : ℝ) * a) := hsum_all
    _ ≤ (2 * Real.exp (-cstar * (n : ℝ))) * Real.exp ((cstar / 2) * (n : ℝ)) :=
        mul_le_mul hρa hexp_Ma (by positivity) (by positivity)
    _ ≤ Real.exp ((cstar / 6) * (n : ℝ)) * Real.exp (-cstar * (n : ℝ)) * Real.exp ((cstar / 2) * (n : ℝ)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hN₂ n hn2) (le_of_lt (Real.exp_pos _)))
          (le_of_lt (Real.exp_pos _))
    _ = Real.exp (-c * (n : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [c]; ring

/-- Minimum-distance CDF of a uniform `m`-dimensional subspace `C ≤ F^n` (equivalently, a
uniform injective generator `G : F^m →ₗ F^n`): `Pr[d_min(C) > t]`. -/
noncomputable def probMinDistGt (F : Type*) [Field F] [Fintype F] (m n t : ℕ) : ℝ :=
  ((Finset.univ.filter (fun G : GenQ F m n =>
      Function.Injective G ∧ ∀ x : Fin m → F, x ≠ 0 → t < hammingWt (G x))).card : ℝ) /
    ((Finset.univ.filter (fun G : GenQ F m n => Function.Injective G)).card : ℝ)

/-- Minimum-distance CDF of `N = (q^m - 1) / (q - 1)` i.i.d. uniform words on `F^n`. -/
noncomputable def probIndMinDistGt (F : Type*) [Field F] [Fintype F] (m n t : ℕ) : ℝ :=
  (1 - ((hammingBall F n t).card : ℝ) / (Fintype.card F : ℝ) ^ n) ^
    (((Fintype.card F) ^ m - 1) / (Fintype.card F - 1))

/-- Existence of a full set `L` of projective representatives of `F^m \ {0}` of size `(q^m - 1)/(q - 1)`. -/
lemma exists_full_projective_set (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    ∃ L : Finset (Fin m → F), IsProjectiveSet L ∧
      L.card = ((Fintype.card F) ^ m - 1) / (Fintype.card F - 1) ∧
      ∀ x : Fin m → F, x ≠ 0 → ∃ y ∈ L, ∃ c : Fˣ, (c : F) • y = x := by
  -- Define equivalence relation `x ~ y ↔ ∃ c : Fˣ, (c : F) • x = y` on `{x : Fin m → F // x ≠ 0}`,
  -- pick one representative per equivalence class!
  let NZ := {x : Fin m → F // x ≠ 0}
  let r : NZ → NZ → Prop := fun x y => ∃ c : Fˣ, (c : F) • x.1 = y.1
  have hr : Equivalence r :=
    ⟨fun x => ⟨1, by simp⟩,
     fun ⟨c, hc⟩ => ⟨c⁻¹, by rw [← hc, smul_smul]; simp⟩,
     fun ⟨c₁, h1⟩ ⟨c₂, h2⟩ => ⟨c₂ * c₁, by rw [← h2, ← h1, smul_smul]; simp⟩⟩
  let S : Setoid NZ := ⟨r, hr⟩
  let Q := Quotient S
  haveI : Fintype Q := Quotient.fintype S
  let rep : Q → (Fin m → F) := fun q => (Quotient.out q).1
  have hrep_inj : Function.Injective rep := by
    intro q₁ q₂ h
    have heq : Quotient.out q₁ = Quotient.out q₂ := Subtype.ext h
    have h1 := Quotient.out_eq q₁
    have h2 := Quotient.out_eq q₂
    rw [← h1, ← h2, heq]
  let L : Finset (Fin m → F) := Finset.univ.image rep
  have hproj : IsProjectiveSet L := by
    refine ⟨fun x hx => ?_, fun x hx y hy hxy c hc => ?_⟩
    · rcases mem_image.mp hx with ⟨q, _, rfl⟩; exact (Quotient.out q).2
    · rcases mem_image.mp hx with ⟨q₁, _, rfl⟩
      rcases mem_image.mp hy with ⟨q₂, _, rfl⟩
      have hc0 : c ≠ 0 := by
        intro h0; subst h0; simp at hc; exact (Quotient.out q₂).2 hc.symm
      have hrel : r (Quotient.out q₁) (Quotient.out q₂) := ⟨Units.mk0 c hc0, hc⟩
      have hq : q₁ = q₂ := by
        rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
        exact Quotient.sound hrel
      exact hxy (by rw [hq])
  have hcover : ∀ x : Fin m → F, x ≠ 0 → ∃ y ∈ L, ∃ c : Fˣ, (c : F) • y = x := by
    intro x hx
    let q : Q := Quotient.mk S ⟨x, hx⟩
    have hrel : r (Quotient.out q) ⟨x, hx⟩ := Quotient.exact (Quotient.out_eq q)
    rcases hrel with ⟨c, hc⟩
    exact ⟨rep q, mem_image_of_mem _ (mem_univ q), c, hc⟩
  -- Count `L.card * (q - 1) = q^m - 1` via bijection `L × Fˣ ≃ NZ`!
  have hcard_mul : L.card * (Fintype.card F - 1) = (Fintype.card F) ^ m - 1 := by
    have hbij : Fintype.card (↥L × Fˣ) = Fintype.card NZ := by
      refine Fintype.card_congr
        { toFun := fun p => ⟨(p.2 : F) • p.1.1, smul_ne_zero (Units.ne_zero p.2) (hproj.1 p.1.1 p.1.2)⟩
          invFun := fun x =>
            let y := (hcover x.1 x.2).choose
            let hy := (hcover x.1 x.2).choose_spec.1
            let c := (hcover x.1 x.2).choose_spec.2.choose
            (⟨y, hy⟩, c)
          left_inv := fun ⟨⟨y, hy⟩, c⟩ => by
            set x : NZ := ⟨(c : F) • y, smul_ne_zero (Units.ne_zero c) (hproj.1 y hy)⟩
            set y' := (hcover x.1 x.2).choose
            have hy' := (hcover x.1 x.2).choose_spec.1
            set c' := (hcover x.1 x.2).choose_spec.2.choose
            have hc' : (c' : F) • y' = (c : F) • y := (hcover x.1 x.2).choose_spec.2.choose_spec
            have hy_eq : y' = y := by
              by_contra hne
              have : ((c⁻¹ * c' : Fˣ) : F) • y' = y := by
                rw [Units.val_mul, mul_smul, hc', ← mul_smul, ← Units.val_mul, inv_mul_cancel,
                  Units.val_one, one_smul]
              exact hproj.2 y' hy' y hy hne _ this
            have hc_eq : c' = c := by
              rw [hy_eq] at hc'
              have hsub : ((c' : F) - (c : F)) • y = 0 := by rw [sub_smul, hc', sub_self]
              have h0 := (smul_eq_zero.mp hsub).resolve_right (hproj.1 y hy)
              exact Units.ext (sub_eq_zero.mp h0)
            exact Prod.ext (Subtype.ext hy_eq) hc_eq
          right_inv := fun x => by
            apply Subtype.ext
            exact (hcover x.1 x.2).choose_spec.2.choose_spec }
    have hNZ : Fintype.card NZ = (Fintype.card F) ^ m - 1 := by
      have h0 : Fintype.card {x : Fin m → F // x = 0} = 1 := Fintype.card_unique
      have hc := Fintype.card_subtype_compl (fun x : Fin m → F => x = 0)
      rw [Fintype.card_fun, Fintype.card_fin, h0] at hc
      exact hc
    have hFx : Fintype.card Fˣ = Fintype.card F - 1 := by rw [Fintype.card_units]
    rw [Fintype.card_prod, Fintype.card_coe, hFx] at hbij
    omega
  have hq1 : 0 < Fintype.card F - 1 := by have := Fintype.one_lt_card (α := F); omega
  refine ⟨L, hproj, ?_, hcover⟩
  rw [← hcard_mul, Nat.mul_div_cancel _ hq1]

set_option maxHeartbeats 1600000 in
/-- **Theorem 1, Part 2 (`eq:cdf-exp`):** Uniform exponential minimum-distance CDF approximation
over all `t : ℕ` and all `m` with `m / n ∈ [R₁, R₂] ⊂ (0, 1)`. -/
theorem uniform_min_distance_cdf (F : Type*) [Field F] [Fintype F]
    (R₁ R₂ : ℝ) (hR₁ : 0 < R₁) (hR₁₂ : R₁ ≤ R₂) (hR₂ : R₂ < 1) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m : ℕ,
      R₁ ≤ (m : ℝ) / (n : ℝ) → (m : ℝ) / (n : ℝ) ≤ R₂ →
      ∀ t : ℕ, |probMinDistGt F m n t - probIndMinDistGt F m n t| ≤ Real.exp (-c' * (n : ℝ)) := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hq2r : (2 : ℝ) ≤ q := by dsimp [q]; exact_mod_cast hq2
  have hq1_pos : 0 < q - 1 := by linarith
  have hlogq_pos : 0 < Real.log q := Real.log_pos (by linarith)
  -- `q`-ary entropy `h_q(x) = (H_e(x) + x ln(q - 1)) / ln q` on `(0, 1 - 1/q)`:
  -- Note `binKLNat x (1 - 1/q) = (1 - h_q(x)) * ln q`!
  -- Choose `0 < θ₋ < θ₊ < 1 - 1/q` with `binKLNat θ₋ (1 - 1/q) > R₂ * ln q` and `binKLNat θ₊ (1 - 1/q) < R₁ * ln q`.
  let p_q : ℝ := 1 - 1 / q
  have hpq_pos : 0 < p_q := by
    dsimp [p_q]; have : 1 / q ≤ 1 / 2 := by rw [div_le_div_iff₀ hq_pos (by norm_num)]; linarith
    linarith
  have hpq_lt1 : p_q < 1 := by dsimp [p_q]; have hinv : 0 < 1 / q := div_pos one_pos hq_pos; linarith
  have h1pq_pos : 0 < 1 - p_q := by linarith
  -- As `θ → 0⁺`, `binKLNat θ p_q → -ln(1 - p_q) = ln q > R₂ ln q`!
  have hlim0 : Tendsto (fun θ : ℝ => binKLNat θ p_q) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log q)) := by
    have h1 : Tendsto (fun θ : ℝ => θ * Real.log (θ / p_q)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hrew : (fun θ : ℝ => θ * Real.log (θ / p_q)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
          (fun θ : ℝ => θ * Real.log θ - θ * Real.log p_q) := by
        filter_upwards [self_mem_nhdsWithin] with θ hθ
        rw [Real.log_div (ne_of_gt hθ) (ne_of_gt hpq_pos)]; ring
      refine Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
      have ha : Tendsto (fun θ : ℝ => θ * Real.log θ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
          (g := fun θ : ℝ => -2 * Real.sqrt θ) (h := fun _ => (0 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
        · simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds |>.const_mul (-2 : ℝ)
        · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with θ ⟨hθ0, hθ1⟩
          have hsq : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθ0
          have hlog : Real.log (1 / Real.sqrt θ) ≤ 1 / Real.sqrt θ - 1 :=
            Real.log_le_sub_one_of_pos (div_pos one_pos hsq)
          have hlog2 : -Real.log θ = 2 * Real.log (1 / Real.sqrt θ) := by
            rw [one_div, Real.log_inv, Real.log_sqrt (le_of_lt hθ0)]; ring
          have hmul : θ * (1 / Real.sqrt θ) = Real.sqrt θ := by
            rw [mul_one_div, show θ / Real.sqrt θ = (Real.sqrt θ * Real.sqrt θ) / Real.sqrt θ by
              rw [Real.mul_self_sqrt (le_of_lt hθ0)], mul_div_cancel_right₀ _ (ne_of_gt hsq)]
          nlinarith
        · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with θ ⟨hθ0, hθ1⟩
          exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hθ0) (Real.log_nonpos (le_of_lt hθ0) (le_of_lt hθ1))
      have hb : Tendsto (fun θ : ℝ => θ * Real.log p_q) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa using (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds |>.mul_const (Real.log p_q)
      simpa using ha.sub hb
    have h2 : Tendsto (fun θ : ℝ => (1 - θ) * Real.log ((1 - θ) / (1 - p_q))) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (Real.log q)) := by
      have h1pq : 1 - p_q = 1 / q := by dsimp [p_q]; ring
      have hcont : ContinuousAt (fun θ : ℝ => (1 - θ) * Real.log ((1 - θ) / (1 - p_q))) 0 := by
        refine (continuousAt_const.sub continuousAt_id).mul ?_
        exact ((continuousAt_const.sub continuousAt_id).div_const (1 - p_q)).log
          (ne_of_gt (div_pos (by norm_num : (0 : ℝ) < 1 - 0) h1pq_pos))
      have hval : (1 - (0 : ℝ)) * Real.log ((1 - 0) / (1 - p_q)) = Real.log q := by
        rw [h1pq]; simp only [sub_zero, one_mul, one_div, div_inv_eq_mul]
      rw [← hval]
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    simpa [binKLNat] using h1.add h2
  -- As `θ → p_q⁻`, `binKLNat θ p_q → 0 < R₁ ln q`!
  have hlim1 : Tendsto (fun θ : ℝ => binKLNat θ p_q) (nhdsWithin p_q (Set.Iio p_q)) (nhds 0) := by
    have hcont : ContinuousAt (fun θ : ℝ => binKLNat θ p_q) p_q := by
      unfold binKLNat
      refine (continuousAt_id.mul ((continuousAt_id.div_const p_q).log (ne_of_gt (div_pos hpq_pos hpq_pos)))).add ?_
      exact (continuousAt_const.sub continuousAt_id).mul
        (((continuousAt_const.sub continuousAt_id).div_const (1 - p_q)).log (ne_of_gt (div_pos h1pq_pos h1pq_pos)))
    have hval : binKLNat p_q p_q = 0 := by
      unfold binKLNat; rw [div_self (ne_of_gt hpq_pos), div_self (ne_of_gt h1pq_pos), Real.log_one]; ring
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  -- Extract concrete `θ₋` and `θ₊` with `0 < θ₋ < θ₊ < p_q`!
  have hθm_ex : ∃ θm : ℝ, 0 < θm ∧ θm < p_q / 2 ∧ R₂ * Real.log q < binKLNat θm p_q := by
    have h1 := hlim0.eventually (lt_mem_nhds (show R₂ * Real.log q < Real.log q by nlinarith))
    have h2 : ∀ᶠ θ in nhdsWithin (0 : ℝ) (Set.Ioi 0), θ ∈ Set.Ioo 0 (p_q / 2) :=
      Ioo_mem_nhdsGT (by linarith)
    rcases (h1.and h2).exists with ⟨θm, hKL, h0, hlt⟩
    exact ⟨θm, h0, hlt, hKL⟩
  obtain ⟨θm, hθm0, hθm_half, hθm_KL⟩ := hθm_ex
  have hθp_ex : ∃ θp : ℝ, θm < θp ∧ θp < p_q ∧ binKLNat θp p_q < R₁ * Real.log q := by
    have h1 := hlim1.eventually (gt_mem_nhds (show 0 < R₁ * Real.log q by positivity))
    have h2 : ∀ᶠ θ in nhdsWithin p_q (Set.Iio p_q), θ ∈ Set.Ioo θm p_q :=
      Ioo_mem_nhdsLT (by linarith)
    rcases (h1.and h2).exists with ⟨θp, hKL, hgt, hlt⟩
    exact ⟨θp, hgt, hlt, hKL⟩
  obtain ⟨θp, hθmp, hθp_lt, hθp_KL⟩ := hθp_ex
  -- Apply `exponential_marked_tv` on `[θm / 2, (θp + p_q) / 2] ⊂ (0, p_q)`!
  obtain ⟨c_tv, ε_tv, hc_tv_pos, hε_tv_pos, N_tv, htv⟩ :=
    exponential_marked_tv F (θm / 2) ((θp + p_q) / 2) (by linarith) (by linarith) (by linarith)
  -- Constants for the three regimes + full-rank conditioning defect:
  let c_minus : ℝ := (binKLNat θm p_q - R₂ * Real.log q) / 2
  have hc_minus_pos : 0 < c_minus := by dsimp [c_minus]; linarith
  let c_plus : ℝ := (R₁ * Real.log q - binKLNat θp p_q) / 2
  have hc_plus_pos : 0 < c_plus := by dsimp [c_plus]; linarith
  let c_rank : ℝ := (1 - R₂) * Real.log q
  have hc_rank_pos : 0 < c_rank := mul_pos (by linarith) hlogq_pos
  let c_base : ℝ := min (min c_tv ε_tv) (min c_minus c_rank)
  have hc_base_pos : 0 < c_base := lt_min (lt_min hc_tv_pos hε_tv_pos) (lt_min hc_minus_pos hc_rank_pos)
  have hcb_tv : c_base ≤ c_tv := (min_le_left _ _).trans (min_le_left _ _)
  have hcb_eps : c_base ≤ ε_tv := (min_le_left _ _).trans (min_le_right _ _)
  have hcb_m : c_base ≤ c_minus := (min_le_right _ _).trans (min_le_left _ _)
  have hcb_r : c_base ≤ c_rank := (min_le_right _ _).trans (min_le_right _ _)
  let c' : ℝ := c_base / 2
  have hc'_pos : 0 < c' := by dsimp [c']; linarith
  -- Continuity of `binKLNat · p_q` at `θm` and `θp` gives bounds at `t₋ = ⌊θm n⌋` and `t₊ = ⌈θp n⌉`.
  have hev_all : ∃ N₀ : ℕ, ∀ n ≥ N₀,
      N_tv ≤ n ∧ 1 ≤ n ∧
      (θm / 2 ≤ ((Nat.floor (θm * (n : ℝ)) : ℕ) : ℝ) / (n : ℝ)) ∧
      (((Nat.ceil (θp * (n : ℝ)) : ℕ) : ℝ) / (n : ℝ) ≤ (θp + p_q) / 2) ∧
      (0 < Nat.floor (θm * (n : ℝ))) ∧
      (Nat.ceil (θp * (n : ℝ)) < n) ∧
      (R₂ * Real.log q + c_minus ≤ binKLNat (((Nat.floor (θm * (n : ℝ)) : ℕ) : ℝ) / (n : ℝ)) p_q) ∧
      (binKLNat (((Nat.ceil (θp * (n : ℝ)) : ℕ) : ℝ) / (n : ℝ)) p_q ≤ R₁ * Real.log q - c_plus) ∧
      (Real.exp (-(c_base / 2) * (n : ℝ)) * 10 ≤ 1) ∧
      (ε_tv * (n : ℝ) * ((n : ℝ) + 1) * q < Real.exp (c_plus * (n : ℝ))) := by
    have hfl_lim : Tendsto (fun n : ℕ => ((Nat.floor (θm * (n : ℝ)) : ℕ) : ℝ) / (n : ℝ)) atTop (nhds θm) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun n : ℕ => θm - 1 / (n : ℝ)) (h := fun _ => θm) ?_ tendsto_const_nhds ?_ ?_
      · simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        rw [le_div_iff₀ hn_pos, sub_mul, one_div_mul_cancel (ne_of_gt hn_pos)]
        linarith [Nat.lt_floor_add_one (θm * (n : ℝ))]
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        rw [div_le_iff₀ hn_pos]
        exact Nat.floor_le (by positivity)
    have hce_lim : Tendsto (fun n : ℕ => ((Nat.ceil (θp * (n : ℝ)) : ℕ) : ℝ) / (n : ℝ)) atTop (nhds θp) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun _ => θp) (h := fun n : ℕ => θp + 1 / (n : ℝ)) tendsto_const_nhds ?_ ?_ ?_
      · simpa using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        rw [le_div_iff₀ hn_pos]
        exact Nat.le_ceil (θp * (n : ℝ))
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        rw [div_le_iff₀ hn_pos, add_mul, one_div_mul_cancel (ne_of_gt hn_pos)]
        have hθp0 : 0 < θp := by linarith
        linarith [Nat.ceil_lt_add_one (show 0 ≤ θp * (n : ℝ) by positivity)]
    have h1θm : 0 < 1 - θm := by linarith
    have hKL_cont : ContinuousAt (fun θ : ℝ => binKLNat θ p_q) θm := by
      unfold binKLNat
      refine (continuousAt_id.mul ((continuousAt_id.div_const p_q).log (ne_of_gt (div_pos hθm0 hpq_pos)))).add ?_
      exact (continuousAt_const.sub continuousAt_id).mul
        (((continuousAt_const.sub continuousAt_id).div_const (1 - p_q)).log (ne_of_gt (div_pos h1θm h1pq_pos)))
    have h1 := (hfl_lim.eventually (lt_mem_nhds (by linarith : θm / 2 < θm))).mono fun _ h => le_of_lt h
    have h2 := (hce_lim.eventually (gt_mem_nhds (by linarith : θp < (θp + p_q) / 2))).mono fun _ h => le_of_lt h
    have h3 : ∀ᶠ n : ℕ in atTop, 0 < Nat.floor (θm * (n : ℝ)) := by
      filter_upwards [h1, eventually_ge_atTop (Nat.ceil (2 / θm) + 1)] with n hn hnb
      by_contra h0; push_neg at h0
      have : Nat.floor (θm * (n : ℝ)) = 0 := by omega
      rw [this] at hn; simp at hn; linarith
    have h4 : ∀ᶠ n : ℕ in atTop, Nat.ceil (θp * (n : ℝ)) < n := by
      filter_upwards [h2, eventually_ge_atTop 1] with n hn hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hlt : ((Nat.ceil (θp * (n : ℝ)) : ℕ) : ℝ) / (n : ℝ) < 1 := lt_of_le_of_lt hn (by linarith)
      rw [div_lt_one hn_pos] at hlt
      exact_mod_cast hlt
    have h5 : ∀ᶠ n : ℕ in atTop, R₂ * Real.log q + c_minus ≤
        binKLNat (((Nat.floor (θm * (n : ℝ)) : ℕ) : ℝ) / (n : ℝ)) p_q :=
      ((hKL_cont.tendsto.comp hfl_lim).eventually (lt_mem_nhds (by dsimp [c_minus]; linarith))).mono
        fun _ h => le_of_lt h
    have hθp0 : 0 < θp := by linarith
    have h1θp : 0 < 1 - θp := by linarith
    have hKL_cont_p : ContinuousAt (fun θ : ℝ => binKLNat θ p_q) θp := by
      unfold binKLNat
      refine (continuousAt_id.mul ((continuousAt_id.div_const p_q).log (ne_of_gt (div_pos hθp0 hpq_pos)))).add ?_
      exact (continuousAt_const.sub continuousAt_id).mul
        (((continuousAt_const.sub continuousAt_id).div_const (1 - p_q)).log (ne_of_gt (div_pos h1θp h1pq_pos)))
    have h5p : ∀ᶠ n : ℕ in atTop,
        binKLNat (((Nat.ceil (θp * (n : ℝ)) : ℕ) : ℝ) / (n : ℝ)) p_q ≤ R₁ * Real.log q - c_plus :=
      ((hKL_cont_p.tendsto.comp hce_lim).eventually (gt_mem_nhds (by dsimp [c_plus]; linarith))).mono
        fun _ h => le_of_lt h
    have h6 : ∀ᶠ n : ℕ in atTop, Real.exp (-(c_base / 2) * (n : ℝ)) * 10 ≤ 1 := by
      have hlim : Tendsto (fun n : ℕ => Real.exp (-(c_base / 2) * (n : ℝ)) * 10) atTop (nhds 0) := by
        have h0 : Tendsto (fun n : ℕ => Real.exp (-(c_base / 2) * (n : ℝ))) atTop (nhds 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith))
        simpa using h0.mul_const (10 : ℝ)
      filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
      exact le_of_lt hn
    have h7 : ∀ᶠ n : ℕ in atTop, ε_tv * (n : ℝ) * ((n : ℝ) + 1) * q < Real.exp (c_plus * (n : ℝ)) := by
      have hlim : Tendsto (fun n : ℕ => ε_tv * (n : ℝ) * ((n : ℝ) + 1) * q / Real.exp (c_plus * (n : ℝ))) atTop (nhds 0) := by
        have h1 : Tendsto (fun x : ℝ => x ^ 2 / Real.exp x) atTop (nhds 0) := by
          simpa [Real.exp_neg, div_eq_mul_inv] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
        have h2 := h1.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc_plus_pos)
        have h3 : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 / Real.exp (c_plus * (n : ℝ))) atTop (nhds 0) := by
          have := h2.const_mul (c_plus ^ 2)⁻¹
          simp only [mul_zero] at this
          refine this.congr fun n => by
            dsimp only [Function.comp_apply]
            field_simp [ne_of_gt hc_plus_pos, ne_of_gt (Real.exp_pos (c_plus * (n : ℝ)))]
        refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_
          (by simpa using h3.const_mul (2 * ε_tv * q))
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hnn : (n : ℝ) * ((n : ℝ) + 1) ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
        have hpos_eq : 0 ≤ ε_tv * q := by positivity
        have hle : ε_tv * (n : ℝ) * ((n : ℝ) + 1) * q ≤ (2 * ε_tv * q) * (n : ℝ) ^ 2 := by nlinarith
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right hle (le_of_lt (Real.exp_pos _))
      filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
      exact (div_lt_one (Real.exp_pos _)).mp hn
    have hall := (((((((eventually_ge_atTop N_tv).and (eventually_ge_atTop 1)).and h1).and h2).and h3).and h4).and (h5.and h5p)).and (h6.and h7)
    rw [Filter.eventually_atTop] at hall
    rcases hall with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun n hn => ?_⟩
    rcases hN₀ n hn with ⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩, hf⟩, hg1, hg2⟩, hh1, hh2⟩
    exact ⟨ha, hb, hc, hd, he, hf, hg1, hg2, hh1, hh2⟩
  obtain ⟨N₀, hN₀⟩ := hev_all
  refine ⟨c', hc'_pos, N₀, fun n hn m hm1 hm2 t => ?_⟩
  obtain ⟨hn_tv, hn1, hfl_lo, hce_hi, hfl_pos, hce_lt, hfl_KL, hce_KL, hexp10, hexp_cp⟩ := hN₀ n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm_ge1 : 1 ≤ m := by
    by_contra h0; push_neg at h0
    have : m = 0 := by omega
    subst this; simp at hm1; linarith
  -- Obtain full projective set `L` of size `N = (q^m - 1) / (q - 1)`.
  obtain ⟨L, hL_proj, hL_card, hL_cover⟩ := exists_full_projective_set F m
  let N : ℕ := L.card
  have hN_le_qm : (N : ℝ) ≤ q ^ m := by
    have h1 : ((Fintype.card F) ^ m - 1) / (Fintype.card F - 1) ≤ (Fintype.card F) ^ m :=
      (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    change (L.card : ℝ) ≤ (Fintype.card F : ℝ) ^ m
    rw [hL_card]; exact_mod_cast h1
  have hqm_le : q ^ m ≤ Real.exp (R₂ * Real.log q * (n : ℝ)) := by
    rw [show q ^ m = Real.exp ((m : ℝ) * Real.log q) by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq_pos]; ring]
    apply Real.exp_le_exp.mpr
    have hm_le : (m : ℝ) ≤ R₂ * (n : ℝ) := (div_le_iff₀ hn_pos).mp hm2
    nlinarith
  -- Step 1: Full-rank conditioning error `|probMinDistGt F m n t - probEmptyLin t| ≤ exp(-c_rank n)`!
  let E_empty (L₀ : Finset (Fin m → F)) : Finset (↥L₀ × (Fin n → F)) → Prop := fun S => S = ∅
  have hprobEmpty_ind : ∀ (L₀ : Finset (Fin m → F)) (r : ℕ),
      probMarkedInd F L₀ r (E_empty L₀) =
      (1 - ((hammingBall F n r).card : ℝ) / q ^ n) ^ L₀.card := by
    intro L₀ r
    unfold probMarkedInd E_empty
    have hcard : (Finset.univ.filter (fun Z : ↥L₀ → (Fin n → F) => markedHits L₀ r Z = ∅)).card =
        (Fintype.card F ^ n - (hammingBall F n r).card) ^ L₀.card := by
      have h1 : Finset.univ.filter (fun Z : ↥L₀ → (Fin n → F) => markedHits L₀ r Z = ∅) =
          Finset.univ.filter (fun Z : ↥L₀ → (Fin n → F) => ∀ x : ↥L₀, Z x ∉ hammingBall F n r) := by
        ext Z; simp [markedHits, Finset.image_eq_empty, Finset.filter_eq_empty_iff]
      rw [h1]
      have hbij : (Finset.univ.filter (fun Z : ↥L₀ → (Fin n → F) => ∀ x : ↥L₀, Z x ∉ hammingBall F n r)).card =
          Fintype.card (↥L₀ → {y : Fin n → F // y ∉ hammingBall F n r}) := by
        refine Finset.card_bij (fun Z hZ => fun x => ⟨Z x, (mem_filter.mp hZ).2 x⟩)
          (fun _ _ => mem_univ _)
          (fun _ _ _ _ h => funext fun x => congrArg Subtype.val (congrFun h x))
          (fun f _ => ⟨fun x => (f x).1, mem_filter.mpr ⟨mem_univ _, fun x => (f x).2⟩, by funext x; rfl⟩)
      rw [hbij, Fintype.card_fun, Fintype.card_coe, Fintype.card_subtype_compl,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    trans (((Fintype.card F ^ n - (hammingBall F n r).card) ^ L₀.card : ℕ) : ℝ) /
        (Fintype.card (↥L₀ → (Fin n → F)) : ℝ)
    · congr 1; norm_cast; convert hcard
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    have hle : (hammingBall F n r).card ≤ (Fintype.card F) ^ n := by
      have := Finset.card_le_univ (hammingBall F n r)
      simpa [Fintype.card_fun, Fintype.card_fin] using this
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hle, Nat.cast_pow, ← div_pow, sub_div,
      div_self (by positivity : q ^ n ≠ 0)]
  have hprobInd_eq : probIndMinDistGt F m n t = probMarkedInd F L t (E_empty L) := by
    rw [hprobEmpty_ind L t]; unfold probIndMinDistGt; rw [hL_card]
  -- Unconditioned empty probability `probMarkedLin F L r (E_empty L)` equals `Pr[∀ x ≠ 0, wt (G x) > r]`!
  have hprobLin_eq : ∀ r : ℕ, probMarkedLin F L r (E_empty L) =
      ((Finset.univ.filter (fun G : GenQ F m n => ∀ x : Fin m → F, x ≠ 0 → r < hammingWt (G x))).card : ℝ) /
        (Fintype.card (GenQ F m n) : ℝ) := by
    intro r
    unfold probMarkedLin E_empty markedHits
    congr 1; norm_cast; congr 1; ext G
    simp only [mem_filter, Finset.image_eq_empty, Finset.filter_eq_empty_iff]
    constructor
    · intro h
      refine ⟨mem_univ _, fun x hx => ?_⟩
      obtain ⟨y, hyL, c, rfl⟩ := hL_cover x hx
      rw [map_smul, hammingWt_smul_unit]
      have hmem := h.2 (mem_univ (⟨y, hyL⟩ : ↥L))
      exact lt_of_not_ge fun hle => hmem (mem_filter.mpr ⟨mem_univ _, hle⟩)
    · intro h
      refine ⟨mem_univ _, fun x _ hmem => ?_⟩
      exact not_le_of_gt (h.2 x.1 (hL_proj.1 x.1 x.2)) (mem_filter.mp hmem).2
  -- Full-rank defect: `Pr[¬ Injective G] ≤ N / q^n ≤ exp(-c_rank * n)`!
  have hrank_defect :
      ((Finset.univ.filter (fun G : GenQ F m n => ¬ Function.Injective G)).card : ℝ) /
        (Fintype.card (GenQ F m n) : ℝ) ≤ Real.exp (-c_rank * (n : ℝ)) := by
    have hsub : Finset.univ.filter (fun G : GenQ F m n => ¬ Function.Injective G) ⊆
        L.biUnion (fun y => Finset.univ.filter (fun G : GenQ F m n => G y = 0)) := by
      intro G hG
      have hnot : ¬ Function.Injective G := (mem_filter.mp hG).2
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnot
      push_neg at hnot
      rcases hnot with ⟨x, hxker, hx0⟩
      obtain ⟨y, hyL, c, rfl⟩ := hL_cover x hx0
      refine mem_biUnion.mpr ⟨y, hyL, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      rw [LinearMap.mem_ker, map_smul, smul_eq_zero] at hxker
      exact hxker.resolve_left (Units.ne_zero c)
    have hcard_y : ∀ y ∈ L,
        ((Finset.univ.filter (fun G : GenQ F m n => G y = 0)).card : ℝ) /
          (Fintype.card (GenQ F m n) : ℝ) = (q ^ n)⁻¹ := by
      intro y hy
      have hy0 : y ≠ 0 := hL_proj.1 y hy
      have hind : IsIndep (K := F) (fun _ : Unit => y) Finset.univ := by
        unfold IsIndep; rw [Fintype.linearIndependent_iff]
        intro c hc i
        have h0 : c ⟨(), mem_univ ()⟩ • y = 0 := by simpa using hc
        have := (smul_eq_zero.mp h0).resolve_right hy0
        cases i with
        | mk u hu => cases u; exact this
      have hev := eval_indep_uniform (F := F) (m := m) (n := n) (fun _ : Unit => y) Finset.univ hind
        (fun Z => if Z ⟨(), mem_univ ()⟩ = 0 then (1 : ℝ) else 0)
      have hL1 : (∑ G : GenQ F m n, if G y = 0 then (1 : ℝ) else 0) / (Fintype.card (GenQ F m n) : ℝ) =
          ((Finset.univ.filter (fun G : GenQ F m n => G y = 0)).card : ℝ) / (Fintype.card (GenQ F m n) : ℝ) := by
        simp [Finset.sum_boole]
      have hR1 : (∑ Z : ↥(Finset.univ : Finset Unit) → (Fin n → F),
            if Z ⟨(), mem_univ ()⟩ = 0 then (1 : ℝ) else 0) /
          (Fintype.card (↥(Finset.univ : Finset Unit) → (Fin n → F)) : ℝ) = (q ^ n)⁻¹ := by
        have hsum1 : ∑ Z : ↥(Finset.univ : Finset Unit) → (Fin n → F),
            (if Z ⟨(), mem_univ ()⟩ = 0 then (1 : ℝ) else 0) = 1 := by
          rw [Finset.sum_eq_single (fun _ => 0)]
          · simp
          · intro Z _ hZ; rw [if_neg]; intro h0; apply hZ; funext ⟨⟨⟩, _⟩; exact h0
          · intro h; exact absurd (mem_univ _) h
        rw [hsum1, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
          Finset.card_univ, Fintype.card_unit, pow_one]
        push_cast; rw [one_div]
      rw [← hL1, ← hR1]; exact hev
    have hcard_le : ((Finset.univ.filter (fun G : GenQ F m n => ¬ Function.Injective G)).card : ℝ) /
        (Fintype.card (GenQ F m n) : ℝ) ≤ (N : ℝ) / q ^ n := by
      have h1 : (Finset.univ.filter (fun G : GenQ F m n => ¬ Function.Injective G)).card ≤
          ∑ y ∈ L, (Finset.univ.filter (fun G : GenQ F m n => G y = 0)).card :=
        (card_le_card hsub).trans Finset.card_biUnion_le
      have h2 : ((Finset.univ.filter (fun G : GenQ F m n => ¬ Function.Injective G)).card : ℝ) /
          (Fintype.card (GenQ F m n) : ℝ) ≤
          ∑ y ∈ L, ((Finset.univ.filter (fun G : GenQ F m n => G y = 0)).card : ℝ) /
            (Fintype.card (GenQ F m n) : ℝ) := by
        rw [← Finset.sum_div]
        refine div_le_div_of_nonneg_right (by exact_mod_cast h1) (by positivity)
      rw [Finset.sum_congr rfl hcard_y, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv] at h2
      exact h2
    calc _ ≤ (N : ℝ) / q ^ n := hcard_le
      _ ≤ Real.exp (R₂ * Real.log q * (n : ℝ)) / Real.exp ((n : ℝ) * Real.log q) := by
          have hqn : q ^ n = Real.exp ((n : ℝ) * Real.log q) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq_pos]; ring
          rw [hqn]
          exact div_le_div_of_nonneg_right (hN_le_qm.trans hqm_le) (by positivity)
      _ = Real.exp (-c_rank * (n : ℝ)) := by
          rw [← Real.exp_sub]; congr 1; dsimp [c_rank]; ring
  -- Conditioning difference `|probMinDistGt F m n t - probMarkedLin F L t (E_empty L)| ≤ exp(-c_rank n)`!
  have hcond_err : |probMinDistGt F m n t - probMarkedLin F L t (E_empty L)| ≤ Real.exp (-c_rank * (n : ℝ)) := by
    rw [hprobLin_eq t]
    unfold probMinDistGt
    -- Let `P_tot = |GenQ|`, `P_inj = |{Inj}|`, `P_bad = |{¬ Inj}|`, `P_E = |{E}|`, `P_EI = |{Inj ∧ E}|`.
    -- Note `0 ≤ P_E - P_EI ≤ P_bad` and `P_tot = P_inj + P_bad`.
    -- Actually, for ANY `t ≥ 0`: if `∀ x ≠ 0, t < wt (G x)`, then `∀ x ≠ 0, G x ≠ 0`, so `G` IS ALREADY INJECTIVE!
    -- WHOA! `E ⊆ {Inj}`, so `P_EI = P_E`!
    -- Therefore `|P_E / P_inj - P_E / P_tot| = (P_E / P_inj) * (P_bad / P_tot) ≤ P_bad / P_tot`!!
    have hE_imp_inj : ∀ G : GenQ F m n, (∀ x : Fin m → F, x ≠ 0 → t < hammingWt (G x)) → Function.Injective G := by
      intro G hG
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      by_contra hx0
      have hwt := hG x hx0
      rw [LinearMap.mem_ker.mp hx, hammingWt_zero] at hwt
      omega
    have hset_eq : Finset.univ.filter (fun G : GenQ F m n =>
          Function.Injective G ∧ ∀ x : Fin m → F, x ≠ 0 → t < hammingWt (G x)) =
        Finset.univ.filter (fun G : GenQ F m n => ∀ x : Fin m → F, x ≠ 0 → t < hammingWt (G x)) := by
      ext G; simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]; exact hE_imp_inj G
    rw [hset_eq]
    set P_E : ℝ := ((Finset.univ.filter (fun G : GenQ F m n => ∀ x : Fin m → F, x ≠ 0 → t < hammingWt (G x))).card : ℝ)
    set P_inj : ℝ := ((Finset.univ.filter (fun G : GenQ F m n => Function.Injective G)).card : ℝ)
    set P_bad : ℝ := ((Finset.univ.filter (fun G : GenQ F m n => ¬ Function.Injective G)).card : ℝ)
    set P_tot : ℝ := (Fintype.card (GenQ F m n) : ℝ)
    have htot_eq : P_inj + P_bad = P_tot := by
      have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (GenQ F m n)))
        (p := fun G => Function.Injective G)
      simp only [Finset.card_univ] at hc
      dsimp [P_inj, P_bad, P_tot]; exact_mod_cast hc
    have hP_tot_pos : 0 < P_tot := by dsimp [P_tot]; exact_mod_cast Fintype.card_pos
    have hP_bad_lt : P_bad < P_tot := by
      have h1 : P_bad / P_tot ≤ Real.exp (-c_rank * (n : ℝ)) := hrank_defect
      have h2 : Real.exp (-c_rank * (n : ℝ)) < 1 := by
        rw [Real.exp_lt_one_iff]; nlinarith
      exact (div_lt_one hP_tot_pos).mp (lt_of_le_of_lt h1 h2)
    have hP_inj_pos : 0 < P_inj := by linarith
    have hPE_le : P_E ≤ P_inj := by
      dsimp [P_E, P_inj]
      exact_mod_cast card_le_card (fun G hG => mem_filter.mpr ⟨mem_univ _, hE_imp_inj G (mem_filter.mp hG).2⟩)
    have hdiff : P_E / P_inj - P_E / P_tot = (P_E / P_inj) * (P_bad / P_tot) := by
      have h1 : P_tot - P_inj = P_bad := by linarith
      rw [← h1]; field_simp [ne_of_gt hP_inj_pos, ne_of_gt hP_tot_pos]
    have hPE_nn : 0 ≤ P_E := by dsimp [P_E]; positivity
    have hPbad_nn : 0 ≤ P_bad := by dsimp [P_bad]; positivity
    rw [hdiff, abs_of_nonneg (mul_nonneg (div_nonneg hPE_nn (le_of_lt hP_inj_pos)) (div_nonneg hPbad_nn (le_of_lt hP_tot_pos)))]
    have h1 : P_E / P_inj ≤ 1 := (div_le_one hP_inj_pos).mpr hPE_le
    calc (P_E / P_inj) * (P_bad / P_tot) ≤ 1 * (P_bad / P_tot) :=
          mul_le_mul_of_nonneg_right h1 (div_nonneg hPbad_nn (le_of_lt hP_tot_pos))
      _ = P_bad / P_tot := one_mul _
      _ ≤ Real.exp (-c_rank * (n : ℝ)) := hrank_defect
  -- Step 2: Bound `|probMarkedLin F L t (E_empty L) - probMarkedInd F L t (E_empty L)|` in the three ranges of `t`!
  let tm : ℕ := Nat.floor (θm * (n : ℝ))
  let tp : ℕ := Nat.ceil (θp * (n : ℝ))
  -- Helper for `t ∈ [tm, tp]`:
  have hmid : ∀ r : ℕ, tm ≤ r → r ≤ tp →
      |probMarkedLin F L r (E_empty L) - probMarkedInd F L r (E_empty L)| ≤
      4 * Real.exp (-c_base * (n : ℝ)) := by
    intro r hrm hrp
    have hr_lo : θm / 2 ≤ (r : ℝ) / (n : ℝ) := by
      have : (tm : ℝ) / (n : ℝ) ≤ (r : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hrm) (by positivity)
      linarith
    have hr_hi : (r : ℝ) / (n : ℝ) ≤ (θp + p_q) / 2 := by
      have : (r : ℝ) / (n : ℝ) ≤ (tp : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hrp) (by positivity)
      linarith
    let a_r : ℝ := ((hammingBall F n r).card : ℝ) / q ^ n
    have ha_r_pos : 0 < a_r := by
      dsimp [a_r]; have : 0 < (hammingBall F n r).card := card_hammingBall_pos n r; positivity
    have ha_r_le1 : a_r ≤ 1 := by
      dsimp [a_r]; rw [div_le_one (by positivity)]
      have := Finset.card_le_univ (hammingBall F n r)
      simp only [Fintype.card_fun, Fintype.card_fin] at this
      dsimp [q]; exact_mod_cast this
    by_cases hlam : (N : ℝ) * a_r ≤ ε_tv * (n : ℝ)
    · have h1 := htv n hn_tv m hm_ge1 r hr_lo hr_hi L hL_proj hlam (E_empty L)
      have h2 : Real.exp (-c_tv * (n : ℝ)) ≤ Real.exp (-c_base * (n : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith [min_le_left (min c_tv ε_tv) (min c_minus c_rank), min_le_left c_tv ε_tv])
      linarith [Real.exp_pos (-c_base * (n : ℝ))]
    · push_neg at hlam
      let M : ℕ := Nat.floor (ε_tv * (n : ℝ) / a_r)
      have hM_le_N : M ≤ N := by
        have h1 : (M : ℝ) ≤ ε_tv * (n : ℝ) / a_r := Nat.floor_le (by positivity)
        have h2 : ε_tv * (n : ℝ) / a_r < (N : ℝ) := (div_lt_iff₀ ha_r_pos).mpr hlam
        exact_mod_cast (le_of_lt (lt_of_le_of_lt h1 h2))
      obtain ⟨L₀, hL₀_sub, hL₀_card⟩ := Finset.exists_subset_card_eq hM_le_N
      have hL₀_proj : IsProjectiveSet L₀ :=
        ⟨fun x hx => hL_proj.1 x (hL₀_sub hx), fun x hx y hy => hL_proj.2 x (hL₀_sub hx) y (hL₀_sub hy)⟩
      have hMa : (L₀.card : ℝ) * a_r ≤ ε_tv * (n : ℝ) := by
        rw [hL₀_card]
        exact (le_div_iff₀ ha_r_pos).mp (Nat.floor_le (by positivity))
      have htv0 := htv n hn_tv m hm_ge1 r hr_lo hr_hi L₀ hL₀_proj hMa (E_empty L₀)
      have hmono_lin : probMarkedLin F L r (E_empty L) ≤ probMarkedLin F L₀ r (E_empty L₀) := by
        unfold probMarkedLin E_empty markedHits
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact_mod_cast card_le_card fun G hG => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.image_eq_empty,
            Finset.filter_eq_empty_iff] at hG ⊢
          intro x _
          exact @hG ⟨x.1, hL₀_sub x.2⟩ trivial
      have hMa_lb : ε_tv * (n : ℝ) - a_r ≤ (M : ℝ) * a_r := by
        have h1 : ε_tv * (n : ℝ) / a_r - 1 ≤ (M : ℝ) := by linarith [Nat.lt_floor_add_one (ε_tv * (n : ℝ) / a_r)]
        have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt ha_r_pos)
        rwa [sub_mul, div_mul_cancel₀ _ (ne_of_gt ha_r_pos), one_mul] at h2
      have hind_L0 : probMarkedInd F L₀ r (E_empty L₀) ≤ Real.exp (-(ε_tv * (n : ℝ)) + 1) := by
        rw [hprobEmpty_ind L₀ r, hL₀_card]
        have h1 : 1 - a_r ≤ Real.exp (-a_r) := by linarith [Real.add_one_le_exp (-a_r)]
        calc (1 - a_r) ^ M ≤ (Real.exp (-a_r)) ^ M := pow_le_pow_left₀ (by linarith) h1 M
          _ = Real.exp (-((M : ℝ) * a_r)) := by rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (-(ε_tv * (n : ℝ)) + 1) := Real.exp_le_exp.mpr (by linarith)
      have hind_L : probMarkedInd F L r (E_empty L) ≤ Real.exp (-(ε_tv * (n : ℝ))) := by
        rw [hprobEmpty_ind L r]
        have h1 : 1 - a_r ≤ Real.exp (-a_r) := by linarith [Real.add_one_le_exp (-a_r)]
        calc (1 - a_r) ^ N ≤ (Real.exp (-a_r)) ^ N := pow_le_pow_left₀ (by linarith) h1 N
          _ = Real.exp (-((N : ℝ) * a_r)) := by rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (-(ε_tv * (n : ℝ))) := Real.exp_le_exp.mpr (by linarith)
      have hlin_ub : probMarkedLin F L r (E_empty L) ≤
          Real.exp (-(ε_tv * (n : ℝ)) + 1) + Real.exp (-c_tv * (n : ℝ)) := by
        have h1 : probMarkedLin F L₀ r (E_empty L₀) ≤ probMarkedInd F L₀ r (E_empty L₀) + Real.exp (-c_tv * (n : ℝ)) :=
          (sub_le_iff_le_add'.mp (le_of_abs_le htv0))
        linarith
      have hlin_nn : 0 ≤ probMarkedLin F L r (E_empty L) := by unfold probMarkedLin; positivity
      have hind_nn : 0 ≤ probMarkedInd F L r (E_empty L) := by unfold probMarkedInd; positivity
      have hdiff_le : |probMarkedLin F L r (E_empty L) - probMarkedInd F L r (E_empty L)| ≤
          max (probMarkedLin F L r (E_empty L)) (probMarkedInd F L r (E_empty L)) := by
        rw [abs_le]; constructor <;> linarith [le_max_left (probMarkedLin F L r (E_empty L)) (probMarkedInd F L r (E_empty L)),
          le_max_right (probMarkedLin F L r (E_empty L)) (probMarkedInd F L r (E_empty L))]
      have he3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
      have heps_base : Real.exp (-(ε_tv * (n : ℝ))) ≤ Real.exp (-c_base * (n : ℝ)) := by
        apply Real.exp_le_exp.mpr
        rw [← neg_mul]
        exact mul_le_mul_of_nonneg_right (neg_le_neg hcb_eps) (le_of_lt hn_pos)
      have heps : Real.exp (-(ε_tv * (n : ℝ)) + 1) ≤ 3 * Real.exp (-c_base * (n : ℝ)) := by
        rw [Real.exp_add]
        calc Real.exp (-(ε_tv * (n : ℝ))) * Real.exp 1
            ≤ Real.exp (-c_base * (n : ℝ)) * 3 :=
              mul_le_mul heps_base he3 (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))
          _ = 3 * Real.exp (-c_base * (n : ℝ)) := mul_comm _ _
      have hctv : Real.exp (-c_tv * (n : ℝ)) ≤ Real.exp (-c_base * (n : ℝ)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hcb_tv) (le_of_lt hn_pos))
      have hmax_le : max (probMarkedLin F L r (E_empty L)) (probMarkedInd F L r (E_empty L)) ≤
          4 * Real.exp (-c_base * (n : ℝ)) := by
        apply max_le
        · exact hlin_ub.trans (by linarith)
        · exact hind_L.trans (heps_base.trans (by linarith [Real.exp_pos (-c_base * (n : ℝ))]))
      exact hdiff_le.trans hmax_le
  -- Bound `|probMarkedLin F L t (E_empty L) - probMarkedInd F L t (E_empty L)| ≤ 5 * exp(-c_base * n)` in all 3 cases!
  have hmain_diff : |probMarkedLin F L t (E_empty L) - probMarkedInd F L t (E_empty L)| ≤
      5 * Real.exp (-c_base * (n : ℝ)) := by
    by_cases ht_le : t ≤ tm
    · -- Range 1: `t ≤ tm`
      let a_t : ℝ := ((hammingBall F n t).card : ℝ) / q ^ n
      let a_m : ℝ := ((hammingBall F n tm).card : ℝ) / q ^ n
      have ha_mono : a_t ≤ a_m := by
        dsimp [a_t, a_m]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact_mod_cast card_le_card (fun y hy => by
          simp only [hammingBall, mem_filter, mem_univ, true_and] at hy ⊢
          exact hy.trans ht_le)
      have ham_le : a_m ≤ Real.exp (-(n : ℝ) * (R₂ * Real.log q + c_minus)) := by
        have htm_lt : tm < n := by
          have : (tm : ℝ) / (n : ℝ) ≤ θm := by
            rw [div_le_iff₀ hn_pos]; exact Nat.floor_le (by positivity)
          have hlt : (tm : ℝ) / (n : ℝ) < 1 := lt_of_le_of_lt this (by linarith)
          rw [div_lt_one hn_pos] at hlt; exact_mod_cast hlt
        have htm_θ : (tm : ℝ) / (n : ℝ) < p_q := by
          have : (tm : ℝ) / (n : ℝ) ≤ θm := by rw [div_le_iff₀ hn_pos]; exact Nat.floor_le (by positivity)
          linarith
        exact (hammingBall_density_le_exp_neg_KL F n tm hfl_pos htm_lt htm_θ).trans
          (Real.exp_le_exp.mpr (by nlinarith))
      have hNa_le : (N : ℝ) * a_t ≤ Real.exp (-c_minus * (n : ℝ)) := by
        calc (N : ℝ) * a_t ≤ (N : ℝ) * a_m := mul_le_mul_of_nonneg_left ha_mono (by positivity)
          _ ≤ Real.exp (R₂ * Real.log q * (n : ℝ)) * Real.exp (-(n : ℝ) * (R₂ * Real.log q + c_minus)) :=
              mul_le_mul (hN_le_qm.trans hqm_le) ham_le (by positivity) (by positivity)
          _ = Real.exp (-c_minus * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      -- `1 - probMarkedLin ≤ N * a_t` (union bound over `L`) and `1 - probMarkedInd ≤ N * a_t` (Bernoulli)!
      have hlin_ge : 1 - (N : ℝ) * a_t ≤ probMarkedLin F L t (E_empty L) := by
        unfold probMarkedLin E_empty markedHits
        have hcompl : (Fintype.card (GenQ F m n) : ℝ) -
            ((Finset.univ.filter (fun G : GenQ F m n =>
              (Finset.univ.filter (fun x : ↥L => G x.1 ∈ hammingBall F n t)).image (fun x => (x, G x.1)) = ∅)).card : ℝ) =
            ((Finset.univ.filter (fun G : GenQ F m n => ∃ x ∈ L, G x ∈ hammingBall F n t)).card : ℝ) := by
          have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (GenQ F m n)))
            (p := fun G => (Finset.univ.filter (fun x : ↥L => G x.1 ∈ hammingBall F n t)).image (fun x => (x, G x.1)) = ∅)
          have heq : Finset.univ.filter (fun G : GenQ F m n =>
              ¬ (Finset.univ.filter (fun x : ↥L => G x.1 ∈ hammingBall F n t)).image (fun x => (x, G x.1)) = ∅) =
              Finset.univ.filter (fun G : GenQ F m n => ∃ x ∈ L, G x ∈ hammingBall F n t) := by
            ext G; simp [Finset.image_eq_empty, Finset.filter_eq_empty_iff]
          rw [heq, Finset.card_univ] at hc
          have hc' : ((Finset.univ.filter (fun G : GenQ F m n =>
              (Finset.univ.filter (fun x : ↥L => G x.1 ∈ hammingBall F n t)).image (fun x => (x, G x.1)) = ∅)).card : ℝ) +
              ((Finset.univ.filter (fun G : GenQ F m n => ∃ x ∈ L, G x ∈ hammingBall F n t)).card : ℝ) =
              (Fintype.card (GenQ F m n) : ℝ) := by exact_mod_cast hc
          linarith
        have hunion : ((Finset.univ.filter (fun G : GenQ F m n => ∃ x ∈ L, G x ∈ hammingBall F n t)).card : ℝ) /
            (Fintype.card (GenQ F m n) : ℝ) ≤ (N : ℝ) * a_t := by
          have hsub : Finset.univ.filter (fun G : GenQ F m n => ∃ x ∈ L, G x ∈ hammingBall F n t) ⊆
              L.biUnion (fun x => Finset.univ.filter (fun G : GenQ F m n => G x ∈ hammingBall F n t)) := by
            intro G hG; rcases (mem_filter.mp hG).2 with ⟨x, hxL, hxK⟩
            exact mem_biUnion.mpr ⟨x, hxL, mem_filter.mpr ⟨mem_univ _, hxK⟩⟩
          have hcard_x : ∀ x ∈ L,
              ((Finset.univ.filter (fun G : GenQ F m n => G x ∈ hammingBall F n t)).card : ℝ) /
                (Fintype.card (GenQ F m n) : ℝ) = a_t := by
            intro x hx
            have hx0 : x ≠ 0 := hL_proj.1 x hx
            have hind : IsIndep (K := F) (fun _ : Unit => x) Finset.univ := by
              unfold IsIndep; rw [Fintype.linearIndependent_iff]
              intro c hc i
              have h0 : c ⟨(), mem_univ ()⟩ • x = 0 := by simpa using hc
              have := (smul_eq_zero.mp h0).resolve_right hx0
              cases i with
              | mk u hu => cases u; exact this
            have hev := eval_indep_uniform (F := F) (m := m) (n := n) (fun _ : Unit => x) Finset.univ hind
              (fun Z => if Z ⟨(), mem_univ ()⟩ ∈ hammingBall F n t then (1 : ℝ) else 0)
            have hL1 : (∑ G : GenQ F m n, if G x ∈ hammingBall F n t then (1 : ℝ) else 0) /
                (Fintype.card (GenQ F m n) : ℝ) =
                ((Finset.univ.filter (fun G : GenQ F m n => G x ∈ hammingBall F n t)).card : ℝ) /
                  (Fintype.card (GenQ F m n) : ℝ) := by simp [Finset.sum_boole]
            have hR1 : (∑ Z : ↥(Finset.univ : Finset Unit) → (Fin n → F),
                  if Z ⟨(), mem_univ ()⟩ ∈ hammingBall F n t then (1 : ℝ) else 0) /
                (Fintype.card (↥(Finset.univ : Finset Unit) → (Fin n → F)) : ℝ) = a_t := by
              have hbij : (Finset.univ.filter (fun Z : ↥(Finset.univ : Finset Unit) → (Fin n → F) =>
                  Z ⟨(), mem_univ ()⟩ ∈ hammingBall F n t)).card = (hammingBall F n t).card := by
                refine Finset.card_bij (fun Z _ => Z ⟨(), mem_univ ()⟩)
                  (fun Z hZ => (mem_filter.mp hZ).2)
                  (fun Z₁ _ Z₂ _ h => funext fun ⟨⟨⟩, _⟩ => h)
                  (fun y hy => ⟨fun _ => y, mem_filter.mpr ⟨mem_univ _, hy⟩, rfl⟩)
              rw [Finset.sum_boole, hbij, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
                Fintype.card_coe, Finset.card_univ, Fintype.card_unit, pow_one]
              push_cast; rfl
            rw [← hL1, ← hR1]; exact hev
          have h1 : (Finset.univ.filter (fun G : GenQ F m n => ∃ x ∈ L, G x ∈ hammingBall F n t)).card ≤
              ∑ x ∈ L, (Finset.univ.filter (fun G : GenQ F m n => G x ∈ hammingBall F n t)).card :=
            (card_le_card hsub).trans Finset.card_biUnion_le
          have h2 : ((Finset.univ.filter (fun G : GenQ F m n => ∃ x ∈ L, G x ∈ hammingBall F n t)).card : ℝ) /
              (Fintype.card (GenQ F m n) : ℝ) ≤
              ∑ x ∈ L, ((Finset.univ.filter (fun G : GenQ F m n => G x ∈ hammingBall F n t)).card : ℝ) /
                (Fintype.card (GenQ F m n) : ℝ) := by
            rw [← Finset.sum_div]
            exact div_le_div_of_nonneg_right (by exact_mod_cast h1) (by positivity)
          rw [Finset.sum_congr rfl hcard_x, Finset.sum_const, nsmul_eq_mul] at h2
          exact h2
        have hposG : (0 : ℝ) < (Fintype.card (GenQ F m n) : ℝ) := by exact_mod_cast Fintype.card_pos
        have hdiv_eq : 1 - ((Finset.univ.filter (fun G : GenQ F m n =>
              (Finset.univ.filter (fun x : ↥L => G x.1 ∈ hammingBall F n t)).image (fun x => (x, G x.1)) = ∅)).card : ℝ) /
              (Fintype.card (GenQ F m n) : ℝ) =
            ((Finset.univ.filter (fun G : GenQ F m n => ∃ x ∈ L, G x ∈ hammingBall F n t)).card : ℝ) /
              (Fintype.card (GenQ F m n) : ℝ) := by
          rw [← div_self (ne_of_gt hposG), ← sub_div, hcompl]
        have hcard_dec : (Finset.univ.filter (fun G : GenQ F m n =>
              (Finset.univ.filter (fun x : ↥L => G x.1 ∈ hammingBall F n t)).image (fun x => (x, G x.1)) = ∅)).card =
            (Finset.univ.filter (fun G : GenQ F m n =>
              (Finset.univ.filter (fun x : ↥L => G x.1 ∈ hammingBall F n t)).image (fun x => (x, G x.1)) = ∅)).card := rfl
        have hprob_eq : ((Finset.univ.filter (fun G : GenQ F m n =>
              (Finset.univ.filter (fun x : ↥L => G x.1 ∈ hammingBall F n t)).image (fun x => (x, G x.1)) = ∅)).card : ℝ) /
              (Fintype.card (GenQ F m n) : ℝ) =
            1 - ((Finset.univ.filter (fun G : GenQ F m n => ∃ x ∈ L, G x ∈ hammingBall F n t)).card : ℝ) /
              (Fintype.card (GenQ F m n) : ℝ) := by linarith
        calc 1 - (N : ℝ) * a_t
            ≤ 1 - ((Finset.univ.filter (fun G : GenQ F m n => ∃ x ∈ L, G x ∈ hammingBall F n t)).card : ℝ) /
                (Fintype.card (GenQ F m n) : ℝ) := by linarith
          _ = ((Finset.univ.filter (fun G : GenQ F m n =>
                (Finset.univ.filter (fun x : ↥L => G x.1 ∈ hammingBall F n t)).image (fun x => (x, G x.1)) = ∅)).card : ℝ) /
                (Fintype.card (GenQ F m n) : ℝ) := hprob_eq.symm
          _ = _ := by congr 1; norm_cast; convert hcard_dec
      have hind_ge : 1 - (N : ℝ) * a_t ≤ probMarkedInd F L t (E_empty L) := by
        rw [hprobEmpty_ind L t]
        have ha_nn : 0 ≤ a_t := by dsimp [a_t]; positivity
        have ha_le1 : a_t ≤ 1 := by
          dsimp [a_t]; rw [div_le_one (by positivity)]
          have := Finset.card_le_univ (hammingBall F n t)
          simp only [Fintype.card_fun, Fintype.card_fin] at this; dsimp [q]; exact_mod_cast this
        have hbern : ∀ k : ℕ, 1 - (k : ℝ) * a_t ≤ (1 - a_t) ^ k := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ, Nat.cast_add, Nat.cast_one]
            have hka : 0 ≤ (k : ℝ) * a_t ^ 2 := by positivity
            nlinarith
        exact hbern N
      have hlin_le1 : probMarkedLin F L t (E_empty L) ≤ 1 := by
        unfold probMarkedLin; rw [div_le_one (by exact_mod_cast Fintype.card_pos)]; exact_mod_cast Finset.card_le_univ _
      have hind_le1 : probMarkedInd F L t (E_empty L) ≤ 1 := by
        unfold probMarkedInd; rw [div_le_one (by exact_mod_cast Fintype.card_pos)]; exact_mod_cast Finset.card_le_univ _
      have hcm : Real.exp (-c_minus * (n : ℝ)) ≤ Real.exp (-c_base * (n : ℝ)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hcb_m) (le_of_lt hn_pos))
      rw [abs_le]; constructor <;> linarith [Real.exp_pos (-c_base * (n : ℝ))]
    · by_cases ht_le_p : t ≤ tp
      · -- Range 2: `tm < t ≤ tp`
        have h1 := hmid t (by omega) ht_le_p
        linarith [Real.exp_pos (-c_base * (n : ℝ))]
      · -- Range 3: `t > tp`
        have htp_le : tp ≤ t := by omega
        -- At `r = tp`, `(N : ℝ) * a(tp) > ε_tv * n`, so both `probMarkedInd(tp)` and `probMarkedLin(tp)` are tiny!
        let a_p : ℝ := ((hammingBall F n tp).card : ℝ) / q ^ n
        have hap_ge : Real.exp (-(n : ℝ) * (R₁ * Real.log q - c_plus)) / ((n : ℝ) + 1) ≤ a_p := by
          -- `|K(tp)| ≥ C(n, tp) * (q - 1)^{tp}` and `binom_peak_lower_bound`!
          have htp0 : 0 < tp := by
            have : tm < tp := by
              have h1 : (tm : ℝ) ≤ θm * (n : ℝ) := Nat.floor_le (by positivity)
              have h2 : θp * (n : ℝ) ≤ (tp : ℝ) := Nat.le_ceil _
              have h3 : (tm : ℝ) < (tp : ℝ) :=
                lt_of_le_of_lt h1 (lt_of_lt_of_le (mul_lt_mul_of_pos_right hθmp hn_pos) h2)
              exact_mod_cast h3
            omega
          have hpeak := binom_peak_lower_bound n tp htp0 hce_lt
          set θ_p := (tp : ℝ) / (n : ℝ)
          have hθp0 : 0 < θ_p := div_pos (by positivity) hn_pos
          have hθp1 : θ_p < 1 := by dsimp [θ_p]; rw [div_lt_one hn_pos]; exact_mod_cast hce_lt
          have hK_ge : (n.choose tp : ℝ) * (q - 1) ^ tp ≤ ((hammingBall F n tp).card : ℝ) := by
            -- Exact weight `tp` vectors inside `hammingBall F n tp`
            let WtT := (hammingBall F n tp).filter (fun y => hammingWt y = tp)
            have hle : WtT.card ≤ (hammingBall F n tp).card := card_le_card (filter_subset _ _)
            have hcard_WtT : WtT.card = n.choose tp * (Fintype.card F - 1) ^ tp := by
              have hbi : WtT = (Finset.univ.powersetCard tp : Finset (Finset (Fin n))).biUnion
                  (fun S => Finset.univ.filter (fun y : Fin n → F => Finset.univ.filter (fun i => y i ≠ 0) = S)) := by
                ext y
                constructor
                · intro hy
                  have hwt : hammingWt y = tp := (Finset.mem_filter.mp hy).2
                  refine Finset.mem_biUnion.mpr ⟨Finset.univ.filter (fun i => y i ≠ 0),
                    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hwt⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
                · intro hy
                  rcases Finset.mem_biUnion.mp hy with ⟨S, hS, hyS⟩
                  have hSc : S.card = tp := (Finset.mem_powersetCard.mp hS).2
                  have hfeq : Finset.univ.filter (fun i => y i ≠ 0) = S := (Finset.mem_filter.mp hyS).2
                  have hwt : hammingWt y = tp := by unfold hammingWt; rw [hfeq, hSc]
                  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_eq hwt⟩, hwt⟩
              rw [hbi, Finset.card_biUnion]
              · have hfib : ∀ S ∈ (Finset.univ.powersetCard tp : Finset (Finset (Fin n))),
                    (Finset.univ.filter (fun y : Fin n → F => Finset.univ.filter (fun i => y i ≠ 0) = S)).card =
                    (Fintype.card F - 1) ^ tp := by
                  intro S hS
                  have hSc : S.card = tp := (mem_powersetCard.mp hS).2
                  have hbij : (Finset.univ.filter (fun y : Fin n → F => Finset.univ.filter (fun i => y i ≠ 0) = S)).card =
                      Fintype.card (↥S → {c : F // c ≠ 0}) := by
                    refine Finset.card_bij
                      (fun y hy => fun i : ↥S => ⟨y i.1, by
                        have h1 := (mem_filter.mp hy).2
                        have hi : i.1 ∈ Finset.univ.filter (fun j => y j ≠ 0) := by rw [h1]; exact i.2
                        exact (mem_filter.mp hi).2⟩)
                      (fun _ _ => mem_univ _)
                      (fun y₁ hy₁ y₂ hy₂ h => by
                        funext i
                        by_cases hi : i ∈ S
                        · exact congrArg Subtype.val (congrFun h ⟨i, hi⟩)
                        · have h1 : y₁ i = 0 := by
                            by_contra hne
                            have : i ∈ Finset.univ.filter (fun j => y₁ j ≠ 0) := mem_filter.mpr ⟨mem_univ _, hne⟩
                            rw [(mem_filter.mp hy₁).2] at this; exact hi this
                          have h2 : y₂ i = 0 := by
                            by_contra hne
                            have : i ∈ Finset.univ.filter (fun j => y₂ j ≠ 0) := mem_filter.mpr ⟨mem_univ _, hne⟩
                            rw [(mem_filter.mp hy₂).2] at this; exact hi this
                          rw [h1, h2])
                      (fun f _ => ⟨fun i => if hi : i ∈ S then (f ⟨i, hi⟩).1 else 0,
                        mem_filter.mpr ⟨mem_univ _, by
                          ext i; simp only [mem_filter, mem_univ, true_and]
                          by_cases hi : i ∈ S
                          · simp [hi, (f ⟨i, hi⟩).2]
                          · simp [hi]⟩,
                        by funext i; ext; simp [i.2]⟩)
                  have hnz : Fintype.card {c : F // c ≠ 0} = Fintype.card F - 1 := by
                    have h0 : Fintype.card {c : F // c = 0} = 1 := Fintype.card_unique
                    have hc := Fintype.card_subtype_compl (fun c : F => c = 0)
                    change Fintype.card {c : F // ¬ c = 0} = _
                    omega
                  rw [hbij, Fintype.card_fun, Fintype.card_coe, hSc, hnz]
                rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
                  Finset.card_univ, Fintype.card_fin]
              · intro S₁ _ S₂ _ hne
                simp only [Function.onFun, Finset.disjoint_left, mem_filter, mem_univ, true_and]
                intro y h1 h2; exact hne (h1.symm.trans h2)
            have hcast : ((n.choose tp * (Fintype.card F - 1) ^ tp : ℕ) : ℝ) ≤ ((hammingBall F n tp).card : ℝ) := by
              exact_mod_cast hcard_WtT ▸ hle
            rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ Fintype.card F), Nat.cast_one] at hcast
            exact hcast
          have hexp_eq : Real.exp (-(n : ℝ) * binKLNat θ_p p_q) =
              ((q - 1) ^ tp / q ^ n) / (θ_p ^ tp * (1 - θ_p) ^ (n - tp)) := by
            have h1θp : 0 < 1 - θ_p := by linarith
            have h1pq : 1 - p_q = 1 / q := by dsimp [p_q]; ring
            have hpq_eq : p_q = (q - 1) / q := by dsimp [p_q]; field_simp [ne_of_gt hq_pos]
            have hposR : 0 < ((q - 1) ^ tp / q ^ n) / (θ_p ^ tp * (1 - θ_p) ^ (n - tp)) := by positivity
            rw [← Real.exp_log hposR]; congr 1
            rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
              Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
              Nat.cast_sub (le_of_lt hce_lt)]
            unfold binKLNat
            rw [h1pq, hpq_eq, Real.log_div (ne_of_gt hθp0) (by positivity),
              Real.log_div (ne_of_gt hq1_pos) (ne_of_gt hq_pos),
              Real.log_div (ne_of_gt h1θp) (by positivity),
              Real.log_div (by norm_num) (ne_of_gt hq_pos), Real.log_one, zero_sub]
            have htp_eq : (tp : ℝ) = (n : ℝ) * θ_p := by dsimp [θ_p]; field_simp [ne_of_gt hn_pos]
            rw [htp_eq]; ring
          have hap_kl : Real.exp (-(n : ℝ) * binKLNat θ_p p_q) / ((n : ℝ) + 1) ≤ a_p := by
            rw [hexp_eq]
            dsimp [a_p]
            have h1 : 1 / ((n : ℝ) + 1) ≤ (n.choose tp : ℝ) * θ_p ^ tp * (1 - θ_p) ^ (n - tp) := by
              rw [div_le_iff₀ (by positivity)]; linarith
            have h2 : (((q - 1) ^ tp / q ^ n) / (θ_p ^ tp * (1 - θ_p) ^ (n - tp))) / ((n : ℝ) + 1) ≤
                (n.choose tp : ℝ) * (q - 1) ^ tp / q ^ n := by
              have hpos_d : 0 < θ_p ^ tp * (1 - θ_p) ^ (n - tp) :=
                mul_pos (pow_pos hθp0 _) (pow_pos (sub_pos.mpr hθp1) _)
              have h1' : (1 / ((n : ℝ) + 1)) / (θ_p ^ tp * (1 - θ_p) ^ (n - tp)) ≤ (n.choose tp : ℝ) := by
                rw [div_le_iff₀ hpos_d]; linarith
              calc (((q - 1) ^ tp / q ^ n) / (θ_p ^ tp * (1 - θ_p) ^ (n - tp))) / ((n : ℝ) + 1)
                  = ((1 / ((n : ℝ) + 1)) / (θ_p ^ tp * (1 - θ_p) ^ (n - tp))) * ((q - 1) ^ tp / q ^ n) := by ring
                _ ≤ (n.choose tp : ℝ) * ((q - 1) ^ tp / q ^ n) :=
                    mul_le_mul_of_nonneg_right h1' (by positivity)
                _ = (n.choose tp : ℝ) * (q - 1) ^ tp / q ^ n := by ring
            exact h2.trans (div_le_div_of_nonneg_right hK_ge (by positivity))
          have hexp_le : Real.exp (-(n : ℝ) * (R₁ * Real.log q - c_plus)) ≤ Real.exp (-(n : ℝ) * binKLNat θ_p p_q) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hce_KL (neg_nonpos.mpr (le_of_lt hn_pos)))
          exact (div_le_div_of_nonneg_right hexp_le (by positivity)).trans hap_kl
        have hN_ge : q ^ m / q ≤ (N : ℝ) := by
          dsimp [N]; rw [hL_card]
          have h1 : (Fintype.card F) ^ (m - 1) ≤ ((Fintype.card F) ^ m - 1) / (Fintype.card F - 1) := by
            have hdiv : (Fintype.card F - 1) * (Fintype.card F) ^ (m - 1) ≤ (Fintype.card F) ^ m - 1 := by
              have hpow : (Fintype.card F) ^ m = (Fintype.card F) * (Fintype.card F) ^ (m - 1) := by
                rw [← pow_succ', Nat.sub_add_cancel hm_ge1]
              have hge1 : 1 ≤ (Fintype.card F) ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
              zify [show 1 ≤ Fintype.card F by omega, show 1 ≤ (Fintype.card F) ^ m by exact Nat.one_le_pow _ _ (by omega)]
              have hpow' : ((Fintype.card F) ^ m : ℤ) = (Fintype.card F : ℤ) * ((Fintype.card F) ^ (m - 1) : ℤ) := by
                exact_mod_cast hpow
              nlinarith
            exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
          have hcast : ((Fintype.card F : ℝ) ^ (m - 1)) ≤ ((((Fintype.card F) ^ m - 1) / (Fintype.card F - 1) : ℕ) : ℝ) := by
            exact_mod_cast h1
          have hpow : q ^ m / q = (Fintype.card F : ℝ) ^ (m - 1) := by
            dsimp [q]
            have hm1_eq : m = (m - 1) + 1 := by omega
            conv_lhs => rw [hm1_eq, pow_succ]
            exact mul_div_cancel_right₀ _ (ne_of_gt hq_pos)
          rw [hpow]; exact hcast
        have hNap_gt : ε_tv * (n : ℝ) < (N : ℝ) * a_p := by
          have hqm_ge : Real.exp (R₁ * Real.log q * (n : ℝ)) ≤ q ^ m := by
            rw [show q ^ m = Real.exp ((m : ℝ) * Real.log q) by
              rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq_pos]; ring]
            apply Real.exp_le_exp.mpr
            have hm_ge : R₁ * (n : ℝ) ≤ (m : ℝ) := (le_div_iff₀ hn_pos).mp hm1
            nlinarith
          have h1 : Real.exp (c_plus * (n : ℝ)) / (((n : ℝ) + 1) * q) ≤ (N : ℝ) * a_p := by
            calc Real.exp (c_plus * (n : ℝ)) / (((n : ℝ) + 1) * q)
                = (Real.exp (R₁ * Real.log q * (n : ℝ)) / q) *
                  (Real.exp (-(n : ℝ) * (R₁ * Real.log q - c_plus)) / ((n : ℝ) + 1)) := by
                    rw [div_mul_div_comm, ← Real.exp_add]; congr 1
                    · congr 1; ring
                    · ring
              _ ≤ (N : ℝ) * a_p :=
                  mul_le_mul ((div_le_div_of_nonneg_right hqm_ge (le_of_lt hq_pos)).trans hN_ge)
                    hap_ge (by positivity) (by positivity)
          have h2 : ε_tv * (n : ℝ) < Real.exp (c_plus * (n : ℝ)) / (((n : ℝ) + 1) * q) := by
            rw [lt_div_iff₀ (by positivity)]; linarith
          exact lt_of_lt_of_le h2 h1
        have hind_tp : probMarkedInd F L tp (E_empty L) ≤ Real.exp (-c_base * (n : ℝ)) := by
          rw [hprobEmpty_ind L tp]
          have ha_le1 : a_p ≤ 1 := by
            dsimp [a_p]; rw [div_le_one (by positivity)]
            have := Finset.card_le_univ (hammingBall F n tp)
            simp only [Fintype.card_fun, Fintype.card_fin] at this; dsimp [q]; exact_mod_cast this
          have h1 : 1 - a_p ≤ Real.exp (-a_p) := by linarith [Real.add_one_le_exp (-a_p)]
          calc (1 - a_p) ^ N ≤ (Real.exp (-a_p)) ^ N := pow_le_pow_left₀ (by linarith) h1 N
            _ = Real.exp (-((N : ℝ) * a_p)) := by rw [← Real.exp_nat_mul]; congr 1; ring
            _ ≤ Real.exp (-(ε_tv * (n : ℝ))) := Real.exp_le_exp.mpr (by linarith)
            _ ≤ Real.exp (-c_base * (n : ℝ)) := by
                apply Real.exp_le_exp.mpr; rw [← neg_mul]
                exact mul_le_mul_of_nonneg_right (neg_le_neg hcb_eps) (le_of_lt hn_pos)
        have hmid_tp := hmid tp (by
          have h1 : (tm : ℝ) ≤ θm * (n : ℝ) := Nat.floor_le (by positivity)
          have h2 : θp * (n : ℝ) ≤ (tp : ℝ) := Nat.le_ceil _
          exact_mod_cast (show (tm : ℝ) ≤ (tp : ℝ) by nlinarith)) le_rfl
        have hlin_tp : probMarkedLin F L tp (E_empty L) ≤ 5 * Real.exp (-c_base * (n : ℝ)) := by
          have := (sub_le_iff_le_add'.mp (le_of_abs_le hmid_tp)); linarith
        -- Monotonicity from `tp` to `t` (`tp ≤ t`)!
        have hlin_t : probMarkedLin F L t (E_empty L) ≤ probMarkedLin F L tp (E_empty L) := by
          rw [hprobLin_eq t, hprobLin_eq tp]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have hsub : Finset.univ.filter (fun G : GenQ F m n => ∀ x : Fin m → F, x ≠ 0 → t < hammingWt (G x)) ⊆
              Finset.univ.filter (fun G : GenQ F m n => ∀ x : Fin m → F, x ≠ 0 → tp < hammingWt (G x)) :=
            fun G hG => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx =>
              lt_of_le_of_lt htp_le ((Finset.mem_filter.mp hG).2 x hx)⟩
          exact_mod_cast card_le_card hsub
        have hind_t : probMarkedInd F L t (E_empty L) ≤ probMarkedInd F L tp (E_empty L) := by
          rw [hprobEmpty_ind L t, hprobEmpty_ind L tp]
          have hmono_K : ((hammingBall F n tp).card : ℝ) / q ^ n ≤ ((hammingBall F n t).card : ℝ) / q ^ n :=
            div_le_div_of_nonneg_right (by exact_mod_cast card_le_card (fun y hy => by
              simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
              exact hy.trans htp_le)) (by positivity)
          have hle1 : ((hammingBall F n t).card : ℝ) / q ^ n ≤ 1 := by
            rw [div_le_one (by positivity)]
            have := Finset.card_le_univ (hammingBall F n t)
            simp only [Fintype.card_fun, Fintype.card_fin] at this; dsimp [q]; exact_mod_cast this
          exact pow_le_pow_left₀ (by linarith) (by linarith) N
        have hlin_nn : 0 ≤ probMarkedLin F L t (E_empty L) := by unfold probMarkedLin; positivity
        have hind_nn : 0 ≤ probMarkedInd F L t (E_empty L) := by unfold probMarkedInd; positivity
        rw [abs_le]; constructor <;> linarith [Real.exp_pos (-c_base * (n : ℝ))]
  -- Combine `hcond_err` and `hmain_diff`!
  rw [hprobInd_eq]
  have hcrank : Real.exp (-c_rank * (n : ℝ)) ≤ Real.exp (-c_base * (n : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hcb_r) (le_of_lt hn_pos))
  have htri : |probMinDistGt F m n t - probMarkedInd F L t (E_empty L)| ≤
      6 * Real.exp (-c_base * (n : ℝ)) := by
    have := abs_sub_le (probMinDistGt F m n t) (probMarkedLin F L t (E_empty L)) (probMarkedInd F L t (E_empty L))
    linarith
  have hsplit_exp : Real.exp (-c_base * (n : ℝ)) = Real.exp (-(c_base / 2) * (n : ℝ)) * Real.exp (-c' * (n : ℝ)) := by
    rw [← Real.exp_add]; congr 1; dsimp [c']; ring
  rw [hsplit_exp] at htri
  nlinarith [Real.exp_pos (-c' * (n : ℝ)), Real.exp_pos (-(c_base / 2) * (n : ℝ))]

end ExponentialTV

end InfoTheory.PaperProofs.GilbertVarshamovStoppedSieve
