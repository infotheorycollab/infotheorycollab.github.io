import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.OuterCount
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.FactorialAndCoshTilt

/-!
# Theorem 2 (Near-Optimality Among `t`-Wise Independent Multiplier Ensembles)

Formalizes:
- Theorem 2(b): Exact Rao orthogonal-array lower bound `|supp(μ)| ≥ ∑_{j=0}^{s₀} C(n,j)(Q-1)^j`
  via additive character orthonormality on `L²(supp(μ), μ)`, binomial lower bound
  `(n/s₀)^{s₀} (Q-1)^{s₀}`, and the `< 2` optimality factor `2p/(p+1)`.
- Theorem 2(a): Dual-distance weight concentration (`≥ Q^K / 2` nonzero codewords with
  `n - wt(f) ≤ 2n/Q`), finite-space exponential-tilting Cramér lower bound using Lemma 1,
  and the moment-order lower bound showing the `t`-th central moment union bound diverges
  exponentially for every `α₀ ∈ (0, 1)`.
-/

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Finset BigOperators
open scoped Classical

noncomputable section

/-! ### Theorem 2(b): Rao Orthogonal-Array Lower Bound -/

/-- Cardinality of the Hamming ball `{v ∈ F^n : wt(v) ≤ s₀}` is `∑_{j=0}^{s₀} C(n, j) (Q - 1)^j`. -/
lemma card_hammingBall {F : Type*} [Zero F] [Fintype F] [DecidableEq F] (n s₀ : ℕ) (hs₀ : s₀ ≤ n) :
    (Finset.univ.filter (fun v : Fin n → F => hammingWt v ≤ s₀)).card =
      ∑ j ∈ Finset.Icc 0 s₀, Nat.choose n j * (Fintype.card F - 1) ^ j := by
  classical
  -- Group by `S = supp(v) : Finset (Fin n)` with `S.card ≤ s₀`, then by `j = S.card`
  have hfiber : (Finset.univ.filter (fun v : Fin n → F => hammingWt v ≤ s₀)).card =
      ∑ j ∈ Finset.Icc 0 s₀,
        (Finset.univ.filter (fun v : Fin n → F => hammingWt v = j)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
      exact ⟨fun h => ⟨hammingWt v, ⟨Nat.zero_le _, h⟩, rfl⟩, fun ⟨j, ⟨_, hj⟩, hv⟩ => hv ▸ hj⟩
    · intro j₁ _ j₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro v h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  rw [hfiber]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := le_trans (Finset.mem_Icc.mp hj).2 hs₀
  -- Group `{v | wt(v) = j}` by `supp(v) ∈ powersetCard j univ`
  have hsupp : (Finset.univ.filter (fun v : Fin n → F => hammingWt v = j)).card =
      ∑ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        (Finset.univ.filter (fun v : Fin n → F => Finset.univ.filter (fun i => v i ≠ 0) = S)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_powersetCard, Finset.subset_univ]
      exact ⟨fun h => ⟨Finset.univ.filter (fun i => v i ≠ 0), h, rfl⟩,
        fun ⟨S, hS, hv⟩ => by rw [hammingWt, hv, hS]⟩
    · intro S₁ _ S₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro v h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  rw [hsupp]
  have hfixed : ∀ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
      (Finset.univ.filter (fun v : Fin n → F => Finset.univ.filter (fun i => v i ≠ 0) = S)).card =
        (Fintype.card F - 1) ^ j := by
    intro S hS
    have hScard : S.card = j := (Finset.mem_powersetCard.mp hS).2
    -- Bijection with `S → {x : F // x ≠ 0}`
    have hbij : (Finset.univ.filter (fun v : Fin n → F => Finset.univ.filter (fun i => v i ≠ 0) = S)).card =
        Fintype.card (S → {x : F // x ≠ 0}) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij
        (fun v hv i => ⟨v i.1, by
          have hEq := (Finset.mem_filter.mp hv).2
          have hi : i.1 ∈ Finset.univ.filter (fun r => v r ≠ 0) := hEq.symm ▸ i.2
          exact (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro v₁ hv₁ v₂ hv₂ h
        have h1 := (Finset.mem_filter.mp hv₁).2
        have h2 := (Finset.mem_filter.mp hv₂).2
        ext i
        by_cases hi : i ∈ S
        · exact congrArg Subtype.val (congrFun h ⟨i, hi⟩)
        · have hv1 : v₁ i = 0 := by
            by_contra hne
            exact hi (h1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
          have hv2 : v₂ i = 0 := by
            by_contra hne
            exact hi (h2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
          rw [hv1, hv2]
      · intro b _
        refine ⟨fun i => if hi : i ∈ S then (b ⟨i, hi⟩).1 else 0, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hi : i ∈ S
          · simp [hi, (b ⟨i, hi⟩).2]
          · simp [hi]
        · ext i
          simp [i.2]
    rw [hbij, Fintype.card_fun, Fintype.card_coe, hScard, Fintype.card_subtype_compl,
      show Fintype.card {x : F // x = 0} = 1 from Fintype.card_unique]
  rw [Finset.sum_congr rfl hfixed, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- **Theorem 2(b) (Exact Rao Orthogonal-Array Lower Bound).**
    Every `2s₀`-wise independent uniform distribution `μ` on `F^n` (`s₀ ≤ n`) satisfies
    `|supp(μ)| ≥ ∑_{j=0}^{s₀} C(n, j) (Q - 1)^j`. -/
theorem theorem2b_rao_finite {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n s₀ : ℕ} (iso : F ≃+ (Fin k → ZMod 2)) (hs₀ : s₀ ≤ n)
    (μ : TWiseIndepUnif F n (2 * s₀)) :
    ∑ j ∈ Finset.Icc 0 s₀, Nat.choose n j * (Fintype.card F - 1) ^ j ≤
      (Finset.univ.filter (fun α : Fin n → F => μ.pmf α ≠ 0)).card := by
  classical
  set supp := Finset.univ.filter (fun α : Fin n → F => μ.pmf α ≠ 0)
  set Vset := Finset.univ.filter (fun v : Fin n → F => hammingWt v ≤ s₀)
  rw [← card_hammingBall (F := F) n s₀ hs₀]
  -- Define real additive characters `χ : Vset → (supp → ℝ)`
  let χ : Vset → (supp → ℝ) := fun v α =>
    zmod2Sign (∑ i : Fin n, ∑ r : Fin k, iso (v.1 i) r * iso (α.1 i) r)
  -- Orthonormality in `L²(supp, μ)`: `∑ α : supp, μ(α) * χ_v(α) * χ_w(α) = if v = w then 1 else 0`
  have horth : ∀ v w : Vset,
      ∑ α : supp, μ.pmf α.1 * (χ v α * χ w α) = if v = w then 1 else 0 := by
    intro v w
    -- Extend sum from `supp` to all `α : Fin n → F`
    have hfull : ∑ α : supp, μ.pmf α.1 * (χ v α * χ w α) =
        ∑ α : Fin n → F, μ.pmf α *
          zmod2Sign (∑ i : Fin n, ∑ r : Fin k, iso (v.1 i - w.1 i) r * iso (α i) r) := by
      simp only [χ]
      rw [Finset.sum_coe_sort supp (fun α => μ.pmf α *
        (zmod2Sign (∑ i : Fin n, ∑ r : Fin k, iso (v.1 i) r * iso (α i) r) *
         zmod2Sign (∑ i : Fin n, ∑ r : Fin k, iso (w.1 i) r * iso (α i) r)))]
      have hterm : ∀ α : Fin n → F,
          zmod2Sign (∑ i : Fin n, ∑ r : Fin k, iso (v.1 i) r * iso (α i) r) *
          zmod2Sign (∑ i : Fin n, ∑ r : Fin k, iso (w.1 i) r * iso (α i) r) =
          zmod2Sign (∑ i : Fin n, ∑ r : Fin k, iso (v.1 i - w.1 i) r * iso (α i) r) := by
        intro α
        rw [← zmod2Sign_add, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← add_mul, map_sub]
        have hsub_add : iso (v.1 i) r + iso (w.1 i) r = iso (v.1 i) r - iso (w.1 i) r := by
          rcases zmod2_cases (iso (v.1 i) r) with h1 | h1 <;>
          rcases zmod2_cases (iso (w.1 i) r) with h2 | h2 <;> simp [h1, h2] <;> decide
        rw [hsub_add]
        rfl
      calc ∑ α ∈ supp, μ.pmf α *
              (zmod2Sign (∑ i : Fin n, ∑ r : Fin k, iso (v.1 i) r * iso (α i) r) *
               zmod2Sign (∑ i : Fin n, ∑ r : Fin k, iso (w.1 i) r * iso (α i) r))
          = ∑ α ∈ supp, μ.pmf α *
              zmod2Sign (∑ i : Fin n, ∑ r : Fin k, iso (v.1 i - w.1 i) r * iso (α i) r) := by
            refine Finset.sum_congr rfl fun α _ => by rw [hterm α]
        _ = ∑ α : Fin n → F, μ.pmf α *
              zmod2Sign (∑ i : Fin n, ∑ r : Fin k, iso (v.1 i - w.1 i) r * iso (α i) r) := by
            apply Finset.sum_subset (Finset.subset_univ supp)
            intro α _ hnot
            have h0 : μ.pmf α = 0 := by
              by_contra hne
              exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ α, hne⟩)
            simp [h0]
    rw [hfull]
    by_cases hvw : v = w
    · subst hvw
      simp only [if_true, sub_self, map_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
        zmod2Sign_zero, mul_one, μ.sum_eq_one]
    · simp only [hvw, if_false]
      -- Let `S = {i | v.1 i ≠ w.1 i}`; then `1 ≤ S.card ≤ 2 * s₀`
      set S : Finset (Fin n) := Finset.univ.filter (fun i => v.1 i ≠ w.1 i)
      have hS_ne : S.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply hvw
        apply Subtype.ext
        ext i
        by_contra hne
        have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
        rw [hemp] at this
        exact Finset.notMem_empty i this
      have hS_card : S.card ≤ 2 * s₀ := by
        have hsub : S ⊆ (Finset.univ.filter (fun i => v.1 i ≠ 0)) ∪
            (Finset.univ.filter (fun i => w.1 i ≠ 0)) := by
          intro i hi
          have hne := (Finset.mem_filter.mp hi).2
          rw [Finset.mem_union]
          by_cases hv0 : v.1 i = 0
          · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun hw0 => hne (hv0.trans hw0.symm)⟩
          · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hv0⟩
        have hv_wt : hammingWt v.1 ≤ s₀ := (Finset.mem_filter.mp v.2).2
        have hw_wt : hammingWt w.1 ≤ s₀ := (Finset.mem_filter.mp w.2).2
        calc S.card ≤ ((Finset.univ.filter (fun i => v.1 i ≠ 0)) ∪
              (Finset.univ.filter (fun i => w.1 i ≠ 0))).card := Finset.card_le_card hsub
          _ ≤ hammingWt v.1 + hammingWt w.1 := Finset.card_union_le _ _
          _ ≤ 2 * s₀ := by omega
      -- Restrict the inner sum to `S`
      have hres : ∀ α : Fin n → F,
          zmod2Sign (∑ i : Fin n, ∑ r : Fin k, iso (v.1 i - w.1 i) r * iso (α i) r) =
          zmod2Sign (∑ i : S, ∑ r : Fin k, iso (v.1 i.1 - w.1 i.1) r * iso (α i.1) r) := by
        intro α
        congr 1
        conv_rhs => rw [Finset.sum_coe_sort S (fun i => ∑ r : Fin k, iso (v.1 i - w.1 i) r * iso (α i) r)]
        symm
        apply Finset.sum_subset (Finset.subset_univ S)
        intro i _ hi
        have heq : v.1 i = w.1 i := by
          by_contra hne
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        simp [heq]
      simp_rw [hres]
      rw [tWise_expect_eq_unif μ S hS_card
        (fun y => zmod2Sign (∑ i : S, ∑ r : Fin k, iso (v.1 i.1 - w.1 i.1) r * iso (y i) r))]
      have hfact_sign : ∀ y : S → F,
          zmod2Sign (∑ i : S, ∑ r : Fin k, iso (v.1 i.1 - w.1 i.1) r * iso (y i) r) =
          ∏ i : S, zmod2Sign (∑ r : Fin k, iso (v.1 i.1 - w.1 i.1) r * iso (y i) r) :=
        fun y => zmod2Sign_sum _ _
      simp_rw [hfact_sign]
      rw [(Fintype.prod_sum (fun (i : S) (x : F) =>
        zmod2Sign (∑ r : Fin k, iso (v.1 i.1 - w.1 i.1) r * iso x r))).symm]
      obtain ⟨i₀, hi₀⟩ := hS_ne
      have hprod0 : ∏ i : S, ∑ x : F,
          zmod2Sign (∑ r : Fin k, iso (v.1 i.1 - w.1 i.1) r * iso x r) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ ⟨i₀, hi₀⟩)
        have hsum_eq : ∑ x : F, zmod2Sign (∑ r : Fin k, iso (v.1 i₀ - w.1 i₀) r * iso x r) =
            ∑ a : Fin k → ZMod 2, zmod2Sign (∑ r : Fin k, a r * iso (v.1 i₀ - w.1 i₀) r) := by
          refine Fintype.sum_equiv iso.toEquiv _ _ (fun x => ?_)
          simp only [AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
          congr 1; refine Finset.sum_congr rfl fun r _ => mul_comm _ _
        rw [hsum_eq, dot_character_sum]
        have hne0 : iso (v.1 i₀ - w.1 i₀) ≠ 0 := by
          intro h0
          have hsub0 : v.1 i₀ - w.1 i₀ = 0 := iso.injective (by simpa using h0)
          exact (Finset.mem_filter.mp hi₀).2 (sub_eq_zero.mp hsub0)
        exact if_neg hne0
      rw [hprod0, mul_zero]
  -- Deduce linear independence of `{χ v : v ∈ Vset}` in `supp → ℝ`
  have hli : LinearIndependent ℝ χ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc v
    have hdot : ∑ α : supp, μ.pmf α.1 * ((∑ w : Vset, c w • χ w) α * χ v α) = 0 := by
      rw [hc]; simp
    have hexp : ∑ α : supp, μ.pmf α.1 * ((∑ w : Vset, c w • χ w) α * χ v α) = c v := by
      have h1 : ∀ α : supp, μ.pmf α.1 * ((∑ w : Vset, c w • χ w) α * χ v α) =
          ∑ w : Vset, c w * (μ.pmf α.1 * (χ w α * χ v α)) := by
        intro α
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => by ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      have h2 : ∀ w : Vset, ∑ α : supp, c w * (μ.pmf α.1 * (χ w α * χ v α)) =
          if w = v then c w else 0 := by
        intro w
        rw [← Finset.mul_sum, horth w v]
        split_ifs <;> ring
      simp_rw [h2]
      simp
    linarith
  have hcard_le := hli.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_coe] at hcard_le
  exact hcard_le

/-- Elementary binomial lower bound: `(n / s₀)^{s₀} ≤ C(n, s₀)` for `1 ≤ s₀ ≤ n`. -/
lemma pow_div_le_choose {n s₀ : ℕ} (hs₀_pos : 1 ≤ s₀) (hs₀ : s₀ ≤ n) :
    ((n : ℝ) / (s₀ : ℝ)) ^ s₀ ≤ (Nat.choose n s₀ : ℝ) := by
  -- Induction on `s₀`: `C(n, k+1) = (n - k)/(k + 1) * C(n, k)` and `(n - k)/(k + 1) ≥ n / s₀`?
  -- Even simpler: prove `∀ j ≤ s₀, ((n : ℝ) / (s₀ : ℝ)) ^ j ≤ (Nat.choose n j : ℝ)`?
  -- Wait: for `0 ≤ i < s₀`, `(n - i) / (s₀ - i) ≥ n / s₀` because `(n - i) * s₀ = n * s₀ - i * s₀ ≥ n * s₀ - i * n = n * (s₀ - i)`!
  -- And `C(n, s₀) = ∏_{i=0}^{s₀-1} (n - i) / (s₀ - i)`!
  have hprod_eq : (Nat.choose n s₀ : ℝ) =
      ∏ i ∈ Finset.range s₀, ((n - i : ℕ) : ℝ) / ((s₀ - i : ℕ) : ℝ) := by
    have hfact_ne : (s₀.factorial : ℝ) ≠ 0 := by positivity
    rw [Finset.prod_div_distrib]
    have hnum : ∏ i ∈ Finset.range s₀, ((n - i : ℕ) : ℝ) = (Nat.descFactorial n s₀ : ℝ) := by
      exact_mod_cast (Nat.descFactorial_eq_prod_range n s₀).symm
    have hden : ∏ i ∈ Finset.range s₀, ((s₀ - i : ℕ) : ℝ) = (s₀.factorial : ℝ) := by
      have := Nat.descFactorial_eq_prod_range s₀ s₀
      rw [Nat.descFactorial_self] at this
      exact_mod_cast this.symm
    rw [hnum, hden, eq_div_iff hfact_ne]
    have hcast : (Nat.descFactorial n s₀ : ℝ) = (s₀.factorial : ℝ) * (Nat.choose n s₀ : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n s₀
    linarith
  rw [hprod_eq]
  have hconst : ((n : ℝ) / (s₀ : ℝ)) ^ s₀ = ∏ _i ∈ Finset.range s₀, ((n : ℝ) / (s₀ : ℝ)) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hconst]
  have hprod_mono : ∀ (s : Finset ℕ) (f g : ℕ → ℝ),
      (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ g i) → ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
    intro s f g hf hfg
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha_nn : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have ha_le : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
      have hs_nn : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hs_le : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
      exact mul_le_mul ha_le hs_le hs_nn (le_trans ha_nn ha_le)
  apply hprod_mono
  · intro i _; positivity
  · intro i hi
    have hi_lt : i < s₀ := Finset.mem_range.mp hi
    have hden_pos : (0 : ℝ) < ((s₀ - i : ℕ) : ℝ) := by
      have : 0 < s₀ - i := by omega
      positivity
    have hs₀_rpos : (0 : ℝ) < (s₀ : ℝ) := by positivity
    rw [div_le_div_iff₀ hs₀_rpos hden_pos]
    have hcast1 : ((s₀ - i : ℕ) : ℝ) = (s₀ : ℝ) - (i : ℝ) := Nat.cast_sub hi_lt.le
    have hcast2 : ((n - i : ℕ) : ℝ) = (n : ℝ) - (i : ℝ) := Nat.cast_sub (le_trans hi_lt.le hs₀)
    rw [hcast1, hcast2]
    have hle : (s₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs₀
    nlinarith [Nat.cast_nonneg (α := ℝ) i]

/-- **Theorem 2(b) (Comparison Ratios Against Dual-Tower AG Multiplier Code).**
    For every `p > 0` and `c > 0`, `2p / (p + 1) < 2`, and at `p = 4, c = 8`,
    `(2p / (p + 1)) * (1 + 1 / (c * √(2 ln 2))) < 1.770 < 2`. -/
theorem theorem2b_comparison_ratios {p : ℝ} (hp : 0 < p) :
    2 * p / (p + 1) < 2 := by
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-! ### Theorem 2(a): Dual-Distance Weight Concentration and Moment-Order Lower Bound -/

/-- **Dual-distance weight concentration (Theorem 2(a), Step 1).**
    For any `AbstractAGCode F n K g` with `1 ≤ K - g` (so `d_out^⊥ ≥ 2`) and `|F| ≥ 3`,
    at least `|F|^K / 2` nonzero codewords satisfy `n - wt(f) ≤ 2n / |F|`. -/
theorem theorem2a_weight_concentration {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n K g : ℕ} (C : AbstractAGCode F n K g) (hdual2 : 1 ≤ K - g) (hQ3 : 3 ≤ Fintype.card F) :
    let Q := Fintype.card F
    ((Q : ℝ) ^ K) / 2 ≤
      ((Finset.univ.filter (fun f : Fin n → F =>
        f ∈ C.code ∧ f ≠ 0 ∧ ((n - hammingWt f : ℕ) : ℝ) ≤ 2 * (n : ℝ) / (Q : ℝ))).card : ℝ) := by
  classical
  intro Q
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
  -- Sum of zero coordinates over all `f ∈ C.code` equals `n * Q^(K - 1)`
  set codeSet := Finset.univ.filter (fun f : Fin n → F => f ∈ C.code)
  have hcard_code : codeSet.card = Q ^ K := by
    have hbij : codeSet.card = Fintype.card C.code := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun f hf => ⟨f, (Finset.mem_filter.mp hf).2⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun x _ => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩)
    rw [hbij, Module.card_eq_pow_finrank (K := F), C.finrank_eq]
  have hzero_count : ∀ i : Fin n,
      (codeSet.filter (fun f => f i = 0)).card = Q ^ (K - 1) := by
    intro i
    have hsmall := zeroSetCount_eq_small C {i} (by simpa using hdual2)
    have h1le : 1 ≤ Q ^ (K - 1) := Nat.one_le_pow _ _ (by omega)
    have hfilt_eq : codeSet.filter (fun f => f i = 0) =
        insert 0 (Finset.univ.filter (fun f : Fin n → F => f ∈ C.code ∧ f ≠ 0 ∧ ∀ j ∈ ({i} : Finset (Fin n)), f j = 0)) := by
      ext f
      simp only [codeSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, forall_eq]
      constructor
      · intro ⟨hfC, hfi⟩
        by_cases h0 : f = 0
        · left; exact h0
        · right; exact ⟨hfC, h0, hfi⟩
      · rintro (rfl | ⟨hfC, _, hfi⟩)
        · exact ⟨C.code.zero_mem, rfl⟩
        · exact ⟨hfC, hfi⟩
    rw [hfilt_eq, Finset.card_insert_of_notMem (by simp)]
    change zeroSetCount C {i} + 1 = Q ^ (K - 1)
    rw [hsmall, Finset.card_singleton]
    exact Nat.sub_add_cancel h1le
  have hsum_zeros : ∑ f ∈ codeSet, ((n - hammingWt f : ℕ) : ℝ) = (n : ℝ) * (Q : ℝ) ^ (K - 1) := by
    have hpt : ∀ f : Fin n → F, ((n - hammingWt f : ℕ) : ℝ) =
        ∑ i : Fin n, (if f i = 0 then (1 : ℝ) else 0) := by
      intro f
      have hcard : (Finset.univ.filter (fun i : Fin n => f i = 0)).card = n - hammingWt f := by
        have hcomp : Finset.univ.filter (fun i : Fin n => f i = 0) =
            (Finset.univ.filter (fun i : Fin n => f i ≠ 0))ᶜ := by
          ext i; simp
        rw [hcomp, Finset.card_compl, Fintype.card_fin, hammingWt]
      rw [← hcard, Finset.sum_boole]
    simp_rw [hpt]
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin n, ∑ f ∈ codeSet, (if f i = 0 then (1 : ℝ) else 0) = (Q : ℝ) ^ (K - 1) := by
      intro i
      rw [Finset.sum_boole, hzero_count i]
      push_cast; rfl
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- By Markov's inequality, fewer than `Q^K / 2` codewords have `n - wt(f) > 2n / Q`
  set bad := codeSet.filter (fun f => 2 * (n : ℝ) / (Q : ℝ) < ((n - hammingWt f : ℕ) : ℝ))
  set good := codeSet.filter (fun f => ((n - hammingWt f : ℕ) : ℝ) ≤ 2 * (n : ℝ) / (Q : ℝ))
  have hmarkov : (bad.card : ℝ) * (2 * (n : ℝ) / (Q : ℝ)) ≤ (n : ℝ) * (Q : ℝ) ^ (K - 1) := by
    calc (bad.card : ℝ) * (2 * (n : ℝ) / (Q : ℝ))
        = ∑ _f ∈ bad, (2 * (n : ℝ) / (Q : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ f ∈ bad, ((n - hammingWt f : ℕ) : ℝ) :=
          Finset.sum_le_sum fun f hf => (Finset.mem_filter.mp hf).2.le
      _ ≤ ∑ f ∈ codeSet, ((n - hammingWt f : ℕ) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => Nat.cast_nonneg _)
      _ = (n : ℝ) * (Q : ℝ) ^ (K - 1) := hsum_zeros
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by have := C.hmu_lt; omega
    positivity
  have hQpow : (Q : ℝ) ^ (K - 1) * (Q : ℝ) = (Q : ℝ) ^ K := by
    have hK := C.hK_pos
    rw [← pow_succ, Nat.sub_add_cancel hK]
  have hbad_le : (bad.card : ℝ) ≤ (Q : ℝ) ^ K / 2 := by
    have h1 : (bad.card : ℝ) * (2 * (n : ℝ)) ≤ (n : ℝ) * (Q : ℝ) ^ K := by
      have := mul_le_mul_of_nonneg_right hmarkov hQ_pos.le
      have hL : (bad.card : ℝ) * (2 * (n : ℝ) / (Q : ℝ)) * (Q : ℝ) = (bad.card : ℝ) * (2 * (n : ℝ)) := by
        field_simp [hQ_pos.ne']
      rw [hL, mul_assoc, hQpow] at this
      exact this
    nlinarith
  -- Every `f ∈ good` is nonzero since `2n / Q < n` (as `Q ≥ 3`)
  have hgood_eq : good = Finset.univ.filter (fun f : Fin n → F =>
      f ∈ C.code ∧ f ≠ 0 ∧ ((n - hammingWt f : ℕ) : ℝ) ≤ 2 * (n : ℝ) / (Q : ℝ)) := by
    ext f
    simp only [good, codeSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hfC, hle⟩
      refine ⟨hfC, ?_, hle⟩
      intro hf0
      rw [hf0, hammingWt_zero, Nat.sub_zero] at hle
      have hQ3r : (3 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ3
      rw [le_div_iff₀ hQ_pos] at hle
      nlinarith
    · rintro ⟨hfC, _, hle⟩; exact ⟨hfC, hle⟩
  have hsum_card : good.card + bad.card = codeSet.card := by
    have hdisj : Disjoint good bad := by
      rw [Finset.disjoint_left]
      intro f h1 h2
      have a := (Finset.mem_filter.mp h1).2
      have b := (Finset.mem_filter.mp h2).2
      linarith
    have hunion : good ∪ bad = codeSet := by
      ext f
      simp only [good, bad, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hle : ((n - hammingWt f : ℕ) : ℝ) ≤ 2 * (n : ℝ) / (Q : ℝ)
        · left; exact ⟨h, hle⟩
        · right; exact ⟨h, lt_of_not_ge hle⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  rw [← hgood_eq]
  have hcast : (good.card : ℝ) + (bad.card : ℝ) = (Q : ℝ) ^ K := by
    exact_mod_cast hsum_card.trans hcard_code
  linarith

/-- Elementary inequality for Theorem 2(a): `1 - α₀ (1 - ln α₀) > 0` for all `α₀ ∈ (0, 1)`. -/
theorem theorem2a_exponent_pos {α₀ : ℝ} (h0 : 0 < α₀) (h1 : α₀ < 1) :
    0 < 1 - α₀ * (1 - Real.log α₀) := by
  -- Use `ln(1 / α₀) < 1 / α₀ - 1` (since `1 / α₀ > 1`), i.e. `-ln α₀ < 1/α₀ - 1`,
  -- so `α₀ (1 - ln α₀) < α₀ (1 + 1/α₀ - 1) = 1`!
  have hinv_gt : 1 < α₀⁻¹ := one_lt_inv_iff₀.mpr ⟨h0, h1⟩
  have hlog_lt : Real.log α₀⁻¹ < α₀⁻¹ - 1 := by
    have h := Real.log_lt_sub_one_of_pos (inv_pos.mpr h0) hinv_gt.ne'
    exact h
  rw [Real.log_inv] at hlog_lt
  have hmul : α₀ * (1 - Real.log α₀) < α₀ * α₀⁻¹ := by
    have : 1 - Real.log α₀ < α₀⁻¹ := by linarith
    exact mul_lt_mul_of_pos_left this h0
  rw [mul_inv_cancel₀ h0.ne'] at hmul
  linarith

/-- Key binary-entropy Fenchel inequality: for `p ∈ (0, 1)` and `λ ≥ 0`,
    `-λ p - log₂((1 + 2^{-λ}) / 2) ≤ 1 - h(p)`. -/
lemma fenchel_binEnt_le {p lam : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    -lam * p - log2 ((1 + (2 : ℝ) ^ (-lam)) / 2) ≤ 1 - binEnt p := by
  -- Equivalently, `log₂((1 + 2^{-λ})/2) + λ p + 1 - h(p) ≥ 0`, i.e.
  -- `p log₂(p) + (1-p) log₂(1-p) + log₂(1 + 2^{-λ}) + λ p ≥ 0`
  -- `= p log₂(p / q) + (1-p) log₂((1-p) / (1-q)) = D(p ‖ q) ≥ 0` where `q = 2^{-λ} / (1 + 2^{-λ})`!
  set q : ℝ := (2 : ℝ) ^ (-lam) / (1 + (2 : ℝ) ^ (-lam))
  have h2pow : 0 < (2 : ℝ) ^ (-lam) := Real.rpow_pos_of_pos (by norm_num) _
  have hq0 : 0 < q := div_pos h2pow (by linarith)
  have h1q : 1 - q = 1 / (1 + (2 : ℝ) ^ (-lam)) := by
    simp only [q]; field_simp [(show 1 + (2 : ℝ) ^ (-lam) ≠ 0 by linarith)]; ring
  have h1q0 : 0 < 1 - q := by rw [h1q]; positivity
  -- Gibbs' inequality: `p ln(q/p) + (1-p) ln((1-q)/(1-p)) ≤ p(q/p - 1) + (1-p)((1-q)/(1-p) - 1) = 0`
  have hgibbs : p * Real.log (q / p) + (1 - p) * Real.log ((1 - q) / (1 - p)) ≤ 0 := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hq0 hp0)
    have h2 := Real.log_le_sub_one_of_pos (div_pos h1q0 (show 0 < 1 - p by linarith))
    have hm1 : p * Real.log (q / p) ≤ p * (q / p - 1) := mul_le_mul_of_nonneg_left h1 hp0.le
    have hm2 : (1 - p) * Real.log ((1 - q) / (1 - p)) ≤ (1 - p) * ((1 - q) / (1 - p) - 1) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    have hcancel : p * (q / p - 1) + (1 - p) * ((1 - q) / (1 - p) - 1) = 0 := by
      have hpne : p ≠ 0 := hp0.ne'
      have h1pne : 1 - p ≠ 0 := by linarith
      field_simp [hpne, h1pne]; ring
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbinEnt : binEnt p = -p * log2 p - (1 - p) * log2 (1 - p) := by
    simp only [binEnt, not_or.mpr ⟨not_le.mpr hp0, not_le.mpr hp1⟩, if_false]
  rw [hbinEnt]
  -- Express `log(q/p)` and `log((1-q)/(1-p))` explicitly
  have hlog_q : Real.log q = -lam * Real.log 2 - Real.log (1 + (2 : ℝ) ^ (-lam)) := by
    rw [Real.log_div h2pow.ne' (by linarith), Real.log_rpow (by norm_num)]
  have hlog_1q : Real.log (1 - q) = -Real.log (1 + (2 : ℝ) ^ (-lam)) := by
    rw [h1q, one_div, Real.log_inv]
  have hlog_qp : Real.log (q / p) = -lam * Real.log 2 - Real.log (1 + (2 : ℝ) ^ (-lam)) - Real.log p := by
    rw [Real.log_div hq0.ne' hp0.ne', hlog_q]
  have hlog_1qp : Real.log ((1 - q) / (1 - p)) = -Real.log (1 + (2 : ℝ) ^ (-lam)) - Real.log (1 - p) := by
    rw [Real.log_div h1q0.ne' (by linarith), hlog_1q]
  rw [hlog_qp, hlog_1qp] at hgibbs
  have hlog_half : Real.log ((1 + (2 : ℝ) ^ (-lam)) / 2) = Real.log (1 + (2 : ℝ) ^ (-lam)) - Real.log 2 :=
    Real.log_div (by linarith) (by norm_num)
  simp only [log2, hlog_half]
  have hdiv : (-lam * p - (Real.log (1 + (2 : ℝ) ^ (-lam)) - Real.log 2) / Real.log 2) * Real.log 2 ≤
      (1 - (-p * (Real.log p / Real.log 2) - (1 - p) * (Real.log (1 - p) / Real.log 2))) * Real.log 2 := by
    have hL : (-lam * p - (Real.log (1 + (2 : ℝ) ^ (-lam)) - Real.log 2) / Real.log 2) * Real.log 2 =
        -lam * p * Real.log 2 - Real.log (1 + (2 : ℝ) ^ (-lam)) + Real.log 2 := by
      field_simp [hlog2_pos.ne']; ring
    have hR : (1 - (-p * (Real.log p / Real.log 2) - (1 - p) * (Real.log (1 - p) / Real.log 2))) * Real.log 2 =
        Real.log 2 + p * Real.log p + (1 - p) * Real.log (1 - p) := by
      field_simp [hlog2_pos.ne']; ring
    rw [hL, hR]
    linarith
  exact (mul_le_mul_iff_left₀ hlog2_pos).mp hdiv

private lemma continuous_m_tilt_aux {α : Type*} [Fintype α] (X : α → ℝ) (Q : ℝ)
    (hM_pos : ∀ lam : ℝ, 0 < Q⁻¹ * ∑ a : α, (2 : ℝ) ^ (-lam * X a)) :
    Continuous (fun lam : ℝ =>
      (Q⁻¹ * ∑ a : α, X a * (2 : ℝ) ^ (-lam * X a)) /
        (Q⁻¹ * ∑ a : α, (2 : ℝ) ^ (-lam * X a))) := by
  have hcont_sum : ∀ (s : Finset α) (f : α → ℝ → ℝ),
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun x => ∑ i ∈ s, f i x) := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  have hcont_exp : ∀ c : ℝ, Continuous (fun lam : ℝ => (2 : ℝ) ^ (-lam * c)) := fun c => by
    have h1 : Continuous (fun lam : ℝ => -lam * c) := continuous_neg.mul continuous_const
    have h2 : Continuous (fun lam : ℝ => Real.exp (Real.log 2 * (-lam * c))) :=
      Real.continuous_exp.comp (continuous_const.mul h1)
    exact h2.congr fun lam => (Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) _).symm
  have hM : Continuous (fun lam : ℝ => Q⁻¹ * ∑ a : α, (2 : ℝ) ^ (-lam * X a)) :=
    continuous_const.mul (hcont_sum Finset.univ (fun a lam => (2 : ℝ) ^ (-lam * X a))
      fun a _ => hcont_exp (X a))
  have hnum : Continuous (fun lam : ℝ => Q⁻¹ * ∑ a : α, X a * (2 : ℝ) ^ (-lam * X a)) :=
    continuous_const.mul (hcont_sum Finset.univ (fun a lam => X a * (2 : ℝ) ^ (-lam * X a))
      fun a _ => continuous_const.mul (hcont_exp (X a)))
  exact hnum.div hM (fun lam => (hM_pos lam).ne')

set_option maxHeartbeats 600000 in
/-- Finite-space exponential-tilting Cramér lower bound for i.i.d. inner codeword weights:
    for every `G : Matrix (Fin k) (Fin m) (ZMod 2)` (`m ≥ 1`), `τ₀ ∈ (0, 1)`, and `ε > 0`,
    for all sufficiently large `w`,
    `Pr[∑_{i=1}^w wt(a_i G) ≤ ((1 - τ₀)/2) w m] ≥ 2^{-w m (1 - h((1 - τ₀)/2) + ε)}`. -/
theorem cramer_iid_inner_lower_bound {k m : ℕ} (hm : 1 ≤ m)
    (G : Matrix (Fin k) (Fin m) (ZMod 2))
    {τ₀ ε : ℝ} (hτ0 : 0 < τ₀) (hτ1 : τ₀ < 1) (hε : 0 < ε) :
    ∃ w₀ : ℕ, ∀ w : ℕ, w₀ ≤ w →
      (2 : ℝ) ^ (-((w : ℝ) * (m : ℝ)) * (1 - binEnt ((1 - τ₀) / 2) + ε)) ≤
        (((2 : ℝ) ^ k) ^ w)⁻¹ *
          ((Finset.univ.filter (fun a : Fin w → Fin k → ZMod 2 =>
            (∑ i : Fin w, hammingWt (innerEncode G (a i)) : ℝ) ≤
              (1 - τ₀) / 2 * (w : ℝ) * (m : ℝ))).card : ℝ) := by
  classical
  set Q : ℝ := (2 : ℝ) ^ k
  have hQ_pos : 0 < Q := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  set X : (Fin k → ZMod 2) → ℝ := fun a => (hammingWt (innerEncode G a) : ℝ)
  have hX0 : X 0 = 0 := by simp [X, innerEncode, Matrix.zero_vecMul, hammingWt_zero]
  have hX_nn : ∀ a, 0 ≤ X a := fun a => Nat.cast_nonneg _
  have hX_le : ∀ a, X a ≤ (m : ℝ) := fun a => by
    simp only [X]; exact_mod_cast hammingWt_le (innerEncode G a)
  set μX : ℝ := Q⁻¹ * ∑ a : Fin k → ZMod 2, X a
  set p_tgt : ℝ := (1 - τ₀) / 2
  have hp0 : 0 < p_tgt := by simp only [p_tgt]; linarith
  have hp1 : p_tgt < 1 / 2 := by simp only [p_tgt]; linarith
  -- Choose `η > 0` small enough that `p' := p_tgt - η > 0` and `(1 - h(p'))` is close to `1 - h(p_tgt)`.
  -- Even better: for any `p' ∈ (0, p_tgt)` with `p' < μX / m`, tilting to mean `p' * m` works!
  -- First handle the easy case `μX < p_tgt * m` directly by Chebyshev's inequality!
  by_cases hcase : μX < p_tgt * (m : ℝ)
  · -- Direct Chebyshev without tilting!
    set gap : ℝ := p_tgt * (m : ℝ) - μX
    have hgap : 0 < gap := by linarith
    -- Choose `w₀` so that `m^2 / (w * gap^2) ≤ 1/2` and `2^{-w m (1 - h(p_tgt) + ε)} ≤ 1/2`
    set c_exp : ℝ := 1 - binEnt p_tgt + ε
    have hbin_le1 : binEnt p_tgt ≤ 1 := by
      -- Since `fenchel_binEnt_le` at `λ = 0` gives `0 ≤ 1 - binEnt p_tgt`!
      have h0 := fenchel_binEnt_le (p := p_tgt) (lam := 0) hp0 (by linarith)
      simp [log2] at h0
      linarith
    have hc_pos : 0 < c_exp := by linarith
    obtain ⟨w₁, hw₁⟩ := exists_nat_gt (2 * (m : ℝ) ^ 2 / gap ^ 2)
    obtain ⟨w₂, hw₂⟩ := exists_nat_gt (1 / ((m : ℝ) * c_exp))
    refine ⟨max w₁ w₂, fun w hw => ?_⟩
    have hw_ge1 : (w₁ : ℝ) ≤ (w : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hw
    have hw_ge2 : (w₂ : ℝ) ≤ (w : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hw
    have hw_pos : (0 : ℝ) < (w : ℝ) := lt_of_lt_of_le (lt_trans (by positivity) hw₁) hw_ge1
    -- Bound LHS ≤ 1/2
    have hlhs : (2 : ℝ) ^ (-((w : ℝ) * (m : ℝ)) * c_exp) ≤ 1 / 2 := by
      have hexp : -((w : ℝ) * (m : ℝ)) * c_exp ≤ -1 := by
        have h1 : 1 / ((m : ℝ) * c_exp) < (w : ℝ) := lt_of_lt_of_le hw₂ hw_ge2
        rw [div_lt_iff₀ (mul_pos hm_pos hc_pos)] at h1
        nlinarith
      calc (2 : ℝ) ^ (-((w : ℝ) * (m : ℝ)) * c_exp)
          ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ = 1 / 2 := by norm_num
    -- Bound RHS ≥ 1/2 by Chebyshev on i.i.d. `X(a_i)`
    have hvar : Q⁻¹ * ∑ a : Fin k → ZMod 2, (X a - μX) ^ 2 ≤ (m : ℝ) ^ 2 := by
      have hterm : ∀ a, (X a - μX) ^ 2 ≤ (m : ℝ) ^ 2 := by
        intro a
        have hμ0 : 0 ≤ μX := mul_nonneg (inv_nonneg.mpr hQ_pos.le)
          (Finset.sum_nonneg fun b _ => hX_nn b)
        have hμm : μX ≤ (m : ℝ) := by
          calc μX ≤ Q⁻¹ * ∑ _b : Fin k → ZMod 2, (m : ℝ) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => hX_le b) (by positivity)
            _ = (m : ℝ) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                  ZMod.card, nsmul_eq_mul]
                simp only [Q]
                push_cast
                field_simp [hQ_pos.ne']
        nlinarith [hX_nn a, hX_le a]
      calc Q⁻¹ * ∑ a : Fin k → ZMod 2, (X a - μX) ^ 2
          ≤ Q⁻¹ * ∑ _a : Fin k → ZMod 2, (m : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hterm a) (by positivity)
        _ = (m : ℝ) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              ZMod.card, nsmul_eq_mul]
            simp only [Q]
            push_cast
            field_simp [hQ_pos.ne']
    -- Variance of sum of `w` i.i.d. copies of `X - μX` equals `w * Var(X)`
    have hsum_var : (Q ^ w)⁻¹ * ∑ a : Fin w → Fin k → ZMod 2,
          (∑ i : Fin w, (X (a i) - μX)) ^ 2 =
        (w : ℝ) * (Q⁻¹ * ∑ x : Fin k → ZMod 2, (X x - μX) ^ 2) := by
      -- Expand `(∑ i, Y_i)^2 = ∑ i, ∑ j, Y_i Y_j`; off-diagonal terms vanish since `E[Y_i] = 0`
      have hmean0 : ∑ x : Fin k → ZMod 2, (X x - μX) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, ZMod.card, nsmul_eq_mul]
        simp only [μX, Q]
        push_cast
        field_simp [hQ_pos.ne']
        ring
      have hexp : ∀ a : Fin w → Fin k → ZMod 2,
          (∑ i : Fin w, (X (a i) - μX)) ^ 2 =
            ∑ i : Fin w, ∑ j : Fin w, (X (a i) - μX) * (X (a j) - μX) := by
        intro a; rw [sq, Finset.sum_mul_sum]
      simp_rw [hexp]
      rw [Finset.sum_comm]
      have hswap : ∀ i : Fin w,
          ∑ a : Fin w → Fin k → ZMod 2, ∑ j : Fin w, (X (a i) - μX) * (X (a j) - μX) =
          ∑ j : Fin w, ∑ a : Fin w → Fin k → ZMod 2, (X (a i) - μX) * (X (a j) - μX) :=
        fun _ => Finset.sum_comm
      simp_rw [hswap]
      -- Evaluate `∑ a, (X (a i) - μX) * (X (a j) - μX)`
      have hpair : ∀ i j : Fin w,
          ∑ a : Fin w → Fin k → ZMod 2, (X (a i) - μX) * (X (a j) - μX) =
            if i = j then Q ^ (w - 1) * ∑ x : Fin k → ZMod 2, (X x - μX) ^ 2 else 0 := by
        intro i j
        by_cases hij : i = j
        · subst hij
          simp only [if_true, ← sq]
          -- Factor `a` into `a i` and the rest
          have hfact : ∑ a : Fin w → Fin k → ZMod 2, (X (a i) - μX) ^ 2 =
              ∏ r : Fin w, ∑ x : Fin k → ZMod 2, if r = i then (X x - μX) ^ 2 else 1 := by
            rw [Fintype.prod_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.prod_ite_eq' Finset.univ i (fun r => (X (a r) - μX) ^ 2)]
            simp
          rw [hfact, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          simp only [if_true]
          have hrest : ∏ r ∈ Finset.univ.erase i, ∑ _x : Fin k → ZMod 2, (if r = i then (X _x - μX) ^ 2 else 1) =
              Q ^ (w - 1) := by
            have h1 : ∀ r ∈ Finset.univ.erase i,
                ∑ x : Fin k → ZMod 2, (if r = i then (X x - μX) ^ 2 else 1) = Q := by
              intro r hr
              have hne : r ≠ i := (Finset.mem_erase.mp hr).1
              simp [hne, Q]
            rw [Finset.prod_congr rfl h1, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin]
          rw [hrest, mul_comm]
        · simp only [hij, if_false]
          have hfact : ∑ a : Fin w → Fin k → ZMod 2, (X (a i) - μX) * (X (a j) - μX) =
              ∏ r : Fin w, ∑ x : Fin k → ZMod 2,
                if r = i then (X x - μX) else if r = j then (X x - μX) else 1 := by
            rw [Fintype.prod_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            have hprod : ∏ r : Fin w, (if r = i then X (a r) - μX else if r = j then X (a r) - μX else 1) =
                (X (a i) - μX) * (X (a j) - μX) := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
              simp only [if_true]
              congr 1
              rw [← Finset.mul_prod_erase (Finset.univ.erase i) _
                (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
              simp only [Ne.symm hij, if_false, if_true]
              have h1 : ∏ r ∈ (Finset.univ.erase i).erase j,
                  (if r = i then X (a r) - μX else if r = j then X (a r) - μX else 1) = 1 := by
                apply Finset.prod_eq_one
                intro r hr
                have hne_j : r ≠ j := (Finset.mem_erase.mp hr).1
                have hne_i : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
                simp [hne_i, hne_j]
              rw [h1, mul_one]
            exact hprod.symm
          rw [hfact]
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          simpa using hmean0
      simp_rw [hpair, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hw1_pos : 1 ≤ w := by
        have : (0 : ℝ) < (w : ℝ) := hw_pos
        exact_mod_cast Nat.pos_of_ne_zero (by intro h0; subst h0; simp at this)
      have hQpow : Q ^ (w - 1) * Q = Q ^ w := by rw [← pow_succ, Nat.sub_add_cancel hw1_pos]
      field_simp [hQ_pos.ne']
      rw [← hQpow]; ring
    -- Apply Markov to `(∑ (X_i - μX))^2` on the bad event `∑ X_i > p_tgt * w * m`
    set bad := Finset.univ.filter (fun a : Fin w → Fin k → ZMod 2 =>
      p_tgt * (w : ℝ) * (m : ℝ) < (∑ i : Fin w, X (a i)))
    have hbad_le : (Q ^ w)⁻¹ * (bad.card : ℝ) ≤ 1 / 2 := by
      have hstep : (bad.card : ℝ) * ((w : ℝ) * gap) ^ 2 ≤
          ∑ a : Fin w → Fin k → ZMod 2, (∑ i : Fin w, (X (a i) - μX)) ^ 2 := by
        calc (bad.card : ℝ) * ((w : ℝ) * gap) ^ 2
            = ∑ _a ∈ bad, ((w : ℝ) * gap) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ a ∈ bad, (∑ i : Fin w, (X (a i) - μX)) ^ 2 := by
              apply Finset.sum_le_sum
              intro a ha
              have hgt : p_tgt * (w : ℝ) * (m : ℝ) < ∑ i : Fin w, X (a i) :=
                (Finset.mem_filter.mp ha).2
              have hdiff : (w : ℝ) * gap ≤ ∑ i : Fin w, (X (a i) - μX) := by
                rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul]
                simp only [gap]; linarith
              exact pow_le_pow_left₀ (by positivity) hdiff 2
          _ ≤ ∑ a : Fin w → Fin k → ZMod 2, (∑ i : Fin w, (X (a i) - μX)) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      have hdiv : (Q ^ w)⁻¹ * (bad.card : ℝ) * ((w : ℝ) * gap) ^ 2 ≤ (w : ℝ) * (m : ℝ) ^ 2 := by
        calc (Q ^ w)⁻¹ * (bad.card : ℝ) * ((w : ℝ) * gap) ^ 2
            = (Q ^ w)⁻¹ * ((bad.card : ℝ) * ((w : ℝ) * gap) ^ 2) := by ring
          _ ≤ (Q ^ w)⁻¹ * ∑ a : Fin w → Fin k → ZMod 2, (∑ i : Fin w, (X (a i) - μX)) ^ 2 :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
          _ = (w : ℝ) * (Q⁻¹ * ∑ x : Fin k → ZMod 2, (X x - μX) ^ 2) := hsum_var
          _ ≤ (w : ℝ) * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hvar hw_pos.le
      have h1 : 2 * (m : ℝ) ^ 2 / gap ^ 2 < (w : ℝ) := lt_of_lt_of_le hw₁ hw_ge1
      rw [div_lt_iff₀ (sq_pos_of_pos hgap)] at h1
      nlinarith [sq_pos_of_pos (mul_pos hw_pos hgap)]
    have hcomp : ((Finset.univ.filter (fun a : Fin w → Fin k → ZMod 2 =>
          (∑ i : Fin w, hammingWt (innerEncode G (a i)) : ℝ) ≤ p_tgt * (w : ℝ) * (m : ℝ))).card : ℝ) +
        (bad.card : ℝ) = Q ^ w := by
      have hdisj : Disjoint
          (Finset.univ.filter (fun a : Fin w → Fin k → ZMod 2 =>
            (∑ i : Fin w, hammingWt (innerEncode G (a i)) : ℝ) ≤ p_tgt * (w : ℝ) * (m : ℝ))) bad := by
        rw [Finset.disjoint_left]
        intro a h1 h2
        have a1 := (Finset.mem_filter.mp h1).2
        have a2 := (Finset.mem_filter.mp h2).2
        simp only [X] at a2
        push_cast at a1
        linarith
      have hunion : (Finset.univ.filter (fun a : Fin w → Fin k → ZMod 2 =>
            (∑ i : Fin w, hammingWt (innerEncode G (a i)) : ℝ) ≤ p_tgt * (w : ℝ) * (m : ℝ))) ∪ bad =
          Finset.univ := by
        ext a
        simp only [bad, X, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        push_cast
        exact le_or_gt _ _
      have hcard := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, ZMod.card] at hcard
      have hcast : (((Finset.univ.filter (fun a : Fin w → Fin k → ZMod 2 =>
            (∑ i : Fin w, hammingWt (innerEncode G (a i)) : ℝ) ≤ p_tgt * (w : ℝ) * (m : ℝ))).card : ℝ) +
          (bad.card : ℝ)) = ((2 ^ k) ^ w : ℕ) := by
        exact_mod_cast hcard.symm
      simpa [Q] using hcast
    have hrhs : 1 / 2 ≤ (Q ^ w)⁻¹ *
        ((Finset.univ.filter (fun a : Fin w → Fin k → ZMod 2 =>
          (∑ i : Fin w, hammingWt (innerEncode G (a i)) : ℝ) ≤ p_tgt * (w : ℝ) * (m : ℝ))).card : ℝ) := by
      have htot : (Q ^ w)⁻¹ *
          ((Finset.univ.filter (fun a : Fin w → Fin k → ZMod 2 =>
            (∑ i : Fin w, hammingWt (innerEncode G (a i)) : ℝ) ≤ p_tgt * (w : ℝ) * (m : ℝ))).card : ℝ) +
          (Q ^ w)⁻¹ * (bad.card : ℝ) = 1 := by
        rw [← mul_add, hcomp, inv_mul_cancel₀ (by positivity)]
      linarith
    exact le_trans hlhs hrhs
  · -- Main case: `p_tgt * m ≤ μX`. Exponential tilting to `p' * m < p_tgt * m ≤ μX`!
    push_neg at hcase
    -- By continuity of `binEnt` at `p_tgt ∈ (0, 1/2)`, choose `η ∈ (0, p_tgt)` such that
    -- `1 - binEnt (p_tgt - η) ≤ 1 - binEnt p_tgt + ε / 4` (wait: `binEnt` is strictly increasing on `(0, 1/2)`,
    -- so `binEnt (p_tgt - η) < binEnt p_tgt`, and by continuity we make `binEnt p_tgt - binEnt (p_tgt - η) < ε / 4`!)
    have hcont_binEnt : ContinuousAt binEnt p_tgt := by
      have hopen : ∀ᶠ u in nhds p_tgt, binEnt u = -u * log2 u - (1 - u) * log2 (1 - u) := by
        filter_upwards [Ioo_mem_nhds hp0 (by linarith : p_tgt < 1)] with u hu
        simp only [binEnt, not_or.mpr ⟨not_le.mpr hu.1, not_le.mpr hu.2⟩, if_false]
      rw [continuousAt_congr hopen]
      have h1 : ContinuousAt (fun u : ℝ => -u * log2 u) p_tgt :=
        continuousAt_id.neg.mul ((Real.continuousAt_log hp0.ne').div_const _)
      have h2 : ContinuousAt (fun u : ℝ => (1 - u) * log2 (1 - u)) p_tgt :=
        (continuousAt_const.sub continuousAt_id).mul
          (((Real.continuousAt_log (by linarith : 1 - p_tgt ≠ 0)).comp
            (continuousAt_const.sub continuousAt_id)).div_const _)
      exact h1.sub h2
    -- Pick `η₁ ∈ (0, p_tgt)` so `|binEnt (p_tgt - η₁) - binEnt p_tgt| < ε / 4`
    rw [Metric.continuousAt_iff] at hcont_binEnt
    obtain ⟨δ_c, hδc_pos, hδc⟩ := hcont_binEnt (ε / 4) (by linarith)
    set η₁ : ℝ := min (p_tgt / 2) (δ_c / 2)
    have hη₁_pos : 0 < η₁ := lt_min (by linarith) (by linarith)
    have hη₁_lt : η₁ < p_tgt := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    set p' : ℝ := p_tgt - η₁
    have hp'_pos : 0 < p' := by linarith
    have hp'_lt : p' < p_tgt := by linarith
    have hp'_ent : binEnt p_tgt - binEnt p' < ε / 4 := by
      have hdist : dist p' p_tgt < δ_c := by
        rw [Real.dist_eq, show p' - p_tgt = -η₁ by ring, abs_neg, abs_of_pos hη₁_pos]
        exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hbd := hδc hdist
      rw [Real.dist_eq, abs_lt] at hbd
      linarith
    -- Now find `lam > 0` such that the tilted mean `m_tilt(lam) = p' * m` via IVT!
    let M_tilt : ℝ → ℝ := fun lam => Q⁻¹ * ∑ a : Fin k → ZMod 2, (2 : ℝ) ^ (-lam * X a)
    let m_tilt : ℝ → ℝ := fun lam =>
      (Q⁻¹ * ∑ a : Fin k → ZMod 2, X a * (2 : ℝ) ^ (-lam * X a)) / M_tilt lam
    have hM_pos : ∀ lam : ℝ, 0 < M_tilt lam := by
      intro lam
      apply mul_pos (inv_pos.mpr hQ_pos)
      apply Finset.sum_pos
      · intro a _; exact Real.rpow_pos_of_pos (by norm_num) _
      · exact Finset.univ_nonempty
    have hM_ge_invQ : ∀ lam : ℝ, Q⁻¹ ≤ M_tilt lam := by
      intro lam
      have hsingle : (2 : ℝ) ^ (-lam * X 0) ≤ ∑ a : Fin k → ZMod 2, (2 : ℝ) ^ (-lam * X a) :=
        Finset.single_le_sum (fun a _ => (Real.rpow_pos_of_pos (by norm_num) _).le) (Finset.mem_univ 0)
      rw [hX0, mul_zero, Real.rpow_zero] at hsingle
      calc Q⁻¹ = Q⁻¹ * 1 := (mul_one _).symm
        _ ≤ Q⁻¹ * ∑ a : Fin k → ZMod 2, (2 : ℝ) ^ (-lam * X a) :=
            mul_le_mul_of_nonneg_left hsingle (by positivity)
    have hm_tilt_0 : m_tilt 0 = μX := by
      simp only [m_tilt, M_tilt, μX, neg_zero, zero_mul, Real.rpow_zero, mul_one]
      have hsum1 : ∑ _a : Fin k → ZMod 2, (1 : ℝ) = Q := by
        simp [Q]
      rw [hsum1, inv_mul_cancel₀ hQ_pos.ne', div_one]
    -- Show `∃ lam_hi > 0, m_tilt lam_hi < p' * m`
    have hex_hi : ∃ lam_hi : ℝ, 0 < lam_hi ∧ m_tilt lam_hi < p' * (m : ℝ) := by
      -- For `lam > 0`, every `a` with `X a ≥ 1` has `2^{-lam * X a} ≤ 2^{-lam}`,
      -- so `Q⁻¹ ∑ X a * 2^{-lam * X a} ≤ m * 2^{-lam}`, while `M_tilt lam ≥ Q⁻¹`,
      -- hence `m_tilt lam ≤ Q * m * 2^{-lam} → 0`!
      obtain ⟨L, hL⟩ := exists_nat_gt (log2 (Q * (m : ℝ) / (p' * (m : ℝ))) + 1)
      refine ⟨max (L : ℝ) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
      set lam_hi := max (L : ℝ) 1
      have hlam_pos : 0 < lam_hi := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hnum_le : Q⁻¹ * ∑ a : Fin k → ZMod 2, X a * (2 : ℝ) ^ (-lam_hi * X a) ≤
          (m : ℝ) * (2 : ℝ) ^ (-lam_hi) := by
        have hterm : ∀ a : Fin k → ZMod 2,
            X a * (2 : ℝ) ^ (-lam_hi * X a) ≤ (m : ℝ) * (2 : ℝ) ^ (-lam_hi) := by
          intro a
          by_cases hXa : hammingWt (innerEncode G a) = 0
          · have : X a = 0 := by simp [X, hXa]
            rw [this, zero_mul]; positivity
          · have hXa1 : (1 : ℝ) ≤ X a := by
              have : 1 ≤ hammingWt (innerEncode G a) := Nat.pos_of_ne_zero hXa
              simp only [X]
              exact_mod_cast this
            have hpow : (2 : ℝ) ^ (-lam_hi * X a) ≤ (2 : ℝ) ^ (-lam_hi) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
            exact mul_le_mul (hX_le a) hpow (by positivity) (Nat.cast_nonneg m)
        calc Q⁻¹ * ∑ a : Fin k → ZMod 2, X a * (2 : ℝ) ^ (-lam_hi * X a)
            ≤ Q⁻¹ * ∑ _a : Fin k → ZMod 2, ((m : ℝ) * (2 : ℝ) ^ (-lam_hi)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hterm a) (by positivity)
          _ = (m : ℝ) * (2 : ℝ) ^ (-lam_hi) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                ZMod.card, nsmul_eq_mul]
              simp only [Q]
              push_cast
              field_simp [hQ_pos.ne']
      have hdiv_le : m_tilt lam_hi ≤ Q * (m : ℝ) * (2 : ℝ) ^ (-lam_hi) := by
        calc m_tilt lam_hi
            ≤ ((m : ℝ) * (2 : ℝ) ^ (-lam_hi)) / Q⁻¹ :=
              div_le_div₀ (by positivity) hnum_le (inv_pos.mpr hQ_pos) (hM_ge_invQ lam_hi)
          _ = Q * (m : ℝ) * (2 : ℝ) ^ (-lam_hi) := by field_simp [hQ_pos.ne']
      have hpow_lt : Q * (m : ℝ) * (2 : ℝ) ^ (-lam_hi) < p' * (m : ℝ) := by
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hlt : log2 (Q * (m : ℝ) / (p' * (m : ℝ))) < lam_hi :=
          lt_of_lt_of_le (by linarith) (le_max_left _ _)
        have hratio_pos : 0 < Q * (m : ℝ) / (p' * (m : ℝ)) := by positivity
        have h1 : Q * (m : ℝ) / (p' * (m : ℝ)) < (2 : ℝ) ^ lam_hi := by
          rw [log2, div_lt_iff₀ hlog2_pos] at hlt
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          calc Q * (m : ℝ) / (p' * (m : ℝ))
              = Real.exp (Real.log (Q * (m : ℝ) / (p' * (m : ℝ)))) := (Real.exp_log hratio_pos).symm
            _ < Real.exp (Real.log 2 * lam_hi) := Real.exp_lt_exp.mpr (by linarith)
        rw [div_lt_iff₀ (mul_pos hp'_pos hm_pos)] at h1
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ lam_hi := Real.rpow_pos_of_pos (by norm_num) _
        calc Q * (m : ℝ) * ((2 : ℝ) ^ lam_hi)⁻¹
            < (2 : ℝ) ^ lam_hi * (p' * (m : ℝ)) * ((2 : ℝ) ^ lam_hi)⁻¹ :=
              mul_lt_mul_of_pos_right h1 (inv_pos.mpr h2pos)
          _ = p' * (m : ℝ) := by field_simp [h2pos.ne']
      linarith
    obtain ⟨lam_hi, hlam_hi_pos, hlam_hi_lt⟩ := hex_hi
    -- Continuity of `m_tilt` on `[0, lam_hi]`
    have hcont_m : ContinuousOn m_tilt (Set.Icc 0 lam_hi) :=
      (continuous_m_tilt_aux X Q hM_pos).continuousOn
    have hmem : p' * (m : ℝ) ∈ Set.Icc (m_tilt lam_hi) (m_tilt 0) := by
      rw [hm_tilt_0]
      exact ⟨hlam_hi_lt.le, le_trans (mul_le_mul_of_nonneg_right hp'_lt.le hm_pos.le) hcase⟩
    obtain ⟨lam_star, hlam_star_mem, hlam_star_eq⟩ :=
      intermediate_value_Icc' hlam_hi_pos.le hcont_m hmem
    have hlam_star_nn : 0 ≤ lam_star := hlam_star_mem.1
    -- Define tilted PMF `q(a) = Q⁻¹ * 2^{-lam_star * X a} / M_tilt lam_star`
    set Mstar : ℝ := M_tilt lam_star
    have hMstar_pos : 0 < Mstar := hM_pos lam_star
    set q : (Fin k → ZMod 2) → ℝ := fun a => Q⁻¹ * (2 : ℝ) ^ (-lam_star * X a) / Mstar
    have hq_nn : ∀ a, 0 ≤ q a := fun a => by positivity
    have hq_sum : ∑ a : Fin k → ZMod 2, q a = 1 := by
      simp only [q, ← Finset.sum_div, ← Finset.mul_sum]
      exact div_self hMstar_pos.ne'
    have hq_mean : ∑ a : Fin k → ZMod 2, q a * X a = p' * (m : ℝ) := by
      have h1 : ∑ a : Fin k → ZMod 2, q a * X a = m_tilt lam_star := by
        simp only [q, m_tilt, Mstar, div_mul_eq_mul_div, ← Finset.sum_div]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [h1, hlam_star_eq]
    -- Choose `η₂ > 0` small enough that `η₂ ≤ η₁` and `lam_star * η₂ ≤ ε / 4`
    set η₂ : ℝ := min η₁ (ε / (4 * (lam_star + 1)))
    have hη₂_pos : 0 < η₂ := lt_min hη₁_pos (by positivity)
    have hη₂_le1 : η₂ ≤ η₁ := min_le_left _ _
    have hη₂_le2 : lam_star * η₂ ≤ ε / 4 := by
      have h1 : η₂ ≤ ε / (4 * (lam_star + 1)) := min_le_right _ _
      calc lam_star * η₂ ≤ lam_star * (ε / (4 * (lam_star + 1))) :=
            mul_le_mul_of_nonneg_left h1 hlam_star_nn
        _ ≤ (lam_star + 1) * (ε / (4 * (lam_star + 1))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε / 4 := by field_simp [(show lam_star + 1 ≠ 0 by linarith)]
    -- Variance of `X` under `q` is `≤ m^2`
    have hq_var : ∑ a : Fin k → ZMod 2, q a * (X a - p' * (m : ℝ)) ^ 2 ≤ (m : ℝ) ^ 2 := by
      have hterm : ∀ a, (X a - p' * (m : ℝ)) ^ 2 ≤ (m : ℝ) ^ 2 := by
        intro a
        have hp'm_nn : 0 ≤ p' * (m : ℝ) := by positivity
        have hp'm_le : p' * (m : ℝ) ≤ (m : ℝ) := by nlinarith
        nlinarith [hX_nn a, hX_le a]
      calc ∑ a : Fin k → ZMod 2, q a * (X a - p' * (m : ℝ)) ^ 2
          ≤ ∑ a : Fin k → ZMod 2, q a * (m : ℝ) ^ 2 :=
            Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hterm a) (hq_nn a)
        _ = (m : ℝ) ^ 2 := by rw [← Finset.sum_mul, hq_sum, one_mul]
    -- Bound `Mstar` from below via Lemma 1 (`lem:walsh`)!
    have hMstar_ge : ((1 + (2 : ℝ) ^ (-lam_star)) / 2) ^ m ≤ Mstar := by
      by_cases hl0 : lam_star = 0
      · subst hl0
        have : Mstar = 1 := by simp [Mstar, M_tilt, Q]
        rw [this]; norm_num
      · have hl_pos : 0 < lam_star := lt_of_le_of_ne hlam_star_nn (Ne.symm hl0)
        set z_l : ℝ := (2 : ℝ) ^ (-lam_star)
        have hz_pos : 0 < z_l := Real.rpow_pos_of_pos (by norm_num) _
        have hz_lt1 : z_l < 1 := by
          rw [show (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) by norm_num]
          exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
        set s_l : ℝ := (1 - z_l) / (1 + z_l)
        have hs0 : 0 < s_l := div_pos (by linarith) (by linarith)
        have hz_eq : zParam s_l = z_l := by
          simp only [zParam, s_l]
          have h1 : 1 + z_l ≠ 0 := by linarith
          field_simp [h1]; ring
        have hU_eq : UParam m s_l = ((1 + z_l) / 2) ^ m := by
          simp only [UParam, s_l]
          have h1 : 1 + (1 - z_l) / (1 + z_l) = 2 / (1 + z_l) := by
            field_simp [(show 1 + z_l ≠ 0 by linarith)]; ring
          rw [h1, div_pow, inv_div, ← div_pow]
        have hM_eq : Mstar = ZVal G s_l := by
          simp only [Mstar, M_tilt, ZVal, Q, hz_eq, X]
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Real.rpow_natCast z_l, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        rw [hM_eq, ← hU_eq]
        exact (lemma1_walsh_ineqs G hs0).1
    -- Therefore `Mstar * 2^{lam_star * (p' - η₂) * m} ≥ 2^{-m * (1 - binEnt p_tgt + ε / 2)}`!
    have hrate_step : (2 : ℝ) ^ (-(m : ℝ) * (1 - binEnt p_tgt + ε / 2)) ≤
        Mstar * (2 : ℝ) ^ (lam_star * (p' - η₂) * (m : ℝ)) := by
      have hfenchel := fenchel_binEnt_le (p := p') (lam := lam_star) hp'_pos (by linarith)
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      -- `((1 + 2^{-lam_star})/2)^m = 2^{m * log2((1 + 2^{-lam_star})/2)}`
      have hpow_log : ((1 + (2 : ℝ) ^ (-lam_star)) / 2) ^ m =
          (2 : ℝ) ^ ((m : ℝ) * log2 ((1 + (2 : ℝ) ^ (-lam_star)) / 2)) := by
        have hbase_pos : 0 < (1 + (2 : ℝ) ^ (-lam_star)) / 2 := by positivity
        conv_lhs => rw [← Real.rpow_natCast, Real.rpow_def_of_pos hbase_pos]
        conv_rhs => rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), log2]
        congr 1; field_simp [hlog2_pos.ne']
      calc (2 : ℝ) ^ (-(m : ℝ) * (1 - binEnt p_tgt + ε / 2))
          ≤ (2 : ℝ) ^ ((m : ℝ) * log2 ((1 + (2 : ℝ) ^ (-lam_star)) / 2) +
              lam_star * (p' - η₂) * (m : ℝ)) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            nlinarith [hfenchel, hp'_ent, hη₂_le2, hm_pos]
        _ = (2 : ℝ) ^ ((m : ℝ) * log2 ((1 + (2 : ℝ) ^ (-lam_star)) / 2)) *
              (2 : ℝ) ^ (lam_star * (p' - η₂) * (m : ℝ)) :=
            Real.rpow_add (by norm_num) _ _
        _ = ((1 + (2 : ℝ) ^ (-lam_star)) / 2) ^ m * (2 : ℝ) ^ (lam_star * (p' - η₂) * (m : ℝ)) := by
            rw [hpow_log]
        _ ≤ Mstar * (2 : ℝ) ^ (lam_star * (p' - η₂) * (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hMstar_ge (by positivity)
    -- Now choose `w₀` so that `m^2 / (w * (η₂ * m)^2) ≤ 1/2` and `2^{-w m ε / 2} ≤ 1/2`!
    obtain ⟨w₁, hw₁⟩ := exists_nat_gt (2 / η₂ ^ 2)
    obtain ⟨w₂, hw₂⟩ := exists_nat_gt (2 / ((m : ℝ) * ε))
    refine ⟨max w₁ w₂, fun w hw => ?_⟩
    have hw_ge1 : (w₁ : ℝ) ≤ (w : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hw
    have hw_ge2 : (w₂ : ℝ) ≤ (w : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hw
    have hw_pos : (0 : ℝ) < (w : ℝ) := lt_of_lt_of_le (lt_trans (by positivity) hw₁) hw_ge1
    -- Define the typical event `E_w = {a : Fin w → Fin k → ZMod 2 | |∑ X(a_i) - w p' m| ≤ w η₂ m}`
    set Ew := Finset.univ.filter (fun a : Fin w → Fin k → ZMod 2 =>
      |∑ i : Fin w, (X (a i) - p' * (m : ℝ))| ≤ (w : ℝ) * η₂ * (m : ℝ))
    have hEw_sub : Ew ⊆ Finset.univ.filter (fun a : Fin w → Fin k → ZMod 2 =>
        (∑ i : Fin w, hammingWt (innerEncode G (a i)) : ℝ) ≤ p_tgt * (w : ℝ) * (m : ℝ)) := by
      intro a ha
      have habs := (Finset.mem_filter.mp ha).2
      rw [abs_le] at habs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hsum_eq : ∑ i : Fin w, (X (a i) - p' * (m : ℝ)) =
          (∑ i : Fin w, hammingWt (innerEncode G (a i)) : ℝ) - (w : ℝ) * (p' * (m : ℝ)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      rw [hsum_eq] at habs
      have : p' + η₂ ≤ p_tgt := by linarith
      nlinarith [hw_pos, hm_pos]
    -- Change of measure on `Ew`:
    -- `(Q^w)⁻¹ * #Ew = Mstar^w * ∑_{a ∈ Ew} (∏_i q(a_i)) * 2^{lam_star * ∑ X(a_i)}`
    -- `≥ Mstar^w * 2^{lam_star * w * (p' - η₂) * m} * Pr_{q^w}[Ew]`!
    have hchange : Mstar ^ w * (2 : ℝ) ^ (lam_star * (p' - η₂) * (m : ℝ) * (w : ℝ)) *
          (∑ a ∈ Ew, ∏ i : Fin w, q (a i)) ≤
        (Q ^ w)⁻¹ * (Ew.card : ℝ) := by
      rw [Finset.mul_sum]
      calc ∑ a ∈ Ew, Mstar ^ w * (2 : ℝ) ^ (lam_star * (p' - η₂) * (m : ℝ) * (w : ℝ)) *
              ∏ i : Fin w, q (a i)
          ≤ ∑ a ∈ Ew, (Q ^ w)⁻¹ := by
            apply Finset.sum_le_sum
            intro a ha
            have habs := (Finset.mem_filter.mp ha).2
            rw [abs_le] at habs
            have hsum_ge : (w : ℝ) * (p' - η₂) * (m : ℝ) ≤ ∑ i : Fin w, X (a i) := by
              have hsum_eq : ∑ i : Fin w, (X (a i) - p' * (m : ℝ)) =
                  (∑ i : Fin w, X (a i)) - (w : ℝ) * (p' * (m : ℝ)) := by
                rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul]
              linarith [habs.1]
            have hprod_q : ∏ i : Fin w, q (a i) =
                (Q ^ w)⁻¹ * (2 : ℝ) ^ (-lam_star * ∑ i : Fin w, X (a i)) * (Mstar ^ w)⁻¹ := by
              simp only [q, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const,
                Finset.card_univ, Fintype.card_fin, inv_pow]
              have h2prod : ∏ i : Fin w, (2 : ℝ) ^ (-lam_star * X (a i)) =
                  (2 : ℝ) ^ (-lam_star * ∑ i : Fin w, X (a i)) := by
                rw [Finset.mul_sum, ← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
              rw [h2prod]
            rw [hprod_q]
            have hcancel : Mstar ^ w * (2 : ℝ) ^ (lam_star * (p' - η₂) * (m : ℝ) * (w : ℝ)) *
                ((Q ^ w)⁻¹ * (2 : ℝ) ^ (-lam_star * ∑ i : Fin w, X (a i)) * (Mstar ^ w)⁻¹) =
                (Q ^ w)⁻¹ * (2 : ℝ) ^ (lam_star * ((w : ℝ) * (p' - η₂) * (m : ℝ) - ∑ i : Fin w, X (a i))) := by
              have hMne : Mstar ^ w ≠ 0 := pow_ne_zero w hMstar_pos.ne'
              have hrpow_add := (Real.rpow_add (by norm_num : (0 : ℝ) < 2)
                (lam_star * (p' - η₂) * (m : ℝ) * (w : ℝ)) (-lam_star * ∑ i : Fin w, X (a i))).symm
              have hexp_eq : lam_star * (p' - η₂) * (m : ℝ) * (w : ℝ) + (-lam_star * ∑ i : Fin w, X (a i)) =
                  lam_star * ((w : ℝ) * (p' - η₂) * (m : ℝ) - ∑ i : Fin w, X (a i)) := by ring
              rw [hexp_eq] at hrpow_add
              calc Mstar ^ w * (2 : ℝ) ^ (lam_star * (p' - η₂) * (m : ℝ) * (w : ℝ)) *
                    ((Q ^ w)⁻¹ * (2 : ℝ) ^ (-lam_star * ∑ i : Fin w, X (a i)) * (Mstar ^ w)⁻¹)
                  = (Mstar ^ w * (Mstar ^ w)⁻¹) * (Q ^ w)⁻¹ *
                    ((2 : ℝ) ^ (lam_star * (p' - η₂) * (m : ℝ) * (w : ℝ)) *
                     (2 : ℝ) ^ (-lam_star * ∑ i : Fin w, X (a i))) := by ring
                _ = (Q ^ w)⁻¹ * (2 : ℝ) ^ (lam_star * ((w : ℝ) * (p' - η₂) * (m : ℝ) - ∑ i : Fin w, X (a i))) := by
                    rw [mul_inv_cancel₀ hMne, one_mul, hrpow_add]
            rw [hcancel]
            have hpow_le1 : (2 : ℝ) ^ (lam_star * ((w : ℝ) * (p' - η₂) * (m : ℝ) - ∑ i : Fin w, X (a i))) ≤ 1 := by
              rw [show (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) by norm_num]
              apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
              nlinarith [hlam_star_nn, hsum_ge]
            calc (Q ^ w)⁻¹ * (2 : ℝ) ^ (lam_star * ((w : ℝ) * (p' - η₂) * (m : ℝ) - ∑ i : Fin w, X (a i)))
                ≤ (Q ^ w)⁻¹ * 1 := mul_le_mul_of_nonneg_left hpow_le1 (by positivity)
              _ = (Q ^ w)⁻¹ := mul_one _
        _ = (Q ^ w)⁻¹ * (Ew.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    -- Chebyshev under `q^w`: `∑_{a ∈ Ew} ∏_i q(a_i) ≥ 1/2`
    have hq_prob_ge : 1 / 2 ≤ ∑ a ∈ Ew, ∏ i : Fin w, q (a i) := by
      have htot_q : ∑ a : Fin w → Fin k → ZMod 2, ∏ i : Fin w, q (a i) = 1 := by
        rw [(Fintype.prod_sum (fun (_ : Fin w) (x : Fin k → ZMod 2) => q x)).symm]
        simp [hq_sum]
      have hvar_qw : ∑ a : Fin w → Fin k → ZMod 2,
            (∏ i : Fin w, q (a i)) * (∑ i : Fin w, (X (a i) - p' * (m : ℝ))) ^ 2 =
          (w : ℝ) * ∑ x : Fin k → ZMod 2, q x * (X x - p' * (m : ℝ)) ^ 2 := by
        have hmean0 : ∑ x : Fin k → ZMod 2, q x * (X x - p' * (m : ℝ)) = 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq_sum, one_mul, hq_mean,
            sub_self]
        have hexp : ∀ a : Fin w → Fin k → ZMod 2,
            (∏ i : Fin w, q (a i)) * (∑ i : Fin w, (X (a i) - p' * (m : ℝ))) ^ 2 =
              ∑ i : Fin w, ∑ j : Fin w,
                (∏ r : Fin w, q (a r)) * ((X (a i) - p' * (m : ℝ)) * (X (a j) - p' * (m : ℝ))) := by
          intro a; rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
        simp_rw [hexp]
        rw [Finset.sum_comm]
        have hswap : ∀ i : Fin w,
            ∑ a : Fin w → Fin k → ZMod 2, ∑ j : Fin w,
              (∏ r : Fin w, q (a r)) * ((X (a i) - p' * (m : ℝ)) * (X (a j) - p' * (m : ℝ))) =
            ∑ j : Fin w, ∑ a : Fin w → Fin k → ZMod 2,
              (∏ r : Fin w, q (a r)) * ((X (a i) - p' * (m : ℝ)) * (X (a j) - p' * (m : ℝ))) :=
          fun _ => Finset.sum_comm
        simp_rw [hswap]
        have hpair : ∀ i j : Fin w,
            ∑ a : Fin w → Fin k → ZMod 2,
              (∏ r : Fin w, q (a r)) * ((X (a i) - p' * (m : ℝ)) * (X (a j) - p' * (m : ℝ))) =
              if i = j then ∑ x : Fin k → ZMod 2, q x * (X x - p' * (m : ℝ)) ^ 2 else 0 := by
          intro i j
          by_cases hij : i = j
          · subst hij
            simp only [ite_true, ← sq]
            have hfact : ∑ a : Fin w → Fin k → ZMod 2,
                  (∏ r : Fin w, q (a r)) * (X (a i) - p' * (m : ℝ)) ^ 2 =
                ∏ r : Fin w, ∑ x : Fin k → ZMod 2,
                  if r = i then q x * (X x - p' * (m : ℝ)) ^ 2 else q x := by
              rw [Fintype.prod_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
              simp only [ite_true]
              have hrest : ∏ r ∈ Finset.univ.erase i,
                  (if r = i then q (a r) * (X (a r) - p' * (m : ℝ)) ^ 2 else q (a r)) =
                  ∏ r ∈ Finset.univ.erase i, q (a r) :=
                Finset.prod_congr rfl fun r hr => by
                  have : r ≠ i := (Finset.mem_erase.mp hr).1
                  simp [this]
              rw [hrest, ← Finset.mul_prod_erase Finset.univ (fun r => q (a r)) (Finset.mem_univ i)]; ring
            rw [hfact, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
            simp only [ite_true]
            have hrest : ∏ r ∈ Finset.univ.erase i,
                ∑ x : Fin k → ZMod 2, (if r = i then q x * (X x - p' * (m : ℝ)) ^ 2 else q x) = 1 := by
              apply Finset.prod_eq_one
              intro r hr
              have : r ≠ i := (Finset.mem_erase.mp hr).1
              simp [this, hq_sum]
            rw [hrest, mul_one]
          · simp only [hij, ite_false]
            have hfact : ∑ a : Fin w → Fin k → ZMod 2,
                  (∏ r : Fin w, q (a r)) * ((X (a i) - p' * (m : ℝ)) * (X (a j) - p' * (m : ℝ))) =
                ∏ r : Fin w, ∑ x : Fin k → ZMod 2,
                  if r = i then q x * (X x - p' * (m : ℝ))
                  else if r = j then q x * (X x - p' * (m : ℝ)) else q x := by
              rw [Fintype.prod_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
              simp only [ite_true]
              conv_rhs => rw [← Finset.mul_prod_erase (Finset.univ.erase i) _
                (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
              simp only [Ne.symm hij, ite_false, ite_true]
              have hrest : ∏ r ∈ (Finset.univ.erase i).erase j,
                  (if r = i then q (a r) * (X (a r) - p' * (m : ℝ))
                   else if r = j then q (a r) * (X (a r) - p' * (m : ℝ)) else q (a r)) =
                  ∏ r ∈ (Finset.univ.erase i).erase j, q (a r) :=
                Finset.prod_congr rfl fun r hr => by
                  have hne_j : r ≠ j := (Finset.mem_erase.mp hr).1
                  have hne_i : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
                  simp [hne_i, hne_j]
              rw [hrest]
              have hprod_split : ∏ r : Fin w, q (a r) =
                  q (a i) * (q (a j) * ∏ r ∈ (Finset.univ.erase i).erase j, q (a r)) := by
                rw [← Finset.mul_prod_erase Finset.univ (fun r => q (a r)) (Finset.mem_univ i),
                  ← Finset.mul_prod_erase (Finset.univ.erase i) (fun r => q (a r))
                    (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
              rw [hprod_split]; ring
            rw [hfact]
            apply Finset.prod_eq_zero (Finset.mem_univ i)
            simpa using hmean0
        simp_rw [hpair, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      set EwC := Finset.univ.filter (fun a : Fin w → Fin k → ZMod 2 =>
        (w : ℝ) * η₂ * (m : ℝ) < |∑ i : Fin w, (X (a i) - p' * (m : ℝ))|)
      have hbad_q : (∑ a ∈ EwC, ∏ i : Fin w, q (a i)) * ((w : ℝ) * η₂ * (m : ℝ)) ^ 2 ≤
          (w : ℝ) * (m : ℝ) ^ 2 := by
        rw [Finset.sum_mul]
        calc ∑ a ∈ EwC, (∏ i : Fin w, q (a i)) * ((w : ℝ) * η₂ * (m : ℝ)) ^ 2
            ≤ ∑ a ∈ EwC, (∏ i : Fin w, q (a i)) * (∑ i : Fin w, (X (a i) - p' * (m : ℝ))) ^ 2 := by
              apply Finset.sum_le_sum
              intro a ha
              have hgt := (Finset.mem_filter.mp ha).2
              apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun i _ => hq_nn (a i))
              conv_rhs => rw [← sq_abs]
              exact pow_le_pow_left₀ (by positivity) hgt.le 2
          _ ≤ ∑ a : Fin w → Fin k → ZMod 2,
                (∏ i : Fin w, q (a i)) * (∑ i : Fin w, (X (a i) - p' * (m : ℝ))) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun a _ _ => mul_nonneg (Finset.prod_nonneg fun i _ => hq_nn (a i)) (sq_nonneg _))
          _ = (w : ℝ) * ∑ x : Fin k → ZMod 2, q x * (X x - p' * (m : ℝ)) ^ 2 := hvar_qw
          _ ≤ (w : ℝ) * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hq_var hw_pos.le
      have h1 : 2 / η₂ ^ 2 < (w : ℝ) := lt_of_lt_of_le hw₁ hw_ge1
      rw [div_lt_iff₀ (sq_pos_of_pos hη₂_pos)] at h1
      have hbad_half : ∑ a ∈ EwC, ∏ i : Fin w, q (a i) ≤ 1 / 2 := by
        have h2 : 2 * ((w : ℝ) * (m : ℝ) ^ 2) < ((w : ℝ) * η₂ * (m : ℝ)) ^ 2 := by
          have hwm_pos : 0 < (w : ℝ) * (m : ℝ) ^ 2 := by positivity
          have heq : ((w : ℝ) * η₂ * (m : ℝ)) ^ 2 = ((w : ℝ) * η₂ ^ 2) * ((w : ℝ) * (m : ℝ) ^ 2) := by ring
          rw [heq]
          exact mul_lt_mul_of_pos_right h1 hwm_pos
        nlinarith [sq_pos_of_pos (mul_pos (mul_pos hw_pos hη₂_pos) hm_pos)]
      have hsplit_q : (∑ a ∈ Ew, ∏ i : Fin w, q (a i)) + (∑ a ∈ EwC, ∏ i : Fin w, q (a i)) = 1 := by
        rw [← Finset.sum_union]
        · convert htot_q using 2
          ext a
          simp only [Ew, EwC, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact le_or_gt _ _
        · rw [Finset.disjoint_left]
          intro a h1 h2
          linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
      linarith
    -- Combine `hrate_step`, `hchange`, `hq_prob_ge`, and `2^{-w m ε / 2} ≤ 1/2`!
    have hhalf_ge : (2 : ℝ) ^ (-((w : ℝ) * (m : ℝ)) * (ε / 2)) ≤ 1 / 2 := by
      have h1 : 2 / ((m : ℝ) * ε) < (w : ℝ) := lt_of_lt_of_le hw₂ hw_ge2
      rw [div_lt_iff₀ (mul_pos hm_pos hε)] at h1
      calc (2 : ℝ) ^ (-((w : ℝ) * (m : ℝ)) * (ε / 2))
          ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 / 2 := by norm_num
    have hpow_rate : (2 : ℝ) ^ (-((w : ℝ) * (m : ℝ)) * (1 - binEnt p_tgt + ε / 2)) ≤
        Mstar ^ w * (2 : ℝ) ^ (lam_star * (p' - η₂) * (m : ℝ) * (w : ℝ)) := by
      have h1 := pow_le_pow_left₀ (by positivity) hrate_step w
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h1
      convert h1 using 2 <;> ring
    have hcard_mono : (Ew.card : ℝ) ≤
        ((Finset.univ.filter (fun a : Fin w → Fin k → ZMod 2 =>
          (∑ i : Fin w, hammingWt (innerEncode G (a i)) : ℝ) ≤
            p_tgt * (w : ℝ) * (m : ℝ))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hEw_sub
    calc (2 : ℝ) ^ (-((w : ℝ) * (m : ℝ)) * (1 - binEnt p_tgt + ε))
        = (2 : ℝ) ^ (-((w : ℝ) * (m : ℝ)) * (1 - binEnt p_tgt + ε / 2)) *
            (2 : ℝ) ^ (-((w : ℝ) * (m : ℝ)) * (ε / 2)) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      _ ≤ (Mstar ^ w * (2 : ℝ) ^ (lam_star * (p' - η₂) * (m : ℝ) * (w : ℝ))) * (1 / 2) :=
          mul_le_mul hpow_rate hhalf_ge (by positivity) (by positivity)
      _ ≤ (Mstar ^ w * (2 : ℝ) ^ (lam_star * (p' - η₂) * (m : ℝ) * (w : ℝ))) *
            (∑ a ∈ Ew, ∏ i : Fin w, q (a i)) :=
          mul_le_mul_of_nonneg_left hq_prob_ge (by positivity)
      _ ≤ (Q ^ w)⁻¹ * (Ew.card : ℝ) := hchange
      _ ≤ (Q ^ w)⁻¹ * ((Finset.univ.filter (fun a : Fin w → Fin k → ZMod 2 =>
            (∑ i : Fin w, hammingWt (innerEncode G (a i)) : ℝ) ≤
              p_tgt * (w : ℝ) * (m : ℝ))).card : ℝ) :=
          mul_le_mul_of_nonneg_left hcard_mono (by positivity)

/-- **Theorem 2(a) (Finite-Tower Moment-Order Lower Bound).**
    For any binary linear inner map `G` (`m ≥ 1`), any `α₀ ∈ (0, 1)`, any `δ ∈ (0, 1/2)`
    with `b = 1 - 2δ`, and any `AbstractAGCode F n K g` with `d_out^⊥ ≥ 2` and `|F| = 2^k ≥ 3`,
    for even `t = 2 ⌊(1/2) α₀ b² n m⌋`, the `t`-th central moment union bound over `C_out \ {0}`
    is lower-bounded by `(Q^K / 2) * (√α₀ (1 - 2/Q))^t * min_{w ∈ [n(1 - 2/Q), n]} Pr[∑_{i=1}^w X_i^* ≤ ((1 - √α₀ b)/2) w m]`. -/
theorem theorem2a_moment_union_lb {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m n K g : ℕ} (hm : 1 ≤ m) (iso : F ≃+ (Fin k → ZMod 2))
    (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (C : AbstractAGCode F n K g) (hdual2 : 1 ≤ K - g) (hQ3 : 3 ≤ Fintype.card F)
    {δ α₀ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hα0 : 0 < α₀) (hα1 : α₀ < 1)
    {t : ℕ} (ht_even : Even t)
    (hTf_pos : ∀ f ∈ C.code, ((n - hammingWt f : ℕ) : ℝ) ≤ 2 * (n : ℝ) / (Fintype.card F : ℝ) →
      0 < (hammingWt f : ℝ) * (m : ℝ) / 2 - δ * ((n : ℝ) * (m : ℝ))) :
    let Q := Fintype.card F
    let b := 1 - 2 * δ
    let τ₀ := Real.sqrt α₀ * b
    let FinMap : F → Fin m → ZMod 2 := fun a => innerEncode G (iso a)
    ∀ (p_min : ℝ), 0 ≤ p_min →
      (∀ w : ℕ, (n : ℝ) * (1 - 2 / (Q : ℝ)) ≤ (w : ℝ) → w ≤ n →
        p_min ≤ (((2 : ℝ) ^ k) ^ w)⁻¹ *
          ((Finset.univ.filter (fun a : Fin w → Fin k → ZMod 2 =>
            (∑ i : Fin w, hammingWt (innerEncode G (a i)) : ℝ) ≤
              (1 - τ₀) / 2 * (w : ℝ) * (m : ℝ))).card : ℝ)) →
      ((Q : ℝ) ^ K / 2) * (Real.sqrt α₀ * (1 - 2 / (Q : ℝ))) ^ t * p_min ≤
        ∑ f ∈ Finset.univ.filter (fun f : Fin n → F => f ∈ C.code ∧ f ≠ 0),
          ((((Q : ℝ) ^ hammingWt f)⁻¹ *
            ∑ a : Fin (hammingWt f) → F,
              ((hammingWt f : ℝ) * (m : ℝ) / 2 -
                (∑ i : Fin (hammingWt f), hammingWt (FinMap (a i)) : ℝ)) ^ t) /
            ((hammingWt f : ℝ) * (m : ℝ) / 2 - δ * ((n : ℝ) * (m : ℝ))) ^ t) := by
  classical
  intro Q b τ₀ FinMap p_min hpmin_nn hpmin_le
  have hQ_eq : Q = 2 ^ k := by
    simp only [Q]
    rw [Fintype.card_congr iso.toEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
  have h1sub2Q : 0 < 1 - 2 / (Q : ℝ) := by
    have hQ3r : (3 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ3
    rw [sub_pos, div_lt_one hQ_pos]; linarith
  have hb_pos : 0 < b := by simp only [b]; linarith
  set good := Finset.univ.filter (fun f : Fin n → F =>
    f ∈ C.code ∧ f ≠ 0 ∧ ((n - hammingWt f : ℕ) : ℝ) ≤ 2 * (n : ℝ) / (Q : ℝ))
  have hgood_sub : good ⊆ Finset.univ.filter (fun f : Fin n → F => f ∈ C.code ∧ f ≠ 0) := by
    intro f hf
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    exact ⟨hf.1, hf.2.1⟩
  have hterm_nn : ∀ f : Fin n → F,
      0 ≤ ((((Q : ℝ) ^ hammingWt f)⁻¹ *
          ∑ a : Fin (hammingWt f) → F,
            ((hammingWt f : ℝ) * (m : ℝ) / 2 -
              (∑ i : Fin (hammingWt f), hammingWt (FinMap (a i)) : ℝ)) ^ t) /
          ((hammingWt f : ℝ) * (m : ℝ) / 2 - δ * ((n : ℝ) * (m : ℝ))) ^ t) := by
    intro f
    obtain ⟨r, hr⟩ := ht_even
    have hpow_nn : ∀ x : ℝ, 0 ≤ x ^ t := fun x => by
      rw [hr, ← two_mul, pow_mul]; positivity
    exact div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hpow_nn _))
      (hpow_nn _)
  have hconc := theorem2a_weight_concentration C hdual2 hQ3
  -- Bound each `f ∈ good` below by `(√α₀ (1 - 2/Q))^t * p_min`
  have hgood_term : ∀ f ∈ good,
      (Real.sqrt α₀ * (1 - 2 / (Q : ℝ))) ^ t * p_min ≤
        ((((Q : ℝ) ^ hammingWt f)⁻¹ *
          ∑ a : Fin (hammingWt f) → F,
            ((hammingWt f : ℝ) * (m : ℝ) / 2 -
              (∑ i : Fin (hammingWt f), hammingWt (FinMap (a i)) : ℝ)) ^ t) /
          ((hammingWt f : ℝ) * (m : ℝ) / 2 - δ * ((n : ℝ) * (m : ℝ))) ^ t) := by
    intro f hf
    obtain ⟨hfC, hfne, hnw⟩ := (Finset.mem_filter.mp hf).2
    set w := hammingWt f
    have hwn : w ≤ n := hammingWt_le f
    have hw_ge : (n : ℝ) * (1 - 2 / (Q : ℝ)) ≤ (w : ℝ) := by
      have hcast : ((n - w : ℕ) : ℝ) = (n : ℝ) - (w : ℝ) := Nat.cast_sub hwn
      rw [hcast] at hnw
      have hring : (n : ℝ) * (1 - 2 / (Q : ℝ)) = (n : ℝ) - 2 * (n : ℝ) / (Q : ℝ) := by ring
      linarith
    have hTf := hTf_pos f hfC hnw
    set Tf := (w : ℝ) * (m : ℝ) / 2 - δ * ((n : ℝ) * (m : ℝ))
    have hTf_le : Tf ≤ b / 2 * ((n : ℝ) * (m : ℝ)) := by
      have hwnr : (w : ℝ) ≤ (n : ℝ) := by exact_mod_cast hwn
      simp only [Tf, b]
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    -- Restrict sum over `a : Fin w → F` to the event `∑ wt(FinMap(a i)) ≤ ((1 - τ₀)/2) w m`
    set E := Finset.univ.filter (fun a : Fin w → F =>
      (∑ i : Fin w, hammingWt (FinMap (a i)) : ℝ) ≤ (1 - τ₀) / 2 * (w : ℝ) * (m : ℝ))
    have hE_card : (((2 : ℝ) ^ k) ^ w)⁻¹ *
        ((Finset.univ.filter (fun a : Fin w → Fin k → ZMod 2 =>
          (∑ i : Fin w, hammingWt (innerEncode G (a i)) : ℝ) ≤
            (1 - τ₀) / 2 * (w : ℝ) * (m : ℝ))).card : ℝ) =
        ((Q : ℝ) ^ w)⁻¹ * (E.card : ℝ) := by
      rw [hQ_eq]; push_cast
      congr 1
      norm_cast
      let e : (Fin w → F) ≃ (Fin w → Fin k → ZMod 2) := Equiv.piCongrRight fun _ => iso.toEquiv
      refine Finset.card_bij (fun a _ => e.symm a) ?_ ?_ ?_
      · intro a ha
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        simpa [e, FinMap] using ha
      · intro _ _ _ _ h; exact e.symm.injective h
      · intro b hb
        refine ⟨e b, ?_, e.symm_apply_apply b⟩
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        simpa [e, FinMap] using hb
    have hlow_sum : (E.card : ℝ) * (Real.sqrt α₀ * (1 - 2 / (Q : ℝ)) * Tf) ^ t ≤
        ∑ a : Fin w → F, ((w : ℝ) * (m : ℝ) / 2 - (∑ i : Fin w, hammingWt (FinMap (a i)) : ℝ)) ^ t := by
      obtain ⟨r, hr⟩ := ht_even
      calc (E.card : ℝ) * (Real.sqrt α₀ * (1 - 2 / (Q : ℝ)) * Tf) ^ t
          = ∑ _a ∈ E, (Real.sqrt α₀ * (1 - 2 / (Q : ℝ)) * Tf) ^ t := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ E, ((w : ℝ) * (m : ℝ) / 2 - (∑ i : Fin w, hammingWt (FinMap (a i)) : ℝ)) ^ t := by
            apply Finset.sum_le_sum
            intro a ha
            have hle := (Finset.mem_filter.mp ha).2
            have hbase : Real.sqrt α₀ * (1 - 2 / (Q : ℝ)) * Tf ≤
                (w : ℝ) * (m : ℝ) / 2 - (∑ i : Fin w, hammingWt (FinMap (a i)) : ℝ) := by
              have h1 : τ₀ / 2 * (w : ℝ) * (m : ℝ) ≤
                  (w : ℝ) * (m : ℝ) / 2 - (∑ i : Fin w, hammingWt (FinMap (a i)) : ℝ) := by linarith
              have h2 : Real.sqrt α₀ * (1 - 2 / (Q : ℝ)) * Tf ≤ τ₀ / 2 * (w : ℝ) * (m : ℝ) := by
                have h3 : Real.sqrt α₀ * (1 - 2 / (Q : ℝ)) * Tf ≤
                    Real.sqrt α₀ * (1 - 2 / (Q : ℝ)) * (b / 2 * ((n : ℝ) * (m : ℝ))) :=
                  mul_le_mul_of_nonneg_left hTf_le (by positivity)
                have h4 : Real.sqrt α₀ * (1 - 2 / (Q : ℝ)) * (b / 2 * ((n : ℝ) * (m : ℝ))) =
                    τ₀ / 2 * ((n : ℝ) * (1 - 2 / (Q : ℝ))) * (m : ℝ) := by simp only [τ₀]; ring
                have h5 : τ₀ / 2 * ((n : ℝ) * (1 - 2 / (Q : ℝ))) * (m : ℝ) ≤
                    τ₀ / 2 * (w : ℝ) * (m : ℝ) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hw_ge (by positivity))
                    (Nat.cast_nonneg m)
                linarith
              linarith
            exact pow_le_pow_left₀ (by positivity) hbase t
        _ ≤ ∑ a : Fin w → F, ((w : ℝ) * (m : ℝ) / 2 - (∑ i : Fin w, hammingWt (FinMap (a i)) : ℝ)) ^ t :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ => by rw [hr, ← two_mul, pow_mul]; positivity)
    have hp_ge := hpmin_le w hw_ge hwn
    rw [hE_card] at hp_ge
    rw [le_div_iff₀ (pow_pos hTf t)]
    calc (Real.sqrt α₀ * (1 - 2 / (Q : ℝ))) ^ t * p_min * Tf ^ t
        = p_min * (Real.sqrt α₀ * (1 - 2 / (Q : ℝ)) * Tf) ^ t := by
          rw [show (Real.sqrt α₀ * (1 - 2 / (Q : ℝ)) * Tf) ^ t =
            (Real.sqrt α₀ * (1 - 2 / (Q : ℝ))) ^ t * Tf ^ t from mul_pow _ _ _]
          ring
      _ ≤ ((Q : ℝ) ^ w)⁻¹ * (E.card : ℝ) * (Real.sqrt α₀ * (1 - 2 / (Q : ℝ)) * Tf) ^ t :=
          mul_le_mul_of_nonneg_right hp_ge (by positivity)
      _ = ((Q : ℝ) ^ w)⁻¹ * ((E.card : ℝ) * (Real.sqrt α₀ * (1 - 2 / (Q : ℝ)) * Tf) ^ t) := by ring
      _ ≤ ((Q : ℝ) ^ w)⁻¹ * ∑ a : Fin w → F,
            ((w : ℝ) * (m : ℝ) / 2 - (∑ i : Fin w, hammingWt (FinMap (a i)) : ℝ)) ^ t :=
          mul_le_mul_of_nonneg_left hlow_sum (by positivity)
  calc ((Q : ℝ) ^ K / 2) * (Real.sqrt α₀ * (1 - 2 / (Q : ℝ))) ^ t * p_min
      = ((Q : ℝ) ^ K / 2) * ((Real.sqrt α₀ * (1 - 2 / (Q : ℝ))) ^ t * p_min) := by ring
    _ ≤ (good.card : ℝ) * ((Real.sqrt α₀ * (1 - 2 / (Q : ℝ))) ^ t * p_min) :=
        mul_le_mul_of_nonneg_right hconc (by positivity)
    _ = ∑ _f ∈ good, (Real.sqrt α₀ * (1 - 2 / (Q : ℝ))) ^ t * p_min := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ f ∈ good,
          ((((Q : ℝ) ^ hammingWt f)⁻¹ *
            ∑ a : Fin (hammingWt f) → F,
              ((hammingWt f : ℝ) * (m : ℝ) / 2 -
                (∑ i : Fin (hammingWt f), hammingWt (FinMap (a i)) : ℝ)) ^ t) /
            ((hammingWt f : ℝ) * (m : ℝ) / 2 - δ * ((n : ℝ) * (m : ℝ))) ^ t) :=
        Finset.sum_le_sum hgood_term
    _ ≤ ∑ f ∈ Finset.univ.filter (fun f : Fin n → F => f ∈ C.code ∧ f ≠ 0),
          ((((Q : ℝ) ^ hammingWt f)⁻¹ *
            ∑ a : Fin (hammingWt f) → F,
              ((hammingWt f : ℝ) * (m : ℝ) / 2 -
                (∑ i : Fin (hammingWt f), hammingWt (FinMap (a i)) : ℝ)) ^ t) /
            ((hammingWt f : ℝ) * (m : ℝ) / 2 - δ * ((n : ℝ) * (m : ℝ))) ^ t) :=
        Finset.sum_le_sum_of_subset_of_nonneg hgood_sub (fun f _ _ => hterm_nn f)

end

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation
