import InfoTheory.PaperProofs.UniversalPolarCodesCompoundGapSupport.PolarizingLimit

/-!
# Proposition 1(2)–(3): supremum form and the two-channel statements

* `compoundRate_le_depth_iSup`: the depth-`k` converse (2) with a supremum
  over an arbitrary nonempty family.
* `capacity_sub_compoundRate_ge`: for two channels of equal entropy,
  `C - R_G({S, E}) ≥ (1/2) ℓ^{-k} Σ_v |H(S_k^{(v)}) - H(E_k^{(v)})|`, and at
  depth one the prefix form `≥ ℓ^{-1} |Σ_{i<r} (H_i(E) - H_i(S))|`
  (by the chain rule the partial sum is `H(U_{≤r}|Y_E) - H(U_{≤r}|Y_S)`).
* `tendsto_halfMeanAbsGap`: for a polarizing kernel under standard ties,
  `(1/2) E|H_k(S) - H_k(E)| → C - R_G({S, E})`.
-/

open scoped BigOperators
open Filter Topology

namespace InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap

open InfoTheory.Solutions.PolarCodeScalingExponent
open InfoTheory.Problems.PolarCodeScalingExponent

variable {ℓ : ℕ}

/-- **Proposition 1(2), supremum form (eq. (depthk-converse)).** -/
theorem compoundRate_le_depth_iSup (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2)
    (hG : IsInvertibleKernel ℓ G) (F : Set FiniteBMS) (hF : F.Nonempty) (D : DecoderFamily ℓ)
    (hD : ∀ W m A, IsStandardSC hℓ G W (D W m A)) (k : ℕ) :
    compoundRate ℓ F (scError hℓ G D) ≤
      1 - ((ℓ : ℝ) ^ k)⁻¹ *
        ∑ v : Fin k → Fin ℓ, ⨆ W : F, (descend (FiniteBMS.child G) k W.1 v).entropy := by
  haveI : Nonempty F := hF.to_subtype
  have hpos : (0 : ℝ) < (ℓ : ℝ) ^ k := by positivity
  have hbdd : ∀ v : Fin k → Fin ℓ,
      BddAbove (Set.range fun W : F => (descend (FiniteBMS.child G) k W.1 v).entropy) :=
    fun v => ⟨1, by rintro _ ⟨W, rfl⟩; exact (FiniteBMS.entropy_mem_Icc _).2⟩
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hc : ∀ v : Fin k → Fin ℓ, ∃ W : F,
      (⨆ W : F, (descend (FiniteBMS.child G) k W.1 v).entropy) - δ <
        (descend (FiniteBMS.child G) k W.1 v).entropy :=
    fun v => exists_lt_of_lt_ciSup (sub_lt_self _ hδ)
  choose choice hchoice using hc
  have h := compoundRate_le_depth hℓ G hG F D hD k (fun v => (choice v).1) (fun v => (choice v).2)
  have hsum : ∑ v : Fin k → Fin ℓ, (⨆ W : F, (descend (FiniteBMS.child G) k W.1 v).entropy) ≤
      ∑ v : Fin k → Fin ℓ, (descend (FiniteBMS.child G) k (choice v).1 v).entropy +
        (ℓ : ℝ) ^ k * δ := by
    have hcard : ∑ _v : Fin k → Fin ℓ, δ = (ℓ : ℝ) ^ k * δ := by
      simp [Fintype.card_pi]
    rw [← hcard, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => by linarith [hchoice v]
  have : ((ℓ : ℝ) ^ k)⁻¹ * ∑ v : Fin k → Fin ℓ,
      (⨆ W : F, (descend (FiniteBMS.child G) k W.1 v).entropy) ≤
      ((ℓ : ℝ) ^ k)⁻¹ * ∑ v : Fin k → Fin ℓ,
        (descend (FiniteBMS.child G) k (choice v).1 v).entropy + δ := by
    calc _ ≤ ((ℓ : ℝ) ^ k)⁻¹ * (∑ v : Fin k → Fin ℓ,
          (descend (FiniteBMS.child G) k (choice v).1 v).entropy + (ℓ : ℝ) ^ k * δ) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)
      _ = _ := by rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  linarith

theorem max_eq_avg_add_half_abs (a b : ℝ) : max a b = (a + b) / 2 + |a - b| / 2 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring

/-- `(1/2) ℓ^{-k} Σ_v |H(S_k^{(v)}) - H(E_k^{(v)})|`, half the mean absolute
entropy gap at depth `k`. -/
noncomputable def halfMeanAbsGap (G : Fin ℓ → Fin ℓ → ZMod 2) (S E : FiniteBMS) (k : ℕ) : ℝ :=
  (1 / 2) * (((ℓ : ℝ) ^ k)⁻¹ *
    ∑ v : Fin k → Fin ℓ, |(descend (FiniteBMS.child G) k S v).entropy -
      (descend (FiniteBMS.child G) k E v).entropy|)

/-- For two channels of equal entropy, `M_k({S, E}) = H(S) + halfMeanAbsGap`. -/
theorem maxEntMean_pair (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2) (hG : IsInvertibleKernel ℓ G)
    [DecidableEq FiniteBMS] (S E : FiniteBMS) (hSE : S.entropy = E.entropy) (k : ℕ) :
    maxEntMean G {S, E} (Finset.insert_nonempty S {E}) k =
      S.entropy + halfMeanAbsGap G S E k := by
  have hpos : (0 : ℝ) < (ℓ : ℝ) ^ k := by positivity
  have hpt : ∀ v : Fin k → Fin ℓ, maxEnt G {S, E} (Finset.insert_nonempty S {E}) k v =
      ((descend (FiniteBMS.child G) k S v).entropy + (descend (FiniteBMS.child G) k E v).entropy) / 2
        + |(descend (FiniteBMS.child G) k S v).entropy -
            (descend (FiniteBMS.child G) k E v).entropy| / 2 := by
    intro v
    rw [← max_eq_avg_add_half_abs]
    unfold maxEnt
    rw [Finset.sup'_insert (H := Finset.singleton_nonempty E), Finset.sup'_singleton]
  unfold maxEntMean halfMeanAbsGap
  simp_rw [hpt]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
    sum_descend_entropy G hG k S, sum_descend_entropy G hG k E, ← hSE, ← Finset.sum_div]
  field_simp
  ring

/-- **Proposition 1(2), two channels (eq. (prefix-converse), first form).**
Under standard ties, for channels of equal entropy `1 - C`,
`C - R_G({S, E}) ≥ (1/2) ℓ^{-k} Σ_v |H(S_k^{(v)}) - H(E_k^{(v)})|`. -/
theorem capacity_sub_compoundRate_ge (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2)
    (hG : IsInvertibleKernel ℓ G) (S E : FiniteBMS) (hSE : S.entropy = E.entropy)
    (D : DecoderFamily ℓ) (hD : ∀ W m A, IsStandardSC hℓ G W (D W m A)) (k : ℕ) :
    halfMeanAbsGap G S E k ≤ (1 - S.entropy) - compoundRate ℓ {S, E} (scError hℓ G D) := by
  classical
  have h := compoundRate_le_one_sub_maxEntMean hℓ G hG (Finset.insert_nonempty S {E}) D hD k
  rw [maxEntMean_pair hℓ G hG S E hSE, Finset.coe_pair] at h
  linarith

/-- The prefix form: at depth one, half the summed absolute gap dominates
the absolute partial-sum gap over any prefix. -/
theorem prefix_gap_le (a b : Fin ℓ → ℝ) (hsum : ∑ i, a i = ∑ i, b i) (r : ℕ) :
    |∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => i.val < r), (a i - b i)| ≤
      (1 / 2) * ∑ i, |a i - b i| := by
  set P := Finset.univ.filter (fun i : Fin ℓ => i.val < r)
  set Q := Finset.univ.filter (fun i : Fin ℓ => ¬ i.val < r)
  have htot : ∑ i ∈ P, (a i - b i) + ∑ i ∈ Q, (a i - b i) = 0 := by
    rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_sub_distrib, hsum, sub_self]
  have habs : ∑ i, |a i - b i| = ∑ i ∈ P, |a i - b i| + ∑ i ∈ Q, |a i - b i| :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have h1 := Finset.abs_sum_le_sum_abs (fun i => a i - b i) P
  have h2 := Finset.abs_sum_le_sum_abs (fun i => a i - b i) Q
  have hQ : |∑ i ∈ Q, (a i - b i)| = |∑ i ∈ P, (a i - b i)| := by
    rw [show ∑ i ∈ Q, (a i - b i) = -∑ i ∈ P, (a i - b i) by linarith, abs_neg]
  rw [habs]
  linarith

/-- **Proposition 1(2), eq. (prefix-converse) at depth one.** With
`H_i(W)` the entropy of the `i`-th first-level channel and `1 - C` the
common entropy of `S` and `E`:
`C - R_G({S, E}) ≥ (1/(2ℓ)) Σ_i |H_i(S) - H_i(E)| ≥ (1/ℓ) |Σ_{i<r} (H_i(E) - H_i(S))|`. -/
theorem prefix_converse (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2)
    (hG : IsInvertibleKernel ℓ G) (S E : FiniteBMS) (hSE : S.entropy = E.entropy)
    (D : DecoderFamily ℓ) (hD : ∀ W m A, IsStandardSC hℓ G W (D W m A)) (r : ℕ) :
    (1 / (2 * (ℓ : ℝ))) * ∑ i : Fin ℓ, |(S.child G i).entropy - (E.child G i).entropy| ≤
        (1 - S.entropy) - compoundRate ℓ {S, E} (scError hℓ G D) ∧
      (1 / (ℓ : ℝ)) * |∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => i.val < r),
          ((E.child G i).entropy - (S.child G i).entropy)| ≤
        (1 / (2 * (ℓ : ℝ))) * ∑ i : Fin ℓ, |(S.child G i).entropy - (E.child G i).entropy| := by
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  obtain ⟨K, hK⟩ := hG
  constructor
  · have h := capacity_sub_compoundRate_ge hℓ G ⟨K, hK⟩ S E hSE D hD 1
    have hre : halfMeanAbsGap G S E 1 =
        (1 / (2 * (ℓ : ℝ))) * ∑ i : Fin ℓ, |(S.child G i).entropy - (E.child G i).entropy| := by
      unfold halfMeanAbsGap
      rw [← (Equiv.funUnique (Fin 1) (Fin ℓ)).symm.sum_comp, pow_one]
      simp only [Equiv.funUnique_symm_apply]
      have hd : ∀ (W : FiniteBMS) (i : Fin ℓ),
          descend (FiniteBMS.child G) 1 W (uniqueElim i) = W.child G i := fun W i => rfl
      simp_rw [hd]
      field_simp
    linarith
  · have hsum : ∑ i, (E.child G i).entropy = ∑ i, (S.child G i).entropy := by
      rw [FiniteBMS.child_entropy_sum G K (kernelWord_leftInverse hK) E,
        FiniteBMS.child_entropy_sum G K (kernelWord_leftInverse hK) S, hSE]
    have h := prefix_gap_le (fun i => (E.child G i).entropy) (fun i => (S.child G i).entropy)
      hsum r
    have habs : ∑ i : Fin ℓ, |(E.child G i).entropy - (S.child G i).entropy| =
        ∑ i : Fin ℓ, |(S.child G i).entropy - (E.child G i).entropy| :=
      Finset.sum_congr rfl fun i _ => abs_sub_comm _ _
    rw [habs] at h
    have hinv : (0 : ℝ) ≤ 1 / (ℓ : ℝ) := by positivity
    calc (1 / (ℓ : ℝ)) * |∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => i.val < r),
          ((E.child G i).entropy - (S.child G i).entropy)|
        ≤ (1 / (ℓ : ℝ)) * ((1 / 2) *
            ∑ i : Fin ℓ, |(S.child G i).entropy - (E.child G i).entropy|) :=
          mul_le_mul_of_nonneg_left h hinv
      _ = _ := by field_simp

/-- **Proposition 1(3), two channels (eq. (polarizing-limit)).** For a
polarizing kernel under standard SC ties and two channels of equal capacity
`C = 1 - H(S)`, `(1/2) E|H_k(S) - H_k(E)| → C - R_G({S, E})`. -/
theorem tendsto_halfMeanAbsGap (hKSU : KSUTheorem9) (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2)
    (hpol : IsPolarizing ℓ G) (S E : FiniteBMS) (hSE : S.entropy = E.entropy)
    (D : DecoderFamily ℓ) (hD : ∀ W m A, IsStandardSC hℓ G W (D W m A)) :
    Tendsto (halfMeanAbsGap G S E) atTop
      (𝓝 ((1 - S.entropy) - compoundRate ℓ {S, E} (scError hℓ G D))) := by
  classical
  have hF := Finset.insert_nonempty S ({E} : Finset FiniteBMS)
  have hrate := compoundRate_eq_of_polarizing hKSU hℓ G hpol hF D hD
  rw [Finset.coe_pair] at hrate
  rw [hrate]
  have hT := tendsto_maxEntMean hℓ G hpol.1 hF
  have heq : halfMeanAbsGap G S E = fun k => maxEntMean G {S, E} hF k - S.entropy := by
    funext k
    rw [maxEntMean_pair hℓ G hpol.1 S E hSE]
    ring
  rw [heq]
  convert hT.sub_const S.entropy using 2
  ring

end InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
