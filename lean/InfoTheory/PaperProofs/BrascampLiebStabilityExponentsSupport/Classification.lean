import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.HellingerLaw

/-! # The exponents of arbitrary extremizable data

The geometric theorems are transported along the `GL`-equivalence with a geometric datum. -/

noncomputable section
namespace InfoTheory.PaperProofs.BrascampLiebStabilityExponents
open MeasureTheory ProbabilityTheory InformationTheory Real Module Filter
open scoped ENNReal RealInnerProductSpace Topology

namespace Datum
variable {ι : Type*} [Fintype ι]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {H : ι → Type*} [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℝ (H j)]
  [∀ j, FiniteDimensional ℝ (H j)] [∀ j, MeasurableSpace (H j)] [∀ j, BorelSpace (H j)]
  {D D' D'' : Datum ι V H}

/-- A nontrivial datum lives on a nonzero space. -/
theorem nontrivial_space (hnt : D.dep ≠ ⊥ ∨ 2 ≤ D.r) : Nontrivial V := by
  have key : ∀ {K : Submodule ℝ V}, K ≠ ⊥ → Nontrivial V := fun hK => by
    obtain ⟨x, _, hx⟩ := (Submodule.ne_bot_iff _).mp hK
    exact ⟨x, 0, hx⟩
  rcases hnt with h | h
  · exact key h
  · exact key (Vb_ne_bot (D := D) ⟨0, by omega⟩)

theorem GLEquiv.BL_ne_top_of_geom (e : GLEquiv D D') (hG : D'.IsGeom) : D.BL ≠ ∞ :=
  e.symm.BL_ne_top hG.BL_ne_top

/-- **Theorem 1.** Non-commuting geometric form: `α_KL = 0`. -/
theorem stabExp_kl_eq_zero (hV : ValdimarssonCharacterization ι V H) (e : GLEquiv D D')
    (hG : D'.IsGeom) (hU : D'.dep ≠ ⊥) : D.stabExp D.klE = 0 := by
  rw [← e.stabExp_kl (e.BL_ne_top_of_geom hG)]
  exact hG.stabExp_kl_noncommuting hV hU

/-- **Theorem 1, the family.** In geometric coordinates with `U ≠ 0`, the two-scale mixture is
admissible, centered, has identity covariance and a smooth strictly positive density; its deficit
is at most `(C - 1) H₂(ε)` while its relative entropy to the extremizers is at least
`(1 - 3ε/2) log (1/ε) - H₂(ε)`. -/
theorem IsGeom.noncommuting_family (hV : ValdimarssonCharacterization ι V H) (hG : D.IsGeom)
    (hU : D.dep ≠ ⊥) :
    1 < ∑ j, D.c j ∧
    (∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2), IsAdm (twoScale V ε) ∧ ∫ x, x ∂(twoScale V ε) = 0 ∧
      (∀ u v, ∫ x, ⟪u, x⟫ * ⟪v, x⟫ ∂(twoScale V ε) = ⟪u, v⟫) ∧
      HasSmoothPosDensity (twoScale V ε) ∧ 0 ≤ D.deficit (twoScale V ε) ∧
      D.deficit (twoScale V ε) ≤ ((∑ j, D.c j) - 1) * binEntropy ε ∧
      ENNReal.ofReal ((1 - 3 * ε / 2) * log (1 / ε) - binEntropy ε) ≤ D.klE (twoScale V ε)) ∧
    Tendsto (fun ε => D.deficit (twoScale V ε)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) ∧
    Tendsto (fun ε => D.klE (twoScale V ε)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ∞) := by
  have hC := one_lt_sum_c hG.coisom hG.resolve (Or.inl hU)
  refine ⟨hC, fun ε hε => ⟨isAdm_twoScale hε.1 hε.2, integral_twoScale_id hε.1 hε.2,
    fun u v => integral_twoScale_inner hε.1 hε.2 u v, twoScale_density hε.1 hε.2,
    deficit_nonneg (isAdm_twoScale hε.1 hε.2) hG.BL_ne_top,
    hG.deficit_twoScale_le hC.le hε.1 hε.2, hG.klE_twoScale_ge hV hU hε.1 hε.2⟩,
    hG.tendsto_deficit_twoScale hC.le, hG.tendsto_klE_twoScale hV hU⟩

/-- **Theorem 2(b).** Commuting geometric form with at least two blocks: `α_KL = 1`. -/
theorem stabExp_kl_eq_one (e : GLEquiv D D') (hG : D'.IsGeom) (hU : D'.dep = ⊥)
    (hr : 2 ≤ D'.r) : D.stabExp D.klE = 1 := by
  rw [← e.stabExp_kl (e.BL_ne_top_of_geom hG)]
  exact hG.stabExp_kl_commuting hU hr

/-- **Theorem 2(b).** The linear bound in the original coordinates. -/
theorem klE_le_Kstar (e : GLEquiv D D') (hG : D'.IsGeom) (hU : D'.dep = ⊥) (hr : 2 ≤ D'.r)
    {μ : Measure V} (h : IsAdm μ) : D.klE μ ≤ ENNReal.ofReal (D'.Kstar hr * D.deficit μ) := by
  have hB := e.BL_ne_top_of_geom hG
  rw [← e.klE_map hB h, ← (e.deficit_map hB h).2]
  exact hG.klE_le hU hr (e.deficit_map hB h).1

/-- **Theorem 2(a).** Commuting geometric form with at most one block: the deficit vanishes
identically. -/
theorem deficit_eq_zero_of_trivial (e : GLEquiv D D') (hG : D'.IsGeom) (hU : D'.dep = ⊥)
    (hr : D'.r ≤ 1) {μ : Measure V} (h : IsAdm μ) : D.deficit μ = 0 := by
  have hB := e.BL_ne_top_of_geom hG
  rw [← (e.deficit_map hB h).2]
  exact hG.deficit_eq_zero_of_r_le_one hU hr (e.deficit_map hB h).1

/-- **Theorem 2(a), exponents.** -/
theorem stabExp_eq_top_of_trivial (e : GLEquiv D D') (hG : D'.IsGeom) (hU : D'.dep = ⊥)
    (hr : D'.r ≤ 1) :
    D.stabExp D.klE = ∞ ∧ D.stabExp D.l1E = ∞ ∧ D.stabExp D.w2E = ∞ :=
  stabExp_eq_top_of_deficit_zero fun _ hμ => deficit_eq_zero_of_trivial e hG hU hr hμ

/-- **Theorem 3.** `α_{W₂} = 0` for every nontrivial extremizable datum. -/
theorem stabExp_w2_eq_zero (hV : D'.dep ≠ ⊥ → ValdimarssonCharacterization ι V H)
    (e : GLEquiv D D') (hG : D'.IsGeom) (hnt : D'.dep ≠ ⊥ ∨ 2 ≤ D'.r) :
    D.stabExp D.w2E = 0 := by
  have := nontrivial_space hnt
  rw [← e.stabExp_w2 (e.BL_ne_top_of_geom hG)]
  exact hG.stabExp_w2 hV hnt

/-- **Theorem 4(a).** `α_{L¹} ≤ 1/2` for every nontrivial extremizable datum. -/
theorem stabExp_l1_le_half (hV : D'.dep ≠ ⊥ → ValdimarssonCharacterization ι V H)
    (e : GLEquiv D D') (hG : D'.IsGeom) (hnt : D'.dep ≠ ⊥ ∨ 2 ≤ D'.r) :
    D.stabExp D.l1E ≤ ENNReal.ofReal (1 / 2) := by
  rw [← e.stabExp_l1 (e.BL_ne_top_of_geom hG)]
  exact hG.stabExp_l1_le hV hnt

/-- **Theorem 4(b).** `α_{L¹} = 1/2` in the commuting case. -/
theorem stabExp_l1_eq_half_of_commuting (e : GLEquiv D D') (hG : D'.IsGeom) (hU : D'.dep = ⊥)
    (hr : 2 ≤ D'.r) : D.stabExp D.l1E = ENNReal.ofReal (1 / 2) := by
  rw [← e.stabExp_l1 (e.BL_ne_top_of_geom hG)]
  exact hG.stabExp_l1_commuting hU hr

/-- **Proposition 1(3), invariance.** Whether `U = 0` does not depend on the choice of the
geometric normalization. -/
theorem dep_eq_bot_invariant (hV : ValdimarssonCharacterization ι V H) (e' : GLEquiv D D')
    (e'' : GLEquiv D D'') (h' : D'.IsGeom) (h'' : D''.IsGeom) : D'.dep = ⊥ ↔ D''.dep = ⊥ := by
  have key : ∀ {A B : Datum ι V H}, GLEquiv D A → GLEquiv D B → A.IsGeom → B.IsGeom →
      A.dep = ⊥ → B.dep = ⊥ := by
    intro A B a b hA hB hU
    by_contra hne
    have h0 := stabExp_kl_eq_zero hV b hB hne
    rcases Nat.lt_or_ge 1 A.r with hr | hr
    · rw [stabExp_kl_eq_one a hA hU hr] at h0
      exact one_ne_zero h0
    · rw [(stabExp_eq_top_of_trivial a hA hU hr).1] at h0
      exact ENNReal.top_ne_zero h0
  exact ⟨key e' e'' h' h'', key e'' e' h'' h'⟩

/-- **The classification.** Every extremizable datum has a geometric form, and that form
determines the three exponents. Only the lower bound for `L¹` in the non-commuting case is
missing here; it is `stabExp_l1_eq_half` below. -/
theorem exponent_classification (hB : ExtremizableGeometricForm ι V H)
    (hV : ValdimarssonCharacterization ι V H) (hD : D.Extremizable) :
    ∃ D' : Datum ι V H, D'.IsGeom ∧ Nonempty (GLEquiv D D') ∧
      (D'.dep ≠ ⊥ → D.stabExp D.klE = 0 ∧ D.stabExp D.w2E = 0 ∧
        D.stabExp D.l1E ≤ ENNReal.ofReal (1 / 2)) ∧
      (D'.dep = ⊥ → 2 ≤ D'.r → D.stabExp D.klE = 1 ∧ D.stabExp D.w2E = 0 ∧
        D.stabExp D.l1E = ENNReal.ofReal (1 / 2)) ∧
      (D'.dep = ⊥ → D'.r ≤ 1 → D.stabExp D.klE = ∞ ∧ D.stabExp D.w2E = ∞ ∧
        D.stabExp D.l1E = ∞) := by
  obtain ⟨D', hG, ⟨e⟩⟩ := hB D hD
  refine ⟨D', hG, ⟨e⟩, fun hU => ⟨stabExp_kl_eq_zero hV e hG hU,
    stabExp_w2_eq_zero (fun _ => hV) e hG (Or.inl hU),
    stabExp_l1_le_half (fun _ => hV) e hG (Or.inl hU)⟩, fun hU hr => ⟨stabExp_kl_eq_one e hG hU hr,
    stabExp_w2_eq_zero (fun _ => hV) e hG (Or.inr hr), stabExp_l1_eq_half_of_commuting e hG hU hr⟩,
    fun hU hr => ?_⟩
  obtain ⟨a, b, c⟩ := stabExp_eq_top_of_trivial e hG hU hr
  exact ⟨a, c, b⟩

/-- **Corollary 1.** Given Ammari's functional stability theorem, every nontrivial extremizable
datum satisfies the square-root `L¹` bound with the stated constant, and `α_{L¹} = 1/2`. -/
theorem stabExp_l1_eq_half [∀ j, Nontrivial (H j)] (hB : ExtremizableGeometricForm ι V H)
    (hV : ValdimarssonCharacterization ι V H) (hA : AmmariFunctionalStability ι V H)
    (hD : D.Extremizable) :
    ∃ D' : Datum ι V H, D'.IsGeom ∧ Nonempty (GLEquiv D D') ∧ ∃ a : ℝ, 0 < a ∧
      D'.HellingerStable a ∧
      (∀ μ, IsAdm μ → D.l1E μ ≤
        ENNReal.ofReal (2 * (1 + √(a⁻¹ * ∑ j, (D.c j)⁻¹)) * √(D.deficit μ))) ∧
      (D'.dep ≠ ⊥ ∨ 2 ≤ D'.r → D.stabExp D.l1E = ENNReal.ofReal (1 / 2)) := by
  obtain ⟨D', hG, ⟨e⟩⟩ := hB D hD
  obtain ⟨a, ha, hS⟩ := hA D' hG
  have hBL := e.BL_ne_top_of_geom hG
  refine ⟨D', hG, ⟨e⟩, a, ha, hS, fun μ hμ => ?_, fun hnt => ?_⟩
  · rw [← e.l1E_map hBL hμ, ← (e.deficit_map hBL hμ).2, ← e.weights]
    exact hG.l1E_le_of_hellinger hV ha hS (e.deficit_map hBL hμ).1
  · rw [← e.stabExp_l1 hBL]
    exact hG.stabExp_l1_of_hellinger hV hnt ha hS

end Datum
end InfoTheory.PaperProofs.BrascampLiebStabilityExponents
