import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.StairLimit

/-!
# Theorem 1, part 2: the unrestricted and Subset Selection minimax limits
-/

open scoped BigOperators ENNReal NNReal
open Set Filter Topology

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {k : ℕ}

/-- Unrestricted minimax risk `R_n^LDP(k, ε)` over all finite-output `ε`-LDP channels. -/
noncomputable def ldpRisk (k : ℕ) (ε : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ⨅ (m : ℕ) (Q : DMC (Fin k) (Fin m)) (_ : IsEpsLDP ε Q), minimaxRisk Q n

/-- `Q ∈ 𝒬_{ε,s}^SS(k)`: an `s`-uniform regular multi-design channel, `E = e^ε`. -/
def IsSubsetSelection (E : ℝ) (s : ℕ) {m : ℕ} (Q : DMC (Fin k) (Fin m)) : Prop :=
  ∃ (S : Fin m → Finset (Fin k)) (c : ℝ), 0 < c ∧ (∀ y, (S y).card = s) ∧
    ∀ x y, Q.trans x y = c * staircasePattern E (S y) x

/-- Subset Selection minimax risk `R_n^SS(k, ε)`. -/
noncomputable def ssRisk (k : ℕ) (ε : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ⨅ (s : ℕ) (_ : 1 ≤ s ∧ s < k) (m : ℕ) (Q : DMC (Fin k) (Fin m))
    (_ : IsSubsetSelection (Real.exp ε) s Q), minimaxRisk Q n

/-- `C^*(k, ε) = min_{μ ∈ 𝒰} C(Q_μ)`, as an infimum; it is attained by `Cstar_attained`. -/
noncomputable def Cstar (k : ℕ) {E : ℝ} (hE : 1 < E) : ℝ≥0∞ := ⨅ μ : StairDesign k E, CU hE μ

/-- `C_SS^*(k, ε) = min_{1 ≤ s < k} min_{μ ∈ 𝒰_s} C(Q_μ)`. -/
noncomputable def CstarSS (k : ℕ) {E : ℝ} (hE : 1 < E) : ℝ≥0∞ :=
  ⨅ (s : ℕ) (_ : 1 ≤ s ∧ s < k) (μ : StairDesign k E) (_ : InSingleLayerFace k s E μ.1), CU hE μ

/-- The union of the single-layer faces. -/
def ssFamily (k : ℕ) (E : ℝ) : Set (StairDesign k E) :=
  {μ | ∃ s, (1 ≤ s ∧ s < k) ∧ InSingleLayerFace k s E μ.1}

lemma CstarSS_eq {E : ℝ} (hE : 1 < E) : CstarSS k hE = ⨅ μ ∈ ssFamily k E, CU hE μ := by
  refine le_antisymm (le_iInf₂ fun μ hμ => ?_) (le_iInf₂ fun s hs => le_iInf₂ fun μ hμ => ?_)
  · obtain ⟨s, hs, hμs⟩ := hμ
    exact (iInf₂_le s hs).trans (iInf₂_le μ hμs)
  · exact iInf₂_le μ ⟨s, hs, hμ⟩

lemma isClosed_ssFamily (k : ℕ) (E : ℝ) : IsClosed (ssFamily k E) := by
  have h : ssFamily k E = ⋃ s ∈ Finset.Ico 1 k, {μ : StairDesign k E | ∀ S, S.card ≠ s → μ.1 S = 0} := by
    ext μ
    simp only [ssFamily, InSingleLayerFace, mem_setOf_eq, mem_iUnion, Finset.mem_Ico, exists_prop]
    exact ⟨fun ⟨s, hs, h⟩ => ⟨s, hs, h.2⟩, fun ⟨s, hs, h⟩ => ⟨s, hs, μ.2, h⟩⟩
  rw [h]
  refine isClosed_biUnion_finset fun s _ => ?_
  simp only [setOf_forall]
  refine isClosed_iInter fun S => isClosed_iInter fun _ => ?_
  exact isClosed_eq ((continuous_apply S).comp continuous_subtype_val) continuous_const

lemma epsLDP_usedPositive {α : Type*} [Fintype α] {ε : ℝ} {Q : DMC (Fin k) α} (h : IsEpsLDP ε Q) :
    UsedPositive Q := by
  intro y
  by_cases h0 : ∃ x, Q.trans x y = 0
  · obtain ⟨x₀, hx₀⟩ := h0
    left; intro x
    refine le_antisymm ?_ (Q.nonneg x y)
    have := h x x₀ y
    rwa [hx₀, mul_zero] at this
  · push Not at h0
    exact Or.inr fun x => lt_of_le_of_ne (Q.nonneg x y) (h0 x).symm

/-- Relabelling outputs along an equivalence. -/
def relabel {α β : Type*} [Fintype α] [Fintype β] (Q : DMC (Fin k) α) (e : β ≃ α) : DMC (Fin k) β where
  trans x y := Q.trans x (e y)
  nonneg x y := Q.nonneg x (e y)
  sum_one x := by rw [← Q.sum_one x]; exact e.sum_comp fun y => Q.trans x y

lemma relabel_risk {α β : Type*} [Fintype α] [Fintype β] (Q : DMC (Fin k) α) (e : β ≃ α) (n : ℕ) :
    minimaxRisk (relabel Q e) n ≤ minimaxRisk Q n := by
  classical
  refine minimaxRisk_le_of_garbling _ _ (fun b a => if e b = a then 1 else 0)
    (fun _ _ => by split_ifs <;> norm_num) (fun b => by simp) (fun i a => ?_) n
  rw [Finset.sum_eq_single (e.symm a)]
  · simp [relabel]
  · intro b _ hb
    rw [if_neg, zero_mul]
    intro h; exact hb (by rw [← h, Equiv.symm_apply_apply])
  · simp

lemma output_pos {m : ℕ} (hk : 0 < k) (Q : DMC (Fin k) (Fin m)) : 1 ≤ m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h
    have := Q.sum_one ⟨0, hk⟩
    simp at this
  · exact h

/-- The refined design of an `ε`-LDP channel (Lemma 2). -/
noncomputable def refine2 (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) {m : ℕ} (Q : DMC (Fin k) (Fin m))
    (hQ : IsEpsLDP ε Q) : StairDesign k (Real.exp ε) :=
  ⟨bernoulliRefinement hk ε Q, bernoulliRefinement_mem hk hε hQ⟩

/-- **Lemma 2(1), risk form:** `R_n(Q_μ) ≤ R_n(Q)` for every `n`. -/
theorem refine2_risk (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) {m : ℕ} (Q : DMC (Fin k) (Fin m))
    (hQ : IsEpsLDP ε Q) (n : ℕ) :
    minimaxRisk (stairCh (Real.one_lt_exp_iff.mpr hε) (refine2 hk hε Q hQ)) n ≤ minimaxRisk Q n :=
  minimaxRisk_le_of_garbling _ _ (bernoulliGarbling hk (output_pos hk Q) ε Q)
    (bernoulliGarbling_nonneg hk _ hε hQ) (bernoulliGarbling_sum_one hk _ ε Q)
    (bernoulliRefinement_garbling hk _ hε hQ) n

theorem refine2_Cgauss (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) {m : ℕ} (Q : DMC (Fin k) (Fin m))
    (hQ : IsEpsLDP ε Q) :
    CU (Real.one_lt_exp_iff.mpr hε) (refine2 hk hε Q hQ) ≤ Cgauss Q :=
  Cgauss_le_of_risk_le hk (stair_usedPositive _ _) (epsLDP_usedPositive hQ) (refine2_risk hk hε Q hQ)

theorem ldpRisk_le_stair {ε : ℝ} (hε : 0 < ε) (μ : StairDesign k (Real.exp ε)) (n : ℕ) :
    ldpRisk k ε n ≤ minimaxRisk (stairCh (Real.one_lt_exp_iff.mpr hε) μ) n := by
  classical
  let e := (Fintype.equivFin (Finset (Fin k))).symm
  have h1 : IsEpsLDP ε (relabel (stairCh (Real.one_lt_exp_iff.mpr hε) μ) e) :=
    fun x x' y => staircaseChannel_isEpsLDP hε μ.1 μ.2 x x' (e y)
  refine le_trans ?_ (relabel_risk (stairCh (Real.one_lt_exp_iff.mpr hε) μ) e n)
  exact (iInf_le _ (Fintype.card (Finset (Fin k)))).trans (iInf₂_le _ h1)

/-- **Theorem 1(2), unrestricted limit.** -/
theorem ldp_limit (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (Real.sqrt n) * ldpRisk k ε n) atTop
      (𝓝 (Cstar k (Real.one_lt_exp_iff.mpr hε))) := by
  have h := family_limit hk (Real.one_lt_exp_iff.mpr hε) (F := Set.univ) isClosed_univ (ldpRisk k ε)
    (fun n => ?_) fun μ _ => ?_
  · simpa [Cstar] using h
  · refine le_iInf fun m => le_iInf₂ fun Q hQ => ?_
    exact (iInf₂_le (refine2 hk hε Q hQ) (mem_univ _)).trans (refine2_risk hk hε Q hQ n)
  · rw [← (stair_limit hk (Real.one_lt_exp_iff.mpr hε) μ).limsup_eq]
    exact limsup_le_limsup (Eventually.of_forall fun n => mul_le_mul_right (ldpRisk_le_stair hε μ n) _)

/-! ### Subset Selection channels -/

/-- The refinement of a Subset Selection channel lies in the same single-layer face. -/
theorem ss_refine_face (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) {s : ℕ} (hs : s < k) {m : ℕ}
    (Q : DMC (Fin k) (Fin m)) (hQ : IsSubsetSelection (Real.exp ε) s Q) :
    ∃ hL : IsEpsLDP ε Q, InSingleLayerFace k s (Real.exp ε) (refine2 hk hε Q hL).1 := by
  obtain ⟨T, c, hc, hcard, hT⟩ := hQ
  have hE := Real.one_lt_exp_iff.mpr hε
  have hL : IsEpsLDP ε Q := by
    intro x x' y
    rw [hT, hT]
    have h1 : staircasePattern (Real.exp ε) (T y) x ≤ Real.exp ε := by
      unfold staircasePattern; split_ifs <;> linarith
    have h2 : 1 ≤ staircasePattern (Real.exp ε) (T y) x' := by
      unfold staircasePattern; split_ifs <;> linarith
    calc c * staircasePattern (Real.exp ε) (T y) x ≤ c * Real.exp ε := by gcongr
      _ = Real.exp ε * (c * 1) := by ring
      _ ≤ _ := by gcongr
  refine ⟨hL, (refine2 hk hε Q hL).2, fun S hS => ?_⟩
  show ∑ y : Fin m, minOutProb hk Q y * bernoulliSubsetProb (bernoulliIncl hk ε Q y) S = 0
  refine Finset.sum_eq_zero fun y _ => ?_
  have hmin : minOutProb hk Q y = c := by
    obtain ⟨i₀, hi₀⟩ : ∃ i, i ∉ T y := by
      by_contra hcon
      push Not at hcon
      have : T y = Finset.univ := Finset.eq_univ_iff_forall.mpr hcon
      have h1 := hcard y
      rw [this, Finset.card_univ, Fintype.card_fin] at h1
      omega
    refine le_antisymm ((minOutProb_le hk Q y i₀).trans ?_) ?_
    · rw [hT]; simp [staircasePattern, hi₀]
    · refine Finset.le_inf' _ _ fun i _ => ?_
      rw [hT]
      have h2 : 1 ≤ staircasePattern (Real.exp ε) (T y) i := by
        unfold staircasePattern; split_ifs <;> linarith
      nlinarith
  have hincl : ∀ i, bernoulliIncl hk ε Q y i = if i ∈ T y then 1 else 0 := by
    intro i
    unfold bernoulliIncl
    rw [hmin, if_neg hc.ne', hT, mul_div_cancel_left₀ _ hc.ne', staircasePattern_eq_one_add,
      add_sub_cancel_left, mul_div_cancel_left₀ _ (by linarith)]
  have hne : S ≠ T y := fun h => hS (h ▸ hcard y)
  have h0 : bernoulliSubsetProb (bernoulliIncl hk ε Q y) S = 0 := by
    unfold bernoulliSubsetProb
    by_cases h1 : S ⊆ T y
    · obtain ⟨i, hi1, hi2⟩ := Finset.exists_of_ssubset (h1.ssubset_of_ne hne)
      rw [Finset.prod_eq_zero (i := i) (s := Sᶜ) (Finset.mem_compl.mpr hi2) (by rw [hincl, if_pos hi1, sub_self]),
        mul_zero]
    · obtain ⟨i, hi1, hi2⟩ := Finset.not_subset.mp h1
      rw [Finset.prod_eq_zero (i := i) hi1 (by rw [hincl, if_neg hi2]), zero_mul]
  rw [h0, mul_zero]

/-- A `ℚ`-linear retraction `ℝ → ℚ` that is close to the identity at finitely many points. -/
theorem exists_rat_linear {ι : Type*} [Fintype ι] (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : ℝ →ₗ[ℚ] ℚ, f 1 = 1 ∧ ∀ i, |((f (x i) : ℚ) : ℝ) - x i| < δ := by
  classical
  have hli : LinearIndepOn ℚ id ({1} : Set ℝ) := by
    rw [linearIndepOn_singleton_iff]; exact one_ne_zero
  let b := Module.Basis.extend hli
  have h1mem : (1:ℝ) ∈ hli.extend (subset_univ _) := hli.subset_extend _ (mem_singleton _)
  let i₀ : hli.extend (subset_univ ({1} : Set ℝ)) := ⟨1, h1mem⟩
  have hb1 : b i₀ = 1 := by simp [b, i₀]
  let M : ℝ := ∑ i, ∑ j ∈ (b.repr (x i)).support, |((b.repr (x i) j : ℚ) : ℝ)| + 1
  have hM : 0 < M := by positivity
  have hq : ∀ j, ∃ q : ℚ, |(q : ℝ) - b j| < δ / M := fun j => by
    obtain ⟨q, hq⟩ := exists_rat_near (b j) (div_pos hδ hM)
    exact ⟨q, by rwa [abs_sub_comm]⟩
  choose q hq using hq
  let r : hli.extend (subset_univ ({1} : Set ℝ)) → ℚ := fun j => if j = i₀ then 1 else q j
  have hr : ∀ j, |((r j : ℚ) : ℝ) - b j| ≤ δ / M := by
    intro j
    by_cases h : j = i₀
    · subst h; simp only [r, if_pos rfl, hb1]; simp; positivity
    · simp only [r, if_neg h]; exact (hq j).le
  refine ⟨b.constr ℚ r, ?_, fun i => ?_⟩
  · have := b.constr_basis ℚ r i₀
    rw [hb1] at this; rw [this]; simp [r]
  · have h1 : ((b.constr ℚ r (x i) : ℚ) : ℝ) = ∑ j ∈ (b.repr (x i)).support, ((b.repr (x i) j : ℚ) : ℝ) * (r j : ℝ) := by
      rw [Module.Basis.constr_apply, Finsupp.sum]; push_cast; simp [smul_eq_mul]
    have h2 : x i = ∑ j ∈ (b.repr (x i)).support, ((b.repr (x i) j : ℚ) : ℝ) * b j := by
      conv_lhs => rw [← b.linearCombination_repr (x i), Finsupp.linearCombination_apply, Finsupp.sum]
      exact Finset.sum_congr rfl fun j _ => by rw [Rat.smul_def]
    have h3 : ((b.constr ℚ r (x i) : ℚ) : ℝ) - x i =
        ∑ j ∈ (b.repr (x i)).support, ((b.repr (x i) j : ℚ) : ℝ) * ((r j : ℝ) - b j) := by
      rw [h1]
      calc _ = ∑ j ∈ (b.repr (x i)).support, ((b.repr (x i) j : ℚ) : ℝ) * (r j : ℝ) -
            ∑ j ∈ (b.repr (x i)).support, ((b.repr (x i) j : ℚ) : ℝ) * b j := by rw [← h2]
        _ = _ := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [h3]
    calc _ ≤ ∑ j ∈ (b.repr (x i)).support, |((b.repr (x i) j : ℚ) : ℝ) * ((r j : ℝ) - b j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ (b.repr (x i)).support, |((b.repr (x i) j : ℚ) : ℝ)| * (δ / M) :=
          Finset.sum_le_sum fun j _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hr j) (abs_nonneg _)
      _ = (∑ j ∈ (b.repr (x i)).support, |((b.repr (x i) j : ℚ) : ℝ)|) * (δ / M) := by rw [Finset.sum_mul]
      _ < M * (δ / M) := by
          refine mul_lt_mul_of_pos_right ?_ (div_pos hδ hM)
          have := Finset.single_le_sum (f := fun i => ∑ j ∈ (b.repr (x i)).support, |((b.repr (x i) j : ℚ) : ℝ)|)
            (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)
          simp only [M]; linarith
      _ = δ := by field_simp

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
