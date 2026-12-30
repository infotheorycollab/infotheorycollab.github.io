import InfoTheory.Problems.DmInterferenceChannelCapacity
import InfoTheory.Bridge.ContinuityAndShearer

/-!
# Larger-Alphabet Embedding for DM-ICs (Corollary 1, `cor:no-uniform-depth`)

Shows that duplicating inputs (via surjections `π₁ : X₁ → A₁`, `π₂ : X₂ → A₂` with sections
`ι₁, ι₂`) and adding unused outputs (via injections `j₁ : B₁ → Y₁`, `j₂ : B₂ → Y₂`) embeds
any two-user DM-IC `W : InterferenceChannel A₁ A₂ B₁ B₂` into a channel
`embedIC W π₁ π₂ j₁ j₂ : InterferenceChannel X₁ X₂ Y₁ Y₂` with:
1. `hanKobayashiKLetterRegion k (embedIC W π₁ π₂ j₁ j₂) = hanKobayashiKLetterRegion k W` for all `k`,
2. `icCapacityRegion (embedIC W π₁ π₂ j₁ j₂) = icCapacityRegion W`,
3. Existence of such maps whenever `|A₁| ≤ |X₁|`, `|A₂| ≤ |X₂|`, `|B₁| ≤ |Y₁|`, `|B₂| ≤ |Y₂|`.
-/

open Set InfoTheory InfoTheory.Bridge
open InfoTheory.Problems.DmInterferenceChannelCapacity
open scoped BigOperators

namespace InfoTheory.PaperProofs.DmInterferenceChannelBounds

private lemma probDist_ext {α : Type*} [Fintype α] {P Q : ProbDist α}
    (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q; congr 1; funext a; exact h a

private lemma dmc_ext {α β : Type*} [Fintype α] [Fintype β] {W₁ W₂ : DMC α β}
    (h : ∀ x y, W₁.trans x y = W₂.trans x y) : W₁ = W₂ := by
  cases W₁; cases W₂; congr 1; funext x y; exact h x y

/-! ### 1. Embedding a DM-IC into larger alphabets -/

section EmbedDef

variable {A₁ A₂ B₁ B₂ X₁ X₂ Y₁ Y₂ : Type*}
  [Fintype A₁] [Fintype A₂] [Fintype B₁] [Fintype B₂]
  [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]

/-- Embed a DM-IC `W` on `(A₁, A₂, B₁, B₂)` into `(X₁, X₂, Y₁, Y₂)` by duplicating inputs
    along `(π₁, π₂)` and embedding outputs along `(j₁, j₂)` (leaving symbols outside the
    range of `j₁ × j₂` unused). -/
noncomputable def embedIC (W : InterferenceChannel A₁ A₂ B₁ B₂)
    (π₁ : X₁ → A₁) (π₂ : X₂ → A₂) (j₁ : B₁ → Y₁) (j₂ : B₂ → Y₂) :
    InterferenceChannel X₁ X₂ Y₁ Y₂ where
  trans := fun x y => by
    classical
    exact ∑ b₁ : B₁, ∑ b₂ : B₂,
      if j₁ b₁ = y.1 ∧ j₂ b₂ = y.2 then W.trans (π₁ x.1, π₂ x.2) (b₁, b₂) else 0
  nonneg := fun x y => by
    classical
    exact Finset.sum_nonneg fun b₁ _ => Finset.sum_nonneg fun b₂ _ => by
      split_ifs
      · exact W.nonneg _ _
      · exact le_rfl
  sum_one := fun x => by
    classical
    rw [Fintype.sum_prod_type]
    have hswap1 :
        ∑ y₁ : Y₁, ∑ y₂ : Y₂, ∑ b₁ : B₁, ∑ b₂ : B₂,
          (if j₁ b₁ = y₁ ∧ j₂ b₂ = y₂ then W.trans (π₁ x.1, π₂ x.2) (b₁, b₂) else 0) =
        ∑ b₁ : B₁, ∑ b₂ : B₂, ∑ y₁ : Y₁, ∑ y₂ : Y₂,
          (if j₁ b₁ = y₁ ∧ j₂ b₂ = y₂ then W.trans (π₁ x.1, π₂ x.2) (b₁, b₂) else 0) := by
      trans ∑ y₁ : Y₁, ∑ b₁ : B₁, ∑ y₂ : Y₂, ∑ b₂ : B₂,
          (if j₁ b₁ = y₁ ∧ j₂ b₂ = y₂ then W.trans (π₁ x.1, π₂ x.2) (b₁, b₂) else 0)
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      trans ∑ y₁ : Y₁, ∑ b₂ : B₂, ∑ y₂ : Y₂,
          (if j₁ b₁ = y₁ ∧ j₂ b₂ = y₂ then W.trans (π₁ x.1, π₂ x.2) (b₁, b₂) else 0)
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      exact Finset.sum_comm
    rw [hswap1]
    have hinner (b₁ : B₁) (b₂ : B₂) :
        ∑ y₁ : Y₁, ∑ y₂ : Y₂,
          (if j₁ b₁ = y₁ ∧ j₂ b₂ = y₂ then W.trans (π₁ x.1, π₂ x.2) (b₁, b₂) else 0) =
        W.trans (π₁ x.1, π₂ x.2) (b₁, b₂) := by
      rw [Finset.sum_eq_single (j₁ b₁)]
      · rw [Finset.sum_eq_single (j₂ b₂)]
        · simp
        · intro y₂ _ hy₂; simp [Ne.symm hy₂]
        · simp
      · intro y₁ _ hy₁; exact Finset.sum_eq_zero fun y₂ _ => by simp [Ne.symm hy₁]
      · simp
    simp_rw [hinner]
    rw [← Fintype.sum_prod_type]
    exact W.sum_one (π₁ x.1, π₂ x.2)

lemma embedIC_trans_apply (W : InterferenceChannel A₁ A₂ B₁ B₂)
    (π₁ : X₁ → A₁) (π₂ : X₂ → A₂) {j₁ : B₁ → Y₁} {j₂ : B₂ → Y₂}
    (hj₁ : Function.Injective j₁) (hj₂ : Function.Injective j₂)
    (x : X₁ × X₂) (b₁ : B₁) (b₂ : B₂) :
    (embedIC W π₁ π₂ j₁ j₂).trans x (j₁ b₁, j₂ b₂) = W.trans (π₁ x.1, π₂ x.2) (b₁, b₂) := by
  classical
  dsimp only [embedIC]
  rw [Finset.sum_eq_single b₁]
  · rw [Finset.sum_eq_single b₂]
    · simp
    · intro b₂' _ hb₂'; simp [hj₂.eq_iff, hb₂']
    · simp
  · intro b₁' _ hb₁'; exact Finset.sum_eq_zero fun b₂' _ => by simp [hj₁.eq_iff, hb₁']
  · simp

lemma embedIC_trans_eq_zero_of_not_mem (W : InterferenceChannel A₁ A₂ B₁ B₂)
    (π₁ : X₁ → A₁) (π₂ : X₂ → A₂) (j₁ : B₁ → Y₁) (j₂ : B₂ → Y₂)
    (x : X₁ × X₂) (y : Y₁ × Y₂)
    (h : ¬ (∃ b₁, j₁ b₁ = y.1) ∨ ¬ (∃ b₂, j₂ b₂ = y.2)) :
    (embedIC W π₁ π₂ j₁ j₂).trans x y = 0 := by
  classical
  dsimp only [embedIC]
  refine Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun b₂ _ => ?_
  rcases h with h1 | h2
  · have : j₁ b₁ ≠ y.1 := fun heq => h1 ⟨b₁, heq⟩
    simp [this]
  · have : j₂ b₂ ≠ y.2 := fun heq => h2 ⟨b₂, heq⟩
    simp [this]

lemma icPower_embedIC (W : InterferenceChannel A₁ A₂ B₁ B₂)
    (π₁ : X₁ → A₁) (π₂ : X₂ → A₂) {j₁ : B₁ → Y₁} {j₂ : B₂ → Y₂}
    (hj₁ : Function.Injective j₁) (hj₂ : Function.Injective j₂) (k : ℕ) :
    icPower (embedIC W π₁ π₂ j₁ j₂) k =
      embedIC (icPower W k) (fun x i => π₁ (x i)) (fun x i => π₂ (x i))
        (fun b i => j₁ (b i)) (fun b i => j₂ (b i)) := by
  classical
  apply dmc_ext
  rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
  simp only [icPower, embedIC]
  by_cases h1 : ∀ i : Fin k, ∃ b₁ : B₁, j₁ b₁ = y₁ i
  · by_cases h2 : ∀ i : Fin k, ∃ b₂ : B₂, j₂ b₂ = y₂ i
    · choose b₁₀ hb₁₀ using h1
      choose b₂₀ hb₂₀ using h2
      have hy₁ : y₁ = fun i => j₁ (b₁₀ i) := funext fun i => (hb₁₀ i).symm
      have hy₂ : y₂ = fun i => j₂ (b₂₀ i) := funext fun i => (hb₂₀ i).symm
      subst hy₁; subst hy₂
      have hL : ∏ i : Fin k, (∑ b₁ : B₁, ∑ b₂ : B₂,
          if j₁ b₁ = j₁ (b₁₀ i) ∧ j₂ b₂ = j₂ (b₂₀ i) then W.trans (π₁ (x₁ i), π₂ (x₂ i)) (b₁, b₂) else 0) =
          ∏ i : Fin k, W.trans (π₁ (x₁ i), π₂ (x₂ i)) (b₁₀ i, b₂₀ i) :=
        Finset.prod_congr rfl fun i _ => embedIC_trans_apply W π₁ π₂ hj₁ hj₂ (x₁ i, x₂ i) (b₁₀ i) (b₂₀ i)
      rw [hL, Finset.sum_eq_single b₁₀]
      · rw [Finset.sum_eq_single b₂₀]
        · simp
        · intro b₂' _ hb₂'
          have hne : (fun i => j₂ (b₂' i)) ≠ (fun i => j₂ (b₂₀ i)) := fun heq =>
            hb₂' (funext fun i => hj₂ (congr_fun heq i))
          simp [hne]
        · simp
      · intro b₁' _ hb₁'
        refine Finset.sum_eq_zero fun b₂' _ => ?_
        have hne : (fun i => j₁ (b₁' i)) ≠ (fun i => j₁ (b₁₀ i)) := fun heq =>
          hb₁' (funext fun i => hj₁ (congr_fun heq i))
        simp [hne]
      · simp
    · push Not at h2
      obtain ⟨i₀, hi₀⟩ := h2
      have hL : ∏ i : Fin k, (∑ b₁ : B₁, ∑ b₂ : B₂,
          if j₁ b₁ = y₁ i ∧ j₂ b₂ = y₂ i then W.trans (π₁ (x₁ i), π₂ (x₂ i)) (b₁, b₂) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀)
          (embedIC_trans_eq_zero_of_not_mem W π₁ π₂ j₁ j₂ (x₁ i₀, x₂ i₀) (y₁ i₀, y₂ i₀)
            (Or.inr fun ⟨b₂, hb₂⟩ => hi₀ b₂ hb₂))
      rw [hL]
      symm
      refine Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun b₂ _ => ?_
      have hne : (fun i => j₂ (b₂ i)) ≠ y₂ := fun heq => hi₀ (b₂ i₀) (congr_fun heq i₀)
      simp [hne]
  · push Not at h1
    obtain ⟨i₀, hi₀⟩ := h1
    have hL : ∏ i : Fin k, (∑ b₁ : B₁, ∑ b₂ : B₂,
        if j₁ b₁ = y₁ i ∧ j₂ b₂ = y₂ i then W.trans (π₁ (x₁ i), π₂ (x₂ i)) (b₁, b₂) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀)
        (embedIC_trans_eq_zero_of_not_mem W π₁ π₂ j₁ j₂ (x₁ i₀, x₂ i₀) (y₁ i₀, y₂ i₀)
          (Or.inl fun ⟨b₁, hb₁⟩ => hi₀ b₁ hb₁))
    rw [hL]
    symm
    refine Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun b₂ _ => ?_
    have hne : (fun i => j₁ (b₁ i)) ≠ y₁ := fun heq => hi₀ (b₁ i₀) (congr_fun heq i₀)
    simp [hne]

/-! ### 2. Conditional mutual information invariance under sufficient statistics -/

private lemma negPLogP_mul {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    negPLogP (p * q) = q * negPLogP p + p * negPLogP q := by
  by_cases hp0 : p = 0
  · simp [hp0, negPLogP]
  · by_cases hq0 : q = 0
    · simp [hq0, negPLogP]
    · have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
      have hq_pos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
      unfold negPLogP log2
      rw [if_neg (not_le.mpr (mul_pos hp_pos hq_pos)),
        if_neg (not_le.mpr hp_pos), if_neg (not_le.mpr hq_pos),
        Real.log_mul hp_pos.ne' hq_pos.ne']
      ring

/-- If `P(a, b, c) = P_{AC}(a, c) * K(f a, c, b)` for a stochastic kernel `K` depending on `a`
    only through `f a`, then `I(f(A); B | C) = I(A; B | C)`. -/
private theorem condMutualInfo_map_fst_of_kernel {α α' β γ : Type*}
    [Fintype α] [Fintype α'] [Fintype β] [Fintype γ]
    (P : ProbDist (α × β × γ)) (f : α → α') (K : α' → γ → β → ℝ)
    (hK_nn : ∀ a' c b, 0 ≤ K a' c b) (hK_sum : ∀ a' c, ∑ b : β, K a' c b = 1)
    (hP : ∀ a b c, P.pmf (a, b, c) = (P.map (fun t => (t.1, t.2.2))).pmf (a, c) * K (f a) c b) :
    condMutualInfo (P.map (fun t => (f t.1, t.2.1, t.2.2))) = condMutualInfo P := by
  classical
  let Pf := P.map (fun t => (f t.1, t.2.1, t.2.2))
  have hBC : Pf.map (fun t => (t.2.1, t.2.2)) = P.map (fun t => (t.2.1, t.2.2)) := by
    simp only [Pf, map_comp_eq, Function.comp_def]
  have hC : Pf.map (fun t => t.2.2) = P.map (fun t => t.2.2) := by
    simp only [Pf, map_comp_eq, Function.comp_def]
  have hPf_pmf (a' : α') (b : β) (c : γ) :
      Pf.pmf (a', b, c) = (Pf.map (fun t => (t.1, t.2.2))).pmf (a', c) * K a' c b := by
    have h1 : Pf.pmf (a', b, c) = ∑ a : α, if f a = a' then P.pmf (a, b, c) else 0 := by
      simp only [Pf, ProbDist.map]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single c]
        · simp [Prod.ext_iff]
        · intro c' _ hc'; simp [Prod.ext_iff, hc']
        · simp
      · intro b' _ hb'; exact Finset.sum_eq_zero fun c' _ => by simp [Prod.ext_iff, hb']
      · simp
    have h2 : (Pf.map (fun t => (t.1, t.2.2))).pmf (a', c) =
        ∑ a : α, if f a = a' then (P.map (fun t => (t.1, t.2.2))).pmf (a, c) else 0 := by
      have hmap : Pf.map (fun t => (t.1, t.2.2)) =
          (P.map (fun t => (t.1, t.2.2))).map (fun p => (f p.1, p.2)) := by
        simp only [Pf, map_comp_eq, Function.comp_def]
      rw [hmap]
      simp only [ProbDist.map]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single c]
      · simp [Prod.ext_iff]
      · intro c' _ hc'; simp [Prod.ext_iff, hc']
      · simp
    rw [h1, h2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : f a = a'
    · rw [if_pos ha, if_pos ha, hP a b c, ha]
    · simp [ha]
  -- Compute H(A, B, C) - H(A, C) for both P and Pf!
  have hdiff_P : shannonEntropy P - shannonEntropy (P.map (fun t => (t.1, t.2.2))) =
      ∑ a : α, ∑ c : γ, (P.map (fun t => (t.1, t.2.2))).pmf (a, c) * ∑ b : β, negPLogP (K (f a) c b) := by
    unfold shannonEntropy
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have h1 : ∀ a : α, ∑ b : β, ∑ c : γ, negPLogP (P.pmf (a, b, c)) =
        ∑ c : γ, (negPLogP ((P.map (fun t => (t.1, t.2.2))).pmf (a, c)) +
          (P.map (fun t => (t.1, t.2.2))).pmf (a, c) * ∑ b : β, negPLogP (K (f a) c b)) := fun a => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hterm (b : β) : negPLogP (P.pmf (a, b, c)) =
          K (f a) c b * negPLogP ((P.map (fun t => (t.1, t.2.2))).pmf (a, c)) +
          (P.map (fun t => (t.1, t.2.2))).pmf (a, c) * negPLogP (K (f a) c b) := by
        rw [hP a b c]; exact negPLogP_mul ((P.map _).nonneg _) (hK_nn _ _ _)
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hK_sum, one_mul, ← Finset.mul_sum]
    simp_rw [h1, Finset.sum_add_distrib]
    ring
  have hdiff_Pf : shannonEntropy Pf - shannonEntropy (Pf.map (fun t => (t.1, t.2.2))) =
      ∑ a' : α', ∑ c : γ, (Pf.map (fun t => (t.1, t.2.2))).pmf (a', c) * ∑ b : β, negPLogP (K a' c b) := by
    unfold shannonEntropy
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have h1 : ∀ a' : α', ∑ b : β, ∑ c : γ, negPLogP (Pf.pmf (a', b, c)) =
        ∑ c : γ, (negPLogP ((Pf.map (fun t => (t.1, t.2.2))).pmf (a', c)) +
          (Pf.map (fun t => (t.1, t.2.2))).pmf (a', c) * ∑ b : β, negPLogP (K a' c b)) := fun a' => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hterm (b : β) : negPLogP (Pf.pmf (a', b, c)) =
          K a' c b * negPLogP ((Pf.map (fun t => (t.1, t.2.2))).pmf (a', c)) +
          (Pf.map (fun t => (t.1, t.2.2))).pmf (a', c) * negPLogP (K a' c b) := by
        rw [hPf_pmf a' b c]; exact negPLogP_mul ((Pf.map _).nonneg _) (hK_nn _ _ _)
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hK_sum, one_mul, ← Finset.mul_sum]
    simp_rw [h1, Finset.sum_add_distrib]
    ring
  have hdiff_eq : shannonEntropy Pf - shannonEntropy (Pf.map (fun t => (t.1, t.2.2))) =
      shannonEntropy P - shannonEntropy (P.map (fun t => (t.1, t.2.2))) := by
    rw [hdiff_Pf, hdiff_P]
    have hmap (a' : α') (c : γ) : (Pf.map (fun t => (t.1, t.2.2))).pmf (a', c) =
        ∑ a : α, if f a = a' then (P.map (fun t => (t.1, t.2.2))).pmf (a, c) else 0 := by
      have hm : Pf.map (fun t => (t.1, t.2.2)) =
          (P.map (fun t => (t.1, t.2.2))).map (fun p => (f p.1, p.2)) := by
        simp only [Pf, map_comp_eq, Function.comp_def]
      rw [hm]; simp only [ProbDist.map]; rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single c]
      · simp [Prod.ext_iff]
      · intro c' _ hc'; simp [Prod.ext_iff, hc']
      · simp
    simp_rw [hmap, Finset.sum_mul]
    rw [Finset.sum_comm]
    trans ∑ c : γ, ∑ a : α, (P.map (fun t => (t.1, t.2.2))).pmf (a, c) * ∑ b : β, negPLogP (K (f a) c b)
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single (f a)]
      · simp
      · intro a' _ ha'; simp [Ne.symm ha']
      · simp
    · exact Finset.sum_comm
  unfold condMutualInfo
  dsimp only [Pf] at hBC hC hdiff_eq ⊢
  rw [hBC, hC]
  linarith

/-- Invariance of `condMutualInfo` under injective maps on all three coordinates. -/
private theorem condMutualInfo_map_inj {α α' β β' γ γ' : Type*}
    [Fintype α] [Fintype α'] [Fintype β] [Fintype β'] [Fintype γ] [Fintype γ']
    (P : ProbDist (α × β × γ)) (f : α → α') (g : β → β') (h : γ → γ')
    (hf : Function.Injective f) (hg : Function.Injective g) (hh : Function.Injective h) :
    condMutualInfo (P.map (fun t => (f t.1, g t.2.1, h t.2.2))) = condMutualInfo P := by
  unfold condMutualInfo
  dsimp only
  have h1 : (P.map (fun t => (f t.1, g t.2.1, h t.2.2))).map (fun t => (t.1, t.2.2)) =
      (P.map (fun t => (t.1, t.2.2))).map (fun p => (f p.1, h p.2)) := by
    simp only [map_comp_eq, Function.comp_def]
  have h2 : (P.map (fun t => (f t.1, g t.2.1, h t.2.2))).map (fun t => (t.2.1, t.2.2)) =
      (P.map (fun t => (t.2.1, t.2.2))).map (fun p => (g p.1, h p.2)) := by
    simp only [map_comp_eq, Function.comp_def]
  have h3 : (P.map (fun t => (f t.1, g t.2.1, h t.2.2))).map (fun t => t.2.2) =
      (P.map (fun t => t.2.2)).map h := by
    simp only [map_comp_eq, Function.comp_def]
  have hfh : Function.Injective (fun p : α × γ => (f p.1, h p.2)) := fun _ _ heq =>
    Prod.ext (hf (congr_arg Prod.fst heq)) (hh (congr_arg Prod.snd heq))
  have hgh : Function.Injective (fun p : β × γ => (g p.1, h p.2)) := fun _ _ heq =>
    Prod.ext (hg (congr_arg Prod.fst heq)) (hh (congr_arg Prod.snd heq))
  have hfgh : Function.Injective (fun t : α × β × γ => (f t.1, g t.2.1, h t.2.2)) := fun _ _ heq =>
    Prod.ext (hf (congr_arg Prod.fst heq))
      (Prod.ext (hg (congr_arg (fun p => p.2.1) heq)) (hh (congr_arg (fun p => p.2.2) heq)))
  rw [h1, h2, h3,
    shannonEntropy_map_injective _ hfh,
    shannonEntropy_map_injective _ hgh,
    shannonEntropy_map_injective _ hfgh,
    shannonEntropy_map_injective _ hh]

/-! ### 3. Equality of `hanKobayashiRegion`, `hanKobayashiKLetterRegion`, and `icCapacityRegion` -/

/-- Joint distribution appearing in `hanKobayashiRegion`. -/
private def hkJoint {X₁ X₂ Y₁ Y₂ : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    (W : InterferenceChannel X₁ X₂ Y₁ Y₂)
    {kQ kU₁ kU₂ : ℕ} (Pq : ProbDist (Fin kQ))
    (P₁ : Fin kQ → ProbDist (Fin kU₁ × X₁))
    (P₂ : Fin kQ → ProbDist (Fin kU₂ × X₂)) :
    ProbDist (Fin kQ × (Fin kU₁ × X₁) × (Fin kU₂ × X₂) × (Y₁ × Y₂)) where
  pmf := fun t => Pq.pmf t.1 * (P₁ t.1).pmf t.2.1 * (P₂ t.1).pmf t.2.2.1 *
    W.trans (t.2.1.2, t.2.2.1.2) t.2.2.2
  nonneg := fun t => mul_nonneg (mul_nonneg (mul_nonneg (Pq.nonneg _)
    ((P₁ _).nonneg _)) ((P₂ _).nonneg _)) (W.nonneg _ _)
  sum_one := by
    simp_rw [Fintype.sum_prod_type]
    have hW : ∀ x₁ x₂, ∑ y₁ : Y₁, ∑ y₂ : Y₂, W.trans (x₁, x₂) (y₁, y₂) = 1 :=
      fun x₁ x₂ => by rw [← Fintype.sum_prod_type]; exact W.sum_one (x₁, x₂)
    simp_rw [← Finset.mul_sum, hW, mul_one]
    have h2 : ∀ q, ∑ u₂ : Fin kU₂, ∑ x₂ : X₂, (P₂ q).pmf (u₂, x₂) = 1 :=
      fun q => by rw [← Fintype.sum_prod_type]; exact (P₂ q).sum_one
    simp_rw [← Finset.mul_sum, h2, mul_one]
    have h1 : ∀ q, ∑ u₁ : Fin kU₁, ∑ x₁ : X₁, (P₁ q).pmf (u₁, x₁) = 1 :=
      fun q => by rw [← Fintype.sum_prod_type]; exact (P₁ q).sum_one
    simp_rw [← Finset.mul_sum, h1, mul_one, Pq.sum_one]

private lemma hkJoint_embedIC_push [Nonempty Y₁] [Nonempty Y₂]
    (W : InterferenceChannel A₁ A₂ B₁ B₂)
    (π₁ : X₁ → A₁) (π₂ : X₂ → A₂) (j₁ : B₁ → Y₁) (j₂ : B₂ → Y₂)
    {kQ kU₁ kU₂ : ℕ} (Pq : ProbDist (Fin kQ))
    (P₁' : Fin kQ → ProbDist (Fin kU₁ × X₁))
    (P₂' : Fin kQ → ProbDist (Fin kU₂ × X₂)) :
    (hkJoint (embedIC W π₁ π₂ j₁ j₂) Pq P₁' P₂').map
      (fun t => (t.1, (t.2.1.1, π₁ t.2.1.2), (t.2.2.1.1, π₂ t.2.2.1.2), t.2.2.2)) =
    (hkJoint W Pq (fun q => (P₁' q).map (fun p => (p.1, π₁ p.2)))
      (fun q => (P₂' q).map (fun p => (p.1, π₂ p.2)))).map
      (fun t => (t.1, t.2.1, t.2.2.1, (j₁ t.2.2.2.1, j₂ t.2.2.2.2))) := by
  classical
  apply probDist_ext
  rintro ⟨q, ⟨u₁, a₁⟩, ⟨u₂, a₂⟩, ⟨y₁, y₂⟩⟩
  have hL0 : ((hkJoint (embedIC W π₁ π₂ j₁ j₂) Pq P₁' P₂').map
      (fun t => (t.1, (t.2.1.1, π₁ t.2.1.2), (t.2.2.1.1, π₂ t.2.2.1.2), t.2.2.2))).pmf
      (q, (u₁, a₁), (u₂, a₂), (y₁, y₂)) =
      ∑ x : Fin kQ × (Fin kU₁ × X₁) × (Fin kU₂ × X₂) × (Y₁ × Y₂),
        if (x.1, (x.2.1.1, π₁ x.2.1.2), (x.2.2.1.1, π₂ x.2.2.1.2), x.2.2.2) =
            (q, (u₁, a₁), (u₂, a₂), (y₁, y₂)) then
          Pq.pmf x.1 * (P₁' x.1).pmf x.2.1 * (P₂' x.1).pmf x.2.2.1 *
            (embedIC W π₁ π₂ j₁ j₂).trans (x.2.1.2, x.2.2.1.2) x.2.2.2
        else 0 :=
    Finset.sum_congr rfl fun x _ => by simp only [hkJoint]; split_ifs <;> rfl
  have hR0 : ((hkJoint W Pq (fun q => (P₁' q).map (fun p => (p.1, π₁ p.2)))
      (fun q => (P₂' q).map (fun p => (p.1, π₂ p.2)))).map
      (fun t => (t.1, t.2.1, t.2.2.1, (j₁ t.2.2.2.1, j₂ t.2.2.2.2)))).pmf
      (q, (u₁, a₁), (u₂, a₂), (y₁, y₂)) =
      ∑ x : Fin kQ × (Fin kU₁ × A₁) × (Fin kU₂ × A₂) × (B₁ × B₂),
        if (x.1, x.2.1, x.2.2.1, (j₁ x.2.2.2.1, j₂ x.2.2.2.2)) =
            (q, (u₁, a₁), (u₂, a₂), (y₁, y₂)) then
          Pq.pmf x.1 * ((P₁' x.1).map (fun p => (p.1, π₁ p.2))).pmf x.2.1 *
            ((P₂' x.1).map (fun p => (p.1, π₂ p.2))).pmf x.2.2.1 *
            W.trans (x.2.1.2, x.2.2.1.2) x.2.2.2
        else 0 :=
    Finset.sum_congr rfl fun x _ => by simp only [hkJoint]; split_ifs <;> rfl
  rw [hL0, hR0]
  have hLHS :
      (∑ x : Fin kQ × (Fin kU₁ × X₁) × (Fin kU₂ × X₂) × (Y₁ × Y₂),
        if (x.1, (x.2.1.1, π₁ x.2.1.2), (x.2.2.1.1, π₂ x.2.2.1.2), x.2.2.2) =
            (q, (u₁, a₁), (u₂, a₂), (y₁, y₂)) then
          Pq.pmf x.1 * (P₁' x.1).pmf x.2.1 * (P₂' x.1).pmf x.2.2.1 *
            (embedIC W π₁ π₂ j₁ j₂).trans (x.2.1.2, x.2.2.1.2) x.2.2.2
        else 0) =
      ∑ x₁ : X₁, ∑ x₂ : X₂,
        if π₁ x₁ = a₁ ∧ π₂ x₂ = a₂ then
          Pq.pmf q * (P₁' q).pmf (u₁, x₁) * (P₂' q).pmf (u₂, x₂) *
            (embedIC W π₁ π₂ j₁ j₂).trans (x₁, x₂) (y₁, y₂)
        else 0 := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single q]
    · rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single u₁]
      · refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single u₂]
        · refine Finset.sum_congr rfl fun x₂ _ => ?_
          rw [Finset.sum_eq_single (y₁, y₂)]
          · simp [Prod.ext_iff]
          · intro y' _ hy'; simp [Prod.ext_iff, hy']
          · simp
        · intro u₂' _ hu₂'
          exact Finset.sum_eq_zero fun x₂ _ => Finset.sum_eq_zero fun y' _ => by simp [Prod.ext_iff, hu₂']
        · simp
      · intro u₁' _ hu₁'
        exact Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun p _ => by simp [Prod.ext_iff, hu₁']
      · simp
    · intro q' _ hq'; exact Finset.sum_eq_zero fun p _ => by simp [Prod.ext_iff, hq']
    · simp
  have hRHS :
      (∑ x : Fin kQ × (Fin kU₁ × A₁) × (Fin kU₂ × A₂) × (B₁ × B₂),
        if (x.1, x.2.1, x.2.2.1, (j₁ x.2.2.2.1, j₂ x.2.2.2.2)) =
            (q, (u₁, a₁), (u₂, a₂), (y₁, y₂)) then
          Pq.pmf x.1 * ((P₁' x.1).map (fun p => (p.1, π₁ p.2))).pmf x.2.1 *
            ((P₂' x.1).map (fun p => (p.1, π₂ p.2))).pmf x.2.2.1 *
            W.trans (x.2.1.2, x.2.2.1.2) x.2.2.2
        else 0) =
      Pq.pmf q *
        (∑ x₁ : X₁, if π₁ x₁ = a₁ then (P₁' q).pmf (u₁, x₁) else 0) *
        (∑ x₂ : X₂, if π₂ x₂ = a₂ then (P₂' q).pmf (u₂, x₂) else 0) *
        (∑ b₁ : B₁, ∑ b₂ : B₂, if j₁ b₁ = y₁ ∧ j₂ b₂ = y₂ then W.trans (a₁, a₂) (b₁, b₂) else 0) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single q]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single (u₁, a₁)]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single (u₂, a₂)]
        · have hp1 : ((P₁' q).map (fun p => (p.1, π₁ p.2))).pmf (u₁, a₁) =
              ∑ x₁ : X₁, if π₁ x₁ = a₁ then (P₁' q).pmf (u₁, x₁) else 0 := by
            simp only [ProbDist.map]
            rw [Fintype.sum_prod_type, Finset.sum_eq_single u₁]
            · refine Finset.sum_congr rfl fun x₁ _ => by simp [Prod.ext_iff]
            · intro u₁' _ hu₁'; exact Finset.sum_eq_zero fun x₁ _ => by simp [Prod.ext_iff, hu₁']
            · simp
          have hp2 : ((P₂' q).map (fun p => (p.1, π₂ p.2))).pmf (u₂, a₂) =
              ∑ x₂ : X₂, if π₂ x₂ = a₂ then (P₂' q).pmf (u₂, x₂) else 0 := by
            simp only [ProbDist.map]
            rw [Fintype.sum_prod_type, Finset.sum_eq_single u₂]
            · refine Finset.sum_congr rfl fun x₂ _ => by simp [Prod.ext_iff]
            · intro u₂' _ hu₂'; exact Finset.sum_eq_zero fun x₂ _ => by simp [Prod.ext_iff, hu₂']
            · simp
          dsimp only
          rw [hp1, hp2, Fintype.sum_prod_type]
          conv_rhs => rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b₁ _ => ?_
          conv_rhs => rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b₂ _ => by
            by_cases hb : j₁ b₁ = y₁ ∧ j₂ b₂ = y₂ <;> simp [hb]
        · intro p _ hp; exact Finset.sum_eq_zero fun b _ => by simp [Prod.ext_iff, hp]
        · simp
      · intro p _ hp; exact Finset.sum_eq_zero fun p' _ => by simp [Prod.ext_iff, hp]
      · simp
    · intro q' _ hq'; exact Finset.sum_eq_zero fun p _ => by simp [Prod.ext_iff, hq']
    · simp
  rw [hLHS, hRHS]
  trans ∑ x₁ : X₁, ∑ x₂ : X₂,
      (Pq.pmf q * (if π₁ x₁ = a₁ then (P₁' q).pmf (u₁, x₁) else 0)) *
        (if π₂ x₂ = a₂ then (P₂' q).pmf (u₂, x₂) else 0) *
        (∑ b₁ : B₁, ∑ b₂ : B₂, if j₁ b₁ = y₁ ∧ j₂ b₂ = y₂ then W.trans (a₁, a₂) (b₁, b₂) else 0)
  · refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
    by_cases hx1 : π₁ x₁ = a₁
    · by_cases hx2 : π₂ x₂ = a₂
      · simp only [hx1, hx2, and_self, ↓reduceIte, embedIC]
      · simp [hx1, hx2]
    · simp [hx1]
  · simp_rw [← Finset.sum_mul]
    congr 1
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- General CMI invariance for receiver-1 terms (`a₁, b₁, c₁, d₁`) under `embedIC`. -/
private lemma cmi_rx1_embedIC [Nonempty Y₁] [Nonempty Y₂]
    (W : InterferenceChannel A₁ A₂ B₁ B₂)
    (π₁ : X₁ → A₁) (ι₁ : A₁ → X₁) (hπ₁ : ∀ a, π₁ (ι₁ a) = a)
    (π₂ : X₂ → A₂) {j₁ : B₁ → Y₁} {j₂ : B₂ → Y₂}
    (hj₁ : Function.Injective j₁)
    {kQ kU₁ kU₂ : ℕ} (Pq : ProbDist (Fin kQ))
    (P₁' : Fin kQ → ProbDist (Fin kU₁ × X₁))
    (P₂' : Fin kQ → ProbDist (Fin kU₂ × X₂))
    {α α' γ : Type*} [Fintype α] [Fintype α'] [Fintype γ]
    (f : α → α')
    (gA' : Fin kQ → Fin kU₁ → X₁ → Fin kU₂ → α)
    (gA : Fin kQ → Fin kU₁ → A₁ → Fin kU₂ → α')
    (gC' : Fin kQ → Fin kU₁ → X₁ → Fin kU₂ → γ)
    (gC : Fin kQ → Fin kU₁ → A₁ → Fin kU₂ → γ)
    (hcompA : ∀ q u₁ x₁ u₂, f (gA' q u₁ x₁ u₂) = gA q u₁ (π₁ x₁) u₂)
    (hcompC : ∀ q u₁ x₁ u₂, gC' q u₁ x₁ u₂ = gC q u₁ (π₁ x₁) u₂)
    (getA₁ : α' → γ → A₁) (getU₂ : α' → γ → Fin kU₂) (getQ : α' → γ → Fin kQ)
    (hdet : ∀ q u₁ x₁ u₂,
      getA₁ (f (gA' q u₁ x₁ u₂)) (gC' q u₁ x₁ u₂) = π₁ x₁ ∧
      getU₂ (f (gA' q u₁ x₁ u₂)) (gC' q u₁ x₁ u₂) = u₂ ∧
      getQ (f (gA' q u₁ x₁ u₂)) (gC' q u₁ x₁ u₂) = q) :
    let W' := embedIC W π₁ π₂ j₁ j₂
    let J' := hkJoint W' Pq P₁' P₂'
    let J := hkJoint W Pq (fun q => (P₁' q).map (fun p => (p.1, π₁ p.2)))
      (fun q => (P₂' q).map (fun p => (p.1, π₂ p.2)))
    condMutualInfo (J.map (fun t => (gA t.1 t.2.1.1 t.2.1.2 t.2.2.1.1, t.2.2.2.1, gC t.1 t.2.1.1 t.2.1.2 t.2.2.1.1))) =
      condMutualInfo (J'.map (fun t => (gA' t.1 t.2.1.1 t.2.1.2 t.2.2.1.1, t.2.2.2.1, gC' t.1 t.2.1.1 t.2.1.2 t.2.2.1.1))) := by
  classical
  dsimp only
  let W' := embedIC W π₁ π₂ j₁ j₂
  let J' := hkJoint W' Pq P₁' P₂'
  let J := hkJoint W Pq (fun q => (P₁' q).map (fun p => (p.1, π₁ p.2)))
    (fun q => (P₂' q).map (fun p => (p.1, π₂ p.2)))
  have hpush_eq := hkJoint_embedIC_push W π₁ π₂ j₁ j₂ Pq P₁' P₂'
  have h1 : condMutualInfo (J.map (fun t => (gA t.1 t.2.1.1 t.2.1.2 t.2.2.1.1, t.2.2.2.1, gC t.1 t.2.1.1 t.2.1.2 t.2.2.1.1))) =
      condMutualInfo ((J'.map (fun t => (gA' t.1 t.2.1.1 t.2.1.2 t.2.2.1.1, t.2.2.2.1, gC' t.1 t.2.1.1 t.2.1.2 t.2.2.1.1))).map
        (fun s => (f s.1, s.2.1, s.2.2))) := by
    rw [← condMutualInfo_map_inj _ id j₁ id Function.injective_id hj₁ Function.injective_id]
    congr 1
    rw [map_comp_eq, map_comp_eq]
    have hL : J.map ((fun s => (id s.1, j₁ s.2.1, id s.2.2)) ∘
        fun t => (gA t.1 t.2.1.1 t.2.1.2 t.2.2.1.1, t.2.2.2.1, gC t.1 t.2.1.1 t.2.1.2 t.2.2.1.1)) =
        (J.map (fun t => (t.1, t.2.1, t.2.2.1, (j₁ t.2.2.2.1, j₂ t.2.2.2.2)))).map
          (fun t => (gA t.1 t.2.1.1 t.2.1.2 t.2.2.1.1, t.2.2.2.1, gC t.1 t.2.1.1 t.2.1.2 t.2.2.1.1)) := by
      rw [map_comp_eq]; rfl
    rw [hL, ← hpush_eq, map_comp_eq]
    congr 1; funext t
    exact Prod.ext (hcompA t.1 t.2.1.1 t.2.1.2 t.2.2.1.1).symm
      (Prod.ext rfl (hcompC t.1 t.2.1.1 t.2.1.2 t.2.2.1.1).symm)
  rw [h1]
  let K₁ (a' : α') (c : γ) (y₁ : Y₁) : ℝ :=
    let a₁ := getA₁ a' c
    let u₂ := getU₂ a' c
    let q := getQ a' c
    let denom := ∑ x₂ : X₂, (P₂' q).pmf (u₂, x₂)
    if denom = 0 then (if y₁ = Classical.arbitrary Y₁ then 1 else 0)
    else (∑ x₂ : X₂, (P₂' q).pmf (u₂, x₂) * ∑ y₂ : Y₂, W'.trans (ι₁ a₁, x₂) (y₁, y₂)) / denom
  have hK₁_nn : ∀ a' c y₁, 0 ≤ K₁ a' c y₁ := fun a' c y₁ => by
    dsimp only [K₁]; split_ifs
    · norm_num
    · norm_num
    · exact div_nonneg (Finset.sum_nonneg fun x₂ _ => mul_nonneg ((P₂' _).nonneg _)
        (Finset.sum_nonneg fun y₂ _ => W'.nonneg _ _))
        (Finset.sum_nonneg fun x₂ _ => (P₂' _).nonneg _)
  have hK₁_sum : ∀ a' c, ∑ y₁ : Y₁, K₁ a' c y₁ = 1 := fun a' c => by
    dsimp only [K₁]; split_ifs with hd
    · simp
    · rw [← Finset.sum_div, Finset.sum_comm]
      have hsum : ∀ x₂ : X₂, ∑ y₁ : Y₁, (P₂' (getQ a' c)).pmf (getU₂ a' c, x₂) *
          ∑ y₂ : Y₂, W'.trans (ι₁ (getA₁ a' c), x₂) (y₁, y₂) =
          (P₂' (getQ a' c)).pmf (getU₂ a' c, x₂) := fun x₂ => by
        rw [← Finset.mul_sum, ← Fintype.sum_prod_type, W'.sum_one, mul_one]
      simp_rw [hsum]; exact div_self hd
  refine condMutualInfo_map_fst_of_kernel _ f K₁ hK₁_nn hK₁_sum ?_
  intro a y₁ c
  rw [map_comp_eq]
  simp only [ProbDist.map, Function.comp_def, J', hkJoint]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hL_ux1 :
      (∑ p : (Fin kU₁ × X₁) × (Fin kU₂ × X₂) × (Y₁ × Y₂),
        if (gA' q p.1.1 p.1.2 p.2.1.1, p.2.2.1, gC' q p.1.1 p.1.2 p.2.1.1) = (a, y₁, c) then
          Pq.pmf q * (P₁' q).pmf p.1 * (P₂' q).pmf p.2.1 * W'.trans (p.1.2, p.2.1.2) p.2.2
        else 0) =
      ∑ ux₁ : Fin kU₁ × X₁, ∑ p : (Fin kU₂ × X₂) × (Y₁ × Y₂),
        if (gA' q ux₁.1 ux₁.2 p.1.1, p.2.1, gC' q ux₁.1 ux₁.2 p.1.1) = (a, y₁, c) then
          Pq.pmf q * (P₁' q).pmf ux₁ * (P₂' q).pmf p.1 * W'.trans (ux₁.2, p.1.2) p.2
        else 0 := Fintype.sum_prod_type _
  have hR_ux1 :
      (∑ p : (Fin kU₁ × X₁) × (Fin kU₂ × X₂) × (Y₁ × Y₂),
        if (gA' q p.1.1 p.1.2 p.2.1.1, gC' q p.1.1 p.1.2 p.2.1.1) = (a, c) then
          Pq.pmf q * (P₁' q).pmf p.1 * (P₂' q).pmf p.2.1 * W'.trans (p.1.2, p.2.1.2) p.2.2
        else 0) =
      ∑ ux₁ : Fin kU₁ × X₁, ∑ p : (Fin kU₂ × X₂) × (Y₁ × Y₂),
        if (gA' q ux₁.1 ux₁.2 p.1.1, gC' q ux₁.1 ux₁.2 p.1.1) = (a, c) then
          Pq.pmf q * (P₁' q).pmf ux₁ * (P₂' q).pmf p.1 * W'.trans (ux₁.2, p.1.2) p.2
        else 0 := Fintype.sum_prod_type _
  rw [hL_ux1, hR_ux1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ux₁ _ => ?_
  have hL_split :
      (∑ p : (Fin kU₂ × X₂) × (Y₁ × Y₂),
        if (gA' q ux₁.1 ux₁.2 p.1.1, p.2.1, gC' q ux₁.1 ux₁.2 p.1.1) = (a, y₁, c) then
          Pq.pmf q * (P₁' q).pmf ux₁ * (P₂' q).pmf p.1 * W'.trans (ux₁.2, p.1.2) p.2
        else 0) =
      ∑ u₂ : Fin kU₂, ∑ x₂ : X₂, ∑ y : Y₁ × Y₂,
        if (gA' q ux₁.1 ux₁.2 u₂, y.1, gC' q ux₁.1 ux₁.2 u₂) = (a, y₁, c) then
          Pq.pmf q * (P₁' q).pmf ux₁ * (P₂' q).pmf (u₂, x₂) * W'.trans (ux₁.2, x₂) y
        else 0 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hR_split :
      (∑ p : (Fin kU₂ × X₂) × (Y₁ × Y₂),
        if (gA' q ux₁.1 ux₁.2 p.1.1, gC' q ux₁.1 ux₁.2 p.1.1) = (a, c) then
          Pq.pmf q * (P₁' q).pmf ux₁ * (P₂' q).pmf p.1 * W'.trans (ux₁.2, p.1.2) p.2
        else 0) =
      ∑ u₂ : Fin kU₂, ∑ x₂ : X₂, ∑ y : Y₁ × Y₂,
        if (gA' q ux₁.1 ux₁.2 u₂, gC' q ux₁.1 ux₁.2 u₂) = (a, c) then
          Pq.pmf q * (P₁' q).pmf ux₁ * (P₂' q).pmf (u₂, x₂) * W'.trans (ux₁.2, x₂) y
        else 0 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [hL_split, hR_split, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u₂ _ => ?_
  by_cases hac : gA' q ux₁.1 ux₁.2 u₂ = a ∧ gC' q ux₁.1 ux₁.2 u₂ = c
  · obtain ⟨ha, hc⟩ := hac
    have hdet' := hdet q ux₁.1 ux₁.2 u₂
    rw [ha, hc] at hdet'
    have hL : (∑ x₂ : X₂, ∑ y : Y₁ × Y₂,
        if (gA' q ux₁.1 ux₁.2 u₂, y.1, gC' q ux₁.1 ux₁.2 u₂) = (a, y₁, c) then
          Pq.pmf q * (P₁' q).pmf ux₁ * (P₂' q).pmf (u₂, x₂) * W'.trans (ux₁.2, x₂) y
        else 0) =
        ∑ x₂ : X₂, ∑ y₂ : Y₂, Pq.pmf q * (P₁' q).pmf ux₁ * (P₂' q).pmf (u₂, x₂) * W'.trans (ux₁.2, x₂) (y₁, y₂) := by
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single y₁]
      · refine Finset.sum_congr rfl fun y₂ _ => by simp [ha, hc]
      · intro y₁' _ hy₁'; exact Finset.sum_eq_zero fun y₂ _ => by simp [Prod.ext_iff, hy₁']
      · simp
    have hR : (∑ x₂ : X₂, ∑ y : Y₁ × Y₂,
        if (gA' q ux₁.1 ux₁.2 u₂, gC' q ux₁.1 ux₁.2 u₂) = (a, c) then
          Pq.pmf q * (P₁' q).pmf ux₁ * (P₂' q).pmf (u₂, x₂) * W'.trans (ux₁.2, x₂) y
        else 0) =
        Pq.pmf q * (P₁' q).pmf ux₁ * ∑ x₂ : X₂, (P₂' q).pmf (u₂, x₂) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      simp only [ha, hc, ↓reduceIte]
      rw [← Finset.mul_sum, W'.sum_one, mul_one]
    rw [hL, hR]
    dsimp only [K₁]
    rw [hdet'.1, hdet'.2.1, hdet'.2.2]
    by_cases hd : ∑ x₂ : X₂, (P₂' q).pmf (u₂, x₂) = 0
    · rw [ite_eq_left hd, hd, mul_zero, zero_mul]
      refine Finset.sum_eq_zero fun x₂ _ => Finset.sum_eq_zero fun y₂ _ => ?_
      have hx2 : (P₂' q).pmf (u₂, x₂) = 0 := le_antisymm
        ((Finset.single_le_sum (fun x₂' _ => (P₂' q).nonneg (u₂, x₂')) (Finset.mem_univ x₂)).trans hd.le)
        ((P₂' q).nonneg _)
      simp [hx2]
    · rw [ite_eq_right hd, mul_assoc, mul_div_cancel₀ _ hd, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₂ _ => ?_
      have hW' : W'.trans (ux₁.2, x₂) (y₁, y₂) = W'.trans (ι₁ (π₁ ux₁.2), x₂) (y₁, y₂) := by
        dsimp only [W', embedIC]; simp only [hπ₁]
      rw [hW']; ring
  · have hL : (∑ x₂ : X₂, ∑ y : Y₁ × Y₂,
        if (gA' q ux₁.1 ux₁.2 u₂, y.1, gC' q ux₁.1 ux₁.2 u₂) = (a, y₁, c) then
          Pq.pmf q * (P₁' q).pmf ux₁ * (P₂' q).pmf (u₂, x₂) * W'.trans (ux₁.2, x₂) y
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun x₂ _ => Finset.sum_eq_zero fun y _ => ?_
      have hne : (gA' q ux₁.1 ux₁.2 u₂, y.1, gC' q ux₁.1 ux₁.2 u₂) ≠ (a, y₁, c) := fun h =>
        hac ⟨congr_arg Prod.fst h, congr_arg (fun p => p.2.2) h⟩
      simp [hne]
    have hR : (∑ x₂ : X₂, ∑ y : Y₁ × Y₂,
        if (gA' q ux₁.1 ux₁.2 u₂, gC' q ux₁.1 ux₁.2 u₂) = (a, c) then
          Pq.pmf q * (P₁' q).pmf ux₁ * (P₂' q).pmf (u₂, x₂) * W'.trans (ux₁.2, x₂) y
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun x₂ _ => Finset.sum_eq_zero fun y _ => ?_
      have hne : (gA' q ux₁.1 ux₁.2 u₂, gC' q ux₁.1 ux₁.2 u₂) ≠ (a, c) := fun h =>
        hac ⟨congr_arg Prod.fst h, congr_arg Prod.snd h⟩
      simp [hne]
    rw [hL, hR, zero_mul]

/-- General CMI invariance for receiver-2 terms (`a₂, b₂, c₂, d₂`) under `embedIC`. -/
private lemma cmi_rx2_embedIC [Nonempty Y₁] [Nonempty Y₂]
    (W : InterferenceChannel A₁ A₂ B₁ B₂)
    (π₁ : X₁ → A₁) (π₂ : X₂ → A₂) (ι₂ : A₂ → X₂) (hπ₂ : ∀ a, π₂ (ι₂ a) = a)
    {j₁ : B₁ → Y₁} {j₂ : B₂ → Y₂} (hj₂ : Function.Injective j₂)
    {kQ kU₁ kU₂ : ℕ} (Pq : ProbDist (Fin kQ))
    (P₁' : Fin kQ → ProbDist (Fin kU₁ × X₁))
    (P₂' : Fin kQ → ProbDist (Fin kU₂ × X₂))
    {α α' γ : Type*} [Fintype α] [Fintype α'] [Fintype γ]
    (f : α → α')
    (gA' : Fin kQ → Fin kU₁ → Fin kU₂ → X₂ → α)
    (gA : Fin kQ → Fin kU₁ → Fin kU₂ → A₂ → α')
    (gC' : Fin kQ → Fin kU₁ → Fin kU₂ → X₂ → γ)
    (gC : Fin kQ → Fin kU₁ → Fin kU₂ → A₂ → γ)
    (hcompA : ∀ q u₁ u₂ x₂, f (gA' q u₁ u₂ x₂) = gA q u₁ u₂ (π₂ x₂))
    (hcompC : ∀ q u₁ u₂ x₂, gC' q u₁ u₂ x₂ = gC q u₁ u₂ (π₂ x₂))
    (getA₂ : α' → γ → A₂) (getU₁ : α' → γ → Fin kU₁) (getQ : α' → γ → Fin kQ)
    (hdet : ∀ q u₁ u₂ x₂,
      getA₂ (f (gA' q u₁ u₂ x₂)) (gC' q u₁ u₂ x₂) = π₂ x₂ ∧
      getU₁ (f (gA' q u₁ u₂ x₂)) (gC' q u₁ u₂ x₂) = u₁ ∧
      getQ (f (gA' q u₁ u₂ x₂)) (gC' q u₁ u₂ x₂) = q) :
    let W' := embedIC W π₁ π₂ j₁ j₂
    let J' := hkJoint W' Pq P₁' P₂'
    let J := hkJoint W Pq (fun q => (P₁' q).map (fun p => (p.1, π₁ p.2)))
      (fun q => (P₂' q).map (fun p => (p.1, π₂ p.2)))
    condMutualInfo (J.map (fun t => (gA t.1 t.2.1.1 t.2.2.1.1 t.2.2.1.2, t.2.2.2.2, gC t.1 t.2.1.1 t.2.2.1.1 t.2.2.1.2))) =
      condMutualInfo (J'.map (fun t => (gA' t.1 t.2.1.1 t.2.2.1.1 t.2.2.1.2, t.2.2.2.2, gC' t.1 t.2.1.1 t.2.2.1.1 t.2.2.1.2))) := by
  classical
  dsimp only
  let W' := embedIC W π₁ π₂ j₁ j₂
  let J' := hkJoint W' Pq P₁' P₂'
  let J := hkJoint W Pq (fun q => (P₁' q).map (fun p => (p.1, π₁ p.2)))
    (fun q => (P₂' q).map (fun p => (p.1, π₂ p.2)))
  have hpush_eq := hkJoint_embedIC_push W π₁ π₂ j₁ j₂ Pq P₁' P₂'
  have h1 : condMutualInfo (J.map (fun t => (gA t.1 t.2.1.1 t.2.2.1.1 t.2.2.1.2, t.2.2.2.2, gC t.1 t.2.1.1 t.2.2.1.1 t.2.2.1.2))) =
      condMutualInfo ((J'.map (fun t => (gA' t.1 t.2.1.1 t.2.2.1.1 t.2.2.1.2, t.2.2.2.2, gC' t.1 t.2.1.1 t.2.2.1.1 t.2.2.1.2))).map
        (fun s => (f s.1, s.2.1, s.2.2))) := by
    rw [← condMutualInfo_map_inj _ id j₂ id Function.injective_id hj₂ Function.injective_id]
    congr 1
    rw [map_comp_eq, map_comp_eq]
    have hL : J.map ((fun s => (id s.1, j₂ s.2.1, id s.2.2)) ∘
        fun t => (gA t.1 t.2.1.1 t.2.2.1.1 t.2.2.1.2, t.2.2.2.2, gC t.1 t.2.1.1 t.2.2.1.1 t.2.2.1.2)) =
        (J.map (fun t => (t.1, t.2.1, t.2.2.1, (j₁ t.2.2.2.1, j₂ t.2.2.2.2)))).map
          (fun t => (gA t.1 t.2.1.1 t.2.2.1.1 t.2.2.1.2, t.2.2.2.2, gC t.1 t.2.1.1 t.2.2.1.1 t.2.2.1.2)) := by
      rw [map_comp_eq]; rfl
    rw [hL, ← hpush_eq, map_comp_eq]
    congr 1; funext t
    exact Prod.ext (hcompA t.1 t.2.1.1 t.2.2.1.1 t.2.2.1.2).symm
      (Prod.ext rfl (hcompC t.1 t.2.1.1 t.2.2.1.1 t.2.2.1.2).symm)
  rw [h1]
  let K₂ (a' : α') (c : γ) (y₂ : Y₂) : ℝ :=
    let a₂ := getA₂ a' c
    let u₁ := getU₁ a' c
    let q := getQ a' c
    let denom := ∑ x₁ : X₁, (P₁' q).pmf (u₁, x₁)
    if denom = 0 then (if y₂ = Classical.arbitrary Y₂ then 1 else 0)
    else (∑ x₁ : X₁, (P₁' q).pmf (u₁, x₁) * ∑ y₁ : Y₁, W'.trans (x₁, ι₂ a₂) (y₁, y₂)) / denom
  have hK₂_nn : ∀ a' c y₂, 0 ≤ K₂ a' c y₂ := fun a' c y₂ => by
    dsimp only [K₂]; split_ifs
    · norm_num
    · norm_num
    · exact div_nonneg (Finset.sum_nonneg fun x₁ _ => mul_nonneg ((P₁' _).nonneg _)
        (Finset.sum_nonneg fun y₁ _ => W'.nonneg _ _))
        (Finset.sum_nonneg fun x₁ _ => (P₁' _).nonneg _)
  have hK₂_sum : ∀ a' c, ∑ y₂ : Y₂, K₂ a' c y₂ = 1 := fun a' c => by
    dsimp only [K₂]; split_ifs with hd
    · simp
    · rw [← Finset.sum_div, Finset.sum_comm]
      have hsum : ∀ x₁ : X₁, ∑ y₂ : Y₂, (P₁' (getQ a' c)).pmf (getU₁ a' c, x₁) *
          ∑ y₁ : Y₁, W'.trans (x₁, ι₂ (getA₂ a' c)) (y₁, y₂) =
          (P₁' (getQ a' c)).pmf (getU₁ a' c, x₁) := fun x₁ => by
        rw [← Finset.mul_sum, Finset.sum_comm, ← Fintype.sum_prod_type, W'.sum_one, mul_one]
      simp_rw [hsum]; exact div_self hd
  refine condMutualInfo_map_fst_of_kernel _ f K₂ hK₂_nn hK₂_sum ?_
  intro a y₂ c
  rw [map_comp_eq]
  simp only [ProbDist.map, Function.comp_def, J', hkJoint]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hL_u1 :
      (∑ p : (Fin kU₁ × X₁) × (Fin kU₂ × X₂) × (Y₁ × Y₂),
        if (gA' q p.1.1 p.2.1.1 p.2.1.2, p.2.2.2, gC' q p.1.1 p.2.1.1 p.2.1.2) = (a, y₂, c) then
          Pq.pmf q * (P₁' q).pmf p.1 * (P₂' q).pmf p.2.1 * W'.trans (p.1.2, p.2.1.2) p.2.2
        else 0) =
      ∑ u₁ : Fin kU₁, ∑ x₁ : X₁, ∑ p : (Fin kU₂ × X₂) × (Y₁ × Y₂),
        if (gA' q u₁ p.1.1 p.1.2, p.2.2, gC' q u₁ p.1.1 p.1.2) = (a, y₂, c) then
          Pq.pmf q * (P₁' q).pmf (u₁, x₁) * (P₂' q).pmf p.1 * W'.trans (x₁, p.1.2) p.2
        else 0 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hR_u1 :
      (∑ p : (Fin kU₁ × X₁) × (Fin kU₂ × X₂) × (Y₁ × Y₂),
        if (gA' q p.1.1 p.2.1.1 p.2.1.2, gC' q p.1.1 p.2.1.1 p.2.1.2) = (a, c) then
          Pq.pmf q * (P₁' q).pmf p.1 * (P₂' q).pmf p.2.1 * W'.trans (p.1.2, p.2.1.2) p.2.2
        else 0) =
      ∑ u₁ : Fin kU₁, ∑ x₁ : X₁, ∑ p : (Fin kU₂ × X₂) × (Y₁ × Y₂),
        if (gA' q u₁ p.1.1 p.1.2, gC' q u₁ p.1.1 p.1.2) = (a, c) then
          Pq.pmf q * (P₁' q).pmf (u₁, x₁) * (P₂' q).pmf p.1 * W'.trans (x₁, p.1.2) p.2
        else 0 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [hL_u1, hR_u1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u₁ _ => ?_
  have hswapL :
      (∑ x₁ : X₁, ∑ p : (Fin kU₂ × X₂) × (Y₁ × Y₂),
        if (gA' q u₁ p.1.1 p.1.2, p.2.2, gC' q u₁ p.1.1 p.1.2) = (a, y₂, c) then
          Pq.pmf q * (P₁' q).pmf (u₁, x₁) * (P₂' q).pmf p.1 * W'.trans (x₁, p.1.2) p.2
        else 0) =
      ∑ ux₂ : Fin kU₂ × X₂, ∑ x₁ : X₁, ∑ y : Y₁ × Y₂,
        if (gA' q u₁ ux₂.1 ux₂.2, y.2, gC' q u₁ ux₂.1 ux₂.2) = (a, y₂, c) then
          Pq.pmf q * (P₁' q).pmf (u₁, x₁) * (P₂' q).pmf ux₂ * W'.trans (x₁, ux₂.2) y
        else 0 := by
    trans ∑ x₁ : X₁, ∑ ux₂ : Fin kU₂ × X₂, ∑ y : Y₁ × Y₂,
        if (gA' q u₁ ux₂.1 ux₂.2, y.2, gC' q u₁ ux₂.1 ux₂.2) = (a, y₂, c) then
          Pq.pmf q * (P₁' q).pmf (u₁, x₁) * (P₂' q).pmf ux₂ * W'.trans (x₁, ux₂.2) y
        else 0
    · exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
    · exact Finset.sum_comm
  have hswapR :
      (∑ x₁ : X₁, ∑ p : (Fin kU₂ × X₂) × (Y₁ × Y₂),
        if (gA' q u₁ p.1.1 p.1.2, gC' q u₁ p.1.1 p.1.2) = (a, c) then
          Pq.pmf q * (P₁' q).pmf (u₁, x₁) * (P₂' q).pmf p.1 * W'.trans (x₁, p.1.2) p.2
        else 0) =
      ∑ ux₂ : Fin kU₂ × X₂, ∑ x₁ : X₁, ∑ y : Y₁ × Y₂,
        if (gA' q u₁ ux₂.1 ux₂.2, gC' q u₁ ux₂.1 ux₂.2) = (a, c) then
          Pq.pmf q * (P₁' q).pmf (u₁, x₁) * (P₂' q).pmf ux₂ * W'.trans (x₁, ux₂.2) y
        else 0 := by
    trans ∑ x₁ : X₁, ∑ ux₂ : Fin kU₂ × X₂, ∑ y : Y₁ × Y₂,
        if (gA' q u₁ ux₂.1 ux₂.2, gC' q u₁ ux₂.1 ux₂.2) = (a, c) then
          Pq.pmf q * (P₁' q).pmf (u₁, x₁) * (P₂' q).pmf ux₂ * W'.trans (x₁, ux₂.2) y
        else 0
    · exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
    · exact Finset.sum_comm
  rw [hswapL, hswapR, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ux₂ _ => ?_
  by_cases hac : gA' q u₁ ux₂.1 ux₂.2 = a ∧ gC' q u₁ ux₂.1 ux₂.2 = c
  · obtain ⟨ha, hc⟩ := hac
    have hdet' := hdet q u₁ ux₂.1 ux₂.2
    rw [ha, hc] at hdet'
    have hL : (∑ x₁ : X₁, ∑ y : Y₁ × Y₂,
        if (gA' q u₁ ux₂.1 ux₂.2, y.2, gC' q u₁ ux₂.1 ux₂.2) = (a, y₂, c) then
          Pq.pmf q * (P₁' q).pmf (u₁, x₁) * (P₂' q).pmf ux₂ * W'.trans (x₁, ux₂.2) y
        else 0) =
        ∑ x₁ : X₁, ∑ y₁ : Y₁, Pq.pmf q * (P₁' q).pmf (u₁, x₁) * (P₂' q).pmf ux₂ * W'.trans (x₁, ux₂.2) (y₁, y₂) := by
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      rw [Finset.sum_eq_single y₂]
      · simp [ha, hc]
      · intro y₂' _ hy₂'; simp [Prod.ext_iff, hy₂']
      · simp
    have hR : (∑ x₁ : X₁, ∑ y : Y₁ × Y₂,
        if (gA' q u₁ ux₂.1 ux₂.2, gC' q u₁ ux₂.1 ux₂.2) = (a, c) then
          Pq.pmf q * (P₁' q).pmf (u₁, x₁) * (P₂' q).pmf ux₂ * W'.trans (x₁, ux₂.2) y
        else 0) =
        Pq.pmf q * (∑ x₁ : X₁, (P₁' q).pmf (u₁, x₁)) * (P₂' q).pmf ux₂ := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      simp only [ha, hc, ↓reduceIte]
      rw [← Finset.mul_sum, W'.sum_one, mul_one]
    rw [hL, hR]
    dsimp only [K₂]
    rw [hdet'.1, hdet'.2.1, hdet'.2.2]
    by_cases hd : ∑ x₁ : X₁, (P₁' q).pmf (u₁, x₁) = 0
    · rw [ite_eq_left hd, hd, mul_zero, zero_mul, zero_mul]
      refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun y₁ _ => ?_
      have hx1 : (P₁' q).pmf (u₁, x₁) = 0 := le_antisymm
        ((Finset.single_le_sum (fun x₁' _ => (P₁' q).nonneg (u₁, x₁')) (Finset.mem_univ x₁)).trans hd.le)
        ((P₁' q).nonneg _)
      simp [hx1]
    · rw [ite_eq_right hd]
      have hcancel : Pq.pmf q * (∑ x₁ : X₁, (P₁' q).pmf (u₁, x₁)) * (P₂' q).pmf ux₂ *
          ((∑ x₁ : X₁, (P₁' q).pmf (u₁, x₁) * ∑ y₁ : Y₁, W'.trans (x₁, ι₂ (π₂ ux₂.2)) (y₁, y₂)) /
            ∑ x₁ : X₁, (P₁' q).pmf (u₁, x₁)) =
          Pq.pmf q * (P₂' q).pmf ux₂ *
            ∑ x₁ : X₁, (P₁' q).pmf (u₁, x₁) * ∑ y₁ : Y₁, W'.trans (x₁, ι₂ (π₂ ux₂.2)) (y₁, y₂) := by
        field_simp [hd]
      rw [hcancel, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      have hW' : W'.trans (x₁, ux₂.2) (y₁, y₂) = W'.trans (x₁, ι₂ (π₂ ux₂.2)) (y₁, y₂) := by
        dsimp only [W', embedIC]; simp only [hπ₂]
      rw [hW']; ring
  · have hL : (∑ x₁ : X₁, ∑ y : Y₁ × Y₂,
        if (gA' q u₁ ux₂.1 ux₂.2, y.2, gC' q u₁ ux₂.1 ux₂.2) = (a, y₂, c) then
          Pq.pmf q * (P₁' q).pmf (u₁, x₁) * (P₂' q).pmf ux₂ * W'.trans (x₁, ux₂.2) y
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun y _ => ?_
      have hne : (gA' q u₁ ux₂.1 ux₂.2, y.2, gC' q u₁ ux₂.1 ux₂.2) ≠ (a, y₂, c) := fun h =>
        hac ⟨congr_arg Prod.fst h, congr_arg (fun p => p.2.2) h⟩
      simp [hne]
    have hR : (∑ x₁ : X₁, ∑ y : Y₁ × Y₂,
        if (gA' q u₁ ux₂.1 ux₂.2, gC' q u₁ ux₂.1 ux₂.2) = (a, c) then
          Pq.pmf q * (P₁' q).pmf (u₁, x₁) * (P₂' q).pmf ux₂ * W'.trans (x₁, ux₂.2) y
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun y _ => ?_
      have hne : (gA' q u₁ ux₂.1 ux₂.2, gC' q u₁ ux₂.1 ux₂.2) ≠ (a, c) := fun h =>
        hac ⟨congr_arg Prod.fst h, congr_arg Prod.snd h⟩
      simp [hne]
    rw [hL, hR, zero_mul]

theorem hanKobayashiRegion_embedIC [Nonempty Y₁] [Nonempty Y₂]
    (W : InterferenceChannel A₁ A₂ B₁ B₂)
    (π₁ : X₁ → A₁) (ι₁ : A₁ → X₁) (hπ₁ : ∀ a, π₁ (ι₁ a) = a)
    (π₂ : X₂ → A₂) (ι₂ : A₂ → X₂) (hπ₂ : ∀ a, π₂ (ι₂ a) = a)
    {j₁ : B₁ → Y₁} {j₂ : B₂ → Y₂}
    (hj₁ : Function.Injective j₁) (hj₂ : Function.Injective j₂) :
    hanKobayashiRegion (embedIC W π₁ π₂ j₁ j₂) = hanKobayashiRegion W := by
  classical
  have hι₁ : Function.Injective ι₁ := Function.LeftInverse.injective hπ₁
  have hι₂ : Function.Injective ι₂ := Function.LeftInverse.injective hπ₂
  ext r
  constructor
  · -- Direction `embedIC W → W`
    rintro ⟨hr1, hr2, kQ, kU₁, kU₂, Pq, P₁', P₂', h7⟩
    let P₁ : Fin kQ → ProbDist (Fin kU₁ × A₁) := fun q => (P₁' q).map (fun p => (p.1, π₁ p.2))
    let P₂ : Fin kQ → ProbDist (Fin kU₂ × A₂) := fun q => (P₂' q).map (fun p => (p.1, π₂ p.2))
    refine ⟨hr1, hr2, kQ, kU₁, kU₂, Pq, P₁, P₂, ?_⟩
    have ha1 := cmi_rx1_embedIC W π₁ ι₁ hπ₁ π₂ (j₂ := j₂) hj₁ Pq P₁' P₂'
      π₁ (fun _ _ x₁ _ => x₁) (fun _ _ a₁ _ => a₁)
      (fun q _ _ u₂ => (u₂, q)) (fun q _ _ u₂ => (u₂, q))
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun a₁ _ => a₁) (fun _ uq => uq.1) (fun _ uq => uq.2) (fun _ _ _ _ => ⟨rfl, rfl, rfl⟩)
    have ha2 := cmi_rx2_embedIC W π₁ π₂ ι₂ hπ₂ (j₁ := j₁) hj₂ Pq P₁' P₂'
      π₂ (fun _ _ _ x₂ => x₂) (fun _ _ _ a₂ => a₂)
      (fun q u₁ _ _ => (u₁, q)) (fun q u₁ _ _ => (u₁, q))
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun a₂ _ => a₂) (fun _ uq => uq.1) (fun _ uq => uq.2) (fun _ _ _ _ => ⟨rfl, rfl, rfl⟩)
    have hb1 := cmi_rx1_embedIC W π₁ ι₁ hπ₁ π₂ (j₂ := j₂) hj₁ Pq P₁' P₂'
      (fun p : X₁ × Fin kU₂ => (π₁ p.1, p.2))
      (fun _ _ x₁ u₂ => (x₁, u₂)) (fun _ _ a₁ u₂ => (a₁, u₂))
      (fun q _ _ _ => q) (fun q _ _ _ => q)
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun au _ => au.1) (fun au _ => au.2) (fun _ q => q) (fun _ _ _ _ => ⟨rfl, rfl, rfl⟩)
    have hb2 := cmi_rx2_embedIC W π₁ π₂ ι₂ hπ₂ (j₁ := j₁) hj₂ Pq P₁' P₂'
      (fun p : X₂ × Fin kU₁ => (π₂ p.1, p.2))
      (fun _ u₁ _ x₂ => (x₂, u₁)) (fun _ u₁ _ a₂ => (a₂, u₁))
      (fun q _ _ _ => q) (fun q _ _ _ => q)
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun au _ => au.1) (fun au _ => au.2) (fun _ q => q) (fun _ _ _ _ => ⟨rfl, rfl, rfl⟩)
    have hc1 := cmi_rx1_embedIC W π₁ ι₁ hπ₁ π₂ (j₂ := j₂) hj₁ Pq P₁' P₂'
      π₁ (fun _ _ x₁ _ => x₁) (fun _ _ a₁ _ => a₁)
      (fun q u₁ _ u₂ => (u₁, u₂, q)) (fun q u₁ _ u₂ => (u₁, u₂, q))
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun a₁ _ => a₁) (fun _ uuq => uuq.2.1) (fun _ uuq => uuq.2.2) (fun _ _ _ _ => ⟨rfl, rfl, rfl⟩)
    have hc2 := cmi_rx2_embedIC W π₁ π₂ ι₂ hπ₂ (j₁ := j₁) hj₂ Pq P₁' P₂'
      π₂ (fun _ _ _ x₂ => x₂) (fun _ _ _ a₂ => a₂)
      (fun q u₁ u₂ _ => (u₁, u₂, q)) (fun q u₁ u₂ _ => (u₁, u₂, q))
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun a₂ _ => a₂) (fun _ uuq => uuq.1) (fun _ uuq => uuq.2.2) (fun _ _ _ _ => ⟨rfl, rfl, rfl⟩)
    have hd1 := cmi_rx1_embedIC W π₁ ι₁ hπ₁ π₂ (j₂ := j₂) hj₁ Pq P₁' P₂'
      (fun p : X₁ × Fin kU₂ => (π₁ p.1, p.2))
      (fun _ _ x₁ u₂ => (x₁, u₂)) (fun _ _ a₁ u₂ => (a₁, u₂))
      (fun q u₁ _ _ => (u₁, q)) (fun q u₁ _ _ => (u₁, q))
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun au _ => au.1) (fun au _ => au.2) (fun _ uq => uq.2) (fun _ _ _ _ => ⟨rfl, rfl, rfl⟩)
    have hd2 := cmi_rx2_embedIC W π₁ π₂ ι₂ hπ₂ (j₁ := j₁) hj₂ Pq P₁' P₂'
      (fun p : X₂ × Fin kU₁ => (π₂ p.1, p.2))
      (fun _ u₁ _ x₂ => (x₂, u₁)) (fun _ u₁ _ a₂ => (a₂, u₁))
      (fun q _ u₂ _ => (u₂, q)) (fun q _ u₂ _ => (u₂, q))
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun au _ => au.1) (fun au _ => au.2) (fun _ uq => uq.2) (fun _ _ _ _ => ⟨rfl, rfl, rfl⟩)
    dsimp only [hkJoint] at ha1 ha2 hb1 hb2 hc1 hc2 hd1 hd2 h7 ⊢
    rw [ha1, ha2, hb1, hb2, hc1, hc2, hd1, hd2]
    exact h7
  · -- Direction `W → embedIC W`
    rintro ⟨hr1, hr2, kQ, kU₁, kU₂, Pq, P₁, P₂, h7⟩
    let P₁' : Fin kQ → ProbDist (Fin kU₁ × X₁) := fun q => (P₁ q).map (fun p => (p.1, ι₁ p.2))
    let P₂' : Fin kQ → ProbDist (Fin kU₂ × X₂) := fun q => (P₂ q).map (fun p => (p.1, ι₂ p.2))
    refine ⟨hr1, hr2, kQ, kU₁, kU₂, Pq, P₁', P₂', ?_⟩
    let J := hkJoint W Pq P₁ P₂
    let J' := hkJoint (embedIC W π₁ π₂ j₁ j₂) Pq P₁' P₂'
    have hJ'_eq : J' = J.map (fun t => (t.1, (t.2.1.1, ι₁ t.2.1.2), (t.2.2.1.1, ι₂ t.2.2.1.2),
        (j₁ t.2.2.2.1, j₂ t.2.2.2.2))) := by
      apply probDist_ext
      rintro ⟨q, ⟨u₁, x₁⟩, ⟨u₂, x₂⟩, ⟨y₁, y₂⟩⟩
      simp only [ProbDist.map, J', J, hkJoint, P₁', P₂']
      symm
      rw [Fintype.sum_prod_type, Finset.sum_eq_single q]
      · rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single u₁]
        · by_cases hx1 : ∃ a₁, ι₁ a₁ = x₁
          · obtain ⟨a₁, rfl⟩ := hx1
            by_cases hx2 : ∃ a₂, ι₂ a₂ = x₂
            · obtain ⟨a₂, rfl⟩ := hx2
              rw [Finset.sum_eq_single a₁]
              · rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single u₂]
                · rw [Finset.sum_eq_single a₂]
                  · have hp1 : (∑ p : Fin kU₁ × A₁, if (p.1, ι₁ p.2) = (u₁, ι₁ a₁) then (P₁ q).pmf p else 0) =
                        (P₁ q).pmf (u₁, a₁) := by
                      rw [Finset.sum_eq_single (u₁, a₁)]
                      · simp
                      · intro p _ hp; simp [Prod.ext_iff, hι₁.eq_iff]; intro h1 h2; exact (hp (Prod.ext h1 h2)).elim
                      · simp
                    have hp2 : (∑ p : Fin kU₂ × A₂, if (p.1, ι₂ p.2) = (u₂, ι₂ a₂) then (P₂ q).pmf p else 0) =
                        (P₂ q).pmf (u₂, a₂) := by
                      rw [Finset.sum_eq_single (u₂, a₂)]
                      · simp
                      · intro p _ hp; simp [Prod.ext_iff, hι₂.eq_iff]; intro h1 h2; exact (hp (Prod.ext h1 h2)).elim
                      · simp
                    rw [hp1, hp2, Fintype.sum_prod_type]
                    dsimp only [embedIC]
                    simp only [hπ₁, hπ₂]
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun b₁ _ => ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun b₂ _ => by
                      by_cases hb : j₁ b₁ = y₁ ∧ j₂ b₂ = y₂
                      · simp [hb, Prod.ext_iff]
                      · simp [hb, Prod.ext_iff]
                  · intro a₂' _ ha₂'; exact Finset.sum_eq_zero fun b _ => by simp [Prod.ext_iff, hι₂.eq_iff, ha₂']
                  · simp
                · intro u₂' _ hu₂'; exact Finset.sum_eq_zero fun a₂' _ => Finset.sum_eq_zero fun b _ => by simp [Prod.ext_iff, hu₂']
                · simp
              · intro a₁' _ ha₁'; exact Finset.sum_eq_zero fun p _ => by simp [Prod.ext_iff, hι₁.eq_iff, ha₁']
              · simp
            · have hp2 : (∑ p : Fin kU₂ × A₂, if (p.1, ι₂ p.2) = (u₂, x₂) then (P₂ q).pmf p else 0) = 0 :=
                Finset.sum_eq_zero fun p _ => by
                  have : ι₂ p.2 ≠ x₂ := fun h => hx2 ⟨p.2, h⟩
                  simp [Prod.ext_iff, this]
              rw [hp2, mul_zero, zero_mul]
              refine Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun p _ => ?_
              have : ι₂ p.1.2 ≠ x₂ := fun h => hx2 ⟨p.1.2, h⟩
              simp [Prod.ext_iff, this]
          · have hp1 : (∑ p : Fin kU₁ × A₁, if (p.1, ι₁ p.2) = (u₁, x₁) then (P₁ q).pmf p else 0) = 0 :=
              Finset.sum_eq_zero fun p _ => by
                have : ι₁ p.2 ≠ x₁ := fun h => hx1 ⟨p.2, h⟩
                simp [Prod.ext_iff, this]
            rw [hp1, mul_zero, zero_mul, zero_mul]
            refine Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun p _ => ?_
            have : ι₁ a₁ ≠ x₁ := fun h => hx1 ⟨a₁, h⟩
            simp [Prod.ext_iff, this]
        · intro u₁' _ hu₁'; exact Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun p _ => by simp [Prod.ext_iff, hu₁']
        · simp
      · intro q' _ hq'; exact Finset.sum_eq_zero fun p _ => by simp [Prod.ext_iff, hq']
      · simp
    have hinj1 : Function.Injective (fun p : A₁ × Fin kU₂ => (ι₁ p.1, p.2)) := by
      rintro ⟨a₁, u⟩ ⟨a₁', u'⟩ h; simp only [Prod.mk.injEq] at h; exact Prod.ext (hι₁ h.1) h.2
    have hinj2 : Function.Injective (fun p : A₂ × Fin kU₁ => (ι₂ p.1, p.2)) := by
      rintro ⟨a₂, u⟩ ⟨a₂', u'⟩ h; simp only [Prod.mk.injEq] at h; exact Prod.ext (hι₂ h.1) h.2
    have ha1 : condMutualInfo (J'.map (fun t => (t.2.1.2, t.2.2.2.1, (t.2.2.1.1, t.1)))) =
        condMutualInfo (J.map (fun t => (t.2.1.2, t.2.2.2.1, (t.2.2.1.1, t.1)))) := by
      rw [hJ'_eq, ← condMutualInfo_map_inj _ ι₁ j₁ id hι₁ hj₁ Function.injective_id]
      rw [map_comp_eq, map_comp_eq]; rfl
    have ha2 : condMutualInfo (J'.map (fun t => (t.2.2.1.2, t.2.2.2.2, (t.2.1.1, t.1)))) =
        condMutualInfo (J.map (fun t => (t.2.2.1.2, t.2.2.2.2, (t.2.1.1, t.1)))) := by
      rw [hJ'_eq, ← condMutualInfo_map_inj _ ι₂ j₂ id hι₂ hj₂ Function.injective_id]
      rw [map_comp_eq, map_comp_eq]; rfl
    have hb1 : condMutualInfo (J'.map (fun t => ((t.2.1.2, t.2.2.1.1), t.2.2.2.1, t.1))) =
        condMutualInfo (J.map (fun t => ((t.2.1.2, t.2.2.1.1), t.2.2.2.1, t.1))) := by
      rw [hJ'_eq, ← condMutualInfo_map_inj _ (fun p => (ι₁ p.1, p.2)) j₁ id hinj1 hj₁ Function.injective_id]
      rw [map_comp_eq, map_comp_eq]; rfl
    have hb2 : condMutualInfo (J'.map (fun t => ((t.2.2.1.2, t.2.1.1), t.2.2.2.2, t.1))) =
        condMutualInfo (J.map (fun t => ((t.2.2.1.2, t.2.1.1), t.2.2.2.2, t.1))) := by
      rw [hJ'_eq, ← condMutualInfo_map_inj _ (fun p => (ι₂ p.1, p.2)) j₂ id hinj2 hj₂ Function.injective_id]
      rw [map_comp_eq, map_comp_eq]; rfl
    have hc1 : condMutualInfo (J'.map (fun t => (t.2.1.2, t.2.2.2.1, (t.2.1.1, t.2.2.1.1, t.1)))) =
        condMutualInfo (J.map (fun t => (t.2.1.2, t.2.2.2.1, (t.2.1.1, t.2.2.1.1, t.1)))) := by
      rw [hJ'_eq, ← condMutualInfo_map_inj _ ι₁ j₁ id hι₁ hj₁ Function.injective_id]
      rw [map_comp_eq, map_comp_eq]; rfl
    have hc2 : condMutualInfo (J'.map (fun t => (t.2.2.1.2, t.2.2.2.2, (t.2.1.1, t.2.2.1.1, t.1)))) =
        condMutualInfo (J.map (fun t => (t.2.2.1.2, t.2.2.2.2, (t.2.1.1, t.2.2.1.1, t.1)))) := by
      rw [hJ'_eq, ← condMutualInfo_map_inj _ ι₂ j₂ id hι₂ hj₂ Function.injective_id]
      rw [map_comp_eq, map_comp_eq]; rfl
    have hd1 : condMutualInfo (J'.map (fun t => ((t.2.1.2, t.2.2.1.1), t.2.2.2.1, (t.2.1.1, t.1)))) =
        condMutualInfo (J.map (fun t => ((t.2.1.2, t.2.2.1.1), t.2.2.2.1, (t.2.1.1, t.1)))) := by
      rw [hJ'_eq, ← condMutualInfo_map_inj _ (fun p => (ι₁ p.1, p.2)) j₁ id hinj1 hj₁ Function.injective_id]
      rw [map_comp_eq, map_comp_eq]; rfl
    have hd2 : condMutualInfo (J'.map (fun t => ((t.2.2.1.2, t.2.1.1), t.2.2.2.2, (t.2.2.1.1, t.1)))) =
        condMutualInfo (J.map (fun t => ((t.2.2.1.2, t.2.1.1), t.2.2.2.2, (t.2.2.1.1, t.1)))) := by
      rw [hJ'_eq, ← condMutualInfo_map_inj _ (fun p => (ι₂ p.1, p.2)) j₂ id hinj2 hj₂ Function.injective_id]
      rw [map_comp_eq, map_comp_eq]; rfl
    dsimp only [J, J', hkJoint] at ha1 ha2 hb1 hb2 hc1 hc2 hd1 hd2 h7 ⊢
    rw [ha1, ha2, hb1, hb2, hc1, hc2, hd1, hd2]
    exact h7

theorem hanKobayashiKLetterRegion_embedIC [Nonempty Y₁] [Nonempty Y₂]
    (W : InterferenceChannel A₁ A₂ B₁ B₂)
    (π₁ : X₁ → A₁) (ι₁ : A₁ → X₁) (hπ₁ : ∀ a, π₁ (ι₁ a) = a)
    (π₂ : X₂ → A₂) (ι₂ : A₂ → X₂) (hπ₂ : ∀ a, π₂ (ι₂ a) = a)
    {j₁ : B₁ → Y₁} {j₂ : B₂ → Y₂}
    (hj₁ : Function.Injective j₁) (hj₂ : Function.Injective j₂) (k : ℕ) :
    hanKobayashiKLetterRegion k (embedIC W π₁ π₂ j₁ j₂) = hanKobayashiKLetterRegion k W := by
  unfold hanKobayashiKLetterRegion
  rw [icPower_embedIC W π₁ π₂ hj₁ hj₂ k]
  have hj₁k : Function.Injective (fun b : Fin k → B₁ => fun i => j₁ (b i)) := fun _ _ h =>
    funext fun i => hj₁ (congr_fun h i)
  have hj₂k : Function.Injective (fun b : Fin k → B₂ => fun i => j₂ (b i)) := fun _ _ h =>
    funext fun i => hj₂ (congr_fun h i)
  rw [hanKobayashiRegion_embedIC (icPower W k)
    (fun x i => π₁ (x i)) (fun a i => ι₁ (a i)) (fun a => funext fun i => hπ₁ (a i))
    (fun x i => π₂ (x i)) (fun a i => ι₂ (a i)) (fun a => funext fun i => hπ₂ (a i))
    hj₁k hj₂k]

theorem icCapacityRegion_embedIC [Nonempty B₁] [Nonempty B₂]
    (W : InterferenceChannel A₁ A₂ B₁ B₂)
    (π₁ : X₁ → A₁) (ι₁ : A₁ → X₁) (hπ₁ : ∀ a, π₁ (ι₁ a) = a)
    (π₂ : X₂ → A₂) (ι₂ : A₂ → X₂) (hπ₂ : ∀ a, π₂ (ι₂ a) = a)
    {j₁ : B₁ → Y₁} {j₂ : B₂ → Y₂}
    (hj₁ : Function.Injective j₁) (hj₂ : Function.Injective j₂) :
    icCapacityRegion (embedIC W π₁ π₂ j₁ j₂) = icCapacityRegion W := by
  classical
  unfold icCapacityRegion
  congr 1
  ext p
  simp only [mem_setOf_eq]
  refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun ε _ =>
    exists_congr fun N => forall₂_congr fun n _ => ?_
  set M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * p.1)))
  set M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * p.2)))
  let W' := embedIC W π₁ π₂ j₁ j₂
  -- Left inverse of j₁, j₂ on Y₁, Y₂ (with arbitrary fallback outside range).
  let r₁ : Y₁ → B₁ := fun y₁ => if h : ∃ b₁, j₁ b₁ = y₁ then Classical.choose h else Classical.arbitrary B₁
  let r₂ : Y₂ → B₂ := fun y₂ => if h : ∃ b₂, j₂ b₂ = y₂ then Classical.choose h else Classical.arbitrary B₂
  have hr₁ : ∀ b₁, r₁ (j₁ b₁) = b₁ := fun b₁ => by
    dsimp only [r₁]; rw [dite_eq_left ⟨b₁, rfl⟩]; exact hj₁ (Classical.choose_spec (⟨b₁, rfl⟩ : ∃ b, j₁ b = j₁ b₁))
  have hr₂ : ∀ b₂, r₂ (j₂ b₂) = b₂ := fun b₂ => by
    dsimp only [r₂]; rw [dite_eq_left ⟨b₂, rfl⟩]; exact hj₂ (Classical.choose_spec (⟨b₂, rfl⟩ : ∃ b, j₂ b = j₂ b₂))
  -- Helper: summing over y : Fin n → Y₁ × Y₂ against W'^n equals summing over b : Fin n → B₁ × B₂ against W^n!
  have hsum_emb (x₁ : Fin n → X₁) (x₂ : Fin n → X₂) (f : (Fin n → Y₁ × Y₂) → ℝ) :
      ∑ y : Fin n → Y₁ × Y₂, f y * (W'.power n).trans (fun i => (x₁ i, x₂ i)) y =
      ∑ b : Fin n → B₁ × B₂,
        f (fun i => (j₁ (b i).1, j₂ (b i).2)) *
          (W.power n).trans (fun i => (π₁ (x₁ i), π₂ (x₂ i))) b := by
    let emb : (Fin n → B₁ × B₂) → (Fin n → Y₁ × Y₂) := fun b i => (j₁ (b i).1, j₂ (b i).2)
    have hemb_inj : Function.Injective emb := fun b b' h => funext fun i =>
      Prod.ext (hj₁ (congr_arg Prod.fst (congr_fun h i))) (hj₂ (congr_arg Prod.snd (congr_fun h i)))
    have hsub : ∑ y : Fin n → Y₁ × Y₂, f y * (W'.power n).trans (fun i => (x₁ i, x₂ i)) y =
        ∑ y ∈ Finset.univ.image emb, f y * (W'.power n).trans (fun i => (x₁ i, x₂ i)) y := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hy
      have hex : ∃ i : Fin n, ¬ (∃ b₁, j₁ b₁ = (y i).1) ∨ ¬ (∃ b₂, j₂ b₂ = (y i).2) := by
        by_contra hall; push Not at hall
        have h1 : ∀ i, ∃ b₁, j₁ b₁ = (y i).1 := fun i => (hall i).1
        have h2 : ∀ i, ∃ b₂, j₂ b₂ = (y i).2 := fun i => (hall i).2
        choose b₁ hb₁ using h1; choose b₂ hb₂ using h2
        exact hy (fun i => (b₁ i, b₂ i)) (funext fun i => Prod.ext (hb₁ i) (hb₂ i))
      obtain ⟨i₀, hi₀⟩ := hex
      have h0 : (W'.power n).trans (fun i => (x₁ i, x₂ i)) y = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀)
          (embedIC_trans_eq_zero_of_not_mem W π₁ π₂ j₁ j₂ _ _ hi₀)
      rw [h0, mul_zero]
    rw [hsub, Finset.sum_image (fun a _ b _ h => hemb_inj h)]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    unfold DMC.power; dsimp only [emb]
    exact Finset.prod_congr rfl fun i _ => embedIC_trans_apply W π₁ π₂ hj₁ hj₂ _ _ _
  constructor
  · rintro ⟨enc₁', enc₂', dec₁', dec₂', herr'⟩
    refine ⟨fun m₁ i => π₁ (enc₁' m₁ i), fun m₂ i => π₂ (enc₂' m₂ i),
      fun b₁ => dec₁' (fun i => j₁ (b₁ i)), fun b₂ => dec₂' (fun i => j₂ (b₂ i)), ?_⟩
    convert herr' using 2
    refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => ?_
    have hL := hsum_emb (enc₁' m₁) (enc₂' m₂)
      (fun y => if dec₁' (fun i => (y i).1) ≠ m₁ ∨ dec₂' (fun i => (y i).2) ≠ m₂ then (1 : ℝ) else 0)
    trans ∑ b : Fin n → B₁ × B₂,
        (if dec₁' (fun i => j₁ (b i).1) ≠ m₁ ∨ dec₂' (fun i => j₂ (b i).2) ≠ m₂ then (1 : ℝ) else 0) *
          (W.power n).trans (fun i => (π₁ (enc₁' m₁ i), π₂ (enc₂' m₂ i))) b
    · exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    · rw [← hL]
      exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  · rintro ⟨enc₁, enc₂, dec₁, dec₂, herr⟩
    refine ⟨fun m₁ i => ι₁ (enc₁ m₁ i), fun m₂ i => ι₂ (enc₂ m₂ i),
      fun y₁ => dec₁ (fun i => r₁ (y₁ i)), fun y₂ => dec₂ (fun i => r₂ (y₂ i)), ?_⟩
    convert herr using 2
    refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => ?_
    have hL := hsum_emb (fun i => ι₁ (enc₁ m₁ i)) (fun i => ι₂ (enc₂ m₂ i))
      (fun y => if dec₁ (fun i => r₁ (y i).1) ≠ m₁ ∨ dec₂ (fun i => r₂ (y i).2) ≠ m₂ then (1 : ℝ) else 0)
    trans ∑ y : Fin n → Y₁ × Y₂,
        (if dec₁ (fun i => r₁ (y i).1) ≠ m₁ ∨ dec₂ (fun i => r₂ (y i).2) ≠ m₂ then (1 : ℝ) else 0) *
          (W'.power n).trans (fun i => (ι₁ (enc₁ m₁ i), ι₂ (enc₂ m₂ i))) y
    · exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    · rw [hL]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [hr₁, hr₂, hπ₁, hπ₂]; split_ifs <;> ring

/-! ### 4. Existence of embedding maps from cardinality inequalities -/

/-- Whenever `|A| ≤ |X|` with `A` nonempty, there exist an injection `ι : A → X` and a
    left-inverse surjection `π : X → A` (`∀ a, π (ι a) = a`). -/
theorem exists_retraction_of_card_le {A X : Type*} [Fintype A] [Fintype X] [Nonempty A]
    (hcard : Fintype.card A ≤ Fintype.card X) :
    ∃ (π : X → A) (ι : A → X), (∀ a, π (ι a) = a) ∧ Function.Injective ι := by
  classical
  let eA := Fintype.equivFin A
  let eX := Fintype.equivFin X
  let ι : A → X := fun a => eX.symm ⟨(eA a).1, lt_of_lt_of_le (eA a).2 hcard⟩
  have hι : Function.Injective ι := fun a₁ a₂ h => by
    have h1 : (⟨(eA a₁).1, lt_of_lt_of_le (eA a₁).2 hcard⟩ : Fin (Fintype.card X)) =
        ⟨(eA a₂).1, lt_of_lt_of_le (eA a₂).2 hcard⟩ := eX.symm.injective h
    exact eA.injective (Fin.ext (Fin.mk.inj h1))
  let π : X → A := fun x =>
    if h : (eX x).1 < Fintype.card A then eA.symm ⟨(eX x).1, h⟩ else Classical.arbitrary A
  refine ⟨π, ι, fun a => ?_, hι⟩
  dsimp only [π, ι]
  rw [Equiv.apply_symm_apply, dif_pos (eA a).2]
  exact eA.symm_apply_apply a

end EmbedDef

end InfoTheory.PaperProofs.DmInterferenceChannelBounds
