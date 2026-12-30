import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiShellDecoder
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiShellRound

/-! Theorem 1, Step 1. The quantile and rival arguments are supplied by
gaussQinv_cdf and multiFalsePass_sparse. Only positive dispersion requires
the independent-row Petrov bound. -/

open InfoTheory InfoTheory.Bridge Finset Real Filter
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

universe u
variable {I : Type*} [Fintype I] [DecidableEq I] {Y : Type u} [Fintype Y]

private theorem activeCount {n : ℕ} (x : Fin n → Option I) :
    ((univ.filter fun j => x j ≠ none).card : ℝ) =
      ∑ i : I, ((univ.filter fun j => x j = some i).card : ℝ) := by
  let f := fun a : Option I => if a ≠ none then (1:ℝ) else 0
  have h := sum_fiberwise' univ x f
  rw [Fintype.sum_option] at h
  have ht : (∑ i, f (x i)) = ((univ.filter fun i => x i ≠ none).card : ℝ) := by
    unfold f
    rw [← sum_filter]
    simp
  rw [ht] at h
  simpa [f] using h.symm

/-- At each key the message index ranges over all M+1 initial messages.
Keep the separate true miss and rival bounds needed for pruning. -/
theorem multiShell_reliability
    (P : Option I → ProbDist Y) (hQ : ∀ y, 0 < (P none).pmf y)
    (b : I → ℝ) (hb : ∀ i, 0 ≤ b i) {ε : ℝ} (he : 0 < ε) (he' : ε < 1)
    (hBE : 0 < ∑ i, b i * trueRowVar (P none) (P (some i)) →
      ∃ C > 0, PetrovIndependentRows.{u} C)
    (hq : ∀ {α : ℝ}, 0 < α → α < 1 → stdNormalCDF (gaussQinv α) = 1 - α)
    (hrival : ∀ {C : ℝ}, 0 < C →
      ∃ B : ℝ, ∀ (n : ℕ), 0 < n → ∀ (R : Fin n → ProbDist Y) (A : Finset (Fin n)),
      (∀ i ∉ A, R i = P none) → (∀ i ∈ A, ∃ j, R i = P j) →
      (A.card:ℝ) ≤ C * √n →
      ∀ (γ : ℝ) (M : ℕ), (M:ℝ) ≤ exp γ / (n:ℝ)^13 →
        (∑ y : Fin n → Y,
          ((∑ σ : Equiv.Perm (Fin n), ∏ i, (R (σ i)).pmf (y i)) /
            Fintype.card (Equiv.Perm (Fin n))) *
          ((∑ Z : Fin M → Equiv.Perm (Fin n),
            if ∃ k, exp γ * (iidDist (P none) n).pmf y < ∏ i, (R (Z k i)).pmf (y i)
            then (1:ℝ) else 0) / Fintype.card (Fin M → Equiv.Perm (Fin n)))) ≤ B / (n:ℝ)^13) :
    ∃ B : ℝ, ∀ᶠ n : ℕ in atTop,
      let r := √(n:ℝ) - (n:ℝ)^(3/16:ℝ)
      let m := fun i => ⌊r * b i⌋₊
      let τ := (n:ℝ)^(-(1/8:ℝ))
      let Q := P none
      let v := fun i => trueRowVar Q (P (some i))
      let μ := ∑ i, (m i:ℝ) * trueRowMean Q (P (some i))
      let W := ∑ i, (m i:ℝ) * v i
      let γ := if 0 < ∑ i, b i * v i then μ + √W * gaussQinv (1 - (ε - 2 * τ)) else μ - 1
      ∀ x : Fin n → Option I, (∀ i, (univ.filter fun j => x j = some i).card = m i) →
        multiTrueMiss Q (P ∘ x) γ ≤ ε - τ ∧
        ∀ (M : ℕ), M+1 ≤ ⌊exp γ / (n:ℝ)^13⌋₊ → ∀ j : Fin (M+1),
          (∑ X, multiBookFalsePass Q (P ∘ x) γ X j) /
            Fintype.card (Fin (M+1) → Equiv.Perm (Fin n)) ≤ B / (n:ℝ)^13 ∧
          (∑ X, multiDecoderError Q (P ∘ x) γ X j) /
            Fintype.card (Fin (M+1) → Equiv.Perm (Fin n)) ≤ ε - τ + B / (n:ℝ)^13 := by
  have hC : 0 < (∑ i, b i) + 1 := add_pos_of_nonneg_of_pos
    (sum_nonneg fun i _ => hb i) zero_lt_one
  obtain ⟨B,hB⟩ := hrival hC
  obtain ⟨L,hL⟩ := trueRow_bound (P none) P
  let v₀ := fun i : I => trueRowVar (P none) (P (some i))
  let V := ∑ i, b i * v₀ i
  have hbudget : ∀ᶠ n : ℕ in atTop, 0 < V →
      ∃ C > 0, PetrovIndependentRows.{u} C ∧ ∀ W : ℝ,
        |W - (√(n:ℝ) - (n:ℝ)^(3/16:ℝ)) * V| ≤ ∑ i, |v₀ i| →
          0 < W ∧ C * L ≤ (n:ℝ)^(-(1/8:ℝ)) * √W := by
    by_cases h : 0 < V
    · obtain ⟨C,hc,hp⟩ := hBE h
      filter_upwards [trueWord_variance_budget h (C*L) (∑ i, |v₀ i|)] with n hn
      exact fun _ => ⟨C,hc,hp,hn⟩
    · exact Eventually.of_forall fun _ hp => False.elim (h hp)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(-(1/8:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/8)).comp tendsto_natCast_atTop_atTop
  refine ⟨B, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hbudget,
    ht.eventually (gt_mem_nhds (half_pos he))] with n hn hbud htau
  intro r m τ Q v μ W γ x hx
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hr : 0 ≤ r := by
    apply sub_nonneg.mpr
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
  have hmom := trueWord_composition P x hQ
  dsimp only at hmom
  simp_rw [hx] at hmom
  have hd : (∑ j, trueRowMean Q ((P ∘ x) j)) = μ := hmom.1
  have hw : (∑ j, trueRowVar Q ((P ∘ x) j)) = W := hmom.2
  change τ < ε / 2 at htau
  have hmiss : multiTrueMiss Q (P ∘ x) γ ≤ ε - τ := by
    by_cases hv : 0 < V
    · obtain ⟨C,hc,hp,hcW⟩ := hbud hv
      have hround : |W - r * V| ≤ ∑ i, |v₀ i| := by
        have h : |objective v₀ (fun i => (m i:ℝ)) - r * objective v₀ b| ≤ ∑ i, |v₀ i| := by
          simpa only [Real.norm_eq_abs, smul_eq_mul, objective, m] using
            multiShell_floor_error v₀ b hb hr
        exact h
      obtain ⟨hwpos,hcl⟩ := hcW W hround
      have ht₀ : 0 < τ := by unfold τ; positivity
      have hqt : stdNormalCDF (gaussQinv (1 - (ε - 2 * τ))) = ε - 2 * τ := by
        rw [hq (α := 1 - (ε - 2 * τ)) (by linarith) (by linarith)]
        ring
      have h := multiTrueMiss_positive hc hp Q (P ∘ x) hQ (fun j => hL (x j))
        (by rw [hw]; exact hwpos) hqt (by rw [hw]; exact hcl)
      rw [hd, hw] at h
      unfold γ
      rw [ite_eq_left hv]
      exact h
    · have hv₀ : 0 ≤ V := sum_nonneg fun i _ => mul_nonneg (hb i) (trueRowVar_nonneg _ _)
      have hz : W = 0 := trueWord_floor_zero b v₀ hb (fun _ => trueRowVar_nonneg _ _)
        (le_antisymm (le_of_not_gt hv) hv₀) r
      unfold γ
      rw [ite_eq_right hv, ← hd, multiTrueMiss_zero Q (P ∘ x) hQ (hw.trans hz)]
      linarith
  refine ⟨hmiss, ?_⟩
  intro M hM j
  let A := univ.filter fun k => x k ≠ none
  have ha : (A.card:ℝ) ≤ ((∑ i, b i) + 1) * √n := by
    unfold A
    rw [activeCount]
    simp_rw [hx]
    refine le_trans (b := (∑ i, b i) * √n) ?_
      (mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _))
    rw [sum_mul]
    refine sum_le_sum fun i _ => (Nat.floor_le (mul_nonneg hr (hb i))).trans ?_
    rw [mul_comm (b i)]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (hb i)
  have hm : (M:ℝ) ≤ exp γ / (n:ℝ)^13 :=
    (Nat.cast_le.mpr ((Nat.le_succ M).trans hM)).trans (Nat.floor_le (by positivity))
  have hf := hB n hn (P ∘ x) A (fun i hi => by
    have h : x i = none := by simpa [A] using hi
    simp [h]) (fun i _ => ⟨x i,rfl⟩) ha γ M hm
  rw [multiBookFalsePass_mean]
  exact ⟨hf, multiDecoder_expected Q (P ∘ x) γ j hmiss hf⟩

end

open Lean in
run_cmd do
  for decl in [``activeCount, ``multiShell_reliability] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
