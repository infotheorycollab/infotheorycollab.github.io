import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiShellSoftCovering
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiShellRival

/-! Theorem 1, Step 1. The same random book, indexed by key and message,
generates both the receiver false-pass probabilities and the warden law. -/

open InfoTheory InfoTheory.Bridge Finset Real Filter

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

variable {K J M n : ℕ} {A I Y Z : Type*} [Fintype A] [Nonempty A]
  [Fintype I] [DecidableEq I] [Fintype Y] [Fintype Z]

private theorem keyMarginal (f : A → ℝ) (k : Fin K) :
    (∑ X : Fin K → A, f (X k)) / Fintype.card (Fin K → A) =
    (∑ a, f a) / Fintype.card A := by
  have hu (X : Fin K → A) : (iidDist ProbDist.uniform K).pmf X =
      1 / (Fintype.card (Fin K → A):ℝ) := by simp [iidDist, ProbDist.uniform]
  have h := iidDist_sum_coord ProbDist.uniform f k
  simp_rw [hu] at h
  simpa only [ProbDist.uniform, one_div, inv_mul_eq_div, ← sum_div] using h

private theorem receiverMean (hK : 0 < K) (f : A → Fin (M+1) → ℝ) {b : ℝ}
    (hf : ∀ j, (∑ a, f a j) / Fintype.card A ≤ b) :
    (∑ X : Fin K → A, (∑ k, ∑ j, f (X k) j) / ((K:ℝ)*((M+1:ℕ):ℝ))) /
      Fintype.card (Fin K → A) ≤ b := by
  have hk : (0:ℝ) < K := by exact_mod_cast hK
  rw [← sum_div, div_right_comm, div_le_iff₀ (by positivity), sum_comm, sum_div]
  calc
    _ ≤ ∑ _ : Fin K, ∑ _ : Fin (M+1), b := by
      refine sum_le_sum fun k _ => ?_
      rw [sum_comm, sum_div]
      exact sum_le_sum fun j _ => (keyMarginal (fun a => f a j) k).trans_le (hf j)
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Flattening the key-message product is a bijection of books and
preserves each empirical law, including in the presence of duplicates. -/
private theorem wardenMean (R : Fin n → ProbDist Z) (K J : ℕ) :
    (∑ X : Fin K → Fin J → Equiv.Perm (Fin n),
      finiteTV (multiEmpirical R (Function.uncurry X)) (permutedRows R).pmf) /
      Fintype.card (Fin K → Fin J → Equiv.Perm (Fin n)) =
    (∑ X : Fin (K*J) → Equiv.Perm (Fin n),
      finiteTV (multiEmpirical R X) (permutedRows R).pmf) /
      Fintype.card (Fin (K*J) → Equiv.Perm (Fin n)) := by
  let e := (Equiv.curry (Fin K) (Fin J) (Equiv.Perm (Fin n))).symm.trans
    (finProdFinEquiv.arrowCongr (Equiv.refl _))
  rw [Fintype.card_congr e]
  congr 1
  refine Fintype.sum_equiv e _ _ fun X => ?_
  have h : multiEmpirical R (Function.uncurry X) = multiEmpirical R (e X) := by
    funext z
    unfold multiEmpirical
    rw [Fintype.card_congr (finProdFinEquiv : Fin K × Fin J ≃ Fin (K*J))]
    congr 1
    refine Fintype.sum_equiv finProdFinEquiv _ _ fun p => ?_
    have he : e X (finProdFinEquiv p) = Function.uncurry X p := by
      change Function.uncurry X (finProdFinEquiv.symm (finProdFinEquiv p)) = _
      rw [Equiv.symm_apply_apply]
    rw [he]
  rw [h]

private theorem jointChoice (f g : A → ℝ) (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a)
    {u v t : ℝ} (hu : (∑ a, f a) / Fintype.card A ≤ u)
    (hv : (∑ a, g a) / Fintype.card A ≤ v) (ht : u + v ≤ t) :
    ∃ a, f a ≤ t ∧ g a ≤ t := by
  have hc : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have h : (∑ a, (f a + g a)) ≤ ∑ _ : A, t := by
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_comm _ t,
      ← div_le_iff₀ hc, add_div]
    exact (add_le_add hu hv).trans ht
  obtain ⟨a,_,ha⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨a,(le_add_of_nonneg_right (hg a)).trans ha, (le_add_of_nonneg_left (hf a)).trans ha⟩

private theorem quarterTail {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^10 * exp (-c * (n:ℝ)^(1/4:ℝ)) ≤ 1/4 := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp tendsto_natCast_atTop_atTop
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 40 c hc).comp ht
  filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))] with n hn
  change ((n:ℝ)^(1/4:ℝ))^(40:ℝ) * exp (-c * (n:ℝ)^(1/4:ℝ)) < 1/4 at hn
  rw [← Real.rpow_mul (Nat.cast_nonneg n), show (1/4:ℝ)*40 = ((10:ℕ):ℝ) by norm_num,
    Real.rpow_natCast] at hn
  exact hn.le

private theorem jointBudget (B : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, B / (n:ℝ)^13 +
      (exp (-c * (n:ℝ)^(1/4:ℝ)) + exp (-(n:ℝ)^(3/8:ℝ)/2) / 2) ≤ 1 / (n:ℝ)^10 := by
  filter_upwards [eventually_ge_atTop 1, quarterTail hc,
    quarterTail (show (0:ℝ) < 1/2 by norm_num),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*B))] with n hn h₁ h₂ hB
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  change 2*B ≤ (n:ℝ) at hB
  have h₃ : (n:ℝ)^10 * (B / (n:ℝ)^13) ≤ 1/2 := by
    rw [show (n:ℝ)^10 * (B / (n:ℝ)^13) = B / (n:ℝ)^3 by field_simp]
    rw [div_le_iff₀ (by positivity)]
    linarith only [hB, le_self_pow₀ hn' (by decide : 3 ≠ (0:ℕ))]
  have h₄ : exp (-(n:ℝ)^(3/8:ℝ)/2) ≤ exp (-(1/2:ℝ) * (n:ℝ)^(1/4:ℝ)) := by
    apply Real.exp_le_exp.mpr
    linarith only [Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (1/4:ℝ) ≤ 3/8)]
  rw [le_div_iff₀ (by positivity)]
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left h₄
    (show 0 ≤ (n:ℝ)^10 by positivity)]

/-- Theorem 1, Step 1. The two n⁻¹⁰ budgets hold simultaneously on one
deterministic permutation book. No independent choice of the two books,
Gaussian approximation or free expectation parameter is required. -/
theorem multiShell_selection (P : Option I → ProbDist Y) (Q : Option I → ProbDist Z)
    (hp : ∀ y, 0 < (P none).pmf y) (hq : ∀ z, 0 < (Q none).pmf z)
    {C : ℝ} (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → Option I,
      let m := fun i : I => (univ.filter fun j => x j = some i).card
      let μ := ∑ i, (m i:ℝ) * trueRowMean (Q none) (Q (some i))
      (∑ i, (m i:ℝ)) ≤ C * √n → ∀ (γ : ℝ) (K M : ℕ), 0 < K →
        M+1 ≤ ⌊exp γ / (n:ℝ)^13⌋₊ →
        μ + 2 * (n:ℝ)^(3/8:ℝ) ≤ log ((K*(M+1):ℕ):ℝ) →
        ∃ X : Fin K → Fin (M+1) → Equiv.Perm (Fin n),
          (∑ k, ∑ j, multiBookFalsePass (P none) (P ∘ x) γ (X k) j) /
            ((K:ℝ)*((M+1:ℕ):ℝ)) ≤ 1 / (n:ℝ)^10 ∧
          finiteTV (multiEmpirical (Q ∘ x) (Function.uncurry X))
            (permutedRows (Q ∘ x)).pmf ≤ 1 / (n:ℝ)^10 := by
  obtain ⟨B,hB⟩ := multiFalsePass_sparse (P none) P hp hc
  obtain ⟨c,hc',hW⟩ := multiSoftCovering_sparse Q hq hc.le
  filter_upwards [eventually_ge_atTop 1, jointBudget B hc'] with n hn hbudget
  intro x m μ hw γ K M hK hM hsize
  let A := univ.filter fun j => x j ≠ none
  have ha : (A.card:ℝ) ≤ C * √n := by
    let a := fun i : Option I => if i ≠ none then (1:ℝ) else 0
    have h := sum_fiberwise' univ x a
    rw [Fintype.sum_option] at h
    have ht : (∑ j, a (x j)) = (A.card:ℝ) := by
      unfold a A
      rw [← sum_filter]
      simp
    rw [ht] at h
    exact le_trans (le_of_eq h.symm) (by simpa [a,m] using hw)
  have hm : (M:ℝ) ≤ exp γ / (n:ℝ)^13 :=
    (Nat.cast_le.mpr ((Nat.le_succ M).trans hM)).trans (Nat.floor_le (by positivity))
  have hR := hB n hn (P ∘ x) A (fun i hi => by
    have h : x i = none := by simpa [A] using hi
    simp [h]) (fun i _ => ⟨x i,rfl⟩) ha γ M hm
  let f := fun X (j : Fin (M+1)) => multiBookFalsePass (P none) (P ∘ x) γ X j
  have hf (j : Fin (M+1)) :
      (∑ X, f X j) / Fintype.card (Fin (M+1) → Equiv.Perm (Fin n)) ≤ B / (n:ℝ)^13 := by
    unfold f
    rw [multiBookFalsePass_mean]
    exact hR
  have hv := (wardenMean (Q ∘ x) K (M+1)).trans_le
    (hW n hn x hw (K*(M+1)) (Nat.mul_pos hK (Nat.succ_pos M)) hsize)
  refine jointChoice (fun X : Fin K → Fin (M+1) → Equiv.Perm (Fin n) => (∑ k, ∑ j, f (X k) j) / ((K:ℝ)*((M+1:ℕ):ℝ)))
    (fun X => finiteTV (multiEmpirical (Q ∘ x) (Function.uncurry X))
      (permutedRows (Q ∘ x)).pmf) ?_ ?_ (receiverMean hK f hf) hv hbudget
  · intro X
    refine div_nonneg (sum_nonneg fun k _ => sum_nonneg fun j _ => ?_) (by positivity)
    unfold f multiBookFalsePass
    refine sum_nonneg fun y _ => mul_nonneg (ProbDist.nonneg _ _) ?_
    split <;> norm_num
  · intro X
    unfold finiteTV
    exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

end

open Lean in
run_cmd do
  for decl in [``keyMarginal, ``receiverMean, ``wardenMean, ``jointChoice,
      ``quarterTail, ``jointBudget, ``multiShell_selection] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
