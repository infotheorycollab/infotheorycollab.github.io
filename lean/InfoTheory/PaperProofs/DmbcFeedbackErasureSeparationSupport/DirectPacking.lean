import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.DirectLaws
import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.DirectPipe

/-! Achieving a private or common rate with a deterministic side-information function. -/
open InfoTheory.Bridge Finset Filter
namespace InfoTheory.PaperProofs.Dmbc.Direct
noncomputable section
open scoped Classical

variable {N X Z Y S : Type} [Fintype N] [Fintype X] [Fintype Z] [Fintype Y] {n : ℕ}

lemma zero_pipe [Nonempty X] (μ : ProbDist N) (φ : X → Z ≃ Y) (v : N → Z)
    (s : (Fin n → N) → S) {δ : ℝ} (hδ : 0 ≤ δ) : Pipe μ φ v s 0 δ := by
  intro A M _ _ _ P z m _ hc
  have hm : Fintype.card M ≤ 1 := by exact_mod_cast (show (Fintype.card M : ℝ) ≤ 1 by
    simpa using hc)
  haveI := Fintype.card_le_one_iff_subsingleton.mp hm
  refine ⟨fun _ _ => Classical.arbitrary _, fun _ _ => Classical.arbitrary _, ?_⟩
  refine le_trans (b := avg P (fun _ => 0)) (avg_le P ?_) (by simpa using hδ)
  intro a
  simp [flag, show Classical.arbitrary M = m a from Subsingleton.elim _ _]

lemma pack_decay {R H δ : ℝ} (D : ℕ) (hD : 0 < D) (hR : R < log2 D - H)
    (hd : 0 < δ) : ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, (M : ℝ) ≤ (2 : ℝ) ^ (n * R) →
      M * ((1 / (D : ℝ)) ^ n / (2 : ℝ) ^ (-(n * H))) ≤ δ := by
  filter_upwards [grow (sub_pos.mpr hR) (1/δ)] with n hn M hm
  have he : (1 / (D : ℝ)) ^ n = (2 : ℝ) ^ (-(n * log2 D)) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), mul_comm, Real.rpow_mul
      (by norm_num : (0 : ℝ) ≤ 2), exp_log2 _ (by positivity), Real.rpow_natCast,
      one_div, inv_pow]
  rw [he]
  apply le_trans (mul_le_mul_of_nonneg_right hm (by positivity))
  rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show (n : ℝ) * R + (-(n * log2 D) - -(n * H)) = -(n * (log2 D - H - R)) by ring,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_le_comm₀ (by positivity) hd]
  simpa using hn

theorem pipe_of_likelihood [Nonempty Z] (μ : ProbDist N) (φ : X → Z ≃ Y)
    (v : N → Z) (π : ProbDist X)
    (hu : ∀ a, 0 < μ.pmf a → ∀ y, (∑ x, if φ x (v a) = y then π.pmf x else 0) =
      1 / (Fintype.card Y : ℝ))
    {H R δ : ℝ} (hR : R < log2 (Fintype.card Z) - H) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Type} (s : (Fin n → N) → S)
      (w : S → Fin n → ProbDist Z) (G : (Fin n → N) → Prop),
      avg (iidDist μ n) (fun x => flag (¬G x)) ≤ δ / 2 →
      (∀ x, G x → (∀ t, 0 < (w (s x) t).pmf (v (x t))) ∧
        (∑ t, -log2 ((w (s x) t).pmf (v (x t)))) ≤ n * H) →
      Pipe μ φ v s R δ := by
  filter_upwards [pack_decay _ Fintype.card_pos hR (half_pos hd)]
    with n hn S s w G hg hgood
  intro A M _ _ _ P z m hz hm
  have hu' (a : A) (ha : 0 < P.pmf a) (t : Fin n) := hu _ (coord_pos (hz.pos a ha) t)
  obtain ⟨e,d,he⟩ := likelihood_pack φ π P m (s ∘ z) (fun a t => v (z a t)) w hu'
    (show 0 < (2 : ℝ) ^ (-(n * H)) by positivity)
  refine ⟨e,d,he.trans ?_⟩
  have hc : Fintype.card Y = Fintype.card Z := by
    obtain ⟨x,_⟩ := avg_min π (fun _ => 0)
    exact Fintype.card_congr (φ x).symm
  rw [hc]
  refine le_trans (add_le_add (b := δ/2) ?_ (hn _ hm)) (by linarith)
  · rw [← hz (fun x => flag (¬G x))] at hg
    apply le_trans _ hg
    apply avg_le
    intro a
    by_cases h : G (z a)
    · obtain ⟨hp,ht⟩ := hgood _ h
      rw [sum_neg_distrib] at ht
      have hh := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
        (neg_le.mp ht)
      rw [product_log2 hp] at hh
      simp [Function.comp_def, flag, h, hh]
    · simp only [Function.comp_def, flag, h, not_false_eq_true, ite_true]
      split <;> norm_num

end
end InfoTheory.PaperProofs.Dmbc.Direct
