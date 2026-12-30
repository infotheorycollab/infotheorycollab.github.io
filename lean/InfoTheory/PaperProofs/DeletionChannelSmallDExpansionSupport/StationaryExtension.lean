import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.FreshRun

/-! The two boundary runs incur only constant factors. Interior run factors use the original geometric envelope with no extra multiplicative constant per run. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

variable {n : ℕ}

open Renewal
variable {v : ℂ → ℕ → ℂ} {τ : ℝ}

def normalizer (v : ℂ → ℕ → ℂ) (t : ℂ) := 2*suffix (suffix v) t 0

theorem second_suffix_real {p : RunLaw} {t : ℂ} (h : Matches v t p) (k : ℕ) :
    suffix (suffix v) t k = ((∑' j : ℕ, p.tail (j+k) : ℝ):ℂ) := by
  rw [suffix,Complex.ofReal_tsum]
  exact tsum_congr fun j => suffix_real h _

theorem normalizer_real {X : StationaryLaw} {p : RunLaw} {t : ℂ} {μ : ℝ}
    (h : Matches v t p) (hr : Residual X p μ) : normalizer v t = (2*μ:ℝ) := by
  rw [normalizer,second_suffix_real h]
  simp [(p.tail_sum hr.mean).tsum_eq]

theorem Envelope.norm_diff (h : Envelope v τ ρ) :
    DifferentiableOn ℂ (normalizer v) (region τ) :=
  (h.suffix.suffix.diff 0).const_mul 2

theorem stationary_extension (h : Envelope v τ ρ)
    (hn : ∀ t, ‖t‖ < τ → 1 ≤ ‖normalizer v t‖) (w : List Bool) :
    Extends v τ (fun X _ => X.prob w) (18*ρ^w.length) := by
  have hn' (t) (ht : t ∈ region τ) : normalizer v t ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le one_pos (hn t ht))
  have hr := rho_pos
  cases w with
  | nil =>
    refine ⟨fun _ => 1,differentiableOn_const _,fun _ _ => by simp,?_⟩
    intro t p X μ _ _; dsimp only
    rw [X.consistent.1,Complex.ofReal_one]
  | cons a w =>
    rcases split_word a w with hc|⟨k,z,hz⟩
    · have he : a::w = runPrefix a w.length := by
        rw [runPrefix,List.replicate_succ,← hc]
      refine ⟨fun t => suffix (suffix v) t w.length / normalizer v t,
        (h.suffix.suffix.diff _).div h.norm_diff hn',?_,?_⟩
      · intro t ht
        rw [norm_div]
        refine (div_le_self (norm_nonneg _) (hn t ht)).trans ?_
        refine (h.suffix.suffix.bound t ht _).trans ?_
        rw [List.length_cons,pow_succ]
        have hp := pow_nonneg hr.le w.length
        nlinarith [mul_nonneg hr.le hp]
      · intro t p X μ hm hx; dsimp only
        rw [second_suffix_real hm,normalizer_real hm hx,he,residual_constant hx,
          Complex.ofReal_div]
    · obtain ⟨f,hf,hb,he⟩ := complete_extension h (!a) z
      refine ⟨fun t => suffix v t k / normalizer v t * f t,
        ((h.suffix.diff _).div h.norm_diff hn').mul hf,?_,?_⟩
      · intro t ht
        rw [norm_mul,norm_div,hz,List.length_cons,List.length_append,List.length_replicate,
          List.length_cons]
        have hs := (div_le_self (norm_nonneg (suffix v t k)) (hn t ht)).trans
          (h.suffix.bound t ht k)
        refine (mul_le_mul hs (hb t ht) (norm_nonneg _) (by positivity)).trans ?_
        rw [pow_succ,pow_add,pow_succ]
        linarith [mul_le_mul_of_nonneg_right rho_range.1 (by positivity : 0 ≤ ρ*ρ^k*ρ^z.length)]
      · intro t p X μ hm hx; dsimp only
        have hh : a::w = runPrefix a k ++ ((!a)::z) := by
          rw [hz,runPrefix,List.replicate_succ,List.cons_append]
        rw [suffix_real hm,normalizer_real hm hx,he t p X μ hm hx,hh,hx.continuation]
        simp only [Complex.ofReal_mul,Complex.ofReal_div]

open Lean in
run_cmd do
  for nm in #[``second_suffix_real,``normalizer_real,``Envelope.norm_diff,``stationary_extension] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
end
