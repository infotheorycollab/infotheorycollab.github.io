import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.OutputEnvelope

/-! A tunable geometric envelope for the analytic probability of a renewal word. The base may be arbitrarily close to one half. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
variable {v : ℂ → ℕ → ℂ} {τ B α : ℝ}

structure SharpEnvelope (v : ℂ → ℕ → ℂ) (τ α B : ℝ) : Prop where
  coarse : Envelope v τ B
  lower : 1/2 ≤ α
  upper : α ≤ ρ
  bound : ∀ t, ‖t‖ < τ → ∀ k, ‖v t k‖ ≤ B*α^k

theorem SharpEnvelope.pos (h : SharpEnvelope v τ α B) : 0 < α := by linarith [h.lower]
theorem SharpEnvelope.lt (h : SharpEnvelope v τ α B) : α < 1 := h.upper.trans_lt rho_lt

theorem SharpEnvelope.tail (h : SharpEnvelope v τ α B) :
    SharpEnvelope (suffix v) τ α (3*B) := by
  refine ⟨h.coarse.suffix,h.lower,h.upper,?_⟩
  have hb := h.coarse.nonneg
  have hr := h.pos
  have hh (k) := (hasSum_geometric_of_lt_one hr.le h.lt).mul_left (B*α^k)
  have ht (k j : ℕ) (t : ℂ) (hz : t ∈ region τ) : ‖v t (j+k)‖ ≤ B*α^k * α^j := by
    rw [mul_assoc,← pow_add,Nat.add_comm k]
    exact h.bound t hz _
  intro t hz k
  have hs := Summable.of_nonneg_of_le (fun j => norm_nonneg (v t (j+k)))
    (fun j => ht k j t hz) (hh k).summable
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  refine (hs.tsum_le_tsum (fun j => ht k j t hz) (hh k).summable).trans ?_
  rw [(hh k).tsum_eq]
  have hw : (1-α)⁻¹ ≤ 3 := by rw [inv_eq_one_div,div_le_iff₀ (sub_pos.mpr h.lt)]; linarith [h.upper.trans rho_range.2]
  exact (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ B*α^k)).trans_eq (by ring)

theorem sharp_complete (h : SharpEnvelope v τ α α) (a : Bool) (w : List Bool) :
    Extends v τ (fun X μ => completeLaw X μ a w) (3*α^w.length) := by
  by_cases hc : w = List.replicate w.length a
  · refine ⟨fun t => suffix v t w.length,h.coarse.suffix.diff _,fun t ht =>
      (h.tail.bound t ht _).trans ?_,?_⟩
    · exact mul_le_mul_of_nonneg_right (by linarith [h.lt])
        (pow_nonneg h.pos.le _)
    intro t p X μ hm hr; dsimp only
    rw [suffix_real hm]
    exact congrArg Complex.ofReal ((congrArg (completeLaw X μ a) hc).trans
      (complete_constant hr a _)).symm
  obtain ⟨k,z,hz⟩ := (split_word a w).resolve_left hc
  have hl : z.length < w.length := by rw [hz]; simp; omega
  obtain ⟨f,hf,hb,he⟩ := sharp_complete h (!a) z
  refine ⟨fun t => v t k*f t,(h.coarse.diff _).mul hf,?_,?_⟩
  · intro t ht
    rw [norm_mul,hz,List.length_append,List.length_replicate,List.length_cons]
    refine (mul_le_mul (h.bound t ht k) (hb t ht) (norm_nonneg _) (by
      have := h.pos; positivity)).trans_eq ?_
    rw [pow_add,pow_succ]
    ring
  · intro t p X μ hm hr; dsimp only
    rw [hm k,he t p X μ hm hr,hz,hr.regeneration,Complex.ofReal_mul]
termination_by w.length

theorem sharp_stationary (h : SharpEnvelope v τ α α)
    (hn : ∀ t, ‖t‖ < τ → 1 ≤ ‖normalizer v t‖) (w : List Bool) :
    Extends v τ (fun X _ => X.prob w) (18*α^w.length) := by
  have hd : DifferentiableOn ℂ (normalizer v) (region τ) :=
    (h.coarse.suffix.suffix.diff 0).const_mul 2
  have hn' (t) (ht : t ∈ region τ) : normalizer v t ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le one_pos (hn t ht))
  have hr := h.pos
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
        (h.coarse.suffix.suffix.diff _).div hd hn',?_,?_⟩
      · intro t ht
        rw [norm_div]
        refine (div_le_self (norm_nonneg _) (hn t ht)).trans ?_
        refine (h.tail.tail.bound t ht _).trans ?_
        rw [List.length_cons,pow_succ]
        have hp := pow_nonneg hr.le w.length
        nlinarith [mul_nonneg hr.le hp]
      · intro t p X μ hm hx; dsimp only
        rw [second_suffix_real hm,normalizer_real hm hx,he,residual_constant hx,
          Complex.ofReal_div]
    · obtain ⟨f,hf,hb,he⟩ := sharp_complete h (!a) z
      refine ⟨fun t => suffix v t k / normalizer v t * f t,
        ((h.coarse.suffix.diff _).div hd hn').mul hf,?_,?_⟩
      · intro t ht
        rw [norm_mul,norm_div,hz,List.length_cons,List.length_append,List.length_replicate,
          List.length_cons]
        have hs := (div_le_self (norm_nonneg (suffix v t k)) (hn t ht)).trans
          (h.tail.bound t ht k)
        refine (mul_le_mul hs (hb t ht) (norm_nonneg _) (by positivity)).trans ?_
        rw [pow_succ,pow_add,pow_succ]
        linarith [mul_le_mul_of_nonneg_right h.lower (by positivity : 0 ≤ α*α^k*α^z.length)]
      · intro t p X μ hm hx; dsimp only
        have hh : a::w = runPrefix a k ++ ((!a)::z) := by
          rw [hz,runPrefix,List.replicate_succ,List.cons_append]
        rw [suffix_real hm,normalizer_real hm hx,he t p X μ hm hx,hh,hx.continuation]
        simp only [Complex.ofReal_mul,Complex.ofReal_div]


open Lean in
run_cmd do
  for nm in #[``SharpEnvelope.pos,``SharpEnvelope.lt,``SharpEnvelope.tail,``sharp_complete,``sharp_stationary] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
