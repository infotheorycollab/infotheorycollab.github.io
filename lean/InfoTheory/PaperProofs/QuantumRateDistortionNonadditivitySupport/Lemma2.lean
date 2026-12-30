import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.MatrixConverse

/-!
# Lemma 2, parts 1 and 2, as printed

`t` is the largest eigenvalue of `C Cᴴ` (`t = sv C j₁` with `j₁` a maximizer), the leading
singular pair of `M` is indexed by `i₁` (`λ = sv M i₁`, `√λ v = wvec M i₁`), and the second
squared singular value is `V² = sv M i₂`.  For `S = I₂ ⊗ C`,
`Re⟨S, M_⊥⟩ = Re⟨S, M⟩ - √λ Re(u† S v)` with `M_⊥ = M - √λ u v†`.
-/

noncomputable section

namespace InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity

open Matrix Real
open scoped Matrix ComplexOrder ComplexConjugate BigOperators

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **Lemma 2(1)** (weighted Cauchy bound), with `t` the top eigenvalue of `C Cᴴ`:
`√λ Re(u† S v) ≤ b/2 + (c/2)‖Sv‖² + ½(p t/(b+ct) + (λ-p)(1-t)/(b+c(1-t)))`. -/
theorem lemma2_part1 {M : Matrix (Fin 2 × X) (Fin 2 × Y) ℂ} {p : ℝ} (hp : 1 / 2 ≤ p)
    (hM : RefMarg M (qw p)) (C : Matrix X Y ℂ) (hC : frob C = 1) (i₁ : Fin 2 × X)
    (hl : p ≤ sv M i₁) (j₁ : X) (hmax : ∀ j, sv C j ≤ sv C j₁) {b c : ℝ} (hb : 0 < b)
    (hc : 0 < c) :
    (ip (lvec M i₁) (Smat (R := Fin 2) C *ᵥ wvec M i₁)).re ≤
      b / 2 + c / 2 * (nsq (Smat (R := Fin 2) C *ᵥ wvec M i₁) / sv M i₁) +
        1 / 2 * (p * sv C j₁ / (b + c * sv C j₁) +
          (sv M i₁ - p) * (1 - sv C j₁) / (b + c * (1 - sv C j₁))) := by
  have hp0 : 0 < p := by linarith
  have hl0 : 0 < sv M i₁ := by linarith
  have hC1 : ∑ j, sv C j = 1 := by rw [sum_sv]; exact hC
  have hW := weighted_cauchy (M := M) C i₁ hl0 hb hc
  have hws := weighted_phi_sum (sv C) (fun j => sv M i₁ * nsq (slice (lvec C j) (lvec M i₁))) j₁
    hb hc.le (sv_nonneg C) hC1 hmax
    (fun j => mul_nonneg hl0.le (nsq_nonneg _))
    (fun j => slice_bound hM (qw_le hp) hp0.le (lvec C j) (nsq_lvec C j) i₁)
    (by rw [← Finset.mul_sum, sum_nsq_slice, nsq_lvec, mul_one]) hl
  have e : p * sv C j₁ / (b + c * sv C j₁) +
      (sv M i₁ - p) * (1 - sv C j₁) / (b + c * (1 - sv C j₁)) =
      p * phiW b c (sv C j₁) + (sv M i₁ - p) * phiW b c (1 - sv C j₁) := by
    unfold phiW; ring
  rw [e]
  linarith

/-- **Lemma 2(2)** (remainder bound): if `c ≤ V`, then
`Re⟨S, M_⊥⟩ ≤ V√t + s f/(2c) + (c/2)(2 - ‖Sv‖² - t)`, where `s f = 1 - λ - V²`. -/
theorem lemma2_part2 {M : Matrix (Fin 2 × X) (Fin 2 × Y) ℂ} {p : ℝ}
    (hM : RefMarg M (qw p)) (C : Matrix X Y ℂ) (hC : frob C = 1) {i₁ i₂ : Fin 2 × X}
    (hT : TopData M i₁ i₂) (j₁ : X) (hmax : ∀ j, sv C j ≤ sv C j₁) {c : ℝ} (hc : 0 < c)
    (hcV : c ≤ √(sv M i₂)) :
    hsRe (Smat (R := Fin 2) C) M - (ip (lvec M i₁) (Smat (R := Fin 2) C *ᵥ wvec M i₁)).re ≤
      √(sv M i₂) * √(sv C j₁) + (1 - sv M i₁ - sv M i₂) / (2 * c) +
        c / 2 * (2 - nsq (Smat (R := Fin 2) C *ᵥ wvec M i₁) / sv M i₁ - sv C j₁) := by
  set t := sv C j₁
  have ht0 : 0 ≤ t := sv_nonneg C j₁
  have hC1 : ∑ j, sv C j = 1 := by rw [sum_sv]; exact hC
  have ht1 : t ≤ 1 := by
    rw [← hC1]; exact Finset.single_le_sum (fun j _ => sv_nonneg C j) (Finset.mem_univ j₁)
  set S := Smat (R := Fin 2) C
  rw [hsRe_decomp, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁), add_sub_cancel_left]
  have hrest : ∑ i ∈ Finset.univ.erase i₁, (ip (lvec M i) (S *ᵥ wvec M i)).re ≤
      ∑ i ∈ Finset.univ.erase i₁, √(sv M i) * √(nsq (S *ᵥ wvec M i) / sv M i) :=
    Finset.sum_le_sum fun i _ => re_term_le_beta C hmax ht0 i
  have hi₂ : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hT.ne, Finset.mem_univ _⟩
  have hct : c * √t ≤ √(sv M i₂) := by
    have : √t ≤ 1 := by rw [sqrt_le_one]; exact ht1
    nlinarith [sqrt_nonneg t]
  have hR := remainder6 (Finset.univ.erase i₁) hi₂ (sv M)
    (fun i => nsq (S *ᵥ wvec M i) / sv M i) (fun i _ => sv_nonneg M i)
    (fun i _ => div_nonneg (nsq_nonneg _) (sv_nonneg M i)) (fun i _ => beta_le C hmax ht0 i)
    hc hct
  rw [sum_erase_sv hM] at hR
  have hβ := sum_beta_le (M := M) C hC i₁
  have hβc := mul_le_mul_of_nonneg_left hβ (by linarith : 0 ≤ c / 2)
  have e1 : c / 2 * (2 - nsq (S *ᵥ wvec M i₁) / sv M i₁ - t) =
      c / 2 * (2 - nsq (S *ᵥ wvec M i₁) / sv M i₁) - c / 2 * t := by ring
  have e2 : c / 2 * (∑ i ∈ Finset.univ.erase i₁, nsq (S *ᵥ wvec M i) / sv M i - t) =
      c / 2 * (∑ i ∈ Finset.univ.erase i₁, nsq (S *ᵥ wvec M i) / sv M i) - c / 2 * t := by ring
  rw [e1]
  rw [e2] at hR
  linarith

end InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity
