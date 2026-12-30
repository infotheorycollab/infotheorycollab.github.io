import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.MatrixConverse
import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.Grouping

/-!
# Spectral facts extracted from one purification

For a purification matrix `M` of a feasible one-copy output, `ConvFacts p q s m E` packages
the conclusions of Lemmas 1 and 2 in terms of the reals `s = 1 - λ₁`, `m = λ₂` and the
entropy `E = S(Ψ_RX)`.  The scalar Theorem 2 argument only uses these facts.
-/

noncomputable section

namespace InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity

open Matrix Real
open scoped Matrix ComplexOrder ComplexConjugate BigOperators

/-- Spectral facts of Lemmas 1 and 2 for parameters `p`, `q`. -/
structure ConvFacts (p q s m E : ℝ) : Prop where
  s0 : 0 ≤ s
  s1 : s ≤ 1
  m0 : 0 ≤ m
  ms : m ≤ s
  m1 : m ≤ 1 - s
  top : q ≤ s → q ≤ 1 / 2 → binaryEntropy q ≤ E
  fw : p < 1 - s → q ≤ s * (2 - p / (1 - s))
  d6 : ∀ b c : ℝ, 0 < b → 0 < c → b + c = √p → c ≤ √m → p ≤ 1 - s →
    (1 - s) - p ≤ b * (b + √m - c) → √q ≤ √m + (s - m) / (2 * c)
  d7 : ∀ b c : ℝ, 0 < b → 0 < c → b + c = √p → p ≤ 1 - s →
    (1 - s) - p ≤ b ^ 2 → √q ≤ c / 2 + s / (2 * c)
  mpos : 0 < s → 0 < m
  grp : negPLogP (1 - s) + negPLogP m + negPLogP (s - m) ≤ E
  minent : 0 < m → negPLogP (1 - s) + s * (-log2 m) ≤ E

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem sqrt_q_eq {p z : ℝ} (hp1 : p < 1) (hz : p ≤ z) :
    √((z - p) ^ 2 / (1 - p)) = (z - p) / √(1 - p) := by
  rw [sqrt_div (sq_nonneg _), sqrt_sq (by linarith)]

/-- **Lemmas 1–2 combined.** Every purification matrix of a feasible output yields `ConvFacts`. -/
theorem conv_facts {M : Matrix (Fin 2 × X) (Fin 2 × Y) ℂ} {p z : ℝ} (hp : 1 / 2 ≤ p)
    (hp1 : p < 1) (hM : RefMarg M (qw p)) (hz : p ≤ z) (hG : z ^ 2 ≤ frob (Gmat p M)) :
    ∃ s m, ConvFacts p ((z - p) ^ 2 / (1 - p)) s m (S (M * Mᴴ)) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨hC, hov0⟩ := overlap hp hp1 hM hz hG
  set C := Cmat p M
  set q := (z - p) ^ 2 / (1 - p)
  have hq0 : 0 ≤ q := div_nonneg (sq_nonneg _) (by linarith)
  have hov : √p + √q ≤ hsRe (Smat (R := Fin 2) C) M := by
    rw [sqrt_q_eq hp1 hz]; exact hov0
  have hsum := sum_sv_eq_one hM (sum_qw p)
  have hne : (Finset.univ : Finset (Fin 2 × X)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hsum; norm_num at hsum
  obtain ⟨i₁, -, hi₁⟩ := Finset.exists_max_image Finset.univ (sv M) hne
  have hmax : ∀ i, sv M i ≤ sv M i₁ := fun i => hi₁ i (Finset.mem_univ i)
  let j : Fin 2 × X := (if i₁.1 = 0 then 1 else 0, i₁.2)
  have hj : j ≠ i₁ := by
    intro h
    have := congrArg Prod.fst h
    simp only [j] at this
    split_ifs at this with h0 <;> simp_all
  have hne2 : (Finset.univ.erase i₁).Nonempty := ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩⟩
  obtain ⟨i₂, hi₂mem, hi₂⟩ := Finset.exists_max_image (Finset.univ.erase i₁) (sv M) hne2
  have hmax2 : ∀ i, i ≠ i₁ → sv M i ≤ sv M i₂ := fun i hi =>
    hi₂ i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
  have h12 : i₂ ≠ i₁ := Finset.ne_of_mem_erase hi₂mem
  have hT : TopData M i₁ i₂ := ⟨h12, hmax, hmax2⟩
  have hrest := sum_erase_sv hM i₁
  have hl1 := sv_le_one hM i₁
  have hm_le : sv M i₂ ≤ 1 - sv M i₁ := by
    rw [← hrest]; exact Finset.single_le_sum (fun i _ => sv_nonneg M i) hi₂mem
  have hE : S (M * Mᴴ) = ∑ i, negPLogP (sv M i) := S_MMH M
  have hsplit := entropy_split (sv M) hsum i₁
  refine ⟨1 - sv M i₁, sv M i₂, ?_⟩
  have e1 : 1 - (1 - sv M i₁) = sv M i₁ := by ring
  refine
    { s0 := by linarith
      s1 := by linarith [sv_nonneg M i₁]
      m0 := sv_nonneg M i₂
      ms := hm_le
      m1 := by rw [e1]; exact hmax i₂
      top := fun hs hq => by
        rw [hE]; exact entropy_ge_of_top (sv M) (sv_nonneg M) hsum i₁ hmax hq0 hq hs
      fw := fun hl => by
        rw [e1] at hl ⊢
        exact first_weight_bound hp hM C hC i₁ hl hq0 hov
      d6 := fun b c hb hc habc hcV hl hcond => by
        rw [e1] at hl hcond
        have := dual6 hp hM C hC hT hl hb hc habc hcV hcond
        have e : (1 - sv M i₁ - sv M i₂) = (1 - sv M i₁) - sv M i₂ := by ring
        linarith
      d7 := fun b c hb hc habc hl hcond => by
        rw [e1] at hl hcond
        have := dual7 hp hM C hC i₁ hl hb hc habc hcond
        linarith
      mpos := fun hs => by
        by_contra hc
        push Not at hc
        have : ∑ i ∈ Finset.univ.erase i₁, sv M i ≤ 0 :=
          Finset.sum_nonpos fun i hi => (hmax2 i (Finset.ne_of_mem_erase hi)).trans hc
        linarith
      grp := by
        rw [hE, hsplit]
        have := tail_ge_group (sv M) (sv_nonneg M) i₁ i₂ h12
        rw [hrest] at this
        linarith
      minent := fun hm => by
        rw [hE, hsplit]
        have := tail_ge_min (sv M) (sv_nonneg M) i₁ i₂ hmax2 hm
        rw [hrest] at this
        linarith }

end InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity
