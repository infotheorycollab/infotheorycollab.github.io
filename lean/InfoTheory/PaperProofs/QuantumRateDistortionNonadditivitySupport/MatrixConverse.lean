import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.Bessel
import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.ConverseScalar

/-!
# Lemma 1(3) and Lemma 2 for an arbitrary purification matrix

`M : Matrix (Fin 2 × X) (Fin 2 × Y) ℂ` is the coefficient matrix of a purification across `RX : BY`
with reference marginal `diag(p, 1 - p)`; `C` is any `X × Y` matrix with `‖C‖_F = 1` and
`S = I₂ ⊗ C`.  No restriction is placed on the ancilla types `X`, `Y`.
-/

noncomputable section

namespace InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity

open Matrix Real
open scoped Matrix ComplexOrder ComplexConjugate BigOperators

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem sum_qw (p : ℝ) : ∑ a, qw p a = 1 := by simp [qw, Fin.sum_univ_two]

theorem qw_le {p : ℝ} (hp : 1 / 2 ≤ p) (a : Fin 2) : qw p a ≤ p := by
  fin_cases a <;> simp [qw] <;> linarith

theorem frob_Smat_two (C : Matrix X Y ℂ) (hC : frob C = 1) : frob (Smat (R := Fin 2) C) = 2 := by
  rw [frob_Smat, hC]; simp

theorem nsq_lvec {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (N : Matrix ι κ ℂ) (i : ι) :
    nsq (lvec N i) = 1 := by
  apply Complex.ofReal_injective; rw [← ip_self, lvec_orth]; simp

theorem sv_le_one {M : Matrix (Fin 2 × X) (Fin 2 × Y) ℂ} {p : ℝ} (hM : RefMarg M (qw p))
    (i : Fin 2 × X) : sv M i ≤ 1 := by
  rw [← sum_sv_eq_one hM (sum_qw p)]
  exact Finset.single_le_sum (fun j _ => sv_nonneg M j) (Finset.mem_univ i)

theorem sum_erase_sv {M : Matrix (Fin 2 × X) (Fin 2 × Y) ℂ} {p : ℝ} (hM : RefMarg M (qw p))
    (i : Fin 2 × X) : ∑ j ∈ Finset.univ.erase i, sv M j = 1 - sv M i := by
  rw [← sum_sv_eq_one hM (sum_qw p), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; ring

/-- `‖Sᴴ uᵢ‖²` sums to `‖S‖_F² = 2`. -/
theorem sum_erase_adj {M : Matrix (Fin 2 × X) (Fin 2 × Y) ℂ} (C : Matrix X Y ℂ) (hC : frob C = 1)
    (i : Fin 2 × X) :
    ∑ j ∈ Finset.univ.erase i, nsq ((Smat (R := Fin 2) C)ᴴ *ᵥ lvec M j) =
      2 - nsq ((Smat (R := Fin 2) C)ᴴ *ᵥ lvec M i) := by
  rw [← frob_Smat_two C hC, ← sum_nsq_adj_lvec (Smat C) M,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; ring

/-- **Lemma 1(3).** If the top squared singular value `λ` of `M` exceeds `p` and
`Re⟨I₂ ⊗ C, M⟩ ≥ √p + √q`, then `q ≤ s (2 - p/λ)` with `s = 1 - λ`. -/
theorem first_weight_bound {M : Matrix (Fin 2 × X) (Fin 2 × Y) ℂ} {p q : ℝ}
    (hp : 1 / 2 ≤ p) (hM : RefMarg M (qw p)) (C : Matrix X Y ℂ) (hC : frob C = 1)
    (i₁ : Fin 2 × X) (hl : p < sv M i₁) (hq0 : 0 ≤ q)
    (hov : √p + √q ≤ hsRe (Smat (R := Fin 2) C) M) :
    q ≤ (1 - sv M i₁) * (2 - p / sv M i₁) := by
  set l := sv M i₁
  set S := Smat (R := Fin 2) C
  set w := nsq (Sᴴ *ᵥ lvec M i₁)
  have hp0 : 0 < p := by linarith
  have hl0 : 0 < l := by linarith
  have hl1 : l ≤ 1 := sv_le_one hM i₁
  have hw0 : 0 ≤ w := nsq_nonneg _
  have hwp : l * w ≤ p := by
    have := Smat_adj_bound hM (qw_le hp) hp0.le C i₁
    rw [hC, mul_one] at this; exact this
  have hpl : p ≤ 2 * l ^ 2 := by nlinarith
  -- upper bound on the overlap
  have hup : hsRe S M ≤ √w * √l + √(2 - w) * √(1 - l) := by
    rw [hsRe_decomp, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
    have h1 := re_ip_term_le S M i₁
    have h2 : ∑ i ∈ Finset.univ.erase i₁, (ip (lvec M i) (S *ᵥ wvec M i)).re ≤
        ∑ i ∈ Finset.univ.erase i₁, √(nsq (Sᴴ *ᵥ lvec M i)) * √(sv M i) :=
      Finset.sum_le_sum fun i _ => re_ip_term_le S M i
    have h3 := Real.sum_sqrt_mul_sqrt_le (Finset.univ.erase i₁)
      (fun i => nsq_nonneg (Sᴴ *ᵥ lvec M i)) (fun i => sv_nonneg M i)
    rw [sum_erase_adj C hC, sum_erase_sv hM] at h3
    linarith
  have hs := first_weight_scalar (by ring : l + (1 - l) = 1) (by linarith) hl0 hp0 hpl hw0 hwp
  have hsq : √q ≤ √((1 - l) * (2 - p / l)) := by linarith
  have hnn : 0 ≤ (1 - l) * (2 - p / l) := by
    apply mul_nonneg (by linarith)
    have : p / l ≤ 2 * l := by rw [div_le_iff₀ hl0]; nlinarith
    linarith
  exact (sqrt_le_sqrt_iff hnn).mp hsq

/-! ### Lemma 2 -/

theorem amgm_weighted {x y α l b c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hα : 0 ≤ α) (hl : 0 < l)
    (hb : 0 < b) (hc : 0 < c) (hzero : α = 0 → y = 0) :
    x * y ≤ 1 / 2 * (phiW b c α * (l * x ^ 2)) + (b * (y ^ 2 / α) + c * y ^ 2) / (2 * l) := by
  rcases hα.eq_or_lt with h | h
  · rw [← h, hzero h.symm]; simp [phiW]
  · have hd : 0 < b + c * α := by positivity
    have key : x * y ≤ (l * α * x ^ 2) / (2 * (b + c * α)) + ((b + c * α) * y ^ 2) / (2 * l * α) := by
      rw [div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (l * α * x - (b + c * α) * y), mul_pos hl h, mul_pos (mul_pos hl h) hd]
    have e1 : (l * α * x ^ 2) / (2 * (b + c * α)) = 1 / 2 * (phiW b c α * (l * x ^ 2)) := by
      unfold phiW; field_simp
    have e2 : ((b + c * α) * y ^ 2) / (2 * l * α) = (b * (y ^ 2 / α) + c * y ^ 2) / (2 * l) := by
      field_simp
    linarith

/-- **Lemma 2(1), weighted Cauchy bound** for the leading term. -/
theorem weighted_cauchy {M : Matrix (Fin 2 × X) (Fin 2 × Y) ℂ} (C : Matrix X Y ℂ) (i₁ : Fin 2 × X)
    (hl : 0 < sv M i₁) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    (ip (lvec M i₁) (Smat (R := Fin 2) C *ᵥ wvec M i₁)).re ≤
      1 / 2 * ∑ j, phiW b c (sv C j) * (sv M i₁ * nsq (slice (lvec C j) (lvec M i₁))) +
        b / 2 + c / 2 * (nsq (Smat (R := Fin 2) C *ᵥ wvec M i₁) / sv M i₁) := by
  set l := sv M i₁
  set u := lvec M i₁
  set w := wvec M i₁
  rw [ip_Smat]
  refine (Complex.re_le_norm _).trans ?_
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ a j, ‖ip (fun x => u (a, x)) (lvec C j) * ip (wvec C j) (fun y => w (a, y))‖ ≤
      1 / 2 * (phiW b c (sv C j) * (l * ‖ip (lvec C j) (fun x => u (a, x))‖ ^ 2)) +
        (b * (‖ip (wvec C j) (fun y => w (a, y))‖ ^ 2 / sv C j) +
          c * ‖ip (wvec C j) (fun y => w (a, y))‖ ^ 2) / (2 * l) := by
    intro a j
    rw [norm_mul, norm_ip_comm (fun x => u (a, x))]
    refine amgm_weighted (norm_nonneg _) (norm_nonneg _) (sv_nonneg C j) hl hb hc ?_
    intro h0
    have : nsq (wvec C j) = 0 := by rw [nsq_wvec, h0]
    rw [ip_eq_zero_of_nsq_zero this, norm_zero]
  have hsum : ∑ a, ‖∑ j, ip (fun x => u (a, x)) (lvec C j) * ip (wvec C j) (fun y => w (a, y))‖ ≤
      ∑ a, ∑ j, (1 / 2 * (phiW b c (sv C j) * (l * ‖ip (lvec C j) (fun x => u (a, x))‖ ^ 2)) +
        (b * (‖ip (wvec C j) (fun y => w (a, y))‖ ^ 2 / sv C j) +
          c * ‖ip (wvec C j) (fun y => w (a, y))‖ ^ 2) / (2 * l)) :=
    Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hterm a j)
  refine hsum.trans ?_
  simp only [Finset.sum_add_distrib]
  -- first part
  have hA : ∑ a, ∑ j, 1 / 2 * (phiW b c (sv C j) * (l * ‖ip (lvec C j) (fun x => u (a, x))‖ ^ 2)) =
      1 / 2 * ∑ j, phiW b c (sv C j) * (l * nsq (slice (lvec C j) u)) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [← Finset.mul_sum]
    rfl
  -- second part
  have hB : ∑ a, ∑ j, (b * (‖ip (wvec C j) (fun y => w (a, y))‖ ^ 2 / sv C j) +
      c * ‖ip (wvec C j) (fun y => w (a, y))‖ ^ 2) / (2 * l) ≤
      (b * l + c * nsq (Smat (R := Fin 2) C *ᵥ w)) / (2 * l) := by
    simp only [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 : ∑ a, ∑ j, ‖ip (wvec C j) (fun y => w (a, y))‖ ^ 2 / sv C j ≤ l := by
      calc _ ≤ ∑ a, nsq (fun y => w (a, y)) := Finset.sum_le_sum fun a _ => bessel_wvec C _
        _ = l := by rw [← nsq_prod, nsq_wvec]
    have h2 : ∑ a, ∑ j, ‖ip (wvec C j) (fun y => w (a, y))‖ ^ 2 =
        nsq (Smat (R := Fin 2) C *ᵥ w) := by
      rw [nsq_Smat_mulVec]; simp only [nsq_mulVec_eq]
    rw [h2]
    have := mul_le_mul_of_nonneg_left h1 hb.le
    linarith
  rw [hA]
  have e : (b * l + c * nsq (Smat (R := Fin 2) C *ᵥ w)) / (2 * l) =
      b / 2 + c / 2 * (nsq (Smat (R := Fin 2) C *ᵥ w) / l) := by field_simp
  linarith

/-- The squared top singular value of `C` dominates every `‖S ŵᵢ‖²`. -/
theorem beta_le {M : Matrix (Fin 2 × X) (Fin 2 × Y) ℂ} (C : Matrix X Y ℂ) {t : ℝ}
    (ht : ∀ j, sv C j ≤ t) (ht0 : 0 ≤ t) (i : Fin 2 × X) :
    nsq (Smat (R := Fin 2) C *ᵥ wvec M i) / sv M i ≤ t := by
  have h := nsq_Smat_le (R := Fin 2) C ht ht0 (wvec M i)
  rw [nsq_wvec] at h
  rcases (sv_nonneg M i).eq_or_lt with h0 | h0
  · rw [← h0, div_zero]; exact ht0
  · rw [div_le_iff₀ h0]; linarith

theorem re_term_le_beta {M : Matrix (Fin 2 × X) (Fin 2 × Y) ℂ} (C : Matrix X Y ℂ) {t : ℝ}
    (ht : ∀ j, sv C j ≤ t) (ht0 : 0 ≤ t) (i : Fin 2 × X) :
    (ip (lvec M i) (Smat (R := Fin 2) C *ᵥ wvec M i)).re ≤
      √(sv M i) * √(nsq (Smat (R := Fin 2) C *ᵥ wvec M i) / sv M i) := by
  refine (Complex.re_le_norm _).trans ((norm_ip_le _ _).trans ?_)
  rw [nsq_lvec, sqrt_one, one_mul]
  rcases (sv_nonneg M i).eq_or_lt with h0 | h0
  · have h := nsq_Smat_le (R := Fin 2) C ht ht0 (wvec M i)
    rw [nsq_wvec, ← h0, mul_zero] at h
    have : nsq (Smat (R := Fin 2) C *ᵥ wvec M i) = 0 := le_antisymm h (nsq_nonneg _)
    rw [this]; simp
  · rw [← sqrt_mul h0.le, mul_div_cancel₀ _ h0.ne']

theorem sum_beta_le {M : Matrix (Fin 2 × X) (Fin 2 × Y) ℂ} (C : Matrix X Y ℂ) (hC : frob C = 1)
    (i₁ : Fin 2 × X) :
    ∑ i ∈ Finset.univ.erase i₁, nsq (Smat (R := Fin 2) C *ᵥ wvec M i) / sv M i ≤
      2 - nsq (Smat (R := Fin 2) C *ᵥ wvec M i₁) / sv M i₁ := by
  have h := sum_nsq_mulVec_wvec_div (Smat (R := Fin 2) C) M
  have hf : ∑ r, ∑ c, ‖Smat (R := Fin 2) C r c‖ ^ 2 = 2 := frob_Smat_two C hC
  rw [hf, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)] at h
  linarith

/-- Setup shared by the two dual implications. -/
structure TopData (M : Matrix (Fin 2 × X) (Fin 2 × Y) ℂ) (i₁ i₂ : Fin 2 × X) : Prop where
  ne : i₂ ≠ i₁
  max1 : ∀ i, sv M i ≤ sv M i₁
  max2 : ∀ i, i ≠ i₁ → sv M i ≤ sv M i₂

/-- The leading term plus the `G`-function bound, common to both dual implications. -/
theorem lead_bound {M : Matrix (Fin 2 × X) (Fin 2 × Y) ℂ} {p : ℝ} (hp : 1 / 2 ≤ p)
    (hM : RefMarg M (qw p)) (C : Matrix X Y ℂ) (hC : frob C = 1) (i₁ : Fin 2 × X)
    (hl : p ≤ sv M i₁) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ (∀ j, sv C j ≤ t) ∧
      (ip (lvec M i₁) (Smat (R := Fin 2) C *ᵥ wvec M i₁)).re ≤
        1 / 2 * (p * phiW b c t + (sv M i₁ - p) * phiW b c (1 - t)) +
          b / 2 + c / 2 * (nsq (Smat (R := Fin 2) C *ᵥ wvec M i₁) / sv M i₁) := by
  have hp0 : 0 < p := by linarith
  have hl0 : 0 < sv M i₁ := by linarith
  have hC1 : ∑ j, sv C j = 1 := by rw [sum_sv]; exact hC
  have hne : (Finset.univ : Finset X).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hC1; norm_num at hC1
  obtain ⟨j₁, -, hj₁⟩ := Finset.exists_max_image Finset.univ (sv C) hne
  have hmax : ∀ j, sv C j ≤ sv C j₁ := fun j => hj₁ j (Finset.mem_univ j)
  have ht1 : sv C j₁ ≤ 1 := by
    rw [← hC1]; exact Finset.single_le_sum (fun j _ => sv_nonneg C j) (Finset.mem_univ j₁)
  refine ⟨sv C j₁, sv_nonneg C j₁, ht1, hmax, ?_⟩
  have hW := weighted_cauchy (M := M) C i₁ hl0 hb hc
  have hws := weighted_phi_sum (sv C) (fun j => sv M i₁ * nsq (slice (lvec C j) (lvec M i₁))) j₁
    hb hc.le (sv_nonneg C) hC1 hmax
    (fun j => mul_nonneg hl0.le (nsq_nonneg _))
    (fun j => slice_bound hM (qw_le hp) hp0.le (lvec C j) (nsq_lvec C j) i₁)
    (by rw [← Finset.mul_sum, sum_nsq_slice, nsq_lvec, mul_one]) hl
  linarith

end InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity

namespace InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity

open Matrix Real
open scoped Matrix ComplexOrder ComplexConjugate BigOperators

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **Lemma 2(3), dual-6 implication** (restricted to `c ≤ V`). -/
theorem dual6 {M : Matrix (Fin 2 × X) (Fin 2 × Y) ℂ} {p : ℝ} (hp : 1 / 2 ≤ p)
    (hM : RefMarg M (qw p)) (C : Matrix X Y ℂ) (hC : frob C = 1) {i₁ i₂ : Fin 2 × X}
    (hT : TopData M i₁ i₂) (hl : p ≤ sv M i₁) {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (habc : b + c = √p) (hcV : c ≤ √(sv M i₂))
    (hcond : sv M i₁ - p ≤ b * (b + √(sv M i₂) - c)) :
    hsRe (Smat (R := Fin 2) C) M ≤ √p + √(sv M i₂) + (1 - sv M i₁ - sv M i₂) / (2 * c) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨t, ht0, ht1, htmax, hlead⟩ := lead_bound hp hM C hC i₁ hl hb hc
  set S := Smat (R := Fin 2) C
  rw [hsRe_decomp, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
  have hrest : ∑ i ∈ Finset.univ.erase i₁, (ip (lvec M i) (S *ᵥ wvec M i)).re ≤
      ∑ i ∈ Finset.univ.erase i₁, √(sv M i) * √(nsq (S *ᵥ wvec M i) / sv M i) :=
    Finset.sum_le_sum fun i _ => re_term_le_beta C htmax ht0 i
  have hi₂ : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hT.ne, Finset.mem_univ _⟩
  have hct : c * √t ≤ √(sv M i₂) := by
    have : √t ≤ 1 := by rw [sqrt_le_one]; exact ht1
    nlinarith
  have hR := remainder6 (Finset.univ.erase i₁) hi₂ (sv M)
    (fun i => nsq (S *ᵥ wvec M i) / sv M i) (fun i _ => sv_nonneg M i)
    (fun i _ => div_nonneg (nsq_nonneg _) (sv_nonneg M i)) (fun i _ => beta_le C htmax ht0 i)
    hc hct
  rw [sum_erase_sv hM] at hR
  have hβ := sum_beta_le (M := M) C hC i₁
  have hβc := mul_le_mul_of_nonneg_left hβ (by linarith : 0 ≤ c / 2)
  have hG := G_bound hb hc habc (sq_sqrt hp0.le) ht0 ht1 (sqrt_nonneg (sv M i₂))
    (sub_nonneg.2 hl) hcond
  nlinarith

/-- **Lemma 2(3), dual-7 implication.** -/
theorem dual7 {M : Matrix (Fin 2 × X) (Fin 2 × Y) ℂ} {p : ℝ} (hp : 1 / 2 ≤ p)
    (hM : RefMarg M (qw p)) (C : Matrix X Y ℂ) (hC : frob C = 1) (i₁ : Fin 2 × X)
    (hl : p ≤ sv M i₁) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (habc : b + c = √p)
    (hcond : sv M i₁ - p ≤ b ^ 2) :
    hsRe (Smat (R := Fin 2) C) M ≤ √p + c / 2 + (1 - sv M i₁) / (2 * c) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨t, ht0, ht1, htmax, hlead⟩ := lead_bound hp hM C hC i₁ hl hb hc
  set S := Smat (R := Fin 2) C
  rw [hsRe_decomp, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
  have hrest : ∑ i ∈ Finset.univ.erase i₁, (ip (lvec M i) (S *ᵥ wvec M i)).re ≤
      ∑ i ∈ Finset.univ.erase i₁, √(sv M i) * √(nsq (S *ᵥ wvec M i) / sv M i) :=
    Finset.sum_le_sum fun i _ => re_term_le_beta C htmax ht0 i
  have hR := remainder7 (Finset.univ.erase i₁) (sv M)
    (fun i => nsq (S *ᵥ wvec M i) / sv M i) (fun i _ => sv_nonneg M i)
    (fun i _ => div_nonneg (nsq_nonneg _) (sv_nonneg M i)) hc
  rw [sum_erase_sv hM] at hR
  have hβ := sum_beta_le (M := M) C hC i₁
  have hβc := mul_le_mul_of_nonneg_left hβ (by linarith : 0 ≤ c / 2)
  have hG := G7_bound hb hc habc (sq_sqrt hp0.le) ht0 ht1 (sub_nonneg.2 hl) hcond
  nlinarith

end InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity
