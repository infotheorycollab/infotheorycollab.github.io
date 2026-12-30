import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.DiscreteCore
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.DiscreteTheorems
import InfoTheory.Bridge.MrsGerber

/-!
# Discrete Asymptotic & Operational Theorems for RDP Under Limited Randomness

Builds directly on `DiscreteCore`, `DiscreteTheorems`, and `BssConvexity`:
- **Elementary finite-alphabet Hoeffding bound** (`hoeffding_iid_probDist`) proved directly
  from convexity of `exp` and `cosh u ≤ exp (u^2 / 2)`.
- **Lemma 4(i)–(ii)** (`lem:kl-sc`): Non-asymptotic and asymptotic Jensen KL soft-covering
  bounds on finite alphabets:
  - `(i)` `limsup_{n→∞} (1/n) E[D(F_n ‖ ν^n)] ≤ [I(U; T) - S]_+`
  - `(ii)` For `S > I(U; T)`, exponential decay `E[D(F_n ‖ ν^n)] ≤ C · exp(-β n)`.
- **Proposition 1(b) (achievability)** (`bss_rkl_achievability`): Exact BSS reverse-KL
  construction `X = U ⊕ E₁`, `Y = U ⊕ E₂` achieving `h₂⁻¹((1-R)_+) ★ h₂⁻¹((1-R-R_c-P)_+)`.
- **Proposition 2(a) (DMS)** (`prop_collapse_a_dms`): Normalized forward KL collapse via
  `Bern(1/n)` mixing with private `P_X^{⊗n}`.
- **Theorem 2 (`thm:dms-rkl`, single-letter converse)** (`thm_dms_rkl_converse`): Any
  `(n, R, R_c)` discrete code `X^n - L - Y^n` induces a single-letter triple `X - U - Y`
  via time-sharing `U = (L, T)` satisfying `I(X; U) ≤ R`,
  `D(P_Y ‖ P_X) + [I(Y; U) - (R + R_c)]_+ ≤ P_n`, and `E[d(X, Y)] = D_n`.
- **Theorem 4(i) (`thm:tv`, overlap-kernel converse)** (`thm_tv_dms_overlap_converse`):
  Exact four-property binary overlap indicator `E ∈ Bool` for any block TV constraint `τ < 1`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.RdpLimitedCommonRandomness

open Classical

/-! ### 0. Local Private Helpers -/

private lemma probDist_ext' {α : Type*} [Fintype α] {P Q : ProbDist α}
    (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q; congr; funext a; exact h a

private lemma klDivergence_eq_sum' {α : Type*} [Fintype α] (P Q : ProbDist α) :
    klDivergence P Q = ∑ a : α, P.pmf a * log2 (P.pmf a / Q.pmf a) := by
  unfold klDivergence
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  · have h0 : P.pmf a = 0 := le_antisymm h (P.nonneg a); simp [h0]
  · rfl

private lemma probDist_map_pmf {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (f : α → β) (b : β) :
    (P.map f).pmf b = ∑ a : α, if f a = b then P.pmf a else 0 := by
  unfold ProbDist.map; dsimp only

private lemma probDist_prod_map_fst {γ δ ε : Type*} [Fintype γ] [Fintype δ] [Fintype ε]
    (A : ProbDist γ) (B : ProbDist ε) (f : γ → δ) :
    (A.prod B).map (fun p => (f p.1, p.2)) = (A.map f).prod B := by
  apply probDist_ext'; rintro ⟨d, e⟩
  rw [probDist_map_pmf]
  simp only [ProbDist.prod]
  rw [probDist_map_pmf, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_eq_single e]
  · by_cases h : f g = d <;> simp [h]
  · intro e' _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma probDist_fst_eq_map' {α β : Type*} [Fintype α] [Fintype β] (Q : ProbDist (α × β)) :
    Q.fst = Q.map Prod.fst := by
  apply probDist_ext'; intro a
  rw [probDist_map_pmf]
  change ∑ b : β, Q.pmf (a, b) = ∑ p : α × β, if p.1 = a then Q.pmf p else 0
  rw [Fintype.sum_prod_type]; symm; rw [Finset.sum_eq_single a]
  · simp
  · intro a' _ hne; exact Finset.sum_eq_zero fun b _ => by simp [hne]
  · intro h; exact absurd (Finset.mem_univ a) h

private lemma probDist_snd_eq_map' {α β : Type*} [Fintype α] [Fintype β] (Q : ProbDist (α × β)) :
    Q.snd = Q.map Prod.snd := by
  apply probDist_ext'; intro b
  rw [probDist_map_pmf]
  change ∑ a : α, Q.pmf (a, b) = ∑ p : α × β, if p.2 = b then Q.pmf p else 0
  rw [Fintype.sum_prod_type]; symm; refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ b) h

/-! ### 1. Elementary Finite-Alphabet Hoeffding Bound -/

/-- `cosh u ≤ exp (u^2 / 2)` for all real `u`, proved via `g(u) = log(cosh u) - u^2/2`. -/
lemma cosh_le_exp_half_sq (u : ℝ) : (Real.exp u + Real.exp (-u)) / 2 ≤ Real.exp (u ^ 2 / 2) := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) := by
    intro x hx
    let c : ℝ → ℝ := fun t => (Real.exp t + Real.exp (-t)) / 2
    let s : ℝ → ℝ := fun t => (Real.exp t - Real.exp (-t)) / 2
    have hc_pos : ∀ t, 0 < c t := fun t => by dsimp only [c]; positivity
    have hderiv_c : ∀ t, HasDerivAt c (s t) t := fun t => by
      have h1 := Real.hasDerivAt_exp t
      have h2 := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      have h3 := (h1.add h2).div_const 2
      exact h3.congr_deriv (by dsimp only [s]; ring)
    have hderiv_s : ∀ t, HasDerivAt s (c t) t := fun t => by
      have h1 := Real.hasDerivAt_exp t
      have h2 := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      have h3 := (h1.sub h2).div_const 2
      exact h3.congr_deriv (by dsimp only [c]; ring)
    let h : ℝ → ℝ := fun t => s t / c t - t
    have hderiv_h : ∀ t, HasDerivAt h ((c t ^ 2 - s t ^ 2) / c t ^ 2 - 1) t := fun t => by
      have hq := (hderiv_s t).div (hderiv_c t) (ne_of_gt (hc_pos t))
      exact (hq.sub (hasDerivAt_id t)).congr_deriv (by ring)
    have hderiv_h_nonpos : ∀ t, (c t ^ 2 - s t ^ 2) / c t ^ 2 - 1 ≤ 0 := fun t => by
      have hid : c t ^ 2 - s t ^ 2 = 1 := by
        dsimp only [c, s]
        have : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        nlinarith
      rw [hid, sub_nonpos, div_le_one (sq_pos_of_pos (hc_pos t))]
      have hge1 : 1 ≤ c t := by
        dsimp only [c]
        have h1 : Real.exp t + Real.exp (-t) ≥ 2 := by
          have := sq_nonneg (Real.exp (t / 2) - Real.exp (-t / 2))
          have hmul : Real.exp (t / 2) * Real.exp (-t / 2) = 1 := by
            rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
          have hsq1 : Real.exp (t / 2) ^ 2 = Real.exp t := by rw [sq, ← Real.exp_add]; ring_nf
          have hsq2 : Real.exp (-t / 2) ^ 2 = Real.exp (-t) := by rw [sq, ← Real.exp_add]; ring_nf
          nlinarith
        linarith
      nlinarith
    have hh_anti : Antitone h := antitone_of_deriv_nonpos
      (fun t => (hderiv_h t).differentiableAt)
      (fun t => by rw [(hderiv_h t).deriv]; exact hderiv_h_nonpos t)
    let g : ℝ → ℝ := fun t => Real.log (c t) - t ^ 2 / 2
    have hderiv_g : ∀ t, HasDerivAt g (h t) t := fun t => by
      have hlog := (hderiv_c t).log (ne_of_gt (hc_pos t))
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
      exact hlog.sub hsq
    have hg_anti : AntitoneOn g (Set.Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun t _ => (hderiv_g t).continuousAt.continuousWithinAt)
        (fun t _ => (hderiv_g t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Ici, Set.mem_Ioi] at ht
          rw [(hderiv_g t).deriv]
          have h0 : h 0 = 0 := by simp [h, s, c]
          rw [← h0]; exact hh_anti ht.le)
    have hg0 : g 0 = 0 := by simp [g, c]
    have hgx : g x ≤ 0 := hg0 ▸ hg_anti Set.self_mem_Ici hx hx
    have hlog_le : Real.log (c x) ≤ x ^ 2 / 2 := by dsimp only [g] at hgx; linarith
    calc c x = Real.exp (Real.log (c x)) := (Real.exp_log (hc_pos x)).symm
      _ ≤ Real.exp (x ^ 2 / 2) := Real.exp_le_exp.mpr hlog_le
  rcases le_total 0 u with hu | hu
  · exact hnonneg u hu
  · have := hnonneg (-u) (by linarith)
    simpa [add_comm, neg_sq] using this

/-- MGF bound for a centered random variable bounded in `[-B, B]` (with `B > 0`):
`E[exp(t X)] ≤ exp(t^2 B^2 / 2)`. -/
lemma mgf_le_exp_half_sq {α : Type*} [Fintype α] (P : ProbDist α) {f : α → ℝ} {B : ℝ}
    (hB : 0 < B) (hbnd : ∀ a, P.pmf a > 0 → |f a| ≤ B) (hmean : expectDist P f = 0) (t : ℝ) :
    expectDist P (fun a => Real.exp (t * f a)) ≤ Real.exp (t ^ 2 * B ^ 2 / 2) := by
  have hlin : ∀ a, P.pmf a > 0 →
      Real.exp (t * f a) ≤
        ((B - f a) / (2 * B)) * Real.exp (-(t * B)) +
        ((B + f a) / (2 * B)) * Real.exp (t * B) := by
    intro a ha
    have hab := abs_le.mp (hbnd a ha)
    set s : ℝ := (B - f a) / (2 * B)
    set r : ℝ := (B + f a) / (2 * B)
    have hs : 0 ≤ s := div_nonneg (by linarith) (by linarith)
    have hr : 0 ≤ r := div_nonneg (by linarith) (by linarith)
    have hsr : s + r = 1 := by dsimp only [s, r]; field_simp; ring
    have hcomb : s * (-(t * B)) + r * (t * B) = t * f a := by
      dsimp only [s, r]; field_simp; ring
    calc Real.exp (t * f a)
        = Real.exp (s * (-(t * B)) + r * (t * B)) := by rw [hcomb]
      _ ≤ s * Real.exp (-(t * B)) + r * Real.exp (t * B) :=
          convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hs hr hsr
  calc expectDist P (fun a => Real.exp (t * f a))
      = ∑ a : α, P.pmf a * Real.exp (t * f a) := rfl
    _ ≤ ∑ a : α, P.pmf a * (((B - f a) / (2 * B)) * Real.exp (-(t * B)) +
          ((B + f a) / (2 * B)) * Real.exp (t * B)) := by
        refine Finset.sum_le_sum fun a _ => ?_
        by_cases ha : P.pmf a > 0
        · exact mul_le_mul_of_nonneg_left (hlin a ha) ha.le
        · have h0 : P.pmf a = 0 := le_antisymm (not_lt.mp ha) (P.nonneg a)
          simp [h0]
    _ = (Real.exp (-(t * B)) + Real.exp (t * B)) / 2 := by
        have hsum1 : ∑ a : α, P.pmf a * ((B - f a) / (2 * B)) = 1 / 2 := by
          have : ∑ a : α, P.pmf a * ((B - f a) / (2 * B)) =
              (B * (∑ a : α, P.pmf a) - (∑ a : α, P.pmf a * f a)) / (2 * B) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
            exact Finset.sum_congr rfl fun a _ => by ring
          rw [this, P.sum_one, show ∑ a : α, P.pmf a * f a = 0 from hmean]
          field_simp; ring
        have hsum2 : ∑ a : α, P.pmf a * ((B + f a) / (2 * B)) = 1 / 2 := by
          have : ∑ a : α, P.pmf a * ((B + f a) / (2 * B)) =
              (B * (∑ a : α, P.pmf a) + (∑ a : α, P.pmf a * f a)) / (2 * B) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
            exact Finset.sum_congr rfl fun a _ => by ring
          rw [this, P.sum_one, show ∑ a : α, P.pmf a * f a = 0 from hmean]
          field_simp; ring
        calc ∑ a : α, P.pmf a * (((B - f a) / (2 * B)) * Real.exp (-(t * B)) +
                ((B + f a) / (2 * B)) * Real.exp (t * B))
            = (∑ a : α, P.pmf a * ((B - f a) / (2 * B))) * Real.exp (-(t * B)) +
              (∑ a : α, P.pmf a * ((B + f a) / (2 * B))) * Real.exp (t * B) := by
              simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
          _ = (1 / 2) * Real.exp (-(t * B)) + (1 / 2) * Real.exp (t * B) := by rw [hsum1, hsum2]
          _ = (Real.exp (-(t * B)) + Real.exp (t * B)) / 2 := by ring
    _ = (Real.exp (t * B) + Real.exp (-(t * B))) / 2 := by ring
    _ ≤ Real.exp ((t * B) ^ 2 / 2) := cosh_le_exp_half_sq (t * B)
    _ = Real.exp (t ^ 2 * B ^ 2 / 2) := by ring_nf

/-- Product MGF factorization for i.i.d. coordinates. -/
lemma expectDist_iid_prod {α : Type*} [Fintype α] (P : ProbDist α) (n : ℕ) (g : α → ℝ) :
    expectDist (iidDist P n) (fun x => ∏ i : Fin n, g (x i)) = (expectDist P g) ^ n := by
  unfold expectDist
  calc ∑ x : Fin n → α, (∏ i : Fin n, P.pmf (x i)) * (∏ i : Fin n, g (x i))
      = ∑ x : Fin n → α, ∏ i : Fin n, (P.pmf (x i) * g (x i)) :=
        Finset.sum_congr rfl fun x _ => (Finset.prod_mul_distrib).symm
    _ = ∏ _i : Fin n, ∑ a : α, P.pmf a * g a :=
        (Fintype.prod_sum fun (_i : Fin n) (a : α) => P.pmf a * g a).symm
    _ = (∑ a : α, P.pmf a * g a) ^ n := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Finite-alphabet Hoeffding upper-tail inequality** for `n` i.i.d. copies of `f`:
if `|f(a) - E[f]| ≤ B` on `supp(P)` (with `B > 0`), then for every `δ ≥ 0`,
`P((1/n) ∑ᵢ f(Xᵢ) - E[f] ≥ δ) ≤ exp(-n δ^2 / (2 B^2))`. -/
theorem hoeffding_iid_probDist {α : Type*} [Fintype α] (P : ProbDist α) {n : ℕ} (hn : 0 < n)
    {f : α → ℝ} {B δ : ℝ} (hB : 0 < B) (hδ : 0 ≤ δ)
    (hbnd : ∀ a, P.pmf a > 0 → |f a - expectDist P f| ≤ B) :
    (∑ x : Fin n → α,
      if (1 / (n : ℝ)) * (∑ i : Fin n, f (x i)) - expectDist P f ≥ δ
      then (iidDist P n).pmf x else 0) ≤
    Real.exp (-(n : ℝ) * δ ^ 2 / (2 * B ^ 2)) := by
  set μ := expectDist P f
  set g : α → ℝ := fun a => f a - μ
  have hg_mean : expectDist P g = 0 := by
    unfold expectDist; dsimp only [g]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P.sum_one, one_mul]
    change μ - μ = 0; ring
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  set t : ℝ := δ / B ^ 2
  have ht : 0 ≤ t := div_nonneg hδ (sq_nonneg B)
  have hmarkov :
      (∑ x : Fin n → α,
        if (1 / (n : ℝ)) * (∑ i : Fin n, f (x i)) - μ ≥ δ
        then (iidDist P n).pmf x else 0) ≤
      Real.exp (-(n : ℝ) * t * δ) *
        expectDist (iidDist P n) (fun x => Real.exp (t * ∑ i : Fin n, g (x i))) := by
    unfold expectDist
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with h
    · have hsum_g : ∑ i : Fin n, g (x i) ≥ (n : ℝ) * δ := by
        have : ∑ i : Fin n, g (x i) = (∑ i : Fin n, f (x i)) - (n : ℝ) * μ := by
          dsimp only [g]
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
        have h1 : (n : ℝ) * ((1 / (n : ℝ)) * (∑ i : Fin n, f (x i)) - μ) ≥ (n : ℝ) * δ :=
          mul_le_mul_of_nonneg_left h hn_pos.le
        have h2 : (n : ℝ) * ((1 / (n : ℝ)) * (∑ i : Fin n, f (x i)) - μ) =
            (∑ i : Fin n, f (x i)) - (n : ℝ) * μ := by field_simp
        linarith
      have hexp1 : 1 ≤ Real.exp (-(n : ℝ) * t * δ + t * ∑ i : Fin n, g (x i)) := by
        apply Real.one_le_exp
        have : t * ((n : ℝ) * δ) ≤ t * ∑ i : Fin n, g (x i) :=
          mul_le_mul_of_nonneg_left hsum_g ht
        linarith
      have hexp2 : Real.exp (-(n : ℝ) * t * δ) * Real.exp (t * ∑ i : Fin n, g (x i)) =
          Real.exp (-(n : ℝ) * t * δ + t * ∑ i : Fin n, g (x i)) := (Real.exp_add _ _).symm
      calc (iidDist P n).pmf x
          = (iidDist P n).pmf x * 1 := (mul_one _).symm
        _ ≤ (iidDist P n).pmf x * (Real.exp (-(n : ℝ) * t * δ) * Real.exp (t * ∑ i : Fin n, g (x i))) := by
            rw [hexp2]; exact mul_le_mul_of_nonneg_left hexp1 ((iidDist P n).nonneg x)
        _ = Real.exp (-(n : ℝ) * t * δ) * ((iidDist P n).pmf x * Real.exp (t * ∑ i : Fin n, g (x i))) := by
            ring
    · exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg ((iidDist P n).nonneg x) (Real.exp_nonneg _))
  have hprod : expectDist (iidDist P n) (fun x => Real.exp (t * ∑ i : Fin n, g (x i))) =
      (expectDist P (fun a => Real.exp (t * g a))) ^ n := by
    have heq : (fun x : Fin n → α => Real.exp (t * ∑ i : Fin n, g (x i))) =
        (fun x : Fin n → α => ∏ i : Fin n, Real.exp (t * g (x i))) := by
      funext x; rw [Finset.mul_sum, Real.exp_sum]
    rw [heq]; exact expectDist_iid_prod P n (fun a => Real.exp (t * g a))
  have hmgf := mgf_le_exp_half_sq P hB hbnd hg_mean t
  calc _ ≤ Real.exp (-(n : ℝ) * t * δ) * (expectDist P (fun a => Real.exp (t * g a))) ^ n := by
        rw [← hprod]; exact hmarkov
    _ ≤ Real.exp (-(n : ℝ) * t * δ) * (Real.exp (t ^ 2 * B ^ 2 / 2)) ^ n :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Finset.sum_nonneg fun a _ => mul_nonneg (P.nonneg a) (Real.exp_nonneg _)) hmgf n)
          (Real.exp_nonneg _)
    _ = Real.exp (-(n : ℝ) * t * δ + (n : ℝ) * (t ^ 2 * B ^ 2 / 2)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
    _ = Real.exp (-(n : ℝ) * δ ^ 2 / (2 * B ^ 2)) := by
        congr 1; dsimp only [t]; field_simp; ring

/-! ### 2. Lemma 4(i)–(ii) (`lem:kl-sc`, Finite-Alphabet Asymptotic KL Soft Covering) -/

/-- i.i.d. product channel `W^{⊗n} : (Fin n → α) → ProbDist (Fin n → β)`. -/
noncomputable def iidChannel {α β : Type*} [Fintype α] [Fintype β]
    (W : Channel α β) (n : ℕ) : Channel (Fin n → α) (Fin n → β) :=
  fun x =>
    { pmf := fun y => ∏ i : Fin n, (W (x i)).pmf (y i)
      nonneg := fun y => Finset.prod_nonneg fun i _ => (W (x i)).nonneg (y i)
      sum_one := by
        rw [← Fintype.prod_sum fun (i : Fin n) (b : β) => (W (x i)).pmf b]
        simp [(W _).sum_one] }

lemma outputMarginal_iidChannel {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (W : Channel α β) (n : ℕ) :
    outputMarginal (iidDist P n) (iidChannel W n) = iidDist (outputMarginal P W) n := by
  apply probDist_ext'; intro y
  change ∑ x : Fin n → α, (∏ i : Fin n, P.pmf (x i)) * (∏ i : Fin n, (W (x i)).pmf (y i)) =
    ∏ i : Fin n, ∑ a : α, P.pmf a * (W a).pmf (y i)
  calc ∑ x : Fin n → α, (∏ i : Fin n, P.pmf (x i)) * (∏ i : Fin n, (W (x i)).pmf (y i))
      = ∑ x : Fin n → α, ∏ i : Fin n, (P.pmf (x i) * (W (x i)).pmf (y i)) :=
        Finset.sum_congr rfl fun x _ => (Finset.prod_mul_distrib).symm
    _ = ∏ i : Fin n, ∑ a : α, P.pmf a * (W a).pmf (y i) :=
        (Fintype.prod_sum fun (i : Fin n) (a : α) => P.pmf a * (W a).pmf (y i)).symm

lemma jointOfChannel_iidChannel_pmf {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (W : Channel α β) (n : ℕ) (x : Fin n → α) (y : Fin n → β) :
    (jointOfChannel (iidDist P n) (iidChannel W n)).pmf (x, y) =
      (iidDist (jointOfChannel P W) n).pmf (fun i => (x i, y i)) := by
  change (∏ i : Fin n, P.pmf (x i)) * (∏ i : Fin n, (W (x i)).pmf (y i)) =
    ∏ i : Fin n, (P.pmf (x i) * (W (x i)).pmf (y i))
  exact (Finset.prod_mul_distrib).symm

lemma infoDensity_iidChannel_eq_sum {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (W : Channel α β) (n : ℕ) (x : Fin n → α) (y : Fin n → β)
    (hpos : 0 < (jointOfChannel (iidDist P n) (iidChannel W n)).pmf (x, y)) :
    likelihoodRatio (iidDist P n) (iidChannel W n) x y =
      ∏ i : Fin n, likelihoodRatio P W (x i) (y i) ∧
    infoDensity (iidDist P n) (iidChannel W n) x y =
      ∑ i : Fin n, infoDensity P W (x i) (y i) := by
  have hcoord_pos : ∀ i : Fin n, 0 < P.pmf (x i) * (W (x i)).pmf (y i) := fun i => by
    rw [jointOfChannel_iidChannel_pmf] at hpos
    by_contra hnp
    have h0 : P.pmf (x i) * (W (x i)).pmf (y i) = 0 :=
      le_antisymm (not_lt.mp hnp) (mul_nonneg (P.nonneg _) ((W _).nonneg _))
    have : (iidDist (jointOfChannel P W) n).pmf (fun j => (x j, y j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) h0
    linarith
  have hνi_pos : ∀ i : Fin n, 0 < (outputMarginal P W).pmf (y i) := fun i =>
    lt_of_lt_of_le (hcoord_pos i)
      (Finset.single_le_sum (fun a _ => mul_nonneg (P.nonneg a) ((W a).nonneg (y i))) (Finset.mem_univ (x i)))
  have hν_eq : (outputMarginal (iidDist P n) (iidChannel W n)).pmf y =
      ∏ i : Fin n, (outputMarginal P W).pmf (y i) := by
    rw [outputMarginal_iidChannel]; rfl
  have hν_pos : 0 < (outputMarginal (iidDist P n) (iidChannel W n)).pmf y := by
    rw [hν_eq]; exact Finset.prod_pos fun i _ => hνi_pos i
  have hlr : likelihoodRatio (iidDist P n) (iidChannel W n) x y =
      ∏ i : Fin n, likelihoodRatio P W (x i) (y i) := by
    unfold likelihoodRatio
    rw [ite_eq_right (ne_of_gt hν_pos), hν_eq]
    change (∏ i : Fin n, (W (x i)).pmf (y i)) / (∏ i : Fin n, (outputMarginal P W).pmf (y i)) = _
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [ite_eq_right (ne_of_gt (hνi_pos i))]
  refine ⟨hlr, ?_⟩
  unfold infoDensity; rw [hlr]
  have hli_pos : ∀ i : Fin n, 0 < likelihoodRatio P W (x i) (y i) := fun i => by
    unfold likelihoodRatio
    rw [ite_eq_right (ne_of_gt (hνi_pos i))]
    exact div_pos (pos_of_mul_pos_right (hcoord_pos i) (P.nonneg _)) (hνi_pos i)
  unfold log2
  rw [Real.log_prod (fun i _ => ne_of_gt (hli_pos i)), Finset.sum_div]

lemma expectDist_infoDensity_eq_mutualInfo {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (W : Channel α β) :
    expectDist (jointOfChannel P W) (fun p => infoDensity P W p.1 p.2) =
      mutualInfo (jointOfChannel P W) := by
  have hfst : (jointOfChannel P W).fst = P := by
    apply probDist_ext'; intro a; unfold ProbDist.fst
    change ∑ b : β, P.pmf a * (W a).pmf b = P.pmf a
    rw [← Finset.mul_sum, (W a).sum_one, mul_one]
  have hsnd : (jointOfChannel P W).snd = outputMarginal P W := by
    apply probDist_ext'; intro b; rfl
  rw [mutualInfo_eq_klDivergence, klDivergence_eq_sum']
  unfold expectDist infoDensity
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : 0 < (jointOfChannel P W).pmf p
  · have hPa : 0 < P.pmf p.1 := pos_of_mul_pos_left hp ((W p.1).nonneg p.2)
    have hνb : 0 < (outputMarginal P W).pmf p.2 :=
      lt_of_lt_of_le hp
        (Finset.single_le_sum (fun a _ => (jointOfChannel P W).nonneg (a, p.2)) (Finset.mem_univ p.1))
    have hratio : (jointOfChannel P W).pmf p / ((jointOfChannel P W).fst.prod (jointOfChannel P W).snd).pmf p =
        likelihoodRatio P W p.1 p.2 := by
      rw [hfst, hsnd]; unfold likelihoodRatio
      rw [ite_eq_right (ne_of_gt hνb)]
      change (P.pmf p.1 * (W p.1).pmf p.2) / (P.pmf p.1 * (outputMarginal P W).pmf p.2) =
        (W p.1).pmf p.2 / (outputMarginal P W).pmf p.2
      exact mul_div_mul_left _ _ (ne_of_gt hPa)
    rw [hratio]
  · have h0 : (jointOfChannel P W).pmf p = 0 :=
      le_antisymm (not_lt.mp hp) ((jointOfChannel P W).nonneg p)
    simp [h0]

/-- **Lemma 4(i) (`lem:kl-sc`, finite-alphabet non-asymptotic upper bound):**
For any `n ≥ 1`, `N ≥ 1`, and finite-alphabet `(P, W)` with `I := I(U; T)` and
`R_N := (1/n) log₂ N`:
`(1/n) E[D(F_c ‖ ν^{⊗n})] ≤ max (I - R_N) 0 + 1 / n`. -/
theorem kl_soft_covering_part1_finite_n {α β : Type*} [Fintype α] [Fintype β]
    {n N : ℕ} (hn : 0 < n) (hN : 0 < N) (P : ProbDist α) (W : Channel α β) :
    (1 / (n : ℝ)) *
      expectDist (iidDist (iidDist P n) N)
        (fun c => klDivergence (codebookMixture hN (iidChannel W n) c)
          (iidDist (outputMarginal P W) n)) ≤
    max (mutualInfo (jointOfChannel P W) - (1 / (n : ℝ)) * log2 (N : ℝ)) 0 +
      (1 / (n : ℝ)) * (1 +
        expectDist (jointOfChannel (iidDist P n) (iidChannel W n))
          (fun p => max (infoDensity (iidDist P n) (iidChannel W n) p.1 p.2 -
            (n : ℝ) * mutualInfo (jointOfChannel P W)) 0)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  set I := mutualInfo (jointOfChannel P W)
  set RN := (1 / (n : ℝ)) * log2 (N : ℝ)
  have hbase := kl_soft_covering_finite hN (iidDist P n) (iidChannel W n)
  rw [outputMarginal_iidChannel] at hbase
  have hpoint : ∀ p : (Fin n → α) × (Fin n → β),
      0 < (jointOfChannel (iidDist P n) (iidChannel W n)).pmf p →
      log2 (1 + likelihoodRatio (iidDist P n) (iidChannel W n) p.1 p.2 / (N : ℝ)) ≤
      (n : ℝ) * max (I - RN) 0 + 1 +
        max (infoDensity (iidDist P n) (iidChannel W n) p.1 p.2 - (n : ℝ) * I) 0 := by
    intro p hp
    have ⟨_, _⟩ := infoDensity_iidChannel_eq_sum P W n p.1 p.2 hp
    have hν_pos : 0 < (outputMarginal (iidDist P n) (iidChannel W n)).pmf p.2 :=
      lt_of_lt_of_le hp
        (Finset.single_le_sum (fun a _ => (jointOfChannel _ _).nonneg (a, p.2)) (Finset.mem_univ p.1))
    have hWp_pos : 0 < ((iidChannel W n) p.1).pmf p.2 :=
      pos_of_mul_pos_right hp ((iidDist P n).nonneg p.1)
    have hr_pos : 0 < likelihoodRatio (iidDist P n) (iidChannel W n) p.1 p.2 := by
      unfold likelihoodRatio; rw [ite_eq_right (ne_of_gt hν_pos)]; exact div_pos hWp_pos hν_pos
    set a := infoDensity (iidDist P n) (iidChannel W n) p.1 p.2 - log2 (N : ℝ)
    have hpow : (2 : ℝ) ^ a = likelihoodRatio (iidDist P n) (iidChannel W n) p.1 p.2 / (N : ℝ) := by
      dsimp only [a, infoDensity]
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
      have h1 : (2 : ℝ) ^ log2 (likelihoodRatio (iidDist P n) (iidChannel W n) p.1 p.2) =
          likelihoodRatio (iidDist P n) (iidChannel W n) p.1 p.2 := by
        unfold log2; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [mul_div_cancel₀ _ (ne_of_gt (Real.log_pos one_lt_two)), Real.exp_log hr_pos]
      have h2 : (2 : ℝ) ^ log2 (N : ℝ) = (N : ℝ) := by
        unfold log2; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [mul_div_cancel₀ _ (ne_of_gt (Real.log_pos one_lt_two)), Real.exp_log hN_pos]
      rw [h1, h2]
    have hb := (log2_one_add_rpow_bounds a).2
    rw [hpow] at hb
    have ha_le : max a 0 ≤ (n : ℝ) * max (I - RN) 0 +
        max (infoDensity (iidDist P n) (iidChannel W n) p.1 p.2 - (n : ℝ) * I) 0 := by
      have hRN_eq : (n : ℝ) * RN = log2 (N : ℝ) := by dsimp only [RN]; field_simp
      apply max_le
      · have h1 : (n : ℝ) * (I - RN) ≤ (n : ℝ) * max (I - RN) 0 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) hn_pos.le
        have h2 := le_max_left (infoDensity (iidDist P n) (iidChannel W n) p.1 p.2 - (n : ℝ) * I) 0
        dsimp only [a]; linarith
      · exact add_nonneg (mul_nonneg hn_pos.le (le_max_right _ _)) (le_max_right _ _)
    linarith
  have hexp_le :
      expectDist (jointOfChannel (iidDist P n) (iidChannel W n))
        (fun p => log2 (1 + likelihoodRatio (iidDist P n) (iidChannel W n) p.1 p.2 / (N : ℝ))) ≤
      (n : ℝ) * max (I - RN) 0 + 1 +
        expectDist (jointOfChannel (iidDist P n) (iidChannel W n))
          (fun p => max (infoDensity (iidDist P n) (iidChannel W n) p.1 p.2 - (n : ℝ) * I) 0) := by
    set J := jointOfChannel (iidDist P n) (iidChannel W n)
    calc expectDist J (fun p => log2 (1 + likelihoodRatio (iidDist P n) (iidChannel W n) p.1 p.2 / (N : ℝ)))
        ≤ expectDist J (fun p => ((n : ℝ) * max (I - RN) 0 + 1) +
            max (infoDensity (iidDist P n) (iidChannel W n) p.1 p.2 - (n : ℝ) * I) 0) := by
          unfold expectDist; refine Finset.sum_le_sum fun p _ => ?_
          by_cases hp : 0 < J.pmf p
          · exact mul_le_mul_of_nonneg_left (hpoint p hp) hp.le
          · have h0 : J.pmf p = 0 := le_antisymm (not_lt.mp hp) (J.nonneg p)
            simp [h0]
      _ = ((n : ℝ) * max (I - RN) 0 + 1) +
            expectDist J (fun p => max (infoDensity (iidDist P n) (iidChannel W n) p.1 p.2 - (n : ℝ) * I) 0) := by
          unfold expectDist; simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, J.sum_one, one_mul]
  calc (1 / (n : ℝ)) * expectDist (iidDist (iidDist P n) N)
          (fun c => klDivergence (codebookMixture hN (iidChannel W n) c)
            (iidDist (outputMarginal P W) n))
      ≤ (1 / (n : ℝ)) * ((n : ℝ) * max (I - RN) 0 + 1 +
          expectDist (jointOfChannel (iidDist P n) (iidChannel W n))
            (fun p => max (infoDensity (iidDist P n) (iidChannel W n) p.1 p.2 - (n : ℝ) * I) 0)) :=
        mul_le_mul_of_nonneg_left (hbase.trans hexp_le) (by positivity)
    _ = max (I - RN) 0 + (1 / (n : ℝ)) * (1 +
          expectDist (jointOfChannel (iidDist P n) (iidChannel W n))
            (fun p => max (infoDensity (iidDist P n) (iidChannel W n) p.1 p.2 - (n : ℝ) * I) 0)) := by
        field_simp; ring

/-- **Lemma 4(ii) (`lem:kl-sc`, finite-alphabet exponential decay when `S > I(U; T)`):**
If `I(U; T) < S` and `N ≥ 2^{n S}` (with `n ≥ 1`), then letting `δ := (S - I(U; T)) / 2 > 0`,
and letting `B > 0` bound `|i(u; t) - I(U; T)|` on `supp(P_{U,T})`,
`E[D(F_c ‖ ν^{⊗n})] ≤ 2^{-n δ} / ln 2 + n (B + I + 1) · exp(-n δ^2 / (2 B^2))`.
(When `I(U; T) = 0`, `D(F_c ‖ ν^{⊗n}) = 0` identically for every codebook!) -/
theorem kl_soft_covering_part2_exp_decay {α β : Type*} [Fintype α] [Fintype β]
    {n N : ℕ} (hn : 0 < n) (hN : 0 < N) (P : ProbDist α) (W : Channel α β)
    {S B : ℝ} (hS : mutualInfo (jointOfChannel P W) < S) (hB : 0 < B)
    (hN_ge : (2 : ℝ) ^ ((n : ℝ) * S) ≤ (N : ℝ))
    (hbnd : ∀ p : α × β, 0 < (jointOfChannel P W).pmf p →
      |infoDensity P W p.1 p.2 - mutualInfo (jointOfChannel P W)| ≤ B) :
    let I := mutualInfo (jointOfChannel P W)
    let δ := (S - I) / 2
    expectDist (iidDist (iidDist P n) N)
      (fun c => klDivergence (codebookMixture hN (iidChannel W n) c)
        (iidDist (outputMarginal P W) n)) ≤
    (2 : ℝ) ^ (-(n : ℝ) * δ) / Real.log 2 +
      ((n : ℝ) * (B + |I|) + 1) * Real.exp (-(n : ℝ) * δ ^ 2 / (2 * B ^ 2)) := by
  intro I δ
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hln2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set J := jointOfChannel (iidDist P n) (iidChannel W n)
  set J1 := jointOfChannel P W
  have hbase := kl_soft_covering_finite hN (iidDist P n) (iidChannel W n)
  rw [outputMarginal_iidChannel] at hbase
  -- Split expectation over `A = {i_n(x, y) ≤ n (I + δ)}` and `Aᶜ`.
  let good : (Fin n → α) × (Fin n → β) → Prop :=
    fun p => infoDensity (iidDist P n) (iidChannel W n) p.1 p.2 ≤ (n : ℝ) * (I + δ)
  have hgood_bound : ∀ p, 0 < J.pmf p → good p →
      log2 (1 + likelihoodRatio (iidDist P n) (iidChannel W n) p.1 p.2 / (N : ℝ)) ≤
      (2 : ℝ) ^ (-(n : ℝ) * δ) / Real.log 2 := by
    intro p hp hgp
    have hν_pos : 0 < (outputMarginal (iidDist P n) (iidChannel W n)).pmf p.2 :=
      lt_of_lt_of_le hp
        (Finset.single_le_sum (fun a _ => (jointOfChannel _ _).nonneg (a, p.2)) (Finset.mem_univ p.1))
    have hWp_pos : 0 < ((iidChannel W n) p.1).pmf p.2 :=
      pos_of_mul_pos_right hp ((iidDist P n).nonneg p.1)
    have hr_pos : 0 < likelihoodRatio (iidDist P n) (iidChannel W n) p.1 p.2 := by
      unfold likelihoodRatio; rw [ite_eq_right (ne_of_gt hν_pos)]; exact div_pos hWp_pos hν_pos
    have hr_le : likelihoodRatio (iidDist P n) (iidChannel W n) p.1 p.2 ≤
        (2 : ℝ) ^ ((n : ℝ) * (I + δ)) := by
      have h1 : (2 : ℝ) ^ infoDensity (iidDist P n) (iidChannel W n) p.1 p.2 =
          likelihoodRatio (iidDist P n) (iidChannel W n) p.1 p.2 := by
        unfold infoDensity log2; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [mul_div_cancel₀ _ (ne_of_gt hln2_pos), Real.exp_log hr_pos]
      rw [← h1]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hgp
    have hdiv_le : likelihoodRatio (iidDist P n) (iidChannel W n) p.1 p.2 / (N : ℝ) ≤
        (2 : ℝ) ^ (-(n : ℝ) * δ) := by
      calc likelihoodRatio (iidDist P n) (iidChannel W n) p.1 p.2 / (N : ℝ)
          ≤ (2 : ℝ) ^ ((n : ℝ) * (I + δ)) / (2 : ℝ) ^ ((n : ℝ) * S) :=
            div_le_div₀ (by positivity) hr_le (by positivity) hN_ge
        _ = (2 : ℝ) ^ ((n : ℝ) * (I + δ) - (n : ℝ) * S) :=
            (Real.rpow_sub (by norm_num : (0 : ℝ) < 2) _ _).symm
        _ = (2 : ℝ) ^ (-(n : ℝ) * δ) := by congr 1; dsimp only [δ]; ring
    unfold log2
    have hlog_le : Real.log (1 + likelihoodRatio (iidDist P n) (iidChannel W n) p.1 p.2 / (N : ℝ)) ≤
        likelihoodRatio (iidDist P n) (iidChannel W n) p.1 p.2 / (N : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + likelihoodRatio (iidDist P n) (iidChannel W n) p.1 p.2 / (N : ℝ) by positivity)]
    exact (div_le_div_of_nonneg_right (hlog_le.trans hdiv_le) hln2_pos.le)
  have hbad_bound : ∀ p, 0 < J.pmf p → ¬ good p →
      log2 (1 + likelihoodRatio (iidDist P n) (iidChannel W n) p.1 p.2 / (N : ℝ)) ≤
      (n : ℝ) * (B + |I|) + 1 := by
    intro p hp _
    have ⟨_, hsum_i⟩ := infoDensity_iidChannel_eq_sum P W n p.1 p.2 hp
    have hcoord_pos : ∀ i : Fin n, 0 < J1.pmf (p.1 i, p.2 i) := fun i => by
      rw [jointOfChannel_iidChannel_pmf] at hp
      by_contra hnp
      have h0 : J1.pmf (p.1 i, p.2 i) = 0 := le_antisymm (not_lt.mp hnp) (J1.nonneg _)
      have : (iidDist J1 n).pmf (fun j => (p.1 j, p.2 j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) h0
      linarith
    have hi_le : infoDensity (iidDist P n) (iidChannel W n) p.1 p.2 ≤ (n : ℝ) * (B + |I|) := by
      rw [hsum_i]
      calc ∑ i : Fin n, infoDensity P W (p.1 i) (p.2 i)
          ≤ ∑ _i : Fin n, (B + |I|) := Finset.sum_le_sum fun i _ => by
            have := abs_le.mp (hbnd (p.1 i, p.2 i) (hcoord_pos i))
            linarith [le_abs_self I]
        _ = (n : ℝ) * (B + |I|) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hν_pos : 0 < (outputMarginal (iidDist P n) (iidChannel W n)).pmf p.2 :=
      lt_of_lt_of_le hp
        (Finset.single_le_sum (fun a _ => (jointOfChannel _ _).nonneg (a, p.2)) (Finset.mem_univ p.1))
    have hWp_pos : 0 < ((iidChannel W n) p.1).pmf p.2 :=
      pos_of_mul_pos_right hp ((iidDist P n).nonneg p.1)
    have hr_pos : 0 < likelihoodRatio (iidDist P n) (iidChannel W n) p.1 p.2 := by
      unfold likelihoodRatio; rw [ite_eq_right (ne_of_gt hν_pos)]; exact div_pos hWp_pos hν_pos
    have hdiv_le : likelihoodRatio (iidDist P n) (iidChannel W n) p.1 p.2 / (N : ℝ) ≤
        (2 : ℝ) ^ infoDensity (iidDist P n) (iidChannel W n) p.1 p.2 := by
      have h1 : (2 : ℝ) ^ infoDensity (iidDist P n) (iidChannel W n) p.1 p.2 =
          likelihoodRatio (iidDist P n) (iidChannel W n) p.1 p.2 := by
        unfold infoDensity log2; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [mul_div_cancel₀ _ (ne_of_gt hln2_pos), Real.exp_log hr_pos]
      rw [h1]
      exact div_le_self hr_pos.le (by exact_mod_cast hN)
    have hlog_mono : log2 (1 + likelihoodRatio (iidDist P n) (iidChannel W n) p.1 p.2 / (N : ℝ)) ≤
        log2 (1 + (2 : ℝ) ^ infoDensity (iidDist P n) (iidChannel W n) p.1 p.2) := by
      unfold log2
      exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by linarith)) hln2_pos.le
    have hb := (log2_one_add_rpow_bounds (infoDensity (iidDist P n) (iidChannel W n) p.1 p.2)).2
    have hmax_le : max (infoDensity (iidDist P n) (iidChannel W n) p.1 p.2) 0 ≤ (n : ℝ) * (B + |I|) :=
      max_le hi_le (mul_nonneg hn_pos.le (add_nonneg hB.le (abs_nonneg I)))
    linarith
  have hbad_prob : (∑ p : (Fin n → α) × (Fin n → β), if ¬ good p then J.pmf p else 0) ≤
      Real.exp (-(n : ℝ) * δ ^ 2 / (2 * B ^ 2)) := by
    let e : (Fin n → α × β) ≃ (Fin n → α) × (Fin n → β) :=
      { toFun := fun z => (fun i => (z i).1, fun i => (z i).2)
        invFun := fun p i => (p.1 i, p.2 i)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hsum_eq : (∑ p : (Fin n → α) × (Fin n → β), if ¬ good p then J.pmf p else 0) =
        ∑ z : Fin n → α × β, if ¬ good (e z) then (iidDist J1 n).pmf z else 0 := by
      symm
      exact Fintype.sum_equiv e _ _ fun z => by
        by_cases hg : good (e z)
        · simp [hg]
        · simp only [hg, not_false_eq_true, ite_true]
          exact (jointOfChannel_iidChannel_pmf P W n (e z).1 (e z).2).symm
    rw [hsum_eq]
    have hle_tail : (∑ z : Fin n → α × β, if ¬ good (e z) then (iidDist J1 n).pmf z else 0) ≤
        ∑ z : Fin n → α × β,
          if (1 / (n : ℝ)) * (∑ i : Fin n, infoDensity P W (z i).1 (z i).2) -
              expectDist J1 (fun q => infoDensity P W q.1 q.2) ≥ δ
          then (iidDist J1 n).pmf z else 0 := by
      refine Finset.sum_le_sum fun z _ => ?_
      by_cases hz : 0 < (iidDist J1 n).pmf z
      · have hJp : 0 < J.pmf (e z) := by
          change 0 < (jointOfChannel (iidDist P n) (iidChannel W n)).pmf (e z)
          rw [jointOfChannel_iidChannel_pmf]; exact hz
        have hsum_i := (infoDensity_iidChannel_eq_sum P W n (e z).1 (e z).2 hJp).2
        have hmean_eq : expectDist J1 (fun q => infoDensity P W q.1 q.2) = I :=
          expectDist_infoDensity_eq_mutualInfo P W
        by_cases hng : ¬ good (e z)
        · have hgt : (n : ℝ) * (I + δ) < ∑ i : Fin n, infoDensity P W (z i).1 (z i).2 := by
            have := not_le.mp hng; rwa [hsum_i] at this
          have hge : (1 / (n : ℝ)) * (∑ i : Fin n, infoDensity P W (z i).1 (z i).2) -
              expectDist J1 (fun q => infoDensity P W q.1 q.2) ≥ δ := by
            rw [hmean_eq]
            have : I + δ < (1 / (n : ℝ)) * (∑ i : Fin n, infoDensity P W (z i).1 (z i).2) := by
              rw [one_div, lt_inv_mul_iff₀ hn_pos]; exact hgt
            linarith
          simp only [hng, not_false_eq_true, ite_true]
          have hge' : δ ≤ (↑n)⁻¹ * ∑ i : Fin n, infoDensity P W (z i).1 (z i).2 -
              expectDist J1 (fun q => infoDensity P W q.1 q.2) := by
            have := hge; rw [one_div] at this; exact this
          simp [hge']
        · simp only [hng, ite_false]
          split_ifs <;> [exact ((iidDist J1 n).nonneg z); exact le_rfl]
      · have h0 : (iidDist J1 n).pmf z = 0 := le_antisymm (not_lt.mp hz) ((iidDist J1 n).nonneg z)
        simp [h0]
    exact hle_tail.trans (hoeffding_iid_probDist J1 hn hB hδ_pos.le (fun q hq => by
      rw [expectDist_infoDensity_eq_mutualInfo]; exact hbnd q hq))
  calc expectDist (iidDist (iidDist P n) N)
          (fun c => klDivergence (codebookMixture hN (iidChannel W n) c)
            (iidDist (outputMarginal P W) n))
      ≤ expectDist J (fun p => log2 (1 + likelihoodRatio (iidDist P n) (iidChannel W n) p.1 p.2 / (N : ℝ))) := hbase
    _ ≤ ∑ p : (Fin n → α) × (Fin n → β),
          ((if good p then J.pmf p * ((2 : ℝ) ^ (-(n : ℝ) * δ) / Real.log 2) else 0) +
           (if ¬ good p then J.pmf p * ((n : ℝ) * (B + |I|) + 1) else 0)) := by
        unfold expectDist; refine Finset.sum_le_sum fun p _ => ?_
        by_cases hp : 0 < J.pmf p
        · by_cases hgp : good p
          · simp only [hgp, not_true_eq_false, ite_true, ite_false, add_zero]
            exact mul_le_mul_of_nonneg_left (hgood_bound p hp hgp) hp.le
          · simp only [hgp, not_false_eq_true, ite_true, ite_false, zero_add]
            exact mul_le_mul_of_nonneg_left (hbad_bound p hp hgp) hp.le
        · have h0 : J.pmf p = 0 := le_antisymm (not_lt.mp hp) (J.nonneg p)
          simp [h0]
    _ = (∑ p, if good p then J.pmf p else 0) * ((2 : ℝ) ^ (-(n : ℝ) * δ) / Real.log 2) +
        (∑ p, if ¬ good p then J.pmf p else 0) * ((n : ℝ) * (B + |I|) + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
        congr 1 <;> exact Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
    _ ≤ 1 * ((2 : ℝ) ^ (-(n : ℝ) * δ) / Real.log 2) +
        Real.exp (-(n : ℝ) * δ ^ 2 / (2 * B ^ 2)) * ((n : ℝ) * (B + |I|) + 1) := by
        have hgood_le1 : (∑ p, if good p then J.pmf p else 0) ≤ 1 :=
          (Finset.sum_le_sum fun p _ => by split_ifs <;> [exact le_rfl; exact J.nonneg p]).trans J.sum_one.le
        have h1_nn : 0 ≤ (2 : ℝ) ^ (-(n : ℝ) * δ) / Real.log 2 := by positivity
        have h2_nn : 0 ≤ (n : ℝ) * (B + |I|) + 1 := by positivity
        exact add_le_add (mul_le_mul_of_nonneg_right hgood_le1 h1_nn)
          (mul_le_mul_of_nonneg_right hbad_prob h2_nn)
    _ = (2 : ℝ) ^ (-(n : ℝ) * δ) / Real.log 2 +
        ((n : ℝ) * (B + |I|) + 1) * Real.exp (-(n : ℝ) * δ ^ 2 / (2 * B ^ 2)) := by ring

/-! ### 3. Proposition 1(b): BSS Reverse-KL Achievability -/

/-- Joint law `(X, U, Y)` on `Bool × Bool × Bool` with `U ~ Bern(1/2)`,
`X = U ⊕ E₁` (`E₁ ~ Bern(p)`), `Y = U ⊕ E₂` (`E₂ ~ Bern(q)`), independent. -/
noncomputable def bssJoint (p q : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    ProbDist (Bool × Bool × Bool) where
  pmf t := (1 / 2 : ℝ) *
    (if t.1 = t.2.1 then 1 - p else p) *
    (if t.2.2 = t.2.1 then 1 - q else q)
  nonneg t := mul_nonneg
    (mul_nonneg (by norm_num) (by split_ifs <;> linarith [hp.1, hp.2]))
    (by split_ifs <;> linarith [hq.1, hq.2])
  sum_one := by
    change ∑ t : Bool × Bool × Bool, (1 / 2 : ℝ) *
      (if t.1 = t.2.1 then 1 - p else p) *
      (if t.2.2 = t.2.1 then 1 - q else q) = 1
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num; ring

/-- **Proposition 1(b) — BSS Reverse-KL Achievability:**
For all `R, Rc, Pper ≥ 0`, setting `p := h₂⁻¹((1 - R)_+)` and `q := h₂⁻¹((1 - R - Rc - Pper)_+)`,
the distribution `bssJoint p q` satisfies `P_X = P_Y = Bern(1/2)`, `X - U - Y`,
`I(X; U) ≤ R`, `D(P_Y ‖ P_X) + [I(Y; U) - (R + Rc)]_+ ≤ Pper`, and
`P(X ≠ Y) = p ★ q = bssF (max (1 - R) 0) (max (1 - R - Rc - Pper) 0)`. -/
theorem bss_rkl_achievability {R Rc Pper : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hP : 0 ≤ Pper) :
    let px := max (1 - R) 0
    let py := max (1 - R - Rc - Pper) 0
    ∃ (J : ProbDist (Bool × Bool × Bool)),
      J.map (fun t => t.1) = ProbDist.uniform (α := Bool) ∧
      J.map (fun t => t.2.2) = ProbDist.uniform (α := Bool) ∧
      IsMarkovChain J ∧
      mutualInfo (J.map (fun t => (t.1, t.2.1))) ≤ R ∧
      klDivergence (J.map (fun t => t.2.2)) (ProbDist.uniform (α := Bool)) +
        max (mutualInfo (J.map (fun t => (t.2.2, t.2.1))) - (R + Rc)) 0 ≤ Pper ∧
      (∑ t : Bool × Bool × Bool, if t.1 ≠ t.2.2 then J.pmf t else 0) = bssF px py := by
  intro px py
  have hpx_mem : px ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_right _ _, max_le (by linarith) (by norm_num)⟩
  have hpy_mem : py ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_right _ _, max_le (by linarith) (by norm_num)⟩
  set p := invBinaryEntropy px
  set q := invBinaryEntropy py
  have hp_half : p ∈ Set.Icc (0 : ℝ) (1 / 2) := invBinaryEntropy_mem_Icc hpx_mem.1 hpx_mem.2
  have hq_half : q ∈ Set.Icc (0 : ℝ) (1 / 2) := invBinaryEntropy_mem_Icc hpy_mem.1 hpy_mem.2
  have hp_mem : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp_half.1, hp_half.2.trans (by norm_num)⟩
  have hq_mem : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hq_half.1, hq_half.2.trans (by norm_num)⟩
  let J := bssJoint p q hp_mem hq_mem
  have hX : J.map (fun t => t.1) = ProbDist.uniform (α := Bool) := by
    apply probDist_ext'; intro x
    rw [probDist_map_pmf]
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
    cases x <;> (simp [J, bssJoint, ProbDist.uniform, Fintype.card_bool]; ring)
  have hY : J.map (fun t => t.2.2) = ProbDist.uniform (α := Bool) := by
    apply probDist_ext'; intro y
    rw [probDist_map_pmf]
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
    cases y <;> (simp [J, bssJoint, ProbDist.uniform, Fintype.card_bool]; ring)
  have hMC : IsMarkovChain J := by
    unfold IsMarkovChain
    rw [condMutualInfo_eq_zero_iff]
    apply probDist_ext'; rintro ⟨x, y, u⟩
    have hQ : (J.map (fun t => (t.1, t.2.2, t.2.1))).pmf (x, y, u) = J.pmf (x, u, y) := by
      rw [probDist_map_pmf]
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
      cases x <;> cases y <;> cases u <;> simp
    have hQxz : ((J.map (fun t => (t.1, t.2.2, t.2.1))).map (fun t => (t.1, t.2.2))).pmf (x, u) =
        (1 / 2 : ℝ) * (if x = u then 1 - p else p) := by
      rw [map_comp_eq, probDist_map_pmf]
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
      cases x <;> cases u <;> (simp [J, bssJoint]; ring)
    have hQyz : ((J.map (fun t => (t.1, t.2.2, t.2.1))).map (fun t => (t.2.1, t.2.2))).pmf (y, u) =
        (1 / 2 : ℝ) * (if y = u then 1 - q else q) := by
      rw [map_comp_eq, probDist_map_pmf]
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
      cases y <;> cases u <;> (simp [J, bssJoint]; ring)
    have hQz : ((J.map (fun t => (t.1, t.2.2, t.2.1))).map (fun t => t.2.2)).pmf u = 1 / 2 := by
      rw [map_comp_eq, probDist_map_pmf]
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
      cases u <;> (simp [J, bssJoint]; ring)
    rw [hQ]
    change J.pmf (x, u, y) = if ((J.map (fun t => (t.1, t.2.2, t.2.1))).map (fun t => t.2.2)).pmf u = 0
      then 0 else ((J.map (fun t => (t.1, t.2.2, t.2.1))).map (fun t => (t.1, t.2.2))).pmf (x, u) *
        ((J.map (fun t => (t.1, t.2.2, t.2.1))).map (fun t => (t.2.1, t.2.2))).pmf (y, u) /
        ((J.map (fun t => (t.1, t.2.2, t.2.1))).map (fun t => t.2.2)).pmf u
    rw [hQxz, hQyz, hQz, ite_eq_right (by norm_num)]
    unfold J bssJoint; ring
  have hmi_helper : ∀ (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) (A : ProbDist (Bool × Bool)),
      (∀ a u : Bool, A.pmf (a, u) = (1 / 2 : ℝ) * (if a = u then 1 - r else r)) →
      mutualInfo A = 1 - binaryEntropy r := by
    intro r hr A hA
    have hfst : A.fst = ProbDist.uniform (α := Bool) := by
      apply probDist_ext'; intro a
      change ∑ u : Bool, A.pmf (a, u) = (ProbDist.uniform (α := Bool)).pmf a
      rw [Fintype.sum_bool, hA, hA]; cases a <;> (simp [ProbDist.uniform, Fintype.card_bool]; ring)
    have hsnd : A.snd = ProbDist.uniform (α := Bool) := by
      apply probDist_ext'; intro u
      change ∑ a : Bool, A.pmf (a, u) = (ProbDist.uniform (α := Bool)).pmf u
      rw [Fintype.sum_bool, hA, hA]; cases u <;> (simp [ProbDist.uniform, Fintype.card_bool]; ring)
    have hHu : shannonEntropy (ProbDist.uniform (α := Bool)) = 1 := by
      unfold shannonEntropy ProbDist.uniform negPLogP log2
      rw [Fintype.sum_bool]
      simp only [Fintype.card_bool, Nat.cast_ofNat, one_div]
      rw [ite_eq_right (by norm_num), Real.log_inv]
      have hne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
      field_simp; ring
    have hneg_half : ∀ s : ℝ, 0 ≤ s → negPLogP ((1 / 2 : ℝ) * s) = (1 / 2 : ℝ) * (s + negPLogP s) := by
      intro s hs
      unfold negPLogP
      by_cases hs0 : s = 0
      · simp [hs0]
      · have hsp : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
        rw [ite_eq_right (not_le.mpr (mul_pos (by norm_num) hsp)), ite_eq_right (not_le.mpr hsp)]
        unfold log2
        rw [Real.log_mul (by norm_num) (ne_of_gt hsp), one_div, Real.log_inv]
        have hne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
        field_simp; ring
    have hHjoint : shannonEntropy A = 1 + binaryEntropy r := by
      unfold shannonEntropy binaryEntropy
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_bool, hA]
      simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
      rw [hneg_half (1 - r) (by linarith [hr.2]), hneg_half r hr.1]
      ring
    unfold mutualInfo; rw [hfst, hsnd, hHu, hHjoint]; ring
  have hmi_x : mutualInfo (J.map (fun t => (t.1, t.2.1))) = 1 - px := by
    rw [hmi_helper p hp_mem _ (fun a u => by
      rw [probDist_map_pmf]
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
      cases a <;> cases u <;> (simp [J, bssJoint]; ring))]
    rw [binaryEntropy_invBinaryEntropy hpx_mem.1 hpx_mem.2]
  have hmi_y : mutualInfo (J.map (fun t => (t.2.2, t.2.1))) = 1 - py := by
    rw [hmi_helper q hq_mem _ (fun a u => by
      rw [probDist_map_pmf]
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
      cases a <;> cases u <;> (simp [J, bssJoint]; ring))]
    rw [binaryEntropy_invBinaryEntropy hpy_mem.1 hpy_mem.2]
  have hkl_zero : klDivergence (ProbDist.uniform (α := Bool)) (ProbDist.uniform (α := Bool)) = 0 := by
    unfold klDivergence; simp [log2]
  have hdist : (∑ t : Bool × Bool × Bool, if t.1 ≠ t.2.2 then J.pmf t else 0) = bssF px py := by
    unfold bssF binaryConv J bssJoint
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp; ring
  refine ⟨J, hX, hY, hMC, ?_, ?_, hdist⟩
  · rw [hmi_x]; linarith [le_max_left (1 - R) 0]
  · rw [hY, hkl_zero, zero_add, hmi_y]
    exact max_le (by linarith [le_max_left (1 - R - Rc - Pper) 0]) hP

/-! ### 4. Proposition 2(a): Normalized Forward KL Collapse (DMS) -/

/-- **Proposition 2(a) (`prop:collapse`, DMS normalized forward KL collapse):**
Mixing any reconstruction `Q_n` on `Fin n → α` with `P_X^{⊗n}` at weight `ε = 1/n`
produces `Y_n = (1 - 1/n) Q_n + (1/n) P_X^{⊗n}` satisfying
`0 ≤ (1/n) D(P_X^{⊗n} ‖ Y_n) ≤ log₂(n) / n`, while changing any bounded distortion
`0 ≤ d ≤ d_max` by at most `d_max / n`. -/
theorem prop_collapse_a_dms {α : Type*} [Fintype α] {n : ℕ} (hn : 0 < n)
    (P : ProbDist α) (Q : ProbDist (Fin n → α)) :
    let ε : ℝ := 1 / (n : ℝ)
    have hε0 : 0 ≤ ε := by positivity
    have hε1 : ε ≤ 1 := by
      dsimp only [ε]; exact div_le_one_of_le₀ (by exact_mod_cast hn) (by positivity)
    let M : ProbDist (Fin n → α) :=
      { pmf := fun y => (1 - ε) * Q.pmf y + ε * (iidDist P n).pmf y
        nonneg := fun y => add_nonneg (mul_nonneg (by linarith) (Q.nonneg y))
          (mul_nonneg hε0 ((iidDist P n).nonneg y))
        sum_one := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Q.sum_one, (iidDist P n).sum_one]
          ring }
    0 ≤ (1 / (n : ℝ)) * klDivergence (iidDist P n) M ∧
    (1 / (n : ℝ)) * klDivergence (iidDist P n) M ≤ log2 (n : ℝ) / (n : ℝ) ∧
    tvDistance M Q ≤ 1 / (n : ℝ) := by
  intro ε hε0 hε1 M
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hε_pos : 0 < ε := by positivity
  have hac : AbsCont (iidDist P n) M := fun y hM0 => by
    by_contra hne
    have hpos : 0 < (iidDist P n).pmf y := lt_of_le_of_ne ((iidDist P n).nonneg y) (Ne.symm hne)
    have : ε * (iidDist P n).pmf y ≤ M.pmf y := by
      dsimp only [M]; linarith [mul_nonneg (sub_nonneg.mpr hε1) (Q.nonneg y)]
    linarith [mul_pos hε_pos hpos]
  have hnn : 0 ≤ (1 / (n : ℝ)) * klDivergence (iidDist P n) M :=
    mul_nonneg (by positivity) (klDivergence_nonneg (iidDist P n) M hac)
  have hkl_le : klDivergence (iidDist P n) M ≤ log2 (n : ℝ) := by
    rw [klDivergence_eq_sum']
    calc ∑ y : Fin n → α, (iidDist P n).pmf y * log2 ((iidDist P n).pmf y / M.pmf y)
        ≤ ∑ y : Fin n → α, (iidDist P n).pmf y * log2 (n : ℝ) := by
          refine Finset.sum_le_sum fun y _ => ?_
          by_cases hy : 0 < (iidDist P n).pmf y
          · apply mul_le_mul_of_nonneg_left _ hy.le
            have hM_ge : ε * (iidDist P n).pmf y ≤ M.pmf y := by
              dsimp only [M]; linarith [mul_nonneg (sub_nonneg.mpr hε1) (Q.nonneg y)]
            have hM_pos : 0 < M.pmf y := lt_of_lt_of_le (mul_pos hε_pos hy) hM_ge
            have hratio_le : (iidDist P n).pmf y / M.pmf y ≤ (n : ℝ) := by
              rw [div_le_iff₀ hM_pos]
              calc (iidDist P n).pmf y = (n : ℝ) * (ε * (iidDist P n).pmf y) := by
                    dsimp only [ε]; field_simp
                _ ≤ (n : ℝ) * M.pmf y := mul_le_mul_of_nonneg_left hM_ge hn_pos.le
            unfold log2
            exact div_le_div_of_nonneg_right
              (Real.log_le_log (div_pos hy hM_pos) hratio_le) (Real.log_pos one_lt_two).le
          · have h0 : (iidDist P n).pmf y = 0 := le_antisymm (not_lt.mp hy) ((iidDist P n).nonneg y)
            simp [h0]
      _ = log2 (n : ℝ) := by rw [← Finset.sum_mul, (iidDist P n).sum_one, one_mul]
  have htv_le : tvDistance M Q ≤ ε := by
    unfold tvDistance
    calc (1 / 2 : ℝ) * ∑ y : Fin n → α, |M.pmf y - Q.pmf y|
        = (1 / 2 : ℝ) * ∑ y : Fin n → α, ε * |(iidDist P n).pmf y - Q.pmf y| := by
          congr 1; refine Finset.sum_congr rfl fun y _ => ?_
          have : M.pmf y - Q.pmf y = ε * ((iidDist P n).pmf y - Q.pmf y) := by dsimp only [M]; ring
          rw [this, abs_mul, abs_of_nonneg hε0]
      _ ≤ (1 / 2 : ℝ) * (ε * ∑ y : Fin n → α, ((iidDist P n).pmf y + Q.pmf y)) := by
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hε0) (by norm_num)
          refine Finset.sum_le_sum fun y _ => ?_
          calc |(iidDist P n).pmf y - Q.pmf y|
              ≤ |(iidDist P n).pmf y| + |Q.pmf y| := abs_sub _ _
            _ = (iidDist P n).pmf y + Q.pmf y := by
                rw [abs_of_nonneg ((iidDist P n).nonneg y), abs_of_nonneg (Q.nonneg y)]
      _ = ε := by rw [Finset.sum_add_distrib, (iidDist P n).sum_one, Q.sum_one]; ring
  exact ⟨hnn, by simpa [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_left hkl_le (by positivity : (0 : ℝ) ≤ 1 / n), htv_le⟩

/-! ### 5. Theorem 2 (`thm:dms-rkl`, Single-Letter Converse) -/

/-- **Theorem 2 (`thm:dms-rkl`, single-letter converse):**
For any `n ≥ 1`, finite alphabet `α`, auxiliary `L`, and joint law `J` on
`(Fin n → α) × L × (Fin n → α)` satisfying `X^n ~ P^{⊗n}`, `X^n - L - Y^n`,
`I(X^n; L) ≤ n R`, `I(Y^n; L) ≤ n (R + R_c)`, and `D(P_{Y^n} ‖ P^{⊗n}) ≤ n P_n`:
the time-shared triple `U := (L, T)`, `X := X_T`, `Y := Y_T` (`T ~ Unif(Fin n)`) satisfies
1. `P_X = P`,
2. `X - U - Y`,
3. `I(X; U) ≤ R`,
4. `D(P_Y ‖ P) + max (I(Y; U) - (R + R_c)) 0 ≤ P_n`,
5. `E[d(X, Y)] = (1/n) ∑ₜ E[d(Xₜ, Yₜ)]`. -/
theorem thm_dms_rkl_converse {α L : Type*} [Fintype α] [Fintype L]
    {n : ℕ} (hn : 0 < n) (P : ProbDist α)
    (J : ProbDist ((Fin n → α) × L × (Fin n → α)))
    {R Rc Pn : ℝ} (d : α → α → ℝ)
    (hX : J.map (fun t => t.1) = iidDist P n)
    (hMC : IsMarkovChain J)
    (hIX : mutualInfo (J.map (fun t => (t.1, t.2.1))) ≤ (n : ℝ) * R)
    (hIY : mutualInfo (J.map (fun t => (t.2.2, t.2.1))) ≤ (n : ℝ) * (R + Rc))
    (hP : klDivergence (J.map (fun t => t.2.2)) (iidDist P n) ≤ (n : ℝ) * Pn)
    (hac : AbsCont (J.map (fun t => t.2.2)) (iidDist P n)) :
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let Jt : ProbDist (α × (L × Fin n) × α) :=
      (J.prod (ProbDist.uniform (α := Fin n))).map
        (fun p => (p.1.1 p.2, (p.1.2.1, p.2), p.1.2.2 p.2))
    Jt.map (fun t => t.1) = P ∧
    IsMarkovChain Jt ∧
    mutualInfo (Jt.map (fun t => (t.1, t.2.1))) ≤ R ∧
    klDivergence (Jt.map (fun t => t.2.2)) P +
      max (mutualInfo (Jt.map (fun t => (t.2.2, t.2.1))) - (R + Rc)) 0 ≤ Pn ∧
    expectDist Jt (fun t => d t.1 t.2.2) =
      (1 / (n : ℝ)) * expectDist J (fun t => ∑ i : Fin n, d (t.1 i) (t.2.2 i)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  intro Jt
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let QX : ProbDist ((Fin n → α) × L) := J.map (fun t => (t.1, t.2.1))
  let QY : ProbDist ((Fin n → α) × L) := J.map (fun t => (t.2.2, t.2.1))
  have hQX_fst : QX.fst = iidDist P n := by
    rw [probDist_fst_eq_map']; unfold QX; rw [map_comp_eq]; exact hX
  have hQY_fst : QY.fst = J.map (fun t => t.2.2) := by
    rw [probDist_fst_eq_map']; unfold QY; rw [map_comp_eq]; rfl
  have hJtX_eq : Jt.map (fun t => (t.1, t.2.1)) = timeShareDist hn QX := by
    unfold Jt timeShareDist QX
    rw [map_comp_eq]
    have h1 := probDist_prod_map_fst J (ProbDist.uniform (α := Fin n)) (fun t => (t.1, t.2.1))
    calc (J.prod (ProbDist.uniform (α := Fin n))).map
            ((fun p : ((Fin n → α) × L) × Fin n => (p.1.1 p.2, (p.1.2, p.2))) ∘
              (fun p => ((p.1.1, p.1.2.1), p.2)))
        = ((J.prod (ProbDist.uniform (α := Fin n))).map (fun p => ((p.1.1, p.1.2.1), p.2))).map
            (fun p => (p.1.1 p.2, (p.1.2, p.2))) := (map_comp_eq _ _ _).symm
      _ = ((J.map (fun t => (t.1, t.2.1))).prod (ProbDist.uniform (α := Fin n))).map
            (fun p => (p.1.1 p.2, (p.1.2, p.2))) := by rw [h1]
  have hJtY_eq : Jt.map (fun t => (t.2.2, t.2.1)) = timeShareDist hn QY := by
    unfold Jt timeShareDist QY
    have h1 := probDist_prod_map_fst J (ProbDist.uniform (α := Fin n)) (fun t => (t.2.2, t.2.1))
    rw [map_comp_eq]
    calc (J.prod (ProbDist.uniform (α := Fin n))).map
            ((fun p : ((Fin n → α) × L) × Fin n => (p.1.1 p.2, (p.1.2, p.2))) ∘
              (fun p => ((p.1.2.2, p.1.2.1), p.2)))
        = ((J.prod (ProbDist.uniform (α := Fin n))).map (fun p => ((p.1.2.2, p.1.2.1), p.2))).map
            (fun p => (p.1.1 p.2, (p.1.2, p.2))) := (map_comp_eq _ _ _).symm
      _ = ((J.map (fun t => (t.2.2, t.2.1))).prod (ProbDist.uniform (α := Fin n))).map
            (fun p => (p.1.1 p.2, (p.1.2, p.2))) := by rw [h1]
  -- Apply Lemma 1 (discrete) to `QX` and `QY`
  have hkl_zero_n : klDivergence (iidDist P n) (iidDist P n) = 0 := by
    unfold klDivergence; simp [log2]
  have hX_sl := single_letter_kl_discrete hn QX P (by rw [hQX_fst]; exact fun _ h => h)
  have hY_sl := single_letter_kl_discrete hn QY P (by rw [hQY_fst]; exact hac)
  have hkl_X_nn : 0 ≤ klDivergence (timeShareDist hn QX).fst P := by
    refine klDivergence_nonneg _ _ fun a hPa => ?_
    unfold timeShareDist ProbDist.fst ProbDist.map
    refine Finset.sum_eq_zero fun ⟨l, t⟩ _ => Finset.sum_eq_zero fun ⟨⟨x, l'⟩, t'⟩ _ => ?_
    split_ifs with h
    · simp only [Prod.mk.injEq] at h
      have h0 : (iidDist P n).pmf x = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ t') (h.1.symm ▸ hPa)
      have hqx0 : QX.pmf (x, l') = 0 := le_antisymm
        ((Finset.single_le_sum (fun m _ => QX.nonneg (x, m)) (Finset.mem_univ l')).trans
          (show QX.fst.pmf x ≤ 0 by rw [hQX_fst, h0]))
        (QX.nonneg (x, l'))
      simp [ProbDist.prod, hqx0]
    · rfl
  have hkl_X_zero : klDivergence (timeShareDist hn QX).fst P = 0 := by
    have hup := hX_sl.2
    rw [hQX_fst, hkl_zero_n, mul_zero] at hup
    exact le_antisymm hup hkl_X_nn
  have hX_T : Jt.map (fun t => t.1) = P := by
    have hfst : Jt.map (fun t => t.1) = (timeShareDist hn QX).fst := by
      rw [← hJtX_eq, probDist_fst_eq_map']; symm; rw [map_comp_eq]; rfl
    rw [hfst]
    apply (klDivergence_eq_zero_iff (timeShareDist hn QX).fst P ?_).mp hkl_X_zero
    intro a hPa
    unfold timeShareDist ProbDist.fst ProbDist.map
    refine Finset.sum_eq_zero fun ⟨l, t⟩ _ => Finset.sum_eq_zero fun ⟨⟨x, l'⟩, t'⟩ _ => ?_
    split_ifs with h
    · simp only [Prod.mk.injEq] at h
      have h0 : (iidDist P n).pmf x = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ t') (h.1.symm ▸ hPa)
      have hqx0 : QX.pmf (x, l') = 0 := le_antisymm
        ((Finset.single_le_sum (fun m _ => QX.nonneg (x, m)) (Finset.mem_univ l')).trans
          (show QX.fst.pmf x ≤ 0 by rw [hQX_fst, h0]))
        (QX.nonneg (x, l'))
      simp [ProbDist.prod, hqx0]
    · rfl
  have hIX_T : mutualInfo (Jt.map (fun t => (t.1, t.2.1))) ≤ R := by
    rw [hJtX_eq]
    have h1 := hX_sl.1
    rw [hkl_X_zero, add_zero, hQX_fst, hkl_zero_n, mul_zero, add_zero] at h1
    calc mutualInfo (timeShareDist hn QX)
        ≤ (1 / (n : ℝ)) * mutualInfo QX := h1
      _ ≤ (1 / (n : ℝ)) * ((n : ℝ) * R) := mul_le_mul_of_nonneg_left hIX (by positivity)
      _ = R := by field_simp
  have hP_T : klDivergence (Jt.map (fun t => t.2.2)) P +
      max (mutualInfo (Jt.map (fun t => (t.2.2, t.2.1))) - (R + Rc)) 0 ≤ Pn := by
    have hfstY : Jt.map (fun t => t.2.2) = (timeShareDist hn QY).fst := by
      rw [← hJtY_eq, probDist_fst_eq_map']; symm; rw [map_comp_eq]; rfl
    rw [hfstY, hJtY_eq]
    have h1 : klDivergence (timeShareDist hn QY).fst P ≤ Pn := by
      calc klDivergence (timeShareDist hn QY).fst P
          ≤ (1 / (n : ℝ)) * klDivergence QY.fst (iidDist P n) := hY_sl.2
        _ = (1 / (n : ℝ)) * klDivergence (J.map (fun t => t.2.2)) (iidDist P n) := by rw [hQY_fst]
        _ ≤ (1 / (n : ℝ)) * ((n : ℝ) * Pn) := mul_le_mul_of_nonneg_left hP (by positivity)
        _ = Pn := by field_simp
    have h2 : klDivergence (timeShareDist hn QY).fst P + mutualInfo (timeShareDist hn QY) ≤ (R + Rc) + Pn := by
      calc klDivergence (timeShareDist hn QY).fst P + mutualInfo (timeShareDist hn QY)
          = mutualInfo (timeShareDist hn QY) + klDivergence (timeShareDist hn QY).fst P := add_comm _ _
        _ ≤ (1 / (n : ℝ)) * mutualInfo QY + (1 / (n : ℝ)) * klDivergence QY.fst (iidDist P n) := hY_sl.1
        _ ≤ (1 / (n : ℝ)) * ((n : ℝ) * (R + Rc)) + (1 / (n : ℝ)) * ((n : ℝ) * Pn) := by
            rw [hQY_fst]; exact add_le_add (mul_le_mul_of_nonneg_left hIY (by positivity))
              (mul_le_mul_of_nonneg_left hP (by positivity))
        _ = (R + Rc) + Pn := by field_simp
    rcases le_total (mutualInfo (timeShareDist hn QY) - (R + Rc)) 0 with h | h
    · rw [max_eq_right h, add_zero]; exact h1
    · rw [max_eq_left h]; linarith
  -- Markov chain `X_T - (L, T) - Y_T` inherits from `X^n - L - Y^n`
  have hMC_T : IsMarkovChain Jt := by
    unfold IsMarkovChain
    rw [condMutualInfo_eq_zero_iff]
    let Q := J.map (fun t => (t.1, t.2.2, t.2.1))
    have hci := (condMutualInfo_eq_zero_iff Q).mp hMC
    have hJ_fact : ∀ x y : Fin n → α, ∀ l : L,
        J.pmf (x, l, y) = if QY.snd.pmf l = 0 then 0 else
          QX.pmf (x, l) * QY.pmf (y, l) / QY.snd.pmf l := by
      intro x y l
      have hQpmf : Q.pmf (x, y, l) = J.pmf (x, l, y) := by
        unfold Q; rw [probDist_map_pmf, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single l]
          · rw [Finset.sum_eq_single y]
            · simp
            · intro y' _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro l' _ hne; exact Finset.sum_eq_zero fun y' _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x' _ hne; exact Finset.sum_eq_zero fun l' _ => Finset.sum_eq_zero fun y' _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hxz : Q.map (fun t => (t.1, t.2.2)) = QX := by unfold Q QX; rw [map_comp_eq]; rfl
      have hyz : Q.map (fun t => (t.2.1, t.2.2)) = QY := by unfold Q QY; rw [map_comp_eq]; rfl
      have hz : Q.map (fun t => t.2.2) = QY.snd := by
        rw [probDist_snd_eq_map']; unfold Q QY; rw [map_comp_eq, map_comp_eq]; rfl
      have := congrArg (fun d => d.pmf (x, y, l)) hci
      rw [hQpmf] at this
      change J.pmf (x, l, y) = if (Q.map (fun t => t.2.2)).pmf l = 0 then 0 else
        (Q.map (fun t => (t.1, t.2.2))).pmf (x, l) * (Q.map (fun t => (t.2.1, t.2.2))).pmf (y, l) /
        (Q.map (fun t => t.2.2)).pmf l at this
      rwa [hxz, hyz, hz] at this
    apply probDist_ext'; rintro ⟨a, b, l, t⟩
    have hJtQ_pmf : (Jt.map (fun s => (s.1, s.2.2, s.2.1))).pmf (a, b, l, t) =
        (1 / (n : ℝ)) * ∑ x : Fin n → α, ∑ y : Fin n → α,
          if x t = a ∧ y t = b then J.pmf (x, l, y) else 0 := by
      unfold Jt; rw [map_comp_eq, probDist_map_pmf]
      rw [Fintype.sum_prod_type]
      simp_rw [ProbDist.prod, ProbDist.uniform, Fintype.card_fin]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      rw [Finset.sum_eq_single l]
      · refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single t]
        · by_cases h : x t = a ∧ y t = b <;> simp [h] <;> ring
        · intro t' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro l' _ hne
        exact Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun t' _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hJtxz : ((Jt.map (fun s => (s.1, s.2.2, s.2.1))).map (fun s => (s.1, s.2.2))).pmf (a, l, t) =
        (1 / (n : ℝ)) * ∑ x : Fin n → α, if x t = a then QX.pmf (x, l) else 0 := by
      rw [map_comp_eq]
      change (Jt.map (fun s => (s.1, s.2.1))).pmf (a, l, t) = _
      rw [hJtX_eq]; unfold timeShareDist; rw [probDist_map_pmf]
      rw [Fintype.sum_prod_type]; simp_rw [ProbDist.prod, ProbDist.uniform, Fintype.card_fin]
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single l]
      · rw [Finset.sum_eq_single t]
        · by_cases h : x t = a <;> simp [h] <;> ring
        · intro t' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro l' _ hne; exact Finset.sum_eq_zero fun t' _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hJtyz : ((Jt.map (fun s => (s.1, s.2.2, s.2.1))).map (fun s => (s.2.1, s.2.2))).pmf (b, l, t) =
        (1 / (n : ℝ)) * ∑ y : Fin n → α, if y t = b then QY.pmf (y, l) else 0 := by
      rw [map_comp_eq]
      change (Jt.map (fun s => (s.2.2, s.2.1))).pmf (b, l, t) = _
      rw [hJtY_eq]; unfold timeShareDist; rw [probDist_map_pmf]
      rw [Fintype.sum_prod_type]; simp_rw [ProbDist.prod, ProbDist.uniform, Fintype.card_fin]
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single l]
      · rw [Finset.sum_eq_single t]
        · by_cases h : y t = b <;> simp [h] <;> ring
        · intro t' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro l' _ hne; exact Finset.sum_eq_zero fun t' _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hJtz : ((Jt.map (fun s => (s.1, s.2.2, s.2.1))).map (fun s => s.2.2)).pmf (l, t) =
        (1 / (n : ℝ)) * QY.snd.pmf l := by
      rw [map_comp_eq]
      change (Jt.map (fun s => s.2.1)).pmf (l, t) = _
      rw [show Jt.map (fun s => s.2.1) = (Jt.map (fun s => (s.2.2, s.2.1))).snd by
            symm; rw [probDist_snd_eq_map', map_comp_eq]; rfl, hJtY_eq]
      have hsub : ∀ b' : α, (timeShareDist hn QY).pmf (b', l, t) =
          (1 / (n : ℝ)) * ∑ y : Fin n → α, if y t = b' then QY.pmf (y, l) else 0 := by
        intro b'
        unfold timeShareDist; rw [probDist_map_pmf]
        rw [Fintype.sum_prod_type]; simp_rw [ProbDist.prod, ProbDist.uniform, Fintype.card_fin]
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single l]
        · rw [Finset.sum_eq_single t]
          · by_cases h : y t = b' <;> simp [h] <;> ring
          · intro t' _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro l' _ hne; exact Finset.sum_eq_zero fun t' _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      change ∑ b' : α, (timeShareDist hn QY).pmf (b', l, t) = (1 / (n : ℝ)) * QY.snd.pmf l
      simp_rw [hsub]
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      change ∑ y : Fin n → α, ∑ b' : α, (if y t = b' then QY.pmf (y, l) else 0) = ∑ y : Fin n → α, QY.pmf (y, l)
      exact Finset.sum_congr rfl fun y _ => by simp
    rw [hJtQ_pmf]
    change (1 / (n : ℝ)) * ∑ x : Fin n → α, ∑ y : Fin n → α, (if x t = a ∧ y t = b then J.pmf (x, l, y) else 0) =
      if ((Jt.map (fun s => (s.1, s.2.2, s.2.1))).map (fun s => s.2.2)).pmf (l, t) = 0 then 0 else
        ((Jt.map (fun s => (s.1, s.2.2, s.2.1))).map (fun s => (s.1, s.2.2))).pmf (a, l, t) *
        ((Jt.map (fun s => (s.1, s.2.2, s.2.1))).map (fun s => (s.2.1, s.2.2))).pmf (b, l, t) /
        ((Jt.map (fun s => (s.1, s.2.2, s.2.1))).map (fun s => s.2.2)).pmf (l, t)
    rw [hJtxz, hJtyz, hJtz]
    by_cases hl : QY.snd.pmf l = 0
    · simp [hl, hJ_fact]
    · have hne_lt : (1 / (n : ℝ)) * QY.snd.pmf l ≠ 0 := mul_ne_zero (by positivity) hl
      rw [ite_eq_right hne_lt]
      simp_rw [hJ_fact, ite_eq_right hl]
      have hfac : ∑ x : Fin n → α, ∑ y : Fin n → α,
          (if x t = a ∧ y t = b then QX.pmf (x, l) * QY.pmf (y, l) / QY.snd.pmf l else 0) =
          (∑ x : Fin n → α, if x t = a then QX.pmf (x, l) else 0) *
          (∑ y : Fin n → α, if y t = b then QY.pmf (y, l) else 0) / QY.snd.pmf l := by
        rw [Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hx : x t = a <;> by_cases hy : y t = b <;> simp [hx, hy]
      rw [hfac]
      have hinv : (1 / (n : ℝ)) ≠ 0 := by positivity
      field_simp
  have hd_eq : expectDist Jt (fun t => d t.1 t.2.2) =
      (1 / (n : ℝ)) * expectDist J (fun t => ∑ i : Fin n, d (t.1 i) (t.2.2 i)) := by
    unfold expectDist
    calc ∑ s : α × (L × Fin n) × α, Jt.pmf s * d s.1 s.2.2
        = ∑ s : α × (L × Fin n) × α,
            (∑ p : ((Fin n → α) × L × (Fin n → α)) × Fin n,
              if (p.1.1 p.2, (p.1.2.1, p.2), p.1.2.2 p.2) = s
              then (J.prod (ProbDist.uniform (α := Fin n))).pmf p else 0) * d s.1 s.2.2 :=
          Finset.sum_congr rfl fun s _ => by congr 1; convert probDist_map_pmf _ _ s
      _ = ∑ s : α × (L × Fin n) × α,
            ∑ p : ((Fin n → α) × L × (Fin n → α)) × Fin n,
              if (p.1.1 p.2, (p.1.2.1, p.2), p.1.2.2 p.2) = s
              then (J.prod (ProbDist.uniform (α := Fin n))).pmf p * d s.1 s.2.2 else 0 :=
          Finset.sum_congr rfl fun s _ => by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
      _ = ∑ p : ((Fin n → α) × L × (Fin n → α)) × Fin n,
            (J.prod (ProbDist.uniform (α := Fin n))).pmf p * d (p.1.1 p.2) (p.1.2.2 p.2) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun p _ => by simp
      _ = (1 / (n : ℝ)) * ∑ j : (Fin n → α) × L × (Fin n → α),
            J.pmf j * ∑ i : Fin n, d (j.1 i) (j.2.2 i) := by
          rw [Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp_rw [ProbDist.prod, ProbDist.uniform, Fintype.card_fin]
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
  exact ⟨hX_T, hMC_T, hIX_T, hP_T, hd_eq⟩

end InfoTheory.PaperProofs.RdpLimitedCommonRandomness
