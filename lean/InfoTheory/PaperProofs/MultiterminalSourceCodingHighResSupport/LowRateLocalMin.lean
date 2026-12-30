import InfoTheory.PaperProofs.MultiterminalSourceCodingHighResSupport.LowRateBranches

/-!
# Appendix A (Part 2): Local Minimization & Exact Single-Letter Berger–Tung Curve Near `D = 1/2`

Proves **Theorem 5(2)** (`exact_lowrate_bt_curve`) via Appendix A Steps 1–4:
1. Two-point bilinear reduction of the dual Lagrangian `J_λ(A, B) = S - λ F_ρ`.
2. Step 2: Bias convexity in the two-encoder neighborhood (`S(a, b, c, d) ≥ 2 φ(m) - φ(ρ m²)`).
3. Step 3: Opposite-sign hinge bound and strict optimality of `B ≡ 0` in the one-encoder neighborhood.
4. Step 1 & 4: Subsequence localization on the compact normalized box and primal recovery of
   the exact single-letter Berger–Tung sum-rate curve `R_sum^{BT}(D, D)` for `ε ∈ (0, ε₀(ρ))`.
-/

open scoped BigOperators
open Real Set Filter InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Problems.MultiterminalSourceCoding

namespace InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes

/-! ### 1. Centered Two-Point Law Parametrization -/

/-- Positive-side probability `P = a₋ / (a₊ + a₋)` (`0` when `a₊ = a₋ = 0`). -/
noncomputable def twoPtP (ap am : ℝ) : ℝ :=
  if ap + am = 0 then 0 else am / (ap + am)

/-- Negative-side probability `1 - P = a₊ / (a₊ + a₋)` (`1` when `a₊ = a₋ = 0`). -/
noncomputable def twoPtQ (ap am : ℝ) : ℝ :=
  if ap + am = 0 then 1 else ap / (ap + am)

lemma twoPtP_nonneg {ap am : ℝ} (h1 : 0 ≤ ap) (h2 : 0 ≤ am) : 0 ≤ twoPtP ap am := by
  unfold twoPtP; split_ifs with h
  · exact le_rfl
  · exact div_nonneg h2 (by linarith)

lemma twoPtQ_nonneg {ap am : ℝ} (h1 : 0 ≤ ap) (h2 : 0 ≤ am) : 0 ≤ twoPtQ ap am := by
  unfold twoPtQ; split_ifs with h
  · exact zero_le_one
  · exact div_nonneg h1 (by linarith)

lemma twoPtP_add_twoPtQ {ap am : ℝ} (h1 : 0 ≤ ap) (h2 : 0 ≤ am) :
    twoPtP ap am + twoPtQ ap am = 1 := by
  unfold twoPtP twoPtQ; split_ifs with h
  · ring
  · rw [← add_div, add_comm, div_self h]

lemma twoPt_mean_zero {ap am : ℝ} (h1 : 0 ≤ ap) (h2 : 0 ≤ am) :
    twoPtP ap am * ap + twoPtQ ap am * (-am) = 0 := by
  unfold twoPtP twoPtQ; split_ifs with h
  · have h1' : ap = 0 := by linarith
    have h2' : am = 0 := by linarith
    simp [h1', h2']
  · field_simp [h]; ring

lemma twoPt_var {ap am : ℝ} (h1 : 0 ≤ ap) (h2 : 0 ≤ am) :
    twoPtP ap am * ap ^ 2 + twoPtQ ap am * (-am) ^ 2 = ap * am := by
  unfold twoPtP twoPtQ; split_ifs with h
  · have h1' : ap = 0 := by linarith
    have h2' : am = 0 := by linarith
    simp [h1', h2']
  · field_simp [h]

lemma twoPt_l1 {ap am : ℝ} (h1 : 0 ≤ ap) (h2 : 0 ≤ am) :
    twoPtP ap am * |ap| + twoPtQ ap am * |-am| =
      if ap + am = 0 then 0 else 2 * ap * am / (ap + am) := by
  rw [abs_of_nonneg h1, abs_neg, abs_of_nonneg h2]
  unfold twoPtP twoPtQ; split_ifs with h
  · have h1' : ap = 0 := by linarith
    have h2' : am = 0 := by linarith
    simp [h1', h2']
  · field_simp [h]; ring

/-- Rate `E[φ_nats(A)]` of a centered two-point law `(ap, am)`. -/
noncomputable def twoPtRate (ap am : ℝ) : ℝ :=
  twoPtP ap am * phiNats ap + twoPtQ ap am * phiNats am

/-- Mutual information `E_⊗[ψ_nats(ρ A B)]` of two centered two-point laws. -/
noncomputable def twoPtMI (ρ ap am bp bm : ℝ) : ℝ :=
  twoPtP ap am * twoPtP bp bm * psiNats (ρ * ap * bp) +
  twoPtP ap am * twoPtQ bp bm * psiNats (-(ρ * ap * bm)) +
  twoPtQ ap am * twoPtP bp bm * psiNats (-(ρ * am * bp)) +
  twoPtQ ap am * twoPtQ bp bm * psiNats (ρ * am * bm)

/-- Sum rate `S = E[φ(A)] + E[φ(B)] - I(U₁; U₂)` (in nats) of two centered two-point laws. -/
noncomputable def twoPtS (ρ ap am bp bm : ℝ) : ℝ :=
  twoPtRate ap am + twoPtRate bp bm - twoPtMI ρ ap am bp bm

/-- Advantage `F_ρ = E_⊗[|A + ρ B| + |ρ A + B|]` of two centered two-point laws. -/
noncomputable def twoPtF (ρ ap am bp bm : ℝ) : ℝ :=
  twoPtP ap am * twoPtP bp bm * (|ap + ρ * bp| + |ρ * ap + bp|) +
  twoPtP ap am * twoPtQ bp bm * (|ap - ρ * bm| + |ρ * ap - bm|) +
  twoPtQ ap am * twoPtP bp bm * (|-am + ρ * bp| + |-ρ * am + bp|) +
  twoPtQ ap am * twoPtQ bp bm * (|-am - ρ * bm| + |-ρ * am - bm|)

/-- Dual Lagrangian `J_λ(A, B) = S - λ F_ρ` of two centered two-point laws. -/
noncomputable def twoPtJ (ρ lam ap am bp bm : ℝ) : ℝ :=
  twoPtS ρ ap am bp bm - lam * twoPtF ρ ap am bp bm

/-- **Bilinear two-point reduction:** Any lower bound `M ≤ twoPtJ ρ lam ap am bp bm` over
    `ap, am, bp, bm ∈ [0, 1]` holds for ALL finitely supported zero-mean laws `(A, B)` on `[-1, 1]`. -/
theorem twoPt_bilinear_reduction {U₁ U₂ : Type} [Fintype U₁] [Fintype U₂]
    {ρ lam M : ℝ} (P₁ : ProbDist U₁) (P₂ : ProbDist U₂)
    (a : U₁ → ℝ) (b : U₂ → ℝ)
    (ha : ∀ u₁, -1 ≤ a u₁ ∧ a u₁ ≤ 1) (hb : ∀ u₂, -1 ≤ b u₂ ∧ b u₂ ≤ 1)
    (ha0 : ∑ u₁ : U₁, P₁.pmf u₁ * a u₁ = 0)
    (hb0 : ∑ u₂ : U₂, P₂.pmf u₂ * b u₂ = 0)
    (hM : ∀ ap am bp bm : ℝ, ap ∈ Icc (0 : ℝ) 1 → am ∈ Icc (0 : ℝ) 1 →
      bp ∈ Icc (0 : ℝ) 1 → bm ∈ Icc (0 : ℝ) 1 → M ≤ twoPtJ ρ lam ap am bp bm) :
    M ≤ (∑ u₁ : U₁, P₁.pmf u₁ * phiNats (a u₁)) +
        (∑ u₂ : U₂, P₂.pmf u₂ * phiNats (b u₂)) -
        (∑ u₁ : U₁, ∑ u₂ : U₂, P₁.pmf u₁ * P₂.pmf u₂ * psiNats (ρ * a u₁ * b u₂)) -
        lam * (∑ u₁ : U₁, ∑ u₂ : U₂, P₁.pmf u₁ * P₂.pmf u₂ *
          (|a u₁ + ρ * b u₂| + |ρ * a u₁ + b u₂|)) := by
  -- Step 1: Any finitely supported zero-mean law `(P, a)` on `[-1, 1]` is a convex combination of
  -- centered two-point laws on `[-1, 1]` (exact identity for ANY function `f : ℝ → ℝ`)!
  have hdecomp : ∀ {W : Type} [Fintype W] (P : ProbDist W) (x : W → ℝ),
      (∀ w, -1 ≤ x w ∧ x w ≤ 1) → (∑ w : W, P.pmf w * x w = 0) →
      ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (ap am : I → ℝ),
        (∀ i, 0 ≤ w i) ∧ (∑ i : I, w i = 1) ∧
        (∀ i, ap i ∈ Icc (0 : ℝ) 1 ∧ am i ∈ Icc (0 : ℝ) 1) ∧
        (∀ f : ℝ → ℝ, ∑ u : W, P.pmf u * f (x u) =
          ∑ i : I, w i * (twoPtP (ap i) (am i) * f (ap i) + twoPtQ (ap i) (am i) * f (-am i))) := by
    intro W _ P x hx hx0
    classical
    let Spos := Finset.univ.filter (fun u : W => 0 < x u)
    let Sneg := Finset.univ.filter (fun u : W => x u < 0)
    let Szero := Finset.univ.filter (fun u : W => x u = 0)
    set m := ∑ u ∈ Spos, P.pmf u * x u
    have hm_neg : ∑ v ∈ Sneg, P.pmf v * (-x v) = m := by
      have hpart : ∑ u : W, P.pmf u * x u =
          (∑ u ∈ Spos, P.pmf u * x u) + (∑ u ∈ Sneg, P.pmf u * x u) + (∑ u ∈ Szero, P.pmf u * x u) := by
        have h1 : Finset.univ = Spos ∪ (Sneg ∪ Szero) := by
          ext u; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff, Spos, Sneg, Szero]
          rcases lt_trichotomy (x u) 0 with h | h | h <;> tauto
        have hd1 : Disjoint Spos (Sneg ∪ Szero) := by
          rw [Finset.disjoint_left]; intro u hu hv
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, Spos, Sneg, Szero] at hu hv
          rcases hv with h | h <;> linarith
        have hd2 : Disjoint Sneg Szero := by
          rw [Finset.disjoint_left]; intro u hu hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sneg, Szero] at hu hv; linarith
        rw [h1, Finset.sum_union hd1, Finset.sum_union hd2]; ring
      have hzero : ∑ u ∈ Szero, P.pmf u * x u = 0 :=
        Finset.sum_eq_zero fun u hu => by
          have : x u = 0 := (Finset.mem_filter.mp hu).2; simp [this]
      have hsum_neg : ∑ v ∈ Sneg, P.pmf v * (-x v) = -(∑ v ∈ Sneg, P.pmf v * x v) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun v _ => by ring
      linarith
    by_cases hm0 : m = 0
    · -- All mass is on `x u = 0`: return single atom `(0, 0)`!
      refine ⟨Unit, inferInstance, fun _ => 1, fun _ => 0, fun _ => 0,
        fun _ => zero_le_one, by simp, fun _ => ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, fun f => ?_⟩
      have hpos0 : ∀ u ∈ Spos, P.pmf u = 0 := by
        intro u hu
        have hxpos : 0 < x u := (Finset.mem_filter.mp hu).2
        have hmul0 : P.pmf u * x u = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun u' hu' =>
            mul_nonneg (P.nonneg u') (Finset.mem_filter.mp hu').2.le).mp hm0 u hu
        exact (mul_eq_zero.mp hmul0).resolve_right hxpos.ne'
      have hneg0 : ∀ v ∈ Sneg, P.pmf v = 0 := by
        intro v hv
        have hxneg : 0 < -x v := neg_pos.mpr (Finset.mem_filter.mp hv).2
        have hmul0 : P.pmf v * (-x v) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun v' hv' =>
            mul_nonneg (P.nonneg v') (neg_pos.mpr (Finset.mem_filter.mp hv').2).le).mp (by linarith) v hv
        exact (mul_eq_zero.mp hmul0).resolve_right hxneg.ne'
      have hall : ∀ u : W, P.pmf u * f (x u) = P.pmf u * f 0 := by
        intro u
        rcases lt_trichotomy (x u) 0 with h | h | h
        · rw [hneg0 u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)]; simp
        · rw [h]
        · rw [hpos0 u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)]; simp
      simp_rw [hall, ← Finset.sum_mul, P.sum_one, one_mul]
      simp [twoPtP, twoPtQ]
    · have hcoe : ∀ (S : Finset W) (f : W → ℝ), ∑ x : S, f x.1 = ∑ x ∈ S, f x :=
        fun S f => Finset.sum_coe_sort S f
      have hm_pos : 0 < m := lt_of_le_of_ne
        (Finset.sum_nonneg fun u hu => mul_nonneg (P.nonneg u) (Finset.mem_filter.mp hu).2.le)
        (Ne.symm hm0)
      -- Index type: `Option (Spos × Sneg)` (`none` for `Szero`, `some (u, v)` for `(x u, -x v)`)
      refine ⟨Option (Spos × Sneg), inferInstance,
        fun o => match o with
          | none => ∑ u ∈ Szero, P.pmf u
          | some (u, v) => P.pmf u.1 * P.pmf v.1 * (x u.1 + (-x v.1)) / m,
        fun o => match o with | none => 0 | some (u, _) => x u.1,
        fun o => match o with | none => 0 | some (_, v) => -x v.1,
        ?_, ?_, ?_, ?_⟩
      · intro o; rcases o with _ | ⟨u, v⟩
        · exact Finset.sum_nonneg fun u _ => P.nonneg u
        · have hu : 0 < x u.1 := (Finset.mem_filter.mp u.2).2
          have hv : 0 < -x v.1 := neg_pos.mpr (Finset.mem_filter.mp v.2).2
          exact div_nonneg (mul_nonneg (mul_nonneg (P.nonneg _) (P.nonneg _)) (by linarith)) hm_pos.le
      · rw [Fintype.sum_option]
        have hpair : ∑ p : Spos × Sneg, P.pmf p.1.1 * P.pmf p.2.1 * (x p.1.1 + -x p.2.1) / m =
            (∑ u ∈ Spos, P.pmf u) + (∑ v ∈ Sneg, P.pmf v) := by
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_coe_sort Spos (fun u => ∑ v : Sneg, P.pmf u * P.pmf v.1 * (x u + -x v.1) / m)]
          refine (Finset.sum_congr rfl fun u _ => Finset.sum_coe_sort Sneg (fun v => P.pmf u * P.pmf v * (x u + -x v) / m)).trans ?_
          have hexp : ∀ u ∈ Spos, ∑ v ∈ Sneg, P.pmf u * P.pmf v * (x u + -x v) / m =
              P.pmf u * x u * (∑ v ∈ Sneg, P.pmf v) / m + P.pmf u * (∑ v ∈ Sneg, P.pmf v * (-x v)) / m := by
            intro u _
            rw [← Finset.sum_div, ← add_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            congr 1; refine Finset.sum_congr rfl fun v _ => by ring
          rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, hm_neg]
          have h1 : ∑ u ∈ Spos, P.pmf u * x u * (∑ v ∈ Sneg, P.pmf v) / m = ∑ v ∈ Sneg, P.pmf v := by
            rw [← Finset.sum_div, ← Finset.sum_mul]; field_simp [hm_pos.ne']; dsimp only [m]; ring
          have h2 : ∑ u ∈ Spos, P.pmf u * m / m = ∑ u ∈ Spos, P.pmf u := by
            refine Finset.sum_congr rfl fun u _ => by field_simp [hm_pos.ne']
          rw [h1, h2]; ring
        rw [hpair]
        have hpart : (∑ u ∈ Szero, P.pmf u) + ((∑ u ∈ Spos, P.pmf u) + (∑ v ∈ Sneg, P.pmf v)) =
            ∑ u : W, P.pmf u := by
          have h1 : Finset.univ = Szero ∪ (Spos ∪ Sneg) := by
            ext u; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff, Spos, Sneg, Szero]
            rcases lt_trichotomy (x u) 0 with h | h | h <;> tauto
          have hd1 : Disjoint Szero (Spos ∪ Sneg) := by
            rw [Finset.disjoint_left]; intro u hu hv
            simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, Spos, Sneg, Szero] at hu hv
            rcases hv with h | h <;> linarith
          have hd2 : Disjoint Spos Sneg := by
            rw [Finset.disjoint_left]; intro u hu hv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Spos, Sneg] at hu hv; linarith
          rw [h1, Finset.sum_union hd1, Finset.sum_union hd2]
        rw [hpart, P.sum_one]
      · intro o; rcases o with _ | ⟨u, v⟩
        · exact ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
        · have hu : 0 < x u.1 := (Finset.mem_filter.mp u.2).2
          have hv : x v.1 < 0 := (Finset.mem_filter.mp v.2).2
          exact ⟨⟨hu.le, (hx u.1).2⟩, ⟨by linarith, by linarith [(hx v.1).1]⟩⟩
      · intro f
        rw [Fintype.sum_option]
        have hzero_term : (∑ u ∈ Szero, P.pmf u) * (twoPtP 0 0 * f 0 + twoPtQ 0 0 * f (-0)) =
            ∑ u ∈ Szero, P.pmf u * f (x u) := by
          simp only [twoPtP, twoPtQ, add_zero, ↓reduceIte, zero_mul, one_mul, neg_zero, zero_add]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2]
        have hpair_term : ∑ p : Spos × Sneg,
            (P.pmf p.1.1 * P.pmf p.2.1 * (x p.1.1 + -x p.2.1) / m) *
            (twoPtP (x p.1.1) (-x p.2.1) * f (x p.1.1) + twoPtQ (x p.1.1) (-x p.2.1) * f (-(-x p.2.1))) =
            (∑ u ∈ Spos, P.pmf u * f (x u)) + (∑ v ∈ Sneg, P.pmf v * f (x v)) := by
          rw [Fintype.sum_prod_type]
          have hsimp : ∀ u : Spos, ∑ v : Sneg,
              (P.pmf u.1 * P.pmf v.1 * (x u.1 + -x v.1) / m) *
              (twoPtP (x u.1) (-x v.1) * f (x u.1) + twoPtQ (x u.1) (-x v.1) * f (-(-x v.1))) =
              P.pmf u.1 * f (x u.1) * (∑ v ∈ Sneg, P.pmf v * (-x v)) / m +
              P.pmf u.1 * x u.1 * (∑ v ∈ Sneg, P.pmf v * f (x v)) / m := by
            intro u
            rw [Finset.sum_coe_sort Sneg (fun v => (P.pmf u.1 * P.pmf v * (x u.1 + -x v) / m) * (twoPtP (x u.1) (-x v) * f (x u.1) + twoPtQ (x u.1) (-x v) * f (-(-x v))))]
            have hterm : ∀ v ∈ Sneg,
                (P.pmf u.1 * P.pmf v * (x u.1 + -x v) / m) *
                (twoPtP (x u.1) (-x v) * f (x u.1) + twoPtQ (x u.1) (-x v) * f (-(-x v))) =
                (P.pmf u.1 * f (x u.1) * (P.pmf v * (-x v)) + P.pmf u.1 * x u.1 * (P.pmf v * f (x v))) / m := by
              intro v hv
              have hne : x u.1 + -x v ≠ 0 := by
                have := (Finset.mem_filter.mp u.2).2; have := (Finset.mem_filter.mp hv).2; linarith
              unfold twoPtP twoPtQ
              rw [if_neg hne, if_neg hne, neg_neg]
              field_simp [hne, hm_pos.ne']
            rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_add_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum, add_div]
          simp_rw [hsimp]
          rw [Finset.sum_coe_sort Spos (fun u => P.pmf u * f (x u) * (∑ v ∈ Sneg, P.pmf v * -x v) / m + P.pmf u * x u * (∑ v ∈ Sneg, P.pmf v * f (x v)) / m)]
          simp_rw [Finset.sum_add_distrib, hm_neg]
          have h1 : ∑ u ∈ Spos, P.pmf u * f (x u) * m / m = ∑ u ∈ Spos, P.pmf u * f (x u) :=
            Finset.sum_congr rfl fun u _ => by field_simp [hm_pos.ne']
          have h2 : ∑ u ∈ Spos, P.pmf u * x u * (∑ v ∈ Sneg, P.pmf v * f (x v)) / m =
              ∑ v ∈ Sneg, P.pmf v * f (x v) := by
            rw [← Finset.sum_div, ← Finset.sum_mul]; field_simp [hm_pos.ne']; dsimp only [m]; ring
          rw [h1, h2]
        rw [hzero_term, hpair_term]
        have h1 : Finset.univ = Szero ∪ (Spos ∪ Sneg) := by
          ext u; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff, Spos, Sneg, Szero]
          rcases lt_trichotomy (x u) 0 with h | h | h <;> tauto
        have hd1 : Disjoint Szero (Spos ∪ Sneg) := by
          rw [Finset.disjoint_left]; intro u hu hv
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, Spos, Sneg, Szero] at hu hv
          rcases hv with h | h <;> linarith
        have hd2 : Disjoint Spos Sneg := by
          rw [Finset.disjoint_left]; intro u hu hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Spos, Sneg] at hu hv; linarith
        conv_lhs => rw [h1, Finset.sum_union hd1, Finset.sum_union hd2]
  -- Apply `hdecomp` to `(P₁, a)` and `(P₂, b)`!
  obtain ⟨I₁, _, w₁, ap, am, hw₁_nn, hw₁_sum, hap_mem, hdec₁⟩ := hdecomp P₁ a ha ha0
  obtain ⟨I₂, _, w₂, bp, bm, hw₂_nn, hw₂_sum, hbp_mem, hdec₂⟩ := hdecomp P₂ b hb hb0
  have hphi₁ := hdec₁ phiNats
  have hphi₂ := hdec₂ phiNats
  have hbi : ∀ g : ℝ → ℝ → ℝ,
      ∑ u₁ : U₁, ∑ u₂ : U₂, P₁.pmf u₁ * P₂.pmf u₂ * g (a u₁) (b u₂) =
      ∑ i : I₁, ∑ j : I₂, w₁ i * w₂ j *
        (twoPtP (ap i) (am i) * twoPtP (bp j) (bm j) * g (ap i) (bp j) +
         twoPtP (ap i) (am i) * twoPtQ (bp j) (bm j) * g (ap i) (-bm j) +
         twoPtQ (ap i) (am i) * twoPtP (bp j) (bm j) * g (-am i) (bp j) +
         twoPtQ (ap i) (am i) * twoPtQ (bp j) (bm j) * g (-am i) (-bm j)) := by
    intro g
    have h1 : ∀ u₁ : U₁, ∑ u₂ : U₂, P₁.pmf u₁ * P₂.pmf u₂ * g (a u₁) (b u₂) =
        P₁.pmf u₁ * ∑ j : I₂, w₂ j *
          (twoPtP (bp j) (bm j) * g (a u₁) (bp j) + twoPtQ (bp j) (bm j) * g (a u₁) (-bm j)) := by
      intro u₁
      rw [← hdec₂ (g (a u₁)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun u₂ _ => by ring
    simp_rw [h1]
    rw [hdec₁ (fun x => ∑ j : I₂, w₂ j *
      (twoPtP (bp j) (bm j) * g x (bp j) + twoPtQ (bp j) (bm j) * g x (-bm j)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hpsi := hbi (fun x y => psiNats (ρ * x * y))
  have hF := hbi (fun x y => |x + ρ * y| + |ρ * x + y|)
  have htot : (∑ u₁ : U₁, P₁.pmf u₁ * phiNats (a u₁)) +
      (∑ u₂ : U₂, P₂.pmf u₂ * phiNats (b u₂)) -
      (∑ u₁ : U₁, ∑ u₂ : U₂, P₁.pmf u₁ * P₂.pmf u₂ * psiNats (ρ * a u₁ * b u₂)) -
      lam * (∑ u₁ : U₁, ∑ u₂ : U₂, P₁.pmf u₁ * P₂.pmf u₂ *
        (|a u₁ + ρ * b u₂| + |ρ * a u₁ + b u₂|)) =
      ∑ i : I₁, ∑ j : I₂, w₁ i * w₂ j * twoPtJ ρ lam (ap i) (am i) (bp j) (bm j) := by
    rw [hphi₁, hphi₂, hpsi, hF]
    have h1 : ∑ i : I₁, w₁ i * (twoPtP (ap i) (am i) * phiNats (ap i) + twoPtQ (ap i) (am i) * phiNats (-am i)) =
        ∑ i : I₁, ∑ j : I₂, w₁ i * w₂ j * twoPtRate (ap i) (am i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum, hw₂_sum, mul_one]
      unfold twoPtRate; rw [phiNats_neg]
    have h2 : ∑ j : I₂, w₂ j * (twoPtP (bp j) (bm j) * phiNats (bp j) + twoPtQ (bp j) (bm j) * phiNats (-bm j)) =
        ∑ i : I₁, ∑ j : I₂, w₁ i * w₂ j * twoPtRate (bp j) (bm j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : ∑ i : I₁, w₁ i * w₂ j * twoPtRate (bp j) (bm j) =
          (∑ i : I₁, w₁ i) * (w₂ j * twoPtRate (bp j) (bm j)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, hw₁_sum, one_mul]; unfold twoPtRate; rw [phiNats_neg]
    rw [h1, h2, Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold twoPtJ twoPtS twoPtMI twoPtF
    have hn1 : ρ * ap i * -bm j = -(ρ * ap i * bm j) := by ring
    have hn2 : ρ * -am i * bp j = -(ρ * am i * bp j) := by ring
    have hn3 : ρ * -am i * -bm j = ρ * am i * bm j := by ring
    have hn4 : ap i + ρ * -bm j = ap i - ρ * bm j := by ring
    have hn5 : ρ * ap i + -bm j = ρ * ap i - bm j := by ring
    have hn6 : ρ * -am i + bp j = -ρ * am i + bp j := by ring
    have hn7 : -am i + ρ * -bm j = -am i - ρ * bm j := by ring
    have hn8 : ρ * -am i + -bm j = -ρ * am i - bm j := by ring
    rw [hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8]; ring
  rw [htot]
  calc M = ∑ i : I₁, ∑ j : I₂, w₁ i * w₂ j * M := by
        have h1 : ∀ i : I₁, ∑ j : I₂, w₁ i * w₂ j * M = w₁ i * M := fun i => by
          rw [← Finset.sum_mul, ← Finset.mul_sum, hw₂_sum, mul_one]
        simp_rw [h1, ← Finset.sum_mul, hw₁_sum, one_mul]
    _ ≤ ∑ i : I₁, ∑ j : I₂, w₁ i * w₂ j * twoPtJ ρ lam (ap i) (am i) (bp j) (bm j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left
            (hM _ _ _ _ (hap_mem i).1 (hap_mem i).2 (hbp_mem j).1 (hbp_mem j).2)
            (mul_nonneg (hw₁_nn i) (hw₂_nn j))

/-! ### 2. Step 3 of Appendix A: Pointwise `B = 0` Bound & Opposite-Sign Hinge Bound -/

/-- Pointwise bound: `phiNats x - u * |x| ≥ -ln cosh(u)` for all `x ∈ [-1, 1]` and `u ≥ 0`. -/
theorem phiNats_sub_linear_ge_neg_log_cosh {x u : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) (hu : 0 ≤ u) :
    -Real.log (Real.cosh u) ≤ phiNats x - u * |x| := by
  suffices h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → -Real.log (Real.cosh u) ≤ phiNats t - u * t by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; exact h x hx hx2
    · rw [abs_of_nonpos hx, ← phiNats_neg x]; exact h (-x) (by linarith) (by linarith)
  intro t ht0 ht1
  -- Set `x₀ = tanh u ∈ [0, 1)`. Then `phiNats(x₀) - u * x₀ = -ln cosh(u)` and `t ↦ phiNats t - u t`
  -- is decreasing on `[0, x₀]` and increasing on `[x₀, 1]`!
  set x₀ := Real.tanh u
  have hx₀_nn : 0 ≤ x₀ := by
    dsimp only [x₀]; rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr hu) (Real.cosh_pos u).le
  have hx₀_lt1 : x₀ < 1 := by
    dsimp only [x₀]; rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos u)]
    rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-u)]
  have h1px₀ : 1 + x₀ = Real.exp u / Real.cosh u := by
    dsimp only [x₀]; rw [Real.tanh_eq_sinh_div_cosh]
    have hch : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
    field_simp [hch]; rw [Real.sinh_eq, Real.cosh_eq]; ring
  have h1mx₀ : 1 - x₀ = Real.exp (-u) / Real.cosh u := by
    dsimp only [x₀]; rw [Real.tanh_eq_sinh_div_cosh]
    have hch : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
    field_simp [hch]; rw [Real.sinh_eq, Real.cosh_eq]; ring
  have hval_x₀ : phiNats x₀ - u * x₀ = -Real.log (Real.cosh u) := by
    rw [phiNats_eq_half_sum (by linarith) hx₀_lt1]
    have hl1 : Real.log (1 + x₀) = u - Real.log (Real.cosh u) := by
      rw [h1px₀, Real.log_div (Real.exp_pos u).ne' (Real.cosh_pos u).ne', Real.log_exp]
    have hl2 : Real.log (1 - x₀) = -u - Real.log (Real.cosh u) := by
      rw [h1mx₀, Real.log_div (Real.exp_pos (-u)).ne' (Real.cosh_pos u).ne', Real.log_exp]
    rw [hl1, hl2]; ring
  -- Show `phiNats t - u t ≥ phiNats x₀ - u x₀` using `artanh(t) = u` at `t = x₀`
  have hartanh_x₀ : (Real.log (1 + x₀) - Real.log (1 - x₀)) / 2 = u := by
    rw [h1px₀, h1mx₀, Real.log_div (Real.exp_pos u).ne' (Real.cosh_pos u).ne',
      Real.log_div (Real.exp_pos (-u)).ne' (Real.cosh_pos u).ne', Real.log_exp, Real.log_exp]
    ring
  rw [← hval_x₀]
  have hlt_case : ∀ s : ℝ, 0 ≤ s → s < 1 → phiNats x₀ - u * x₀ ≤ phiNats s - u * s := by
    intro s hs0 hs1
    let f : ℝ → ℝ := fun y =>
      ((1 + y) * Real.log (1 + y) + (1 - y) * Real.log (1 - y)) / 2 - u * y
    have hf_deriv : ∀ y ∈ Ico (0 : ℝ) 1,
        HasDerivAt f ((Real.log (1 + y) - Real.log (1 - y)) / 2 - u) y := by
      intro y hy
      have h1 : 0 < 1 + y := by linarith [hy.1]
      have h2 : 0 < 1 - y := by linarith [hy.2]
      have hA : HasDerivAt (fun z : ℝ => 1 + z) 1 y := (hasDerivAt_id y).const_add 1
      have hB : HasDerivAt (fun z : ℝ => 1 - z) (-1) y := by simpa using (hasDerivAt_id y).const_sub 1
      have hd1 : HasDerivAt (fun z => (1 + z) * Real.log (1 + z)) (Real.log (1 + y) + 1) y := by
        convert hA.mul (hA.log h1.ne') using 1; field_simp [h1.ne']
      have hd2 : HasDerivAt (fun z => (1 - z) * Real.log (1 - z)) (-Real.log (1 - y) - 1) y := by
        convert hB.mul (hB.log h2.ne') using 1; field_simp [h2.ne']; ring
      have hd3 : HasDerivAt (fun z : ℝ => u * z) u y := by simpa using (hasDerivAt_id y).const_mul u
      have htot := ((hd1.add hd2).div_const 2).sub hd3
      exact htot.congr_deriv (by ring)
    have hartanh_mono : MonotoneOn (fun y : ℝ => (Real.log (1 + y) - Real.log (1 - y)) / 2) (Ico 0 1) := by
      intro a ha b hb hab
      have h1 : Real.log (1 + a) ≤ Real.log (1 + b) := Real.log_le_log (by linarith [ha.1]) (by linarith)
      have h2 : Real.log (1 - b) ≤ Real.log (1 - a) := Real.log_le_log (by linarith [hb.2]) (by linarith)
      linarith
    rw [phiNats_eq_half_sum (by linarith) hx₀_lt1, phiNats_eq_half_sum (by linarith) hs1]
    rcases le_total x₀ s with hle | hle
    · have hmono : MonotoneOn f (Icc x₀ s) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc x₀ s)
          (fun y hy => (hf_deriv y ⟨le_trans hx₀_nn hy.1, lt_of_le_of_lt hy.2 hs1⟩).continuousAt.continuousWithinAt)
          (fun y hy => by rw [interior_Icc] at hy; exact (hf_deriv y ⟨le_trans hx₀_nn hy.1.le, lt_trans hy.2 hs1⟩).differentiableAt.differentiableWithinAt)
          (fun y hy => by
            rw [interior_Icc] at hy
            have hy' : y ∈ Ico (0 : ℝ) 1 := ⟨le_trans hx₀_nn hy.1.le, lt_trans hy.2 hs1⟩
            rw [(hf_deriv y hy').deriv, ← hartanh_x₀]
            linarith [hartanh_mono ⟨hx₀_nn, hx₀_lt1⟩ hy' hy.1.le])
      exact hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    · have hanti : AntitoneOn f (Icc s x₀) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc s x₀)
          (fun y hy => (hf_deriv y ⟨le_trans hs0 hy.1, lt_of_le_of_lt hy.2 hx₀_lt1⟩).continuousAt.continuousWithinAt)
          (fun y hy => by rw [interior_Icc] at hy; exact (hf_deriv y ⟨le_trans hs0 hy.1.le, lt_trans hy.2 hx₀_lt1⟩).differentiableAt.differentiableWithinAt)
          (fun y hy => by
            rw [interior_Icc] at hy
            have hy' : y ∈ Ico (0 : ℝ) 1 := ⟨le_trans hs0 hy.1.le, lt_trans hy.2 hx₀_lt1⟩
            rw [(hf_deriv y hy').deriv, ← hartanh_x₀]
            linarith [hartanh_mono hy' ⟨hx₀_nn, hx₀_lt1⟩ hy.2.le])
      exact hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  rcases ht1.eq_or_lt with rfl | htlt
  · -- Limit `s → 1⁻`
    have hcont : Continuous (fun s : ℝ => (Real.log 2 - Real.binEntropy ((1 + s) / 2)) - u * s) := by
      have h1 : Continuous (fun s : ℝ => Real.binEntropy ((1 + s) / 2)) :=
        Real.binEntropy_continuous.comp ((continuous_const.add continuous_id).div_const 2)
      exact (continuous_const.sub h1).sub (continuous_const.mul continuous_id)
    have hge : phiNats x₀ - u * x₀ ≤ (Real.log 2 - Real.binEntropy ((1 + 1) / 2)) - u * 1 := by
      refine ge_of_tendsto (hcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))) ?_
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with s hs
      have h := hlt_case s hs.1.le hs.2
      rw [phiNats_eq (by linarith [hs.1]) hs.2.le] at h
      exact h
    rw [phiNats_eq (by norm_num) le_rfl]; exact hge
  · exact hlt_case t ht0 htlt

/-- Elementary hinge quadratic bound: `2 max(y - h, 0) ≤ y² / (2 h)` for `h > 0`. -/
lemma hinge_quad_bound {y h : ℝ} (hh : 0 < h) :
    2 * max (y - h) 0 ≤ y ^ 2 / (2 * h) := by
  by_cases hy : y ≤ h
  · rw [max_eq_right (by linarith), mul_zero]; positivity
  · push Not at hy
    rw [max_eq_left (by linarith), le_div_iff₀ (by positivity : 0 < 2 * h)]
    nlinarith [sq_nonneg (y - 2 * h)]

/-- **Step 3 hinge bound:** For a centered two-point law `A = (ap, am)` with `h = min ap am > 0`
    and any centered two-point law `B = (bp, bm)`,
    `twoPtF ρ ap am bp bm - (1 + ρ) * E|A| ≤ (max P (1 - P) / (2 h)) * (ρ² + 1/ρ) * (bp * bm)`. -/
theorem one_encoder_hinge_bound {ρ ap am bp bm : ℝ} (hρ0 : 0 < ρ)
    (hap : 0 < ap) (ham : 0 < am) (hbp : 0 ≤ bp) (hbm : 0 ≤ bm) :
    twoPtF ρ ap am bp bm - (1 + ρ) * (twoPtP ap am * ap + twoPtQ ap am * am) ≤
      (max (twoPtP ap am) (twoPtQ ap am) / (2 * min ap am)) * (ρ ^ 2 + 1 / ρ) * (bp * bm) := by
  set P := twoPtP ap am
  set Q := twoPtQ ap am
  set Pb := twoPtP bp bm
  set Qb := twoPtQ bp bm
  set h := min ap am
  have hh : 0 < h := lt_min hap ham
  have hP0 : 0 ≤ P := twoPtP_nonneg hap.le ham.le
  have hQ0 : 0 ≤ Q := twoPtQ_nonneg hap.le ham.le
  have hPb0 : 0 ≤ Pb := twoPtP_nonneg hbp hbm
  have hQb0 : 0 ≤ Qb := twoPtQ_nonneg hbp hbm
  have hPbQ : Pb + Qb = 1 := twoPtP_add_twoPtQ hbp hbm
  have hBmean : Pb * bp + Qb * (-bm) = 0 := twoPt_mean_zero hbp hbm
  have hBvar : Pb * bp ^ 2 + Qb * (-bm) ^ 2 = bp * bm := twoPt_var hbp hbm
  -- Helper: for any `u > 0`, `E|A + u B| - E|A| ≤ (max P Q / (2 h)) * u² * (bp * bm)`!
  have hsingle : ∀ u : ℝ, 0 < u →
      (P * Pb * |ap + u * bp| + P * Qb * |ap - u * bm| +
       Q * Pb * |-am + u * bp| + Q * Qb * |-am - u * bm|) - (P * ap + Q * am) ≤
      (max P Q / (2 * h)) * u ^ 2 * (bp * bm) := by
    intro u hu
    -- Use `|x| = x + 2 max(-x, 0)` for `ap + u B` and `|x| = -x + 2 max(x, 0)` for `-am + u B`!
    have hid1 : ∀ x : ℝ, |x| = x + 2 * max (-x) 0 := fun x => by
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx, max_eq_right (by linarith)]; ring
      · rw [abs_of_nonpos hx, max_eq_left (by linarith)]; ring
    have hid2 : ∀ x : ℝ, |x| = -x + 2 * max x 0 := fun x => by
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx, max_eq_left hx]; ring
      · rw [abs_of_nonpos hx, max_eq_right hx]; ring
    have h1 : |ap + u * bp| = ap + u * bp := abs_of_pos (by nlinarith)
    have h4 : |-am - u * bm| = am + u * bm := by rw [abs_of_neg (by nlinarith)]; ring
    have h2 : |ap - u * bm| = (ap - u * bm) + 2 * max (u * bm - ap) 0 := by
      rw [hid1]; congr 2; ring
    have h3 : |-am + u * bp| = (am - u * bp) + 2 * max (u * bp - am) 0 := by
      rw [hid2, show -(-am + u * bp) = am - u * bp by ring, show -am + u * bp = u * bp - am by ring]
    have hlin : (P * Pb * (ap + u * bp) + P * Qb * (ap - u * bm) +
        Q * Pb * (am - u * bp) + Q * Qb * (am + u * bm)) - (P * ap + Q * am) = 0 := by
      have hA1 : P * Pb * ap + P * Qb * ap = P * ap := by linear_combination P * ap * hPbQ
      have hA2 : Q * Pb * am + Q * Qb * am = Q * am := by linear_combination Q * am * hPbQ
      have hB1 : P * Pb * (u * bp) - P * Qb * (u * bm) = 0 := by linear_combination P * u * hBmean
      have hB2 : -Q * Pb * (u * bp) + Q * Qb * (u * bm) = 0 := by linear_combination -Q * u * hBmean
      linarith
    have hdiff : (P * Pb * |ap + u * bp| + P * Qb * |ap - u * bm| +
        Q * Pb * |-am + u * bp| + Q * Qb * |-am - u * bm|) - (P * ap + Q * am) =
        P * Qb * (2 * max (u * bm - ap) 0) + Q * Pb * (2 * max (u * bp - am) 0) := by
      rw [h1, h2, h3, h4]; linarith
    rw [hdiff]
    have hb2 : 2 * max (u * bm - ap) 0 ≤ (u * bm) ^ 2 / (2 * h) :=
      le_trans (hinge_quad_bound hap) (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [min_le_left ap am]))
    have hb3 : 2 * max (u * bp - am) 0 ≤ (u * bp) ^ 2 / (2 * h) :=
      le_trans (hinge_quad_bound ham) (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [min_le_right ap am]))
    calc P * Qb * (2 * max (u * bm - ap) 0) + Q * Pb * (2 * max (u * bp - am) 0)
        ≤ max P Q * Qb * ((u * bm) ^ 2 / (2 * h)) + max P Q * Pb * ((u * bp) ^ 2 / (2 * h)) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left P Q) hQb0) hb2
              (by positivity) (mul_nonneg (le_trans hP0 (le_max_left P Q)) hQb0)
          · exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right P Q) hPb0) hb3
              (by positivity) (mul_nonneg (le_trans hQ0 (le_max_right P Q)) hPb0)
      _ = (max P Q / (2 * h)) * u ^ 2 * (Pb * bp ^ 2 + Qb * (-bm) ^ 2) := by ring
      _ = (max P Q / (2 * h)) * u ^ 2 * (bp * bm) := by rw [hBvar]
  have hs1 := hsingle ρ hρ0
  have hs2 := hsingle (1 / ρ) (by positivity)
  have hscale : (P * Pb * |ρ * ap + bp| + P * Qb * |ρ * ap - bm| +
      Q * Pb * |-ρ * am + bp| + Q * Qb * |-ρ * am - bm|) =
      ρ * (P * Pb * |ap + (1 / ρ) * bp| + P * Qb * |ap - (1 / ρ) * bm| +
        Q * Pb * |-am + (1 / ρ) * bp| + Q * Qb * |-am - (1 / ρ) * bm|) := by
    have hr : ∀ x y : ℝ, |ρ * x + y| = ρ * |x + (1 / ρ) * y| := fun x y => by
      rw [show ρ * x + y = ρ * (x + (1 / ρ) * y) by field_simp [hρ0.ne'], abs_mul, abs_of_pos hρ0]
    have hr1 : |ρ * ap + bp| = ρ * |ap + 1 / ρ * bp| := hr ap bp
    have hr2 : |ρ * ap - bm| = ρ * |ap - 1 / ρ * bm| := by simpa [mul_neg, ← sub_eq_add_neg] using hr ap (-bm)
    have hr3 : |-ρ * am + bp| = ρ * |-am + 1 / ρ * bp| := by simpa [mul_neg, neg_mul] using hr (-am) bp
    have hr4 : |-ρ * am - bm| = ρ * |-am - 1 / ρ * bm| := by simpa [mul_neg, neg_mul, ← sub_eq_add_neg] using hr (-am) (-bm)
    rw [hr1, hr2, hr3, hr4]; ring
  have h2' : (P * Pb * |ρ * ap + bp| + P * Qb * |ρ * ap - bm| +
      Q * Pb * |-ρ * am + bp| + Q * Qb * |-ρ * am - bm|) - ρ * (P * ap + Q * am) ≤
      (max P Q / (2 * h)) * (1 / ρ) * (bp * bm) := by
    rw [hscale]
    have := mul_le_mul_of_nonneg_left hs2 hρ0.le
    have heq : ρ * ((max P Q / (2 * h)) * (1 / ρ) ^ 2 * (bp * bm)) =
        (max P Q / (2 * h)) * (1 / ρ) * (bp * bm) := by field_simp [hρ0.ne']
    linarith
  unfold twoPtF
  dsimp only [P, Q, Pb, Qb] at hs1 h2' ⊢
  linarith

/-- Strict margin of the Step 3 hinge ratio on `[√2 - 1, 1]`:
    `(ρ² + 1 / ρ) / (4 * (1 + ρ)) < 1 / 2` for all `ρ ∈ [√2 - 1, 1]`. -/
theorem hinge_ratio_lt_half {ρ : ℝ} (hρ1 : Real.sqrt 2 - 1 ≤ ρ) (hρ2 : ρ ≤ 1) :
    (ρ ^ 2 + 1 / ρ) / (4 * (1 + ρ)) < 1 / 2 := by
  have hsq2 : (1.414 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hρ0 : 0 < ρ := by linarith
  rw [div_lt_iff₀ (by positivity : 0 < 4 * (1 + ρ))]
  -- Equivalent to `ρ² + 1/ρ < 2 + 2 ρ`, i.e., `ρ³ - 2 ρ² - 2 ρ + 1 < 0`,
  -- i.e. `2 ρ + 2 ρ² - ρ³ - 1 > 0` on `[√2 - 1, 1]`!
  suffices h : 0 < 2 * ρ + 2 * ρ ^ 2 - ρ ^ 3 - 1 by
    have hmul : ρ ^ 2 + 1 / ρ < 2 + 2 * ρ ↔ ρ ^ 3 + 1 < 2 * ρ + 2 * ρ ^ 2 := by
      constructor <;> intro hh
      · have := mul_lt_mul_of_pos_left hh hρ0; field_simp [hρ0.ne'] at this; linarith
      · have : ρ * (ρ ^ 2 + 1 / ρ) < ρ * (2 + 2 * ρ) := by field_simp [hρ0.ne']; linarith
        exact lt_of_mul_lt_mul_left this hρ0.le
    linarith [hmul.mpr (by linarith)]
  -- Derivative of `p(ρ) = 2 ρ + 2 ρ² - ρ³ - 1` is `2 + 4 ρ - 3 ρ² > 0` on `[0, 1]`!
  -- Even simpler: factor `2 ρ + 2 ρ² - ρ³ - 1 = (ρ - (√2 - 1)) * (...) + p(√2 - 1)`!
  -- At `t = √2 - 1`: `t² = 3 - 2√2`, `t³ = 5√2 - 7`, so `2t + 2t² - t³ - 1 = 10 - 7√2 > 0` (since `100 > 98`)!
  set t := Real.sqrt 2 - 1
  have ht_pos : 0 < 2 * t + 2 * t ^ 2 - t ^ 3 - 1 := by
    dsimp only [t]
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2_lt : 7 * Real.sqrt 2 < 10 := by
      have : (7 * Real.sqrt 2) ^ 2 < 10 ^ 2 := by nlinarith
      nlinarith [Real.sqrt_nonneg 2]
    nlinarith
  have hdiff : (2 * ρ + 2 * ρ ^ 2 - ρ ^ 3 - 1) - (2 * t + 2 * t ^ 2 - t ^ 3 - 1) =
      (ρ - t) * (2 + 2 * (ρ + t) - (ρ ^ 2 + ρ * t + t ^ 2)) := by ring
  have hfac_pos : 0 < 2 + 2 * (ρ + t) - (ρ ^ 2 + ρ * t + t ^ 2) := by
    have ht0 : 0 < t := by dsimp only [t]; linarith
    have ht1 : t < 1 := by
      dsimp only [t]; have : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    nlinarith
  nlinarith

/-! ### 3. Step 2 of Appendix A: Two-Encoder Bias Convexity & Symmetry -/

/-- Exact binary-channel rate excess over zero bias:
    for `|a| ≤ 1/4` and `c ∈ [0, 1/4]`,
    `(φ_nats(a + c) + φ_nats(a - c)) / 2 - φ_nats(a) - φ_nats(c) ≥ c² a² / 4`. -/
theorem phiNats_bias_lower {a c : ℝ} (ha1 : -1 / 4 ≤ a) (ha2 : a ≤ 1 / 4)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 4) :
    c ^ 2 * a ^ 2 / 4 ≤ (phiNats (a + c) + phiNats (a - c)) / 2 - phiNats a - phiNats c := by
  suffices h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 4 →
      c ^ 2 * t ^ 2 / 4 ≤ (phiNats (t + c) + phiNats (t - c)) / 2 - phiNats t - phiNats c by
    rcases le_total 0 a with ha | ha
    · exact h a ha ha2
    · have := h (-a) (by linarith) (by linarith)
      rw [show -a + c = -(a - c) by ring, show -a - c = -(a + c) by ring,
          phiNats_neg, phiNats_neg, phiNats_neg] at this
      linarith [show (-a) ^ 2 = a ^ 2 by ring]
  intro t ht0 ht1
  -- Auxiliary: `HasDerivAt phiNats ((log(1+x) - log(1-x))/2) x` on `(-1, 1)`
  have hphi_deriv : ∀ x : ℝ, -1 < x → x < 1 →
      HasDerivAt phiNats ((Real.log (1 + x) - Real.log (1 - x)) / 2) x := by
    intro x hx1 hx2
    have h1 : 0 < 1 + x := by linarith
    have h2 : 0 < 1 - x := by linarith
    have hA : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
    have hB : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by simpa using (hasDerivAt_id x).const_sub 1
    have hd1 : HasDerivAt (fun y => (1 + y) * Real.log (1 + y)) (Real.log (1 + x) + 1) x := by
      convert hA.mul (hA.log h1.ne') using 1; field_simp [h1.ne']
    have hd2 : HasDerivAt (fun y => (1 - y) * Real.log (1 - y)) (-Real.log (1 - x) - 1) x := by
      convert hB.mul (hB.log h2.ne') using 1; field_simp [h2.ne']; ring
    have hd : HasDerivAt (fun y => ((1 + y) * Real.log (1 + y) + (1 - y) * Real.log (1 - y)) / 2)
        ((Real.log (1 + x) - Real.log (1 - x)) / 2) x := by
      convert (hd1.add hd2).div_const 2 using 1; ring
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx1 hx2] with y hy
    exact phiNats_eq_half_sum hy.1 hy.2
  let artanh : ℝ → ℝ := fun x => (Real.log (1 + x) - Real.log (1 - x)) / 2
  have hartanh_deriv : ∀ x : ℝ, -1 < x → x < 1 → HasDerivAt artanh (1 / (1 - x ^ 2)) x := by
    intro x hx1 hx2
    have h1 : 0 < 1 + x := by linarith
    have h2 : 0 < 1 - x := by linarith
    have ha := ((hasDerivAt_id x).const_add 1).log h1.ne'
    have hb := ((hasDerivAt_id x).const_sub 1).log h2.ne'
    convert (ha.sub hb).div_const 2 using 1
    · ext y; simp [artanh, Pi.sub_apply, div_eq_mul_inv]
    · simp only [id]; rw [show 1 - x ^ 2 = (1 + x) * (1 - x) by ring]
      field_simp [h1.ne', h2.ne']; ring
  let f : ℝ → ℝ := fun y => (phiNats (y + c) + phiNats (y - c)) / 2 - phiNats y - phiNats c - c ^ 2 * y ^ 2 / 4
  let f' : ℝ → ℝ := fun y => (artanh (y + c) + artanh (y - c)) / 2 - artanh y - c ^ 2 * y / 2
  have hf_deriv : ∀ y ∈ Icc (0 : ℝ) t, HasDerivAt f (f' y) y := by
    intro y hy
    have h1 : HasDerivAt (fun z => phiNats (z + c)) (artanh (y + c)) y := by
      simpa [Function.comp_def] using (hphi_deriv (y + c) (by linarith [hy.1]) (by linarith [hy.2])).comp y
        ((hasDerivAt_id y).add_const c)
    have h2 : HasDerivAt (fun z => phiNats (z - c)) (artanh (y - c)) y := by
      simpa [Function.comp_def] using (hphi_deriv (y - c) (by linarith [hy.1]) (by linarith [hy.2])).comp y
        ((hasDerivAt_id y).sub_const c)
    have h3 : HasDerivAt phiNats (artanh y) y := hphi_deriv y (by linarith [hy.1]) (by linarith [hy.2])
    have h4 : HasDerivAt (fun z => c ^ 2 * z ^ 2 / 4) (c ^ 2 * y / 2) y := by
      convert (((hasDerivAt_pow 2 y).const_mul (c ^ 2)).div_const 4) using 1; ring
    have htot := ((((h1.add h2).div_const 2).sub h3).sub (hasDerivAt_const y (phiNats c))).sub h4
    exact htot.congr_deriv (by dsimp only [f']; ring)
  have hf'_nn : ∀ y ∈ Icc (0 : ℝ) t, 0 ≤ f' y := by
    intro y hy
    have hf'_deriv : ∀ z ∈ Icc (0 : ℝ) y,
        HasDerivAt f' ((1 / (1 - (z + c) ^ 2) + 1 / (1 - (z - c) ^ 2)) / 2 - 1 / (1 - z ^ 2) - c ^ 2 / 2) z := by
      intro z hz
      have h1 : HasDerivAt (fun w => artanh (w + c)) (1 / (1 - (z + c) ^ 2)) z := by
        simpa [Function.comp_def] using (hartanh_deriv (z + c) (by linarith [hz.1]) (by linarith [hz.2, hy.2])).comp z
          ((hasDerivAt_id z).add_const c)
      have h2 : HasDerivAt (fun w => artanh (w - c)) (1 / (1 - (z - c) ^ 2)) z := by
        simpa [Function.comp_def] using (hartanh_deriv (z - c) (by linarith [hz.1]) (by linarith [hz.2, hy.2])).comp z
          ((hasDerivAt_id z).sub_const c)
      have h3 := hartanh_deriv z (by linarith [hz.1]) (by linarith [hz.2, hy.2])
      have h4 : HasDerivAt (fun w => c ^ 2 * w / 2) (c ^ 2 / 2) z :=
        (((hasDerivAt_id z).const_mul (c ^ 2)).div_const 2).congr_deriv (by ring)
      exact (((h1.add h2).div_const 2).sub h3).sub h4
    have hf'_mono : MonotoneOn f' (Icc 0 y) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
        (fun z hz => (hf'_deriv z hz).continuousAt.continuousWithinAt)
        (fun z hz => by rw [interior_Icc] at hz; exact (hf'_deriv z ⟨hz.1.le, hz.2.le⟩).differentiableAt.differentiableWithinAt)
        (fun z hz => by
          rw [interior_Icc] at hz; rw [(hf'_deriv z ⟨hz.1.le, hz.2.le⟩).deriv]
          have hz1 : z ≤ 1 / 4 := le_trans hz.2.le (le_trans hy.2 ht1)
          have hd1 : 0 < 1 - (z + c) ^ 2 := by nlinarith [hz.1]
          have hd2 : 0 < 1 - (z - c) ^ 2 := by nlinarith [hz.1]
          have hd0 : 0 < 1 - z ^ 2 := by nlinarith [hz.1]
          have hid : (1 / (1 - (z + c) ^ 2) + 1 / (1 - (z - c) ^ 2)) / 2 - 1 / (1 - z ^ 2) =
              c ^ 2 * (1 + 3 * z ^ 2 - c ^ 2) / ((1 - z ^ 2) * (1 - (z + c) ^ 2) * (1 - (z - c) ^ 2)) := by
            field_simp [hd1.ne', hd2.ne', hd0.ne']; ring
          rw [hid, sub_nonneg, le_div_iff₀ (by positivity)]
          have hden : (1 - z ^ 2) * (1 - (z + c) ^ 2) * (1 - (z - c) ^ 2) ≤ 1 := by
            have h1' : 1 - z ^ 2 ≤ 1 := by nlinarith [sq_nonneg z]
            have h2' : 1 - (z + c) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (z + c)]
            have h3' : 1 - (z - c) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (z - c)]
            nlinarith [mul_le_one₀ h1' hd1.le h2']
          have hnum : 1 / 2 ≤ 1 + 3 * z ^ 2 - c ^ 2 := by nlinarith [sq_nonneg z]
          nlinarith [sq_nonneg c])
    have hf'0 : f' 0 = 0 := by
      dsimp only [f', artanh]
      rw [zero_add, zero_sub, show 1 + -c = 1 - c by ring, show 1 - -c = 1 + c by ring]
      ring
    have := hf'_mono ⟨le_rfl, hy.1⟩ ⟨hy.1, le_rfl⟩ hy.1
    rw [hf'0] at this; exact this
  have hf_mono : MonotoneOn f (Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun y hy => (hf_deriv y hy).continuousAt.continuousWithinAt)
      (fun y hy => by rw [interior_Icc] at hy; exact (hf_deriv y ⟨hy.1.le, hy.2.le⟩).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [interior_Icc] at hy; rw [(hf_deriv y ⟨hy.1.le, hy.2.le⟩).deriv]; exact hf'_nn y ⟨hy.1.le, hy.2.le⟩)
  have hf0 : f 0 = 0 := by
    dsimp only [f]; rw [zero_add, zero_sub, phiNats_neg, phiNats_zero]; ring
  have := hf_mono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  rw [hf0] at this; dsimp only [f] at this; linarith

/-- Binary-channel mutual information `I_nats(U₁; U₂)` as a function of biases `(a, b)` and `s = ρ c d`. -/
noncomputable def binaryChannelMI (a b s : ℝ) : ℝ :=
  (((1 + a) * (1 + b) + s) * Real.log (1 + s / ((1 + a) * (1 + b))) +
   ((1 + a) * (1 - b) - s) * Real.log (1 - s / ((1 + a) * (1 - b))) +
   ((1 - a) * (1 + b) - s) * Real.log (1 - s / ((1 - a) * (1 + b))) +
   ((1 - a) * (1 - b) + s) * Real.log (1 + s / ((1 - a) * (1 - b)))) / 4

set_option maxHeartbeats 800000 in
/-- `∂²_s` bias bound on `I_nats(U₁; U₂)`:
    for `|a|, |b| ≤ 1/4` and `s ∈ [0, 1/16]`,
    `binaryChannelMI a b s - phiNats s ≤ 8 * (a² + b²) * s²`. -/
theorem binaryChannelMI_bias_upper {a b s : ℝ}
    (ha1 : -1 / 4 ≤ a) (ha2 : a ≤ 1 / 4) (hb1 : -1 / 4 ≤ b) (hb2 : b ≤ 1 / 4)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 16) :
    binaryChannelMI a b s - phiNats s ≤ 8 * (a ^ 2 + b ^ 2) * s ^ 2 := by
  have hp1 : 0 < (1 + a) * (1 + b) := by nlinarith
  have hp2 : 0 < (1 + a) * (1 - b) := by nlinarith
  have hp3 : 0 < (1 - a) * (1 + b) := by nlinarith
  have hp4 : 0 < (1 - a) * (1 - b) := by nlinarith
  -- Helper: derivative of `y ↦ (p + σ y) log(1 + σ y / p)` for `σ ∈ {-1, 1}` is `σ log(1 + σ y / p) + σ`
  have hterm_d1 : ∀ (p σ y : ℝ), 0 < p → 0 < p + σ * y →
      HasDerivAt (fun z => (p + σ * z) * Real.log (1 + σ * z / p))
        (σ * Real.log (1 + σ * y / p) + σ) y := by
    intro p σ y hp hpy
    have hlin : HasDerivAt (fun z => p + σ * z) σ y := by
      simpa using ((hasDerivAt_id y).const_mul σ).const_add p
    have harg : HasDerivAt (fun z => 1 + σ * z / p) (σ / p) y :=
      ((((hasDerivAt_id y).const_mul σ).div_const p).const_add 1).congr_deriv (by ring)
    have harg_pos : 0 < 1 + σ * y / p := by
      have : 1 + σ * y / p = (p + σ * y) / p := by field_simp [hp.ne']
      rw [this]; exact div_pos hpy hp
    convert hlin.mul (harg.log harg_pos.ne') using 1
    field_simp [hp.ne', harg_pos.ne']
  have hterm_d2 : ∀ (p σ y : ℝ), 0 < p → 0 < p + σ * y → σ ^ 2 = 1 →
      HasDerivAt (fun z => σ * Real.log (1 + σ * z / p) + σ) (1 / (p + σ * y)) y := by
    intro p σ y hp hpy hσ
    have harg : HasDerivAt (fun z => 1 + σ * z / p) (σ / p) y :=
      ((((hasDerivAt_id y).const_mul σ).div_const p).const_add 1).congr_deriv (by ring)
    have harg_pos : 0 < 1 + σ * y / p := by
      have : 1 + σ * y / p = (p + σ * y) / p := by field_simp [hp.ne']
      rw [this]; exact div_pos hpy hp
    convert ((harg.log harg_pos.ne').const_mul σ).add_const σ using 1
    field_simp [hp.ne', harg_pos.ne', hpy.ne']
    nlinarith [hσ]
  let g : ℝ → ℝ := fun y => 8 * (a ^ 2 + b ^ 2) * y ^ 2 - (binaryChannelMI a b y - phiNats y)
  let g' : ℝ → ℝ := fun y => 16 * (a ^ 2 + b ^ 2) * y -
    ((Real.log (1 + y / ((1 + a) * (1 + b))) - Real.log (1 - y / ((1 + a) * (1 - b))) -
      Real.log (1 - y / ((1 - a) * (1 + b))) + Real.log (1 + y / ((1 - a) * (1 - b)))) / 4 -
     (Real.log (1 + y) - Real.log (1 - y)) / 2)
  have hMI_d1 : ∀ y ∈ Icc (0 : ℝ) s,
      HasDerivAt (fun z => binaryChannelMI a b z)
        ((Real.log (1 + y / ((1 + a) * (1 + b))) - Real.log (1 - y / ((1 + a) * (1 - b))) -
          Real.log (1 - y / ((1 - a) * (1 + b))) + Real.log (1 + y / ((1 - a) * (1 - b)))) / 4) y := by
    intro y hy
    have h1 := hterm_d1 ((1 + a) * (1 + b)) 1 y hp1 (by nlinarith [hy.1, hy.2])
    have h2 := hterm_d1 ((1 + a) * (1 - b)) (-1) y hp2 (by nlinarith [hy.1, hy.2])
    have h3 := hterm_d1 ((1 - a) * (1 + b)) (-1) y hp3 (by nlinarith [hy.1, hy.2])
    have h4 := hterm_d1 ((1 - a) * (1 - b)) 1 y hp4 (by nlinarith [hy.1, hy.2])
    convert (((h1.add h2).add h3).add h4).div_const 4 using 1
    · ext z; unfold binaryChannelMI
      simp only [Pi.add_apply, one_mul, neg_mul, ← sub_eq_add_neg, neg_div]
    · simp only [one_mul, neg_mul, ← sub_eq_add_neg, neg_div]; ring
  have hphi_d1 : ∀ y ∈ Icc (0 : ℝ) s,
      HasDerivAt phiNats ((Real.log (1 + y) - Real.log (1 - y)) / 2) y := by
    intro y hy
    have h1 : 0 < 1 + y := by linarith [hy.1]
    have h2 : 0 < 1 - y := by linarith [hy.2]
    have hA : HasDerivAt (fun z : ℝ => 1 + z) 1 y := (hasDerivAt_id y).const_add 1
    have hB : HasDerivAt (fun z : ℝ => 1 - z) (-1) y := by simpa using (hasDerivAt_id y).const_sub 1
    have hd1 : HasDerivAt (fun z => (1 + z) * Real.log (1 + z)) (Real.log (1 + y) + 1) y := by
      convert hA.mul (hA.log h1.ne') using 1; field_simp [h1.ne']
    have hd2 : HasDerivAt (fun z => (1 - z) * Real.log (1 - z)) (-Real.log (1 - y) - 1) y := by
      convert hB.mul (hB.log h2.ne') using 1; field_simp [h2.ne']; ring
    have hd : HasDerivAt (fun z => ((1 + z) * Real.log (1 + z) + (1 - z) * Real.log (1 - z)) / 2)
        ((Real.log (1 + y) - Real.log (1 - y)) / 2) y := by
      convert (hd1.add hd2).div_const 2 using 1; ring
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (by linarith [hy.1] : -1 < y) (by linarith [hy.2] : y < 1)] with z hz
    exact phiNats_eq_half_sum hz.1 hz.2
  have hg_deriv : ∀ y ∈ Icc (0 : ℝ) s, HasDerivAt g (g' y) y := by
    intro y hy
    have h0 : HasDerivAt (fun z => 8 * (a ^ 2 + b ^ 2) * z ^ 2) (16 * (a ^ 2 + b ^ 2) * y) y := by
      convert (hasDerivAt_pow 2 y).const_mul (8 * (a ^ 2 + b ^ 2)) using 1; ring
    exact h0.sub ((hMI_d1 y hy).sub (hphi_d1 y hy))
  have hg'_nn : ∀ y ∈ Icc (0 : ℝ) s, 0 ≤ g' y := by
    intro y hy
    have hg'_deriv : ∀ z ∈ Icc (0 : ℝ) y,
        HasDerivAt g' (16 * (a ^ 2 + b ^ 2) -
          ((1 / ((1 + a) * (1 + b) + z) + 1 / ((1 + a) * (1 - b) - z) +
            1 / ((1 - a) * (1 + b) - z) + 1 / ((1 - a) * (1 - b) + z)) / 4 -
           (1 / (1 + z) + 1 / (1 - z)) / 2)) z := by
      intro z hz
      have h1 := hterm_d2 ((1 + a) * (1 + b)) 1 z hp1 (by nlinarith [hz.1, hz.2, hy.2]) (by norm_num)
      have h2 := hterm_d2 ((1 + a) * (1 - b)) (-1) z hp2 (by nlinarith [hz.1, hz.2, hy.2]) (by norm_num)
      have h3 := hterm_d2 ((1 - a) * (1 + b)) (-1) z hp3 (by nlinarith [hz.1, hz.2, hy.2]) (by norm_num)
      have h4 := hterm_d2 ((1 - a) * (1 - b)) 1 z hp4 (by nlinarith [hz.1, hz.2, hy.2]) (by norm_num)
      have h5 := ((hasDerivAt_id z).const_add 1).log (by linarith [hz.1] : (1 + z) ≠ 0)
      have h6 := ((hasDerivAt_id z).const_sub 1).log (by linarith [hz.2, hy.2] : (1 - z) ≠ 0)
      have h0 : HasDerivAt (fun w => 16 * (a ^ 2 + b ^ 2) * w) (16 * (a ^ 2 + b ^ 2)) z := by
        simpa using (hasDerivAt_id z).const_mul (16 * (a ^ 2 + b ^ 2))
      have htot := h0.sub (((((h1.add h2).add h3).add h4).div_const 4).sub ((h5.sub h6).div_const 2))
      convert htot using 1
      · ext w; simp only [g', Pi.add_apply, Pi.sub_apply, one_mul, neg_mul, ← sub_eq_add_neg, neg_div, id]; ring
      · simp only [one_mul, neg_mul, ← sub_eq_add_neg, id]; ring
    have hg'_mono : MonotoneOn g' (Icc 0 y) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
        (fun z hz => (hg'_deriv z hz).continuousAt.continuousWithinAt)
        (fun z hz => by rw [interior_Icc] at hz; exact (hg'_deriv z ⟨hz.1.le, hz.2.le⟩).differentiableAt.differentiableWithinAt)
        (fun z hz => by
          rw [interior_Icc] at hz; rw [(hg'_deriv z ⟨hz.1.le, hz.2.le⟩).deriv]
          have hz1 : z ≤ 1 / 16 := le_trans hz.2.le (le_trans hy.2 hs1)
          -- Pair `(+, +) + (-, -) - 2/(1+z)` and `(+, -) + (-, +) - 2/(1-z)`!
          have hd1 : 0 < (1 + a) * (1 + b) + z := by nlinarith [hz.1]
          have hd4 : 0 < (1 - a) * (1 - b) + z := by nlinarith [hz.1]
          have hd2 : 0 < (1 + a) * (1 - b) - z := by nlinarith [hz.1]
          have hd3 : 0 < (1 - a) * (1 + b) - z := by nlinarith [hz.1]
          have h1pz : 0 < 1 + z := by linarith [hz.1]
          have h1mz : 0 < 1 - z := by linarith
          have hpair1 : 1 / ((1 + a) * (1 + b) + z) + 1 / ((1 - a) * (1 - b) + z) - 2 / (1 + z) ≤
              32 * (a ^ 2 + b ^ 2) := by
            have hid : 1 / ((1 + a) * (1 + b) + z) + 1 / ((1 - a) * (1 - b) + z) - 2 / (1 + z) =
                2 * (a ^ 2 + b ^ 2 + a * b * (1 - z) - a ^ 2 * b ^ 2) /
                  ((1 + z) * ((1 + a) * (1 + b) + z) * ((1 - a) * (1 - b) + z)) := by
              field_simp [hd1.ne', hd4.ne', h1pz.ne']; ring
            rw [hid, div_le_iff₀ (by positivity)]
            have hden : 1 / 4 ≤ (1 + z) * ((1 + a) * (1 + b) + z) * ((1 - a) * (1 - b) + z) := by
              have h1' : 1 / 2 ≤ (1 + a) * (1 + b) + z := by nlinarith [hz.1]
              have h4' : 1 / 2 ≤ (1 - a) * (1 - b) + z := by nlinarith [hz.1]
              have h14 : 1 / 4 ≤ ((1 + a) * (1 + b) + z) * ((1 - a) * (1 - b) + z) := by nlinarith
              nlinarith [hz.1]
            have hnum : a ^ 2 + b ^ 2 + a * b * (1 - z) - a ^ 2 * b ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
              have hab : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by nlinarith [sq_nonneg (a - b)]
              have hab' : -(a * b) ≤ (a ^ 2 + b ^ 2) / 2 := by nlinarith [sq_nonneg (a + b)]
              nlinarith [sq_nonneg (a * b), hz.1]
            nlinarith [sq_nonneg a, sq_nonneg b]
          have hpair2 : 1 / ((1 + a) * (1 - b) - z) + 1 / ((1 - a) * (1 + b) - z) - 2 / (1 - z) ≤
              32 * (a ^ 2 + b ^ 2) := by
            have hid : 1 / ((1 + a) * (1 - b) - z) + 1 / ((1 - a) * (1 + b) - z) - 2 / (1 - z) =
                2 * (a ^ 2 + b ^ 2 - a * b * (1 + z) - a ^ 2 * b ^ 2) /
                  ((1 - z) * ((1 + a) * (1 - b) - z) * ((1 - a) * (1 + b) - z)) := by
              field_simp [hd2.ne', hd3.ne', h1mz.ne']; ring
            rw [hid, div_le_iff₀ (by positivity)]
            have hden : 1 / 5 ≤ (1 - z) * ((1 + a) * (1 - b) - z) * ((1 - a) * (1 + b) - z) := by
              have h2' : 1 / 2 ≤ (1 + a) * (1 - b) - z := by nlinarith [hz.1]
              have h3' : 1 / 2 ≤ (1 - a) * (1 + b) - z := by nlinarith [hz.1]
              have h1m : 15 / 16 ≤ 1 - z := by linarith
              have h23 : 1 / 4 ≤ ((1 + a) * (1 - b) - z) * ((1 - a) * (1 + b) - z) := by nlinarith
              nlinarith
            have hnum : a ^ 2 + b ^ 2 - a * b * (1 + z) - a ^ 2 * b ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
              have hab : -(a * b) ≤ (a ^ 2 + b ^ 2) / 2 := by nlinarith [sq_nonneg (a + b)]
              have hab' : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by nlinarith [sq_nonneg (a - b)]
              nlinarith [sq_nonneg (a * b), hz.1]
            have hmul := mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ 32 * (a ^ 2 + b ^ 2))
            linarith [hnum, hmul, sq_nonneg a, sq_nonneg b]
          have h2z1 : 2 / (1 + z) = 2 * (1 / (1 + z)) := by ring
          have h2z2 : 2 / (1 - z) = 2 * (1 / (1 - z)) := by ring
          linarith [hpair1, hpair2, h2z1, h2z2])
    have hg'0 : g' 0 = 0 := by simp [g']
    have := hg'_mono ⟨le_rfl, hy.1⟩ ⟨hy.1, le_rfl⟩ hy.1
    rw [hg'0] at this; exact this
  have hg_mono : MonotoneOn g (Icc 0 s) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
      (fun y hy => (hg_deriv y hy).continuousAt.continuousWithinAt)
      (fun y hy => by rw [interior_Icc] at hy; exact (hg_deriv y ⟨hy.1.le, hy.2.le⟩).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [interior_Icc] at hy; rw [(hg_deriv y ⟨hy.1.le, hy.2.le⟩).deriv]; exact hg'_nn y ⟨hy.1.le, hy.2.le⟩)
  have hg0 : g 0 = 0 := by simp [g, binaryChannelMI, phiNats_zero]
  have := hg_mono ⟨le_rfl, hs0⟩ ⟨hs0, le_rfl⟩ hs0
  rw [hg0] at this; dsimp only [g] at this; linarith

/-- Symmetrization of symmetric two-encoder rates:
    for `c, d ∈ [0, 1/4]` and `ρ ∈ [0, 1]`, setting `m = (c + d) / 2`,
    `φ_nats(c) + φ_nats(d) - φ_nats(ρ c d) ≥ 2 φ_nats(m) - φ_nats(ρ m²)`. -/
theorem two_encoder_symm_lower {ρ c d : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 4) (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 4) :
    2 * phiNats ((c + d) / 2) - phiNats (ρ * ((c + d) / 2) ^ 2) ≤
      phiNats c + phiNats d - phiNats (ρ * c * d) := by
  set m := (c + d) / 2
  have hm0 : 0 ≤ m := by dsimp only [m]; linarith
  have hm1 : m ≤ 1 / 4 := by dsimp only [m]; linarith
  -- Part 1: `phiNats c + phiNats d - 2 phiNats m ≥ ((c - d) / 2)²`
  -- Since `x ↦ phiNats x - x² / 2` is convex on `[0, 1/4]` (its derivative `artanh(x) - x` is increasing)!
  have hconv : (c - d) ^ 2 / 4 ≤ phiNats c + phiNats d - 2 * phiNats m := by
    -- By symmetry assume `d ≤ c`, set `δ = (c - d) / 2 ≥ 0`, so `c = m + δ`, `d = m - δ`!
    set δ := |c - d| / 2
    have hδ0 : 0 ≤ δ := by positivity
    have hδ_le : δ ≤ m := by
      dsimp only [δ, m]; rw [div_le_div_iff_of_pos_right two_pos, abs_le]; constructor <;> linarith
    have hcd_eq : phiNats c + phiNats d = phiNats (m + δ) + phiNats (m - δ) := by
      rcases le_total d c with hle | hle
      · have hδ' : δ = (c - d) / 2 := by dsimp only [δ]; rw [abs_of_nonneg (by linarith)]
        rw [show m + δ = c by dsimp only [m]; linarith, show m - δ = d by dsimp only [m]; linarith]
      · have hδ' : δ = (d - c) / 2 := by dsimp only [δ]; rw [abs_of_nonpos (by linarith)]; ring
        rw [show m + δ = d by dsimp only [m]; linarith, show m - δ = c by dsimp only [m]; linarith, add_comm]
    rw [hcd_eq]
    -- Show `t ↦ phiNats (m + t) + phiNats (m - t) - 2 phiNats m - t²` is increasing on `[0, δ]`!
    have hphi_d : ∀ x : ℝ, -1 < x → x < 1 →
        HasDerivAt phiNats ((Real.log (1 + x) - Real.log (1 - x)) / 2) x := by
      intro x hx1 hx2
      have h1 : 0 < 1 + x := by linarith
      have h2 : 0 < 1 - x := by linarith
      have hA : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
      have hB : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by simpa using (hasDerivAt_id x).const_sub 1
      have hd1 : HasDerivAt (fun y => (1 + y) * Real.log (1 + y)) (Real.log (1 + x) + 1) x := by
        convert hA.mul (hA.log h1.ne') using 1; field_simp [h1.ne']
      have hd2 : HasDerivAt (fun y => (1 - y) * Real.log (1 - y)) (-Real.log (1 - x) - 1) x := by
        convert hB.mul (hB.log h2.ne') using 1; field_simp [h2.ne']; ring
      have hd : HasDerivAt (fun y => ((1 + y) * Real.log (1 + y) + (1 - y) * Real.log (1 - y)) / 2)
          ((Real.log (1 + x) - Real.log (1 - x)) / 2) x := by
        convert (hd1.add hd2).div_const 2 using 1; ring
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hx1 hx2] with y hy
      exact phiNats_eq_half_sum hy.1 hy.2
    let f : ℝ → ℝ := fun t => phiNats (m + t) + phiNats (m - t) - 2 * phiNats m - t ^ 2
    let artanh : ℝ → ℝ := fun x => (Real.log (1 + x) - Real.log (1 - x)) / 2
    have hf_d : ∀ t ∈ Icc (0 : ℝ) δ, HasDerivAt f (artanh (m + t) - artanh (m - t) - 2 * t) t := by
      intro t ht
      have hmt1 : m + t ≤ 1 / 4 := by
        have : m + δ = max c d := by
          dsimp only [m, δ]; rcases le_total c d with h | h
          · rw [abs_of_nonpos (by linarith), max_eq_right h]; ring
          · rw [abs_of_nonneg (by linarith), max_eq_left h]; ring
        linarith [ht.2, max_le hc1 hd1]
      have h1 : HasDerivAt (fun z => phiNats (m + z)) (artanh (m + t)) t := by
        simpa [Function.comp_def] using (hphi_d (m + t) (by linarith [ht.1]) (by linarith)).comp t ((hasDerivAt_id t).const_add m)
      have h2 : HasDerivAt (fun z => phiNats (m - z)) (-artanh (m - t)) t := by
        simpa [Function.comp_def] using (hphi_d (m - t) (by linarith [ht.2, hδ_le]) (by linarith [ht.1])).comp t ((hasDerivAt_id t).const_sub m)
      have h3 : HasDerivAt (fun z : ℝ => z ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      exact (((h1.add h2).sub (hasDerivAt_const t (2 * phiNats m))).sub h3).congr_deriv (by ring)
    have hf_mono : MonotoneOn f (Icc 0 δ) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 δ)
        (fun t ht => (hf_d t ht).continuousAt.continuousWithinAt)
        (fun t ht => by rw [interior_Icc] at ht; exact (hf_d t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht; rw [(hf_d t ⟨ht.1.le, ht.2.le⟩).deriv]
          -- `artanh(m + t) - artanh(m - t) ≥ 2 t` because `(artanh x - x)' = x²/(1 - x²) ≥ 0`!
          have hmt1 : m + t < 1 := by
            have : m + δ ≤ 1 / 4 := by
              dsimp only [m, δ]; rcases le_total c d with h | h
              · rw [abs_of_nonpos (by linarith)]; linarith
              · rw [abs_of_nonneg (by linarith)]; linarith
            linarith [ht.2]
          let q : ℝ → ℝ := fun x => artanh x - x
          have hq_d : ∀ x ∈ Icc (m - t) (m + t), HasDerivAt q (x ^ 2 / (1 - x ^ 2)) x := by
            intro x hx
            have hx1 : -1 < x := by linarith [hx.1, ht.2, hδ_le]
            have hx2 : x < 1 := by linarith [hx.2]
            have h1 : 0 < 1 + x := by linarith
            have h2 : 0 < 1 - x := by linarith
            have ha := ((hasDerivAt_id x).const_add 1).log h1.ne'
            have hb := ((hasDerivAt_id x).const_sub 1).log h2.ne'
            convert ((ha.sub hb).div_const 2).sub (hasDerivAt_id x) using 1
            · ext y; simp [q, artanh, Pi.sub_apply, div_eq_mul_inv]
            · simp only [id]; rw [show 1 - x ^ 2 = (1 + x) * (1 - x) by ring]
              field_simp [h1.ne', h2.ne']; ring
          have hq_mono : MonotoneOn q (Icc (m - t) (m + t)) :=
            monotoneOn_of_deriv_nonneg (convex_Icc _ _)
              (fun x hx => (hq_d x hx).continuousAt.continuousWithinAt)
              (fun x hx => by rw [interior_Icc] at hx; exact (hq_d x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt)
              (fun x hx => by
                rw [interior_Icc] at hx; rw [(hq_d x ⟨hx.1.le, hx.2.le⟩).deriv]
                exact div_nonneg (sq_nonneg x) (by nlinarith [hx.1, hx.2, ht.2, hδ_le]))
          have hle := hq_mono ⟨le_rfl, by linarith [ht.1]⟩ ⟨by linarith [ht.1], le_rfl⟩ (by linarith [ht.1])
          dsimp only [q] at hle; linarith)
    have hf0 : f 0 = 0 := by dsimp only [f]; ring
    have hfd := hf_mono ⟨le_rfl, hδ0⟩ ⟨hδ0, le_rfl⟩ hδ0
    rw [hf0] at hfd; dsimp only [f] at hfd
    have hδsq : δ ^ 2 = (c - d) ^ 2 / 4 := by dsimp only [δ]; rw [div_pow, sq_abs]; ring
    have hcd_eq : phiNats (m + δ) + phiNats (m - δ) = phiNats c + phiNats d := by
      dsimp only [m, δ]; rcases le_total c d with h | h
      · rw [abs_of_nonpos (by linarith), show (c + d) / 2 + -(c - d) / 2 = d by ring,
            show (c + d) / 2 - -(c - d) / 2 = c by ring, add_comm]
      · rw [abs_of_nonneg (by linarith), show (c + d) / 2 + (c - d) / 2 = c by ring,
            show (c + d) / 2 - (c - d) / 2 = d by ring]
    linarith
  -- Part 2: `phiNats (ρ c d) ≤ phiNats (ρ m²)` since `0 ≤ ρ c d ≤ ρ m² ≤ 1` and `phiNats` is increasing on `[0, 1]`!
  have hmono : phiNats (ρ * c * d) ≤ phiNats (ρ * m ^ 2) := by
    have hab : ρ * c * d ≤ ρ * m ^ 2 := by
      dsimp only [m]; nlinarith [sq_nonneg (c - d)]
    have hm1' : ρ * m ^ 2 ≤ 1 := by
      have hm2 : m ^ 2 ≤ 1 := pow_le_one₀ hm0 (by linarith)
      exact (mul_le_mul hρ1 hm2 (sq_nonneg m) (by norm_num)).trans_eq (one_mul 1)
    rcases eq_or_lt_of_le (show 0 ≤ ρ * m ^ 2 by positivity) with hb0 | hbpos
    · have ha0 : ρ * c * d = 0 := le_antisymm (hab.trans_eq hb0.symm) (by positivity)
      rw [ha0, ← hb0]
    · set t := (ρ * c * d) / (ρ * m ^ 2)
      have ht0 : 0 ≤ t := div_nonneg (by positivity) hbpos.le
      have ht1 : t ≤ 1 := (div_le_one hbpos).mpr hab
      have hsc := phiNats_scale_le ht0 ht1 (by linarith : -1 ≤ ρ * m ^ 2) hm1'
      rw [show t * (ρ * m ^ 2) = ρ * c * d by dsimp only [t]; exact div_mul_cancel₀ _ hbpos.ne'] at hsc
      have hphi_nn : 0 ≤ phiNats (ρ * m ^ 2) :=
        le_trans (by positivity) (phiNats_ge_half_sq (by linarith) hm1')
      exact hsc.trans ((mul_le_mul_of_nonneg_right (pow_le_one₀ ht0 ht1) hphi_nn).trans_eq (one_mul _))
  linarith [sq_nonneg (c - d), hconv, hmono]

set_option maxHeartbeats 1600000 in
/-- **Step 2 neighborhood optimality:** In the balanced two-encoder neighborhood,
    `G2Branch ρ lam ≤ twoPtJ ρ lam ap am bp bm`. -/
theorem two_encoder_nbhd_ge_G2 {ρ lam ap am bp bm : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hap0 : 0 < ap) (hap1 : ap ≤ 1) (ham0 : 0 < am) (ham1 : am ≤ 1)
    (hbp0 : 0 < bp) (hbp1 : bp ≤ 1) (hbm0 : 0 < bm) (hbm1 : bm ≤ 1)
    (hsep1 : ρ * max bp bm ≤ min ap am) (hsep2 : ρ * max ap am ≤ min bp bm)
    (ha_bias : |(am - ap) / (ap + am)| ≤ 1 / 4)
    (hb_bias : |(bm - bp) / (bp + bm)| ≤ 1 / 4)
    (hc_small : 2 * ap * am / (ap + am) ≤ 1 / 8)
    (hd_small : 2 * bp * bm / (bp + bm) ≤ 1 / 8) :
    G2Branch ρ lam ≤ twoPtJ ρ lam ap am bp bm := by
  set a := (am - ap) / (ap + am)
  set b := (bm - bp) / (bp + bm)
  set c := 2 * ap * am / (ap + am)
  set d := 2 * bp * bm / (bp + bm)
  have hapm : 0 < ap + am := by linarith
  have hbpm : 0 < bp + bm := by linarith
  have hc0 : 0 < c := by dsimp only [c]; positivity
  have hd0 : 0 < d := by dsimp only [d]; positivity
  have ha_mem := abs_le.mp ha_bias
  have hb_mem := abs_le.mp hb_bias
  -- Identities relating `(ap, am)` to `(a, c)`:
  have h1pa : 1 + a = 2 * am / (ap + am) := by dsimp only [a]; field_simp [hapm.ne']; ring
  have h1ma : 1 - a = 2 * ap / (ap + am) := by dsimp only [a]; field_simp [hapm.ne']; ring
  have h1pb : 1 + b = 2 * bm / (bp + bm) := by dsimp only [b]; field_simp [hbpm.ne']; ring
  have h1mb : 1 - b = 2 * bp / (bp + bm) := by dsimp only [b]; field_simp [hbpm.ne']; ring
  have hap_eq : ap = c / (1 + a) := by rw [h1pa]; dsimp only [c]; field_simp [hapm.ne', ham0.ne']
  have ham_eq : am = c / (1 - a) := by rw [h1ma]; dsimp only [c]; field_simp [hapm.ne', hap0.ne']
  have hbp_eq : bp = d / (1 + b) := by rw [h1pb]; dsimp only [d]; field_simp [hbpm.ne', hbm0.ne']
  have hbm_eq : bm = d / (1 - b) := by rw [h1mb]; dsimp only [d]; field_simp [hbpm.ne', hbp0.ne']
  have hP_eq : twoPtP ap am = (1 + a) / 2 := by
    unfold twoPtP; rw [if_neg hapm.ne', h1pa]; ring
  have hQ_eq : twoPtQ ap am = (1 - a) / 2 := by
    unfold twoPtQ; rw [if_neg hapm.ne', h1ma]; ring
  have hPb_eq : twoPtP bp bm = (1 + b) / 2 := by
    unfold twoPtP; rw [if_neg hbpm.ne', h1pb]; ring
  have hQb_eq : twoPtQ bp bm = (1 - b) / 2 := by
    unfold twoPtQ; rw [if_neg hbpm.ne', h1mb]; ring
  -- Rate identity: `twoPtRate ap am = (phiNats (a + c) + phiNats (a - c)) / 2 - phiNats a`
  have hrate_id : ∀ (x y : ℝ), -1 / 4 ≤ x → x ≤ 1 / 4 → 0 < y → y ≤ 1 / 8 →
      ((1 + x) / 2) * phiNats (y / (1 + x)) + ((1 - x) / 2) * phiNats (y / (1 - x)) =
      (phiNats (x + y) + phiNats (x - y)) / 2 - phiNats x := by
    intro x y hx1 hx2 hy0 hy1
    have h1px : 0 < 1 + x := by linarith
    have h1mx : 0 < 1 - x := by linarith
    have hlt1 : y / (1 + x) < 1 := (div_lt_one h1px).mpr (by linarith)
    have hlt2 : y / (1 - x) < 1 := (div_lt_one h1mx).mpr (by linarith)
    rw [phiNats_eq_half_sum (by linarith [div_pos hy0 h1px]) hlt1,
        phiNats_eq_half_sum (by linarith [div_pos hy0 h1mx]) hlt2,
        phiNats_eq_half_sum (by linarith) (by linarith),
        phiNats_eq_half_sum (by linarith) (by linarith),
        phiNats_eq_half_sum (by linarith) (by linarith)]
    have he1 : 1 + y / (1 + x) = (1 + (x + y)) / (1 + x) := by field_simp [h1px.ne']; ring
    have he2 : 1 - y / (1 + x) = (1 + (x - y)) / (1 + x) := by field_simp [h1px.ne']; ring
    have he3 : 1 + y / (1 - x) = (1 - (x - y)) / (1 - x) := by field_simp [h1mx.ne']; ring
    have he4 : 1 - y / (1 - x) = (1 - (x + y)) / (1 - x) := by field_simp [h1mx.ne']; ring
    rw [he1, he2, he3, he4,
        Real.log_div (by linarith) h1px.ne', Real.log_div (by linarith) h1px.ne',
        Real.log_div (by linarith) h1mx.ne', Real.log_div (by linarith) h1mx.ne']
    field_simp [h1px.ne', h1mx.ne']; ring
  have hrateA : phiNats c + c ^ 2 * a ^ 2 / 4 ≤ twoPtRate ap am := by
    unfold twoPtRate; rw [hP_eq, hQ_eq, hap_eq, ham_eq, hrate_id a c (by linarith [ha_mem.1]) ha_mem.2 hc0 hc_small]
    linarith [phiNats_bias_lower (by linarith [ha_mem.1]) ha_mem.2 hc0.le (by linarith)]
  have hrateB : phiNats d + d ^ 2 * b ^ 2 / 4 ≤ twoPtRate bp bm := by
    unfold twoPtRate; rw [hPb_eq, hQb_eq, hbp_eq, hbm_eq, hrate_id b d (by linarith [hb_mem.1]) hb_mem.2 hd0 hd_small]
    linarith [phiNats_bias_lower (by linarith [hb_mem.1]) hb_mem.2 hd0.le (by linarith)]
  -- MI identity: `twoPtMI ρ ap am bp bm = binaryChannelMI a b (ρ * c * d)`
  have hMI_eq : twoPtMI ρ ap am bp bm = binaryChannelMI a b (ρ * c * d) := by
    unfold twoPtMI binaryChannelMI psiNats
    rw [hP_eq, hQ_eq, hPb_eq, hQb_eq, hap_eq, ham_eq, hbp_eq, hbm_eq]
    have h1pa' : 0 < 1 + a := by linarith
    have h1ma' : 0 < 1 - a := by linarith
    have h1pb' : 0 < 1 + b := by linarith
    have h1mb' : 0 < 1 - b := by linarith
    have hrcd : ρ * c * d ≤ 1 / 64 := by
      have hrc : ρ * c ≤ 1 / 8 := by nlinarith
      nlinarith
    have h1 : ρ * (c / (1 + a)) * (d / (1 + b)) = ρ * c * d / ((1 + a) * (1 + b)) := by field_simp [h1pa'.ne', h1pb'.ne']
    have h2 : -(ρ * (c / (1 + a)) * (d / (1 - b))) = -(ρ * c * d / ((1 + a) * (1 - b))) := by field_simp [h1pa'.ne', h1mb'.ne']
    have h3 : -(ρ * (c / (1 - a)) * (d / (1 + b))) = -(ρ * c * d / ((1 - a) * (1 + b))) := by field_simp [h1ma'.ne', h1pb'.ne']
    have h4 : ρ * (c / (1 - a)) * (d / (1 - b)) = ρ * c * d / ((1 - a) * (1 - b)) := by field_simp [h1ma'.ne', h1mb'.ne']
    rw [h1, h2, h3, h4]
    have hd1 : (1 + a) * (1 + b) ≠ 0 := (mul_pos h1pa' h1pb').ne'
    have hd2 : (1 + a) * (1 - b) ≠ 0 := (mul_pos h1pa' h1mb').ne'
    have hd3 : (1 - a) * (1 + b) ≠ 0 := (mul_pos h1ma' h1pb').ne'
    have hd4 : (1 - a) * (1 - b) ≠ 0 := (mul_pos h1ma' h1mb').ne'
    have ha1 : 0 < 1 + ρ * c * d / ((1 + a) * (1 + b)) := by positivity
    have ha2 : 0 < 1 - ρ * c * d / ((1 + a) * (1 - b)) := by
      rw [sub_pos, div_lt_one (mul_pos h1pa' h1mb')]; nlinarith
    have ha3 : 0 < 1 - ρ * c * d / ((1 - a) * (1 + b)) := by
      rw [sub_pos, div_lt_one (mul_pos h1ma' h1pb')]; nlinarith
    have ha4 : 0 < 1 + ρ * c * d / ((1 - a) * (1 - b)) := by positivity
    rw [if_neg (not_le.mpr ha1), if_neg (not_le.mpr (by linarith : 0 < 1 + -(ρ * c * d / ((1 + a) * (1 - b))))),
        if_neg (not_le.mpr (by linarith : 0 < 1 + -(ρ * c * d / ((1 - a) * (1 + b))))),
        if_neg (not_le.mpr ha4)]
    simp only [← sub_eq_add_neg]
    field_simp [hd1, hd2, hd3, hd4]; ring
  have hMI_le : twoPtMI ρ ap am bp bm ≤ phiNats (ρ * c * d) + 8 * (a ^ 2 + b ^ 2) * (ρ * c * d) ^ 2 := by
    rw [hMI_eq]
    have hrcd : ρ * c * d ≤ 1 / 16 := by
      have hrc : ρ * c ≤ 1 / 8 := by nlinarith
      nlinarith
    linarith [binaryChannelMI_bias_upper (by linarith [ha_mem.1]) ha_mem.2 (by linarith [hb_mem.1]) hb_mem.2 (by positivity) hrcd]
  -- Advantage identity in the separation regime: `twoPtF ρ ap am bp bm = c + d`!
  have hF_eq : twoPtF ρ ap am bp bm = c + d := by
    unfold twoPtF
    have h1 : |ap + ρ * bp| = ap + ρ * bp := abs_of_pos (by nlinarith)
    have h2 : |ρ * ap + bp| = ρ * ap + bp := abs_of_pos (by nlinarith)
    have hbm_le : ρ * bm ≤ ρ * max bp bm := mul_le_mul_of_nonneg_left (le_max_right bp bm) hρ0
    have hbp_le : ρ * bp ≤ ρ * max bp bm := mul_le_mul_of_nonneg_left (le_max_left bp bm) hρ0
    have hap_le : ρ * ap ≤ ρ * max ap am := mul_le_mul_of_nonneg_left (le_max_left ap am) hρ0
    have ham_le : ρ * am ≤ ρ * max ap am := mul_le_mul_of_nonneg_left (le_max_right ap am) hρ0
    have h3 : |ap - ρ * bm| = ap - ρ * bm := abs_of_nonneg (by linarith [min_le_left ap am])
    have h4 : |ρ * ap - bm| = bm - ρ * ap := by
      rw [abs_of_nonpos (by linarith [min_le_right bp bm])]; ring
    have h5 : |-am + ρ * bp| = am - ρ * bp := by
      rw [abs_of_nonpos (by linarith [min_le_right ap am])]; ring
    have h6 : |-ρ * am + bp| = bp - ρ * am := by rw [abs_of_nonneg (by linarith [min_le_left bp bm])]; ring
    have h7 : |-am - ρ * bm| = am + ρ * bm := by rw [abs_of_neg (by nlinarith)]; ring
    have h8 : |-ρ * am - bm| = ρ * am + bm := by rw [abs_of_neg (by nlinarith)]; ring
    rw [h1, h2, h3, h4, h5, h6, h7, h8]
    have hPQ : twoPtP ap am + twoPtQ ap am = 1 := twoPtP_add_twoPtQ hap0.le ham0.le
    have hPbQb : twoPtP bp bm + twoPtQ bp bm = 1 := twoPtP_add_twoPtQ hbp0.le hbm0.le
    have hAm : twoPtP ap am * ap - twoPtQ ap am * am = 0 := by linarith [twoPt_mean_zero hap0.le ham0.le]
    have hBm : twoPtP bp bm * bp - twoPtQ bp bm * bm = 0 := by linarith [twoPt_mean_zero hbp0.le hbm0.le]
    have hAl1 : twoPtP ap am * ap + twoPtQ ap am * am = c := by
      unfold twoPtP twoPtQ; rw [if_neg hapm.ne', if_neg hapm.ne']; dsimp only [c]; field_simp [hapm.ne']; ring
    have hBl1 : twoPtP bp bm * bp + twoPtQ bp bm * bm = d := by
      unfold twoPtP twoPtQ; rw [if_neg hbpm.ne', if_neg hbpm.ne']; dsimp only [d]; field_simp [hbpm.ne']; ring
    calc
      _ = (twoPtP ap am * ap + twoPtQ ap am * am) * (twoPtP bp bm + twoPtQ bp bm) +
            (twoPtP bp bm * bp + twoPtQ bp bm * bm) * (twoPtP ap am + twoPtQ ap am) +
            ρ * (twoPtP ap am * ap - twoPtQ ap am * am) * (twoPtP bp bm - twoPtQ bp bm) +
            ρ * (twoPtP bp bm * bp - twoPtQ bp bm * bm) * (twoPtP ap am - twoPtQ ap am) := by ring
      _ = c * 1 + d * 1 + ρ * 0 * (twoPtP bp bm - twoPtQ bp bm) +
            ρ * 0 * (twoPtP ap am - twoPtQ ap am) := by rw [hAl1, hPbQb, hBl1, hPQ, hAm, hBm]
      _ = c + d := by ring
  -- Combine: `8 (a² + b²) (ρ c d)² ≤ c² a² / 4 + d² b² / 4`!
  have hbias_dom : 8 * (a ^ 2 + b ^ 2) * (ρ * c * d) ^ 2 ≤ c ^ 2 * a ^ 2 / 4 + d ^ 2 * b ^ 2 / 4 := by
    have h1 : 8 * (ρ * c * d) ^ 2 ≤ c ^ 2 / 4 := by
      have hρd : ρ * d ≤ 1 / 8 :=
        (mul_le_mul hρ1 (by linarith) hd0.le (by norm_num)).trans_eq (one_mul _)
      have hsq : (ρ * d) ^ 2 ≤ 1 / 64 := (pow_le_pow_left₀ (by positivity) hρd 2).trans_eq (by norm_num)
      calc 8 * (ρ * c * d) ^ 2 = 8 * c ^ 2 * (ρ * d) ^ 2 := by ring
        _ ≤ 8 * c ^ 2 * (1 / 64) := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = c ^ 2 / 8 := by ring
        _ ≤ c ^ 2 / 4 := by linarith [sq_nonneg c]
    have h2 : 8 * (ρ * c * d) ^ 2 ≤ d ^ 2 / 4 := by
      have hρc : ρ * c ≤ 1 / 8 :=
        (mul_le_mul hρ1 (by linarith) hc0.le (by norm_num)).trans_eq (one_mul _)
      have hsq : (ρ * c) ^ 2 ≤ 1 / 64 := (pow_le_pow_left₀ (by positivity) hρc 2).trans_eq (by norm_num)
      calc 8 * (ρ * c * d) ^ 2 = 8 * d ^ 2 * (ρ * c) ^ 2 := by ring
        _ ≤ 8 * d ^ 2 * (1 / 64) := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = d ^ 2 / 8 := by ring
        _ ≤ d ^ 2 / 4 := by linarith [sq_nonneg d]
    calc 8 * (a ^ 2 + b ^ 2) * (ρ * c * d) ^ 2
        = a ^ 2 * (8 * (ρ * c * d) ^ 2) + b ^ 2 * (8 * (ρ * c * d) ^ 2) := by ring
      _ ≤ a ^ 2 * (c ^ 2 / 4) + b ^ 2 * (d ^ 2 / 4) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (sq_nonneg a)) (mul_le_mul_of_nonneg_left h2 (sq_nonneg b))
      _ = c ^ 2 * a ^ 2 / 4 + d ^ 2 * b ^ 2 / 4 := by ring
  have hsymm := two_encoder_symm_lower hρ0 hρ1 hc0.le (by linarith) hd0.le (by linarith)
  have hG2_le : G2Branch ρ lam ≤ twoEncObj ρ lam ((c + d) / 2) := by
    refine csInf_le ?_ ⟨(c + d) / 2, ⟨by linarith, by linarith⟩, rfl⟩
    refine ⟨-2 - 2 * |lam|, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    unfold twoEncObj
    have h1 : 0 ≤ phiNats x := le_trans (by positivity) (phiNats_ge_half_sq (by linarith [hx.1]) hx.2)
    have h2 : phiNats (ρ * x ^ 2) ≤ Real.log 2 := by
      have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx.1 hx.2
      have hrc : ρ * x ^ 2 ≤ 1 := (mul_le_mul hρ1 hx2 (sq_nonneg x) (by norm_num)).trans_eq (one_mul 1)
      have h := phiNats_scale_le (by positivity : 0 ≤ ρ * x ^ 2) hrc (by norm_num) le_rfl
      rw [mul_one, phiNats_one] at h
      exact h.trans ((mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) hrc) (Real.log_nonneg one_le_two)).trans_eq (one_mul _))
    -- wait: `lam` might be arbitrary, so `-2 - 2 * |lam|` is always a lower bound!
    have hlam_bd : -2 * |lam| ≤ -2 * lam * x := by
      have : lam * x ≤ |lam| * 1 := by
        calc lam * x ≤ |lam * x| := le_abs_self _
          _ = |lam| * x := by rw [abs_mul, abs_of_nonneg hx.1]
          _ ≤ |lam| * 1 := mul_le_mul_of_nonneg_left hx.2 (abs_nonneg _)
      linarith
    -- Actually, let's just put `-2 - 2 * |lam|` in `refine ⟨-2 - 2 * |lam|, ?_⟩`!
    linarith [Real.log_two_lt_d9]
  unfold twoEncObj at hG2_le
  unfold twoPtJ twoPtS
  rw [hF_eq]
  linarith

/-- **Step 3 neighborhood optimality:** In the one-dominant-encoder neighborhood,
    `G1Branch ρ lam ≤ twoPtJ ρ lam ap am bp bm`. -/
theorem one_encoder_nbhd_ge_G1 {ρ lam ap am bp bm : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hlam0 : 0 ≤ lam)
    (hap0 : 0 < ap) (hap1 : ap ≤ 1) (ham0 : 0 < am) (ham1 : am ≤ 1)
    (hbp0 : 0 ≤ bp) (hbp1 : bp ≤ 1) (hbm0 : 0 ≤ bm) (hbm1 : bm ≤ 1)
    (hmargin : lam * (max (twoPtP ap am) (twoPtQ ap am) / (2 * min ap am)) * (ρ ^ 2 + 1 / ρ) ≤
      1 / 2 - ρ ^ 2 * (ap * am)) :
    G1Branch ρ lam ≤ twoPtJ ρ lam ap am bp bm := by
  -- 1. `twoPtMI ρ ap am bp bm ≤ ρ² * (ap * am) * (bp * bm)` using `psiNats x ≤ x + x²`
  have hMI_le : twoPtMI ρ ap am bp bm ≤ ρ ^ 2 * (ap * am) * (bp * bm) := by
    unfold twoPtMI
    have hP0 := twoPtP_nonneg hap0.le ham0.le
    have hQ0 := twoPtQ_nonneg hap0.le ham0.le
    have hPb0 := twoPtP_nonneg hbp0 hbm0
    have hQb0 := twoPtQ_nonneg hbp0 hbm0
    have hρap : ρ * ap ≤ 1 := by nlinarith
    have hρam : ρ * am ≤ 1 := by nlinarith
    have h1 := psiNats_le_add_sq (by nlinarith : -1 ≤ ρ * ap * bp)
    have h2 := psiNats_le_add_sq (by nlinarith : -1 ≤ -(ρ * ap * bm))
    have h3 := psiNats_le_add_sq (by nlinarith : -1 ≤ -(ρ * am * bp))
    have h4 := psiNats_le_add_sq (by nlinarith : -1 ≤ ρ * am * bm)
    have hlin : twoPtP ap am * twoPtP bp bm * (ρ * ap * bp) +
        twoPtP ap am * twoPtQ bp bm * (-(ρ * ap * bm)) +
        twoPtQ ap am * twoPtP bp bm * (-(ρ * am * bp)) +
        twoPtQ ap am * twoPtQ bp bm * (ρ * am * bm) = 0 := by
      have hA := twoPt_mean_zero hap0.le ham0.le
      have hB := twoPt_mean_zero hbp0 hbm0
      have : (twoPtP ap am * ap + twoPtQ ap am * (-am)) *
          (twoPtP bp bm * bp + twoPtQ bp bm * (-bm)) = 0 := by rw [hA, zero_mul]
      linear_combination ρ * this
    have hsq : twoPtP ap am * twoPtP bp bm * (ρ * ap * bp) ^ 2 +
        twoPtP ap am * twoPtQ bp bm * (-(ρ * ap * bm)) ^ 2 +
        twoPtQ ap am * twoPtP bp bm * (-(ρ * am * bp)) ^ 2 +
        twoPtQ ap am * twoPtQ bp bm * (ρ * am * bm) ^ 2 = ρ ^ 2 * (ap * am) * (bp * bm) := by
      have hA := twoPt_var hap0.le ham0.le
      have hB := twoPt_var hbp0 hbm0
      have : (twoPtP ap am * ap ^ 2 + twoPtQ ap am * (-am) ^ 2) *
          (twoPtP bp bm * bp ^ 2 + twoPtQ bp bm * (-bm) ^ 2) = (ap * am) * (bp * bm) := by rw [hA, hB]
      linear_combination ρ ^ 2 * this
    have hsum := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left h1 (mul_nonneg hP0 hPb0))
                  (mul_le_mul_of_nonneg_left h2 (mul_nonneg hP0 hQb0)))
      (add_le_add (mul_le_mul_of_nonneg_left h3 (mul_nonneg hQ0 hPb0))
                  (mul_le_mul_of_nonneg_left h4 (mul_nonneg hQ0 hQb0)))
    linarith
  -- 2. `twoPtRate bp bm ≥ (bp * bm) / 2`
  have hrateB : (bp * bm) / 2 ≤ twoPtRate bp bm := by
    unfold twoPtRate
    have h1 := phiNats_ge_half_sq (by linarith : -1 ≤ bp) hbp1
    have h2 := phiNats_ge_half_sq (by linarith : -1 ≤ bm) hbm1
    have hBvar := twoPt_var hbp0 hbm0
    have hPb0 := twoPtP_nonneg hbp0 hbm0
    have hQb0 := twoPtQ_nonneg hbp0 hbm0
    nlinarith [mul_le_mul_of_nonneg_left h1 hPb0, mul_le_mul_of_nonneg_left h2 hQb0]
  -- 3. `twoPtF` hinge bound
  have hhinge := one_encoder_hinge_bound hρ0 hap0 ham0 hbp0 hbm0
  -- 4. Pointwise bound on `A`: `twoPtRate ap am - lam * (1 + ρ) * E|A| ≥ G1Branch ρ lam`
  have hA_ge : G1Branch ρ lam ≤ twoPtRate ap am - lam * (1 + ρ) * (twoPtP ap am * ap + twoPtQ ap am * am) := by
    unfold G1Branch twoPtRate
    have h1 := phiNats_sub_linear_ge_neg_log_cosh (by linarith : -1 ≤ ap) hap1 (by nlinarith : 0 ≤ (1 + ρ) * lam)
    have h2 := phiNats_sub_linear_ge_neg_log_cosh (by linarith : -1 ≤ am) ham1 (by nlinarith : 0 ≤ (1 + ρ) * lam)
    rw [abs_of_nonneg hap0.le] at h1
    rw [abs_of_nonneg ham0.le] at h2
    have hP0 := twoPtP_nonneg hap0.le ham0.le
    have hQ0 := twoPtQ_nonneg hap0.le ham0.le
    have hPQ := twoPtP_add_twoPtQ hap0.le ham0.le
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left h1 hP0) (mul_le_mul_of_nonneg_left h2 hQ0)
    linarith [show (twoPtP ap am + twoPtQ ap am) * (-Real.log (Real.cosh ((1 + ρ) * lam))) =
      -Real.log (Real.cosh ((1 + ρ) * lam)) by rw [hPQ, one_mul]]
  unfold twoPtJ twoPtS
  have hbm_nn : 0 ≤ bp * bm := mul_nonneg hbp0 hbm0
  nlinarith [mul_le_mul_of_nonneg_left hhinge hlam0]

end InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes
